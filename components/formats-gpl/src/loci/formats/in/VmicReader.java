/*
 * #%L
 * OME Bio-Formats package for reading and converting biological file formats.
 * %%
 * Copyright (C) 2005 - 2017 Open Microscopy Environment:
 *   - Board of Regents of the University of Wisconsin-Madison
 *   - Glencoe Software, Inc.
 *   - University of Dundee
 * %%
 * This program is free software: you can redistribute it and/or modify
 * it under the terms of the GNU General Public License as
 * published by the Free Software Foundation, either version 2 of the
 * License, or (at your option) any later version.
 *
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU General Public License for more details.
 *
 * You should have received a copy of the GNU General Public
 * License along with this program.  If not, see
 * <http://www.gnu.org/licenses/gpl-2.0.html>.
 * #L%
 */

package loci.formats.in;

import java.awt.Rectangle;
import java.io.File;
import java.io.FileNotFoundException;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.nio.file.FileSystem;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.nio.file.NoSuchFileException;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.Arrays;
import java.util.HashMap;
import java.util.zip.ZipEntry;
import java.util.zip.ZipFile;

import javax.xml.parsers.DocumentBuilder;
import javax.xml.parsers.DocumentBuilderFactory;
import javax.xml.parsers.ParserConfigurationException;

import org.w3c.dom.Document;
import org.w3c.dom.Element;
import org.w3c.dom.NamedNodeMap;
import org.w3c.dom.Node;
import org.w3c.dom.NodeList;
import org.xml.sax.SAXException;

import loci.common.ByteArrayHandle;
import loci.common.Location;
import loci.formats.CoreMetadata;
import loci.formats.FormatException;
import loci.formats.FormatTools;
import loci.formats.MetadataTools;
import loci.formats.SubResolutionFormatReader;
import loci.formats.meta.MetadataStore;
import ome.units.UNITS;
import ome.units.quantity.Length;

/**
 * Reader for PreciPoint .vmic whole slide images.
 *
 * A .vmic file is a zip archive that contains an inner zip archive
 * (Image.vmici) holding a Deep Zoom image pyramid: dzc_output.xml describes
 * the pyramid (TileSize, Overlap, Format, Size) and dzc_output_files/LEVEL/
 * COLUMN_ROW.EXT contains one JPEG tile per column and row of each level.
 * All known .vmic files use JPEG tiles; tiles that are missing (typically at
 * the edges of a level) are filled with white.
 *
 * @author Kai Wiechen kai.wiechen at pathologie-worms.de
 *
 * Region and tile handling adapted from:
 * https://github.com/usnistgov/pyramidio (DeepZoomImageReader)
 * @author Antoine Vandecreme
 *
 * .vmic format information from:
 * https://github.com/openslide/openslide/issues/168
 * https://lists.andrew.cmu.edu/pipermail/openslide-users/2015-December/001164.html
 */
public class VmicReader extends SubResolutionFormatReader {

  // -- Constants --

  /** Name of the inner zip archive that holds the Deep Zoom pyramid. */
  private static final String INNER_CONTAINER = "Image.vmici";

  /** Name of the Deep Zoom descriptor file within the inner archive. */
  private static final String DZI_FILE = "dzc_output.xml";

  /** Name of the folder holding the Deep Zoom tiles within the inner archive. */
  private static final String DZI_FILES = "dzc_output_files";

  /** Name of the scanner configuration file within the inner archive. */
  private static final String EXTENDED_METADATA = "VMCF/config.osc";

  /** Buffer size for extracting the inner zip archive to a temporary file. */
  private static final int BUFFER_SIZE = 8192;

  /**
   * Minimum size (in pixels) of a resolution level to expose. DZI levels below
   * this carry no information, and rounding can make consecutive levels
   * identical (e.g. 1x1 followed by 1x1), which makes image servers built on
   * Bio-Formats (e.g. QuPath) drop levels with the warning
   * "Resolution levels are out of order".
   */
  private static final int MIN_LEVEL_SIZE = 16;

  // -- Fields --

  /** Tile size in pixels. */
  private int tileSize;

  /** Tile overlap in pixels. */
  private int overlap;

  /** Tile file format as reported by the Deep Zoom descriptor. */
  private String format;

  /** Width of the full resolution image. */
  private int width;

  /** Height of the full resolution image. */
  private int height;

  /** Index of the highest resolution Deep Zoom level. */
  private int maxLevel;

  /**
   * File system over the inner zip archive
   */
  private transient FileSystem innerZipFs;

  /**
   * File system over the outer .vmic zip archive, when the inner archive was
   * opened in place. The inner file system reads through this one, so both
   * must stay open until the reader is closed.
   */
  private transient FileSystem outerZipFs;

  /**
   * Path of the temporary file holding the extracted inner zip archive, or
   * null if the inner archive was opened in place.
   */
  private transient String innerZipPath;

  /**
   * Helper reader used to decode the JPEG tiles.
   */
  private transient JPEGReader tileReader;

  // -- Constructor --

  public VmicReader() {
    super("PreciPoint VMIC", new String[] {"vmic"});
    domains = new String[] {FormatTools.HISTOLOGY_DOMAIN};
    suffixNecessary = true;
    suffixSufficient = true;
  }

  // -- IFormatReader API methods --

  /* @see loci.formats.FormatReader#isThisType(String, boolean) */
  @Override
  public boolean isThisType(String name, boolean open) {
    if (!super.isThisType(name, open)) {
      return false;
    }
    if (!open) {
      return true;
    }
    try (ZipFile outerZipFile = new ZipFile(Location.getMappedId(name))) {
      ZipEntry innerZipEntry = outerZipFile.getEntry(INNER_CONTAINER);
      if (innerZipEntry == null) {
        return false;
      }
      try (InputStream innerZip = outerZipFile.getInputStream(innerZipEntry)) {
        // check inner zip file magic numbers 0x50 0x4B ("PK")
        byte[] bytes = new byte[2];
        int read = innerZip.read(bytes, 0, 2);
        return read == 2 && bytes[0] == 0x50 && bytes[1] == 0x4B;
      }
    }
    catch (IOException e) {
      LOGGER.debug("I/O exception during isThisType() evaluation.", e);
      return false;
    }
  }

  /**
   * @see loci.formats.IFormatReader#openBytes(int, byte[], int, int, int, int)
   */
  @Override
  public byte[] openBytes(int no, byte[] buf, int x, int y, int w, int h)
    throws FormatException, IOException
  {
    FormatTools.checkPlaneParameters(this, no, buf.length, x, y, w, h);

    // white background fills any gaps left by missing edge tiles
    Arrays.fill(buf, (byte) 0xff);

    Rectangle region = new Rectangle(x, y, w, h);
    int level = maxLevel - resolution;

    int firstTileColumn = region.x / tileSize;
    if (tileSize * (firstTileColumn + 1) - overlap <= region.x) {
      firstTileColumn++;
    }
    int firstTileRow = region.y / tileSize;
    if (tileSize * (firstTileRow + 1) - overlap <= region.y) {
      firstTileRow++;
    }
    int lastTileColumn = (region.x + region.width) / tileSize;
    if (tileSize * lastTileColumn + overlap >= region.x + region.width &&
      lastTileColumn != 0)
    {
      lastTileColumn--;
    }
    int lastTileRow = (region.y + region.height) / tileSize;
    if (tileSize * lastTileRow + overlap >= region.y + region.height &&
      lastTileRow != 0)
    {
      lastTileRow--;
    }

    int dx = 0;
    for (int i = firstTileColumn; i <= lastTileColumn; i++) {
      int tx;
      int tw;
      if (i == firstTileColumn) {
        tx = region.x - firstTileColumn * tileSize;
        tw = (i == lastTileColumn) ? region.width : tileSize - tx;
        if (firstTileColumn != 0) {
          tx += overlap;
        }
      }
      else {
        tx = overlap;
        tw = (i == lastTileColumn) ? region.width - dx : tileSize;
      }

      int dy = 0;
      for (int j = firstTileRow; j <= lastTileRow; j++) {
        int ty;
        int th;
        if (j == firstTileRow) {
          ty = region.y - firstTileRow * tileSize;
          th = (j == lastTileRow) ? region.height : tileSize - ty;
          if (firstTileRow != 0) {
            ty += overlap;
          }
        }
        else {
          ty = overlap;
          th = (j == lastTileRow) ? region.height - dy : tileSize;
        }

        copyTile(buf, w, h, new Rectangle(tx, ty, tw, th), dx, dy,
          level, i, j);
        dy += th;
      }
      dx += tw;
    }
    return buf;
  }

  /* @see loci.formats.IFormatReader#getOptimalTileWidth() */
  @Override
  public int getOptimalTileWidth() {
    FormatTools.assertId(currentId, true, 1);
    return tileSize;
  }

  /* @see loci.formats.IFormatReader#getOptimalTileHeight() */
  @Override
  public int getOptimalTileHeight() {
    FormatTools.assertId(currentId, true, 1);
    return tileSize;
  }

  /* @see loci.formats.IFormatReader#openThumbBytes(int) */
  @Override
  public byte[] openThumbBytes(int no) throws FormatException, IOException {
    int currentResolution = getResolution();
    setResolution(getResolutionCount() - 1);
    byte[] thumb = super.openThumbBytes(no);
    setResolution(currentResolution);
    return thumb;
  }

  /* @see loci.formats.IFormatReader#close(boolean) */
  @Override
  public void close(boolean fileOnly) throws IOException {
    super.close(fileOnly);
    if (!fileOnly) {
      if (tileReader != null) {
        tileReader.close();
        tileReader = null;
      }
      closeInnerZip();
      tileSize = 0;
      overlap = 0;
      format = null;
      width = 0;
      height = 0;
      maxLevel = 0;
    }
  }

  // -- Internal FormatReader API methods --

  /* @see loci.formats.FormatReader#reopenFile() */
  @Override
  public void reopenFile() throws IOException {
    super.reopenFile();
    // the file systems over the inner (and outer) zip archives are
    // transient, so that memoization works; rebuild them here after
    // de-serialization
    try {
      initInnerFileSystem();
    }
    catch (FormatException e) {
      throw new IOException(e);
    }
  }

  /* @see loci.formats.FormatReader#initFile(String) */
  @Override
  public void initFile(String id) throws FormatException, IOException {
    super.initFile(id);

    initInnerFileSystem();
    initBasicMetadata();
    initExtendedMetadata();
  }

  // -- Helper methods --

  /**
   * Open file systems over the inner zip archive (Image.vmici) of the
   * current .vmic file. Inner archives larger than Integer.MAX_VALUE bytes
   * are extracted to a temporary file first, as the zip file system
   * provider cannot reliably open a large archive nested inside another
   * zip archive.
   */
  private void initInnerFileSystem() throws FormatException, IOException {
    closeInnerZip();

    try (ZipFile outerZipFile = new ZipFile(Location.getMappedId(currentId))) {
      ZipEntry innerZipEntry = outerZipFile.getEntry(INNER_CONTAINER);
      if (innerZipEntry == null) {
        throw new FormatException(
          "Missing " + INNER_CONTAINER + " in " + currentId);
      }

      if (innerZipEntry.getSize() > Integer.MAX_VALUE - 1L) {
        // extract the inner archive to a temporary file
        File tempFile = File.createTempFile("Image", ".vmici");
        tempFile.deleteOnExit();
        boolean extracted = false;
        try (InputStream innerZip = outerZipFile.getInputStream(innerZipEntry);
          OutputStream out = new FileOutputStream(tempFile))
        {
          byte[] buffer = new byte[BUFFER_SIZE];
          int len;
          while ((len = innerZip.read(buffer)) > 0) {
            out.write(buffer, 0, len);
          }
          extracted = true;
        }
        finally {
          if (!extracted) {
            tempFile.delete();
          }
        }
        innerZipPath = tempFile.getAbsolutePath();
        innerZipFs = FileSystems.newFileSystem(
          Paths.get(innerZipPath), (ClassLoader) null);
      }
      else {
        // open the inner archive directly from within the outer zip file;
        // NB: the outer file system must stay open for as long as the inner
        // one, as the inner file system reads the inner archive through it
        Path outerZip = Paths.get(Location.getMappedId(currentId));
        outerZipFs = FileSystems.newFileSystem(outerZip, (ClassLoader) null);
        boolean opened = false;
        try {
          Path innerZip = outerZipFs.getPath(INNER_CONTAINER);
          innerZipFs = FileSystems.newFileSystem(innerZip, (ClassLoader) null);
          opened = true;
        }
        finally {
          if (!opened) {
            outerZipFs.close();
            outerZipFs = null;
          }
        }
      }
    }
  }

  /**
   * Close the file systems over the inner and outer zip archives and
   * remove any temporary file created for the inner archive.
   */
  private void closeInnerZip() {
    if (innerZipFs != null) {
      try {
        innerZipFs.close();
      }
      catch (IOException e) {
        LOGGER.debug("Could not close inner zip file system", e);
      }
      innerZipFs = null;
    }
    if (outerZipFs != null) {
      try {
        outerZipFs.close();
      }
      catch (IOException e) {
        LOGGER.debug("Could not close outer zip file system", e);
      }
      outerZipFs = null;
    }
    if (innerZipPath != null) {
      try {
        Files.deleteIfExists(Paths.get(innerZipPath));
      }
      catch (IOException e) {
        LOGGER.warn("Could not delete temporary file {}", innerZipPath, e);
      }
      innerZipPath = null;
    }
  }

  /**
   * Parse dzc_output.xml and populate the core metadata: one series with
   * one CoreMetadata per Deep Zoom level, ordered from full resolution to
   * the smallest level.
   */
  private void initBasicMetadata() throws FormatException, IOException {
    try (InputStream is =
      Files.newInputStream(innerZipFs.getPath(DZI_FILE)))
    {
      DocumentBuilderFactory factory = DocumentBuilderFactory.newInstance();
      DocumentBuilder db = factory.newDocumentBuilder();
      Document doc = db.parse(is);
      Element imageNode = doc.getDocumentElement();
      if (!"Image".equals(imageNode.getNodeName())) {
        throw new FormatException("Unsupported Deep Zoom file: " + DZI_FILE);
      }

      try {
        tileSize = Integer.parseInt(imageNode.getAttribute("TileSize"));
        overlap = Integer.parseInt(imageNode.getAttribute("Overlap"));
      }
      catch (NumberFormatException e) {
        throw new FormatException("Invalid TileSize or Overlap in " + DZI_FILE);
      }
      format = imageNode.getAttribute("Format");
      if (tileSize < 1) {
        throw new FormatException("Invalid TileSize: " + tileSize);
      }
      if (overlap < 0) {
        throw new FormatException("Invalid Overlap: " + overlap);
      }
      if (format == null || format.trim().length() == 0) {
        throw new FormatException("Missing tile Format in " + DZI_FILE);
      }
      if (!"jpg".equalsIgnoreCase(format.trim()) &&
        !"jpeg".equalsIgnoreCase(format.trim()))
      {
        LOGGER.warn("Unexpected tile format '{}'; JPEG tiles are expected",
          format);
      }
      format = format.trim();

      NodeList childNodes = imageNode.getChildNodes();
      String w = null;
      String h = null;
      for (int i = 0; i < childNodes.getLength(); i++) {
        Node node = childNodes.item(i);
        if ("Size".equals(node.getNodeName())) {
          NamedNodeMap attributes = node.getAttributes();
          w = attributes.getNamedItem("Width").getNodeValue();
          h = attributes.getNamedItem("Height").getNodeValue();
        }
      }
      if (w == null || h == null) {
        throw new FormatException("Missing image Size in " + DZI_FILE);
      }
      try {
        width = Integer.parseInt(w);
        height = Integer.parseInt(h);
      }
      catch (NumberFormatException e) {
        throw new FormatException("Invalid image Size in " + DZI_FILE);
      }
      if (width < 1 || height < 1) {
        throw new FormatException("Invalid image Size: " + width + "x" + height);
      }
    }
    catch (ParserConfigurationException | SAXException e) {
      throw new IOException(e);
    }

    // index of the highest Deep Zoom level = ceil(log2(max(width, height))),
    // computed with integer arithmetic
    maxLevel = 32 - Integer.numberOfLeadingZeros(
      Math.max(width, height) - 1);

    // find the largest level that fits into a single tile; it makes the
    // most useful thumbnail
    int thumbLevel = 0;
    for (int level = maxLevel; level >= 0; level--) {
      if (levelSize(width, level) <= tileSize &&
        levelSize(height, level) <= tileSize)
      {
        thumbLevel = level;
        break;
      }
    }
    int thumbWidth = levelSize(width, thumbLevel);
    int thumbHeight = levelSize(height, thumbLevel);

    CoreMetadata m0 = core.get(0, 0);
    m0.interleaved = false;
    m0.littleEndian = false;
    m0.sizeX = width;
    m0.sizeY = height;
    m0.sizeZ = 1;
    m0.sizeT = 1;
    m0.sizeC = 3;
    m0.rgb = true;
    m0.imageCount = 1;
    m0.pixelType = FormatTools.UINT8;
    m0.dimensionOrder = "XYCZT";
    m0.metadataComplete = true;
    m0.indexed = false;
    m0.falseColor = false;

    m0.resolutionCount = 1;

    // deep zoom pyramid subresolutions, largest to smallest
    int previousWidth = width;
    int previousHeight = height;
    for (int i = maxLevel - 1; i >= 0; i--) {
      int levelWidth = (int) Math.round(width * Math.pow(2, i - maxLevel));
      int levelHeight = (int) Math.round(height * Math.pow(2, i - maxLevel));

      // stop at the smallest useful level; degenerate levels are never exposed,
      // so they are never read or written by clients (QuPath, bfconvert, ...)
      if (levelWidth < MIN_LEVEL_SIZE || levelHeight < MIN_LEVEL_SIZE) {
        break;
      }
      // levels must strictly decrease (QuPath rejects anything else)
      if (levelWidth >= previousWidth || levelHeight >= previousHeight) {
        break;
      }

      CoreMetadata ms = new CoreMetadata(this, 0);
      core.add(0, ms);
      ms.sizeX = levelWidth;
      ms.sizeY = levelHeight;
      ms.sizeT = m0.sizeT;
      ms.imageCount = m0.imageCount;
      ms.thumbnail = true;
      ms.resolutionCount = 1;
      m0.resolutionCount += 1;

      previousWidth = levelWidth;
      previousHeight = levelHeight;
    }

    // the smallest exposed level doubles as the thumbnail source
    m0.thumbSizeX = previousWidth;
    m0.thumbSizeY = previousHeight;
  }

  /**
   * Parse VMCF/config.osc and populate physical pixel size and objective
   * metadata. Values that are missing or unparsable are skipped with a
   * warning instead of breaking initialization.
   */
  private void initExtendedMetadata() throws FormatException, IOException {
    MetadataStore store = makeFilterMetadata();
    MetadataTools.populatePixels(store, this);

    HashMap<String, String> metaDataMap = new HashMap<>();
    metaDataMap.put("ShortName", null);
    metaDataMap.put("Magnification", null);
    metaDataMap.put("PixelPerMicron", null);

    try (InputStream is =
      Files.newInputStream(innerZipFs.getPath(EXTENDED_METADATA)))
    {
      DocumentBuilderFactory factory = DocumentBuilderFactory.newInstance();
      DocumentBuilder db = factory.newDocumentBuilder();
      Document doc = db.parse(is);
      Element imageNode = doc.getDocumentElement();
      if (!imageNode.getNodeName().contains("ObjectScanConfig")) {
        throw new IOException("Unsupported config.osc file.");
      }

      NodeList outerChildNodes = imageNode.getChildNodes();
      int outerLength = outerChildNodes.getLength();
      for (int i = 0; i < outerLength; i++) {
        Node outerNode = outerChildNodes.item(i);
        if (outerNode.getNodeName().contains("Objective") ||
          outerNode.getNodeName().contains("CombinedOpticalConfig"))
        {
          NodeList innerChildNodes = outerNode.getChildNodes();
          int innerLength = innerChildNodes.getLength();
          for (int j = 0; j < innerLength; j++) {
            Node innerNode = innerChildNodes.item(j);
            String nodeName = innerNode.getNodeName().replace(
              "ObjectScanConfig:", "");
            if (metaDataMap.containsKey(nodeName)) {
              metaDataMap.put(nodeName, innerNode.getTextContent());
            }
          }
        }
      }
    }
    catch (NoSuchFileException | FileNotFoundException e) {
      // the scanner configuration file is optional
      LOGGER.warn("No {} found; scanner metadata will not be populated",
        EXTENDED_METADATA);
      return;
    }
    catch (ParserConfigurationException | SAXException e) {
      throw new IOException(e);
    }

    String pixelPerMicron = metaDataMap.get("PixelPerMicron");
    if (pixelPerMicron == null || pixelPerMicron.trim().length() == 0) {
      LOGGER.warn("PixelPerMicron not found; physical size will not be set");
    }
    else {
      try {
        double micron = Double.parseDouble(pixelPerMicron.trim());
        if (micron > 0) {
          Length physicalSize = FormatTools.createLength(
            1 / micron, UNITS.MICROMETER);
          // physical size per pixel is the same for every pyramid level;
          // in flattened view each level is its own series
          for (int s = 0; s < getSeriesCount(); s++) {
            store.setPixelsPhysicalSizeX(physicalSize, s);
            store.setPixelsPhysicalSizeY(physicalSize, s);
          }
        }
        else {
          LOGGER.warn("Invalid PixelPerMicron value: {}", pixelPerMicron);
        }
      }
      catch (NumberFormatException e) {
        LOGGER.warn("Could not parse PixelPerMicron value: {}", pixelPerMicron);
      }
    }

    String shortName = metaDataMap.get("ShortName");
    String magnification = metaDataMap.get("Magnification");
    if (shortName == null || shortName.trim().length() == 0 ||
      magnification == null || magnification.trim().length() == 0)
    {
      LOGGER.warn("Objective metadata missing; objective will not be set");
    }
    else {
      store.setInstrumentID(MetadataTools.createLSID("Instrument", 0), 0);
      store.setMicroscopeManufacturer("PreciPoint", 0);
      String objectiveId = MetadataTools.createLSID("Objective", 0, 0);
      store.setObjectiveID(objectiveId, 0, 0);
      store.setObjectiveModel(shortName.trim(), 0, 0);
      store.setObjectiveManufacturer("PreciPoint", 0, 0);
      for (int s = 0; s < getSeriesCount(); s++) {
        store.setObjectiveSettingsID(objectiveId, s);
      }
      try {
        store.setObjectiveNominalMagnification(
          Double.parseDouble(magnification.trim()), 0, 0);
      }
      catch (NumberFormatException e) {
        LOGGER.warn("Could not parse Magnification value: {}", magnification);
      }
    }
  }

  /**
   * Get the width or height of the given Deep Zoom level:
   * ceil(fullSize / 2^(maxLevel - level)).
   */
  private int levelSize(int fullSize, int level) {
    return (int) Math.ceil(fullSize * Math.pow(2, level - maxLevel));
  }

  /**
   * Get the path of the given tile within the inner zip archive.
   */
  private String getTilePath(int level, int column, int row) {
    return DZI_FILES + "/" + level + "/" + column + "_" + row + "." + format;
  }

  /**
   * Decode the given region of a single JPEG tile with a JPEGReader and
   * copy it into the destination plane buffer, which uses the planar RGB
   * layout implied by {@link #isInterleaved()} being false. Missing tiles
   * are left white.
   *
   * @param buf the destination plane buffer (planar RGB)
   * @param planeWidth width of the destination plane
   * @param planeHeight height of the destination plane
   * @param area region within the tile to copy
   * @param dx x position of the region within the destination plane
   * @param dy y position of the region within the destination plane
   * @param level Deep Zoom level of the tile
   * @param column tile column
   * @param row tile row
   */
  private void copyTile(byte[] buf, int planeWidth, int planeHeight,
    Rectangle area, int dx, int dy, int level, int column, int row)
    throws FormatException, IOException
  {
    String tilePath = getTilePath(level, column, row);
    Path entry = innerZipFs.getPath(tilePath);
    if (!Files.exists(entry)) {
      LOGGER.debug("Missing tile {}", tilePath);
      return;
    }

    byte[] tileData = Files.readAllBytes(entry);
    String tileId = "vmic:" + tilePath;
    Location.mapFile(tileId, new ByteArrayHandle(tileData));
    try {
      if (tileReader == null) {
        tileReader = new JPEGReader();
        tileReader.getMetadataOptions().setMetadataLevel(MetadataLevel.MINIMUM);
      }
      tileReader.setId(tileId);

      // clamp the requested region to the actual (possibly clipped) tile
      int tw = tileReader.getSizeX();
      int th = tileReader.getSizeY();
      int sx = Math.min(area.x, Math.max(tw - 1, 0));
      int sy = Math.min(area.y, Math.max(th - 1, 0));
      int sw = Math.min(area.width, tw - sx);
      int sh = Math.min(area.height, th - sy);
      if (sw < 1 || sh < 1) {
        return;
      }

      byte[] tile = new byte[sw * sh * 3];
      tileReader.openBytes(0, tile, sx, sy, sw, sh);

      // copy channel by channel, row by row
      for (int c = 0; c < 3; c++) {
        int srcChannelOffset = c * sw * sh;
        int destChannelOffset = c * planeWidth * planeHeight;
        for (int r = 0; r < sh; r++) {
          System.arraycopy(tile, srcChannelOffset + r * sw,
            buf, destChannelOffset + (dy + r) * planeWidth + dx, sw);
        }
      }
    }
    finally {
      try {
        tileReader.close(false);
      }
      catch (IOException e) {
        LOGGER.debug("Could not close tile reader", e);
      }
      Location.mapFile(tileId, null);
    }
  }

}
