(function (global) {
  'use strict';

  var VACANT = 0;
  var TREE = 1;
  var BURNING = 2;
  var RECENT_BASE = -1;
  var DECAY_FRAMES = 48;
  var IGNITION_FRAMES = 3;

  var PALETTES = {
    mineral: {
      ground: '#f1f3f2',
      empty: '#e6ebe8',
      trees: ['#255e45', '#28664b', '#327356'],
      bolt: '#f59b42',
      fire: '#d14124',
      cool1: '#a83b24',
      cool2: '#7a3a2b',
      char: '#b6bdb9',
      ash: '#cdd4d0',
      reticle: '#141918',
      plotGrid: '#d7ddda',
      plotAxis: '#9aa4a0',
      plotInk: '#141918',
      plotMuted: '#4c5854',
      plotPoint: '#28664b',
      plotExcluded: '#8b9691',
      plotFit: '#d14124',
      plotBg: 'transparent'
    },
    mineralBar: {
      ground: '#141918',
      plotGrid: '#28312e',
      plotAxis: '#7d8b85',
      plotInk: '#f1f3f2',
      plotMuted: '#a9b5af',
      plotPoint: '#5ba882',
      plotExcluded: '#7d8b85',
      plotFit: '#f06e50',
      plotBg: 'transparent'
    },
    nocturne: {
      ground: '#0a0b0d',
      empty: '#121518',
      trees: ['#1e553b', '#246646', '#2c7853'],
      bolt: '#ffd166',
      fire: '#e85d2a',
      cool1: '#b8431e',
      cool2: '#6e2a17',
      char: '#2c2320',
      ash: '#1a1b1e',
      reticle: '#e4e7ea',
      plotGrid: '#22282d',
      plotAxis: '#4a535a',
      plotInk: '#e4e7ea',
      plotMuted: '#9aa2ac',
      plotPoint: '#3ea373',
      plotExcluded: '#5e6870',
      plotFit: '#e85d2a',
      plotBg: 'transparent'
    },
    classic: {
      ground: '#1a1a1a',
      empty: '#202020',
      trees: ['#1f7a1f', '#228b22', '#299c29'],
      bolt: '#fff080',
      fire: '#ffbf00',
      cool1: '#d98c00',
      cool2: '#8a4f00',
      char: '#382a18',
      ash: '#292420',
      reticle: '#ffffff',
      plotGrid: '#2c2c2c',
      plotAxis: '#666666',
      plotInk: '#f0f0f0',
      plotMuted: '#a0a0a0',
      plotPoint: '#3cb043',
      plotExcluded: '#6b6b6b',
      plotFit: '#ffbf00',
      plotBg: 'transparent'
    }
  };

  // Seedable PRNG matching TanishkBansode/forestfire (cyrb128 + sfc32)
  function cyrb128(str) {
    var h1 = 1779033703, h2 = 3144134277, h3 = 1013904242, h4 = 2773480762;
    for (var i = 0; i < str.length; i++) {
      var k = str.charCodeAt(i);
      h1 = h2 ^ Math.imul(h1 ^ k, 597399067);
      h2 = h3 ^ Math.imul(h2 ^ k, 2869860233);
      h3 = h4 ^ Math.imul(h3 ^ k, 951274213);
      h4 = h1 ^ Math.imul(h4 ^ k, 2716044179);
    }
    h1 = Math.imul(h3 ^ (h1 >>> 18), 597399067);
    h2 = Math.imul(h4 ^ (h2 >>> 22), 2869860233);
    h3 = Math.imul(h1 ^ (h3 >>> 17), 951274213);
    h4 = Math.imul(h2 ^ (h4 >>> 19), 2716044179);
    return [(h1 ^ h2 ^ h3 ^ h4) >>> 0, (h2 ^ h1) >>> 0, (h3 ^ h1) >>> 0, (h4 ^ h1) >>> 0];
  }

  function createRng(seedStr) {
    var s = cyrb128(String(seedStr));
    var a = s[0], b = s[1], c = s[2], d = s[3];
    return function () {
      a |= 0; b |= 0; c |= 0; d |= 0;
      var t = (a + b | 0) + d | 0;
      d = d + 1 | 0;
      a = b ^ (b >>> 9);
      b = c + (c << 3) | 0;
      c = (c << 21) | (c >>> 11);
      c = c + t | 0;
      return (t >>> 0) / 4294967296;
    };
  }

  function hashBucket(x, y) {
    var h = Math.imul(x + 37, 374761393) + Math.imul(y + 91, 668265263);
    h = Math.imul(h ^ (h >>> 13), 1274126177);
    return ((h ^ (h >>> 16)) >>> 0) % 3;
  }

  function createSim(options) {
    var opts = options || {};
    var cols = opts.cols || 180;
    var rows = opts.rows || 128;
    var total = cols * rows;
    var p = typeof opts.p === 'number' ? opts.p : 0.01;
    var f = typeof opts.f === 'number' ? opts.f : 0.00001;
    var stepsPerFrame = typeof opts.stepsPerFrame === 'number' ? opts.stepsPerFrame : 2500;
    var animateFires = opts.animateFires !== false;
    var seed = opts.seed != null ? String(opts.seed) : '42';
    var paletteName = opts.palette && PALETTES[opts.palette] ? opts.palette : 'mineral';

    var grid = new Int16Array(total);
    var mask = new Uint8Array(total);
    var shade = new Uint8Array(total);
    var queueA = new Int32Array(total);
    var queueB = new Int32Array(total);
    var activeLen = 0;

    var rng = createRng(seed);
    var activeCells = total;
    var isFireActive = false;
    var currentFireSize = 0;
    var recordCurrentFire = true;
    var ignitionAge = 0;
    var firePaceTick = 0;
    var steps = 0;
    var treeCount = 0;
    var totalFires = 0;
    var maxFire = 0;
    var fireStats = new Map();
    var decayDirty = false;
    var statsDirty = true;
    var glints = [];

    for (var y = 0; y < rows; y++) {
      for (var x = 0; x < cols; x++) {
        shade[y * cols + x] = hashBucket(x, y);
      }
    }

    function applyMaskRect(x0, y0, x1, y1) {
      mask.fill(0);
      var cx0 = Math.max(0, Math.min(cols, x0 | 0));
      var cy0 = Math.max(0, Math.min(rows, y0 | 0));
      var cx1 = Math.max(0, Math.min(cols, x1 | 0));
      var cy1 = Math.max(0, Math.min(rows, y1 | 0));
      var blocked = 0;
      for (var ry = cy0; ry < cy1; ry++) {
        var rowOff = ry * cols;
        for (var rx = cx0; rx < cx1; rx++) {
          var idx = rowOff + rx;
          mask[idx] = 1;
          blocked++;
          if (grid[idx] === TREE) treeCount--;
          grid[idx] = VACANT;
        }
      }
      if (isFireActive && activeLen > 0) {
        var kept = 0;
        for (var i = 0; i < activeLen; i++) {
          var qi = queueA[i];
          if (!mask[qi]) queueA[kept++] = qi;
        }
        activeLen = kept;
        if (activeLen === 0) {
          isFireActive = false;
          currentFireSize = 0;
        }
      }
      activeCells = Math.max(1, total - blocked);
      statsDirty = true;
    }

    if (opts.maskRect) {
      applyMaskRect(opts.maskRect.x0, opts.maskRect.y0, opts.maskRect.x1, opts.maskRect.y1);
    }

    function recordFire(size) {
      if (size <= 0) return;
      fireStats.set(size, (fireStats.get(size) || 0) + 1);
      totalFires++;
      if (size > maxFire) maxFire = size;
      statsDirty = true;
    }

    function startFireAtIndex(idx, shouldRecord) {
      if (mask[idx] || grid[idx] !== TREE) return false;
      isFireActive = true;
      recordCurrentFire = shouldRecord !== false;
      ignitionAge = IGNITION_FRAMES;
      grid[idx] = BURNING;
      treeCount--;
      currentFireSize = 1;
      queueA[0] = idx;
      activeLen = 1;
      return true;
    }

    function spreadWave() {
      var nextLen = 0;
      var w = cols;
      var h = rows;
      var decayVal = RECENT_BASE - DECAY_FRAMES + 1;

      for (var i = 0; i < activeLen; i++) {
        var idx = queueA[i];
        var x = idx % w;
        var y = (idx - x) / w;
        var y0 = y > 0 ? y - 1 : 0;
        var y1 = y < h - 1 ? y + 1 : h - 1;
        var x0 = x > 0 ? x - 1 : 0;
        var x1 = x < w - 1 ? x + 1 : w - 1;

        for (var ny = y0; ny <= y1; ny++) {
          var rowOff = ny * w;
          for (var nx = x0; nx <= x1; nx++) {
            var ni = rowOff + nx;
            if (!mask[ni] && grid[ni] === TREE) {
              grid[ni] = BURNING;
              treeCount--;
              currentFireSize++;
              queueB[nextLen++] = ni;
            }
          }
        }
        grid[idx] = decayVal;
        decayDirty = true;
      }

      var tmp = queueA;
      queueA = queueB;
      queueB = tmp;
      activeLen = nextLen;
      if (ignitionAge > 0) ignitionAge--;

      if (activeLen === 0) {
        isFireActive = false;
        if (recordCurrentFire) recordFire(currentFireSize);
        currentFireSize = 0;
        recordCurrentFire = true;
      }
    }

    function resolveFireInstant(shouldRecord, leaveDecay) {
      var head = 0;
      var tail = activeLen;
      var w = cols;
      var h = rows;
      var decayVal = leaveDecay ? (RECENT_BASE - DECAY_FRAMES + 1) : VACANT;

      while (head < tail) {
        var idx = queueA[head++];
        var x = idx % w;
        var y = (idx - x) / w;
        var y0 = y > 0 ? y - 1 : 0;
        var y1 = y < h - 1 ? y + 1 : h - 1;
        var x0 = x > 0 ? x - 1 : 0;
        var x1 = x < w - 1 ? x + 1 : w - 1;

        for (var ny = y0; ny <= y1; ny++) {
          var rowOff = ny * w;
          for (var nx = x0; nx <= x1; nx++) {
            var ni = rowOff + nx;
            if (!mask[ni] && grid[ni] === TREE) {
              grid[ni] = BURNING;
              treeCount--;
              currentFireSize++;
              queueA[tail++] = ni;
            }
          }
        }
        grid[idx] = decayVal;
      }

      if (leaveDecay) decayDirty = true;
      activeLen = 0;
      isFireActive = false;
      ignitionAge = 0;
      if (shouldRecord) recordFire(currentFireSize);
      currentFireSize = 0;
      recordCurrentFire = true;
    }

    function decayBurned() {
      if (!decayDirty) return;
      var anyLeft = false;
      for (var i = 0; i < total; i++) {
        var s = grid[i];
        if (s <= RECENT_BASE) {
          s++;
          if (s > RECENT_BASE) grid[i] = VACANT;
          else {
            grid[i] = s;
            anyLeft = true;
          }
        }
      }
      decayDirty = anyLeft;
    }

    function decayGlints() {
      if (!glints.length) return;
      var next = [];
      for (var i = 0; i < glints.length; i++) {
        var g = glints[i];
        g.ttl--;
        if (g.ttl > 0) next.push(g);
      }
      glints = next;
    }

    function runGrowthSteps() {
      var maxSteps = stepsPerFrame;
      for (var i = 0; i < maxSteps; i++) {
        var ig = (rng() * total) | 0;
        if (!mask[ig] && grid[ig] === VACANT && rng() < p) {
          grid[ig] = TREE;
          treeCount++;
        }
        var il = (rng() * total) | 0;
        if (!mask[il] && grid[il] === TREE && rng() < f) {
          steps += i + 1;
          startFireAtIndex(il, true);
          return;
        }
      }
      steps += maxSteps;
    }

    function pickVisibleClusterSeed(visibleRows) {
      var maxRow = Math.min(rows, visibleRows || rows);
      var visited = new Uint8Array(total);
      var bfs = new Int32Array(total);
      var bestIdx = -1;
      var bestSize = 0;

      // Choose a real connected visible cluster (>= 25 trees) for the initial frame only;
      // all subsequent strikes remain pure uniform random lightning.
      for (var attempt = 0; attempt < 180; attempt++) {
        var cy = (rng() * maxRow) | 0;
        var cx = (rng() * cols) | 0;
        var start = cy * cols + cx;
        if (mask[start] || grid[start] !== TREE || visited[start]) continue;

        var head = 0, tail = 0;
        visited[start] = 1;
        bfs[tail++] = start;
        while (head < tail && tail < 400) {
          var cur = bfs[head++];
          var x = cur % cols;
          var y = (cur - x) / cols;
          var y0 = y > 0 ? y - 1 : 0;
          var y1 = y < rows - 1 ? y + 1 : rows - 1;
          var x0 = x > 0 ? x - 1 : 0;
          var x1 = x < cols - 1 ? x + 1 : cols - 1;
          for (var ny = y0; ny <= y1; ny++) {
            var rowOff = ny * cols;
            for (var nx = x0; nx <= x1; nx++) {
              var ni = rowOff + nx;
              if (!mask[ni] && !visited[ni] && grid[ni] === TREE) {
                visited[ni] = 1;
                bfs[tail++] = ni;
              }
            }
          }
        }

        if (tail >= 25 && tail <= 380) return start;
        if (tail > bestSize) {
          bestSize = tail;
          bestIdx = start;
        }
      }
      return bestIdx;
    }

    function warmup(recordFires, burnInFires, startWithActiveFire, visibleRows) {
      var targetTotal = (burnInFires || 0) + (recordFires || 0);
      if (targetTotal <= 0) return;

      var k = Math.min(1 / Math.max(p, 1e-6), 0.1 / Math.max(f, 1e-9));
      if (!isFinite(k) || k < 1) k = 1;
      var pEff = Math.min(1, p * k);
      var fEff = Math.min(0.1, f * k);

      var seenFires = 0;
      var iters = 0;
      var maxIters = 1200000;

      while (seenFires < targetTotal && iters < maxIters) {
        var ig = (rng() * total) | 0;
        if (!mask[ig] && grid[ig] === VACANT && (pEff >= 1 || rng() < pEff)) {
          grid[ig] = TREE;
          treeCount++;
        }
        var il = (rng() * total) | 0;
        if (!mask[il] && grid[il] === TREE && rng() < fEff) {
          startFireAtIndex(il, false);
          resolveFireInstant(seenFires >= (burnInFires || 0), false);
          seenFires++;
        }
        iters++;
      }

      var recoverIters = 0;
      while (treeCount / activeCells < 0.36 && recoverIters < 260000) {
        var rg = (rng() * total) | 0;
        if (!mask[rg] && grid[rg] === VACANT && (pEff >= 1 || rng() < pEff)) {
          grid[rg] = TREE;
          treeCount++;
        }
        var rl = (rng() * total) | 0;
        if (!mask[rl] && grid[rl] === TREE && rng() < fEff) {
          startFireAtIndex(rl, false);
          resolveFireInstant(true, false);
        }
        recoverIters++;
      }
      iters += recoverIters;
      steps += Math.round(iters * k);

      if (startWithActiveFire) {
        var idx = pickVisibleClusterSeed(visibleRows);
        if (idx !== -1) {
          startFireAtIndex(idx, true);
          for (var w = 0; w < 4 && isFireActive; w++) spreadWave();
        }
      }
      statsDirty = true;
    }

    function advanceFires(count) {
      var target = Math.max(1, Math.min(2000, Math.round(count || 100)));
      var k = Math.min(1 / Math.max(p, 1e-6), 0.1 / Math.max(f, 1e-9));
      if (!isFinite(k) || k < 1) k = 1;
      var pEff = Math.min(1, p * k);
      var fEff = Math.min(0.1, f * k);

      if (isFireActive) resolveFireInstant(recordCurrentFire, false);

      var logged = 0;
      var iters = 0;
      var maxIters = 1500000;
      while (logged < target && iters < maxIters) {
        var ig = (rng() * total) | 0;
        if (!mask[ig] && grid[ig] === VACANT && (pEff >= 1 || rng() < pEff)) {
          grid[ig] = TREE;
          treeCount++;
        }
        var il = (rng() * total) | 0;
        if (!mask[il] && grid[il] === TREE && rng() < fEff) {
          startFireAtIndex(il, true);
          resolveFireInstant(true, false);
          logged++;
        }
        iters++;
      }

      steps += Math.round(iters * k);
      statsDirty = true;
      return logged;
    }

    function stepFrame() {
      decayGlints();
      decayBurned();
      if (isFireActive) {
        if (animateFires) {
          firePaceTick = (firePaceTick + 1) & 1;
          if (firePaceTick === 0) spreadWave();
        } else {
          resolveFireInstant(recordCurrentFire, true);
        }
      } else {
        firePaceTick = 0;
        runGrowthSteps();
      }
    }

    function igniteAt(cx, cy) {
      if (cx < 0 || cx >= cols || cy < 0 || cy >= rows) return { hit: 'masked' };
      var idx = cy * cols + cx;
      if (mask[idx]) return { hit: 'masked' };

      if (grid[idx] === TREE) {
        if (isFireActive) {
          grid[idx] = BURNING;
          treeCount--;
          currentFireSize++;
          queueA[activeLen++] = idx;
          ignitionAge = IGNITION_FRAMES;
          return { hit: 'tree' };
        }
        startFireAtIndex(idx, true);
        return { hit: 'tree' };
      }

      glints.push({ x: cx, y: cy, ttl: 4 });
      return { hit: 'empty' };
    }

    function strikeRandom(visibleRows) {
      if (treeCount === 0) return false;
      var maxRow = Math.min(rows, visibleRows || rows);
      for (var attempt = 0; attempt < 240; attempt++) {
        var cy = (rng() * maxRow) | 0;
        var cx = (rng() * cols) | 0;
        var idx = cy * cols + cx;
        if (!mask[idx] && grid[idx] === TREE) {
          if (isFireActive) {
            grid[idx] = BURNING;
            treeCount--;
            currentFireSize++;
            queueA[activeLen++] = idx;
            ignitionAge = IGNITION_FRAMES;
            return true;
          }
          return startFireAtIndex(idx, true);
        }
      }
      for (var i = 0; i < total; i++) {
        if (!mask[i] && grid[i] === TREE) {
          if (isFireActive) {
            grid[i] = BURNING;
            treeCount--;
            currentFireSize++;
            queueA[activeLen++] = i;
            ignitionAge = IGNITION_FRAMES;
            return true;
          }
          return startFireAtIndex(i, true);
        }
      }
      return false;
    }

    function reset(resetOpts) {
      var ro = resetOpts || {};
      if (typeof ro.p === 'number') p = ro.p;
      if (typeof ro.f === 'number') f = ro.f;
      if (typeof ro.stepsPerFrame === 'number') stepsPerFrame = ro.stepsPerFrame;
      if (typeof ro.animateFires === 'boolean') animateFires = ro.animateFires;
      if (ro.seed != null) seed = String(ro.seed);
      if (ro.palette && PALETTES[ro.palette]) paletteName = ro.palette;

      grid.fill(VACANT);
      glints = [];
      activeLen = 0;
      isFireActive = false;
      currentFireSize = 0;
      recordCurrentFire = true;
      ignitionAge = 0;
      steps = 0;
      treeCount = 0;
      totalFires = 0;
      maxFire = 0;
      decayDirty = false;
      fireStats.clear();
      rng = createRng(seed);

      if (ro.maskRect) {
        applyMaskRect(ro.maskRect.x0, ro.maskRect.y0, ro.maskRect.x1, ro.maskRect.y1);
      }
      if (ro.warmupFires > 0 || ro.burnInFires > 0) {
        warmup(ro.warmupFires || 0, ro.burnInFires || 0, !!ro.startWithActiveFire, ro.visibleRows);
      }
      statsDirty = true;
    }

    function getLogBins(binBase) {
      if (fireStats.size === 0 || totalFires === 0) return [];
      var base = binBase || 1.5;
      var sizes = Array.from(fireStats.keys()).sort(function (a, b) { return a - b; });
      var maxS = sizes[sizes.length - 1];

      var edges = [1];
      var edge = 1;
      while (edge <= maxS) {
        edge *= base;
        var rounded = Math.round(edge);
        if (rounded > edges[edges.length - 1]) edges.push(rounded);
      }
      edges.push(Math.max(edges[edges.length - 1] + 1, Math.round(edge * base)));

      var bins = [];
      var di = 0;
      for (var i = 0; i < edges.length - 1; i++) {
        var bMin = edges[i];
        var bMax = edges[i + 1];
        if (bMin >= bMax) continue;
        var bWidth = bMax - bMin;
        var count = 0;
        var weightedSum = 0;

        while (di < sizes.length && sizes[di] < bMin) di++;
        var k = di;
        while (k < sizes.length && sizes[k] < bMax) {
          var s = sizes[k];
          var c = fireStats.get(s);
          count += c;
          weightedSum += s * c;
          k++;
        }

        if (count > 0) {
          bins.push({
            min: bMin,
            max: bMax - 1,
            count: count,
            meanSize: weightedSum / count,
            density: count / (bWidth * totalFires)
          });
        }
      }
      return bins;
    }

    function getPowerLawFit(bins) {
      if (totalFires < 30 || maxFire < 20) return null;
      var cutoff = maxFire * 0.5;
      var fitBins = bins.filter(function (b) {
        return b.count >= 2 && b.meanSize < cutoff;
      });
      if (fitBins.length < 5) return null;

      var sx = 0, sy = 0, sxx = 0, sxy = 0;
      var n = fitBins.length;
      for (var i = 0; i < n; i++) {
        var lx = Math.log10(fitBins[i].meanSize);
        var ly = Math.log10(fitBins[i].density);
        sx += lx;
        sy += ly;
        sxx += lx * lx;
        sxy += lx * ly;
      }
      var denom = n * sxx - sx * sx;
      if (denom <= 0) return null;
      var slope = (n * sxy - sx * sy) / denom;
      var intercept = (sy - slope * sx) / n;
      var yMean = sy / n;
      var ssTot = 0, ssRes = 0;
      for (var j = 0; j < n; j++) {
        var xl = Math.log10(fitBins[j].meanSize);
        var yl = Math.log10(fitBins[j].density);
        ssTot += (yl - yMean) * (yl - yMean);
        var err = yl - (slope * xl + intercept);
        ssRes += err * err;
      }
      var r2 = ssTot > 0 ? Math.max(0, 1 - ssRes / ssTot) : 0;

      return {
        tau: -slope,
        slope: slope,
        intercept: intercept,
        r2: r2,
        xMin: fitBins[0].meanSize,
        xMax: fitBins[n - 1].meanSize,
        binCount: n
      };
    }

    function renderSlice(canvas, sliceOpts) {
      if (!canvas) return;
      var so = sliceOpts || {};
      var cellPx = so.cellPx || 8;
      var tileSize = Math.max(1, cellPx - (so.seam === 0 ? 0 : 1));
      var startRow = so.startRow || 0;
      var viewCols = Math.min(cols, so.cols || cols);
      var viewRows = Math.min(rows - startRow, so.rows || (rows - startRow));
      if (viewCols <= 0 || viewRows <= 0) return;

      var cssW = viewCols * cellPx;
      var cssH = viewRows * cellPx;
      var dpr = Math.min(global.devicePixelRatio || 1, 2);
      var backW = Math.round(cssW * dpr);
      var backH = Math.round(cssH * dpr);

      if (canvas.width !== backW || canvas.height !== backH) {
        canvas.width = backW;
        canvas.height = backH;
        canvas.style.width = cssW + 'px';
        canvas.style.height = cssH + 'px';
      }

      var ctx = canvas.getContext('2d');
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      ctx.imageSmoothingEnabled = false;

      var pal = PALETTES[paletteName] || PALETTES.mineral;
      ctx.fillStyle = pal.ground;
      ctx.fillRect(0, 0, cssW, cssH);

      var emptyCoords = [];
      var t0 = [], t1 = [], t2 = [];
      var fire = [], cool1 = [], cool2 = [], ch = [], ash = [];

      for (var ry = 0; ry < viewRows; ry++) {
        var gy = startRow + ry;
        var rowOff = gy * cols;
        var py = ry * cellPx;
        for (var cx = 0; cx < viewCols; cx++) {
          var idx = rowOff + cx;
          if (mask[idx]) continue;
          var s = grid[idx];
          var px = cx * cellPx;
          if (s === VACANT) {
            emptyCoords.push(px, py);
          } else if (s === TREE) {
            var b = shade[idx];
            if (b === 0) t0.push(px, py);
            else if (b === 1) t1.push(px, py);
            else t2.push(px, py);
          } else if (s === BURNING) {
            fire.push(px, py);
          } else if (s <= -38) {
            cool1.push(px, py);
          } else if (s <= -26) {
            cool2.push(px, py);
          } else if (s <= -13) {
            ch.push(px, py);
          } else {
            ash.push(px, py);
          }
        }
      }

      function paint(color, coords) {
        if (!coords.length) return;
        ctx.fillStyle = color;
        for (var i = 0; i < coords.length; i += 2) {
          ctx.fillRect(coords[i], coords[i + 1], tileSize, tileSize);
        }
      }

      paint(pal.empty, emptyCoords);
      paint(pal.trees[0], t0);
      paint(pal.trees[1], t1);
      paint(pal.trees[2], t2);
      paint(pal.ash, ash);
      paint(pal.char, ch);
      paint(pal.cool2, cool2);
      paint(pal.cool1, cool1);
      paint(ignitionAge > 0 ? pal.bolt : pal.fire, fire);

      if (glints.length) {
        ctx.strokeStyle = pal.fire;
        ctx.lineWidth = 1;
        for (var gi = 0; gi < glints.length; gi++) {
          var gl = glints[gi];
          if (gl.y >= startRow && gl.y < startRow + viewRows && gl.x < viewCols) {
            ctx.strokeRect(gl.x * cellPx + 0.5, (gl.y - startRow) * cellPx + 0.5, tileSize - 1, tileSize - 1);
          }
        }
      }

      var hover = so.hoverCell;
      if (hover && hover.x >= 0 && hover.x < viewCols && hover.y >= startRow && hover.y < startRow + viewRows) {
        var hi = hover.y * cols + hover.x;
        if (!mask[hi]) {
          ctx.strokeStyle = pal.reticle;
          ctx.lineWidth = 1;
          ctx.strokeRect(hover.x * cellPx + 0.5, (hover.y - startRow) * cellPx + 0.5, tileSize - 1, tileSize - 1);
        }
      }
    }

    function clientToCell(canvas, clientX, clientY, cellPx, startRow) {
      var rect = canvas.getBoundingClientRect();
      return {
        x: Math.floor((clientX - rect.left) / cellPx),
        y: (startRow || 0) + Math.floor((clientY - rect.top) / cellPx)
      };
    }

    function isMasked(col, row) {
      if (col < 0 || col >= cols || row < 0 || row >= rows) return true;
      return !!mask[row * cols + col];
    }

    if (opts.warmupFires || opts.burnInFires) {
      warmup(opts.warmupFires || 0, opts.burnInFires || 0, !!opts.startWithActiveFire, opts.visibleRows);
    }

    return {
      getCols: function () { return cols; },
      getRows: function () { return rows; },
      getActiveCells: function () { return activeCells; },
      getParams: function () {
        return { p: p, f: f, stepsPerFrame: stepsPerFrame, animateFires: animateFires, seed: seed, palette: paletteName };
      },
      setParams: function (next) {
        if (typeof next.p === 'number') p = Math.max(0.0005, Math.min(0.2, next.p));
        if (typeof next.f === 'number') f = Math.max(0.000001, Math.min(p / 10, next.f));
        if (typeof next.stepsPerFrame === 'number') stepsPerFrame = Math.max(100, Math.min(20000, Math.round(next.stepsPerFrame)));
        if (typeof next.animateFires === 'boolean') animateFires = next.animateFires;
        if (next.palette && PALETTES[next.palette]) paletteName = next.palette;
      },
      applyMaskRect: applyMaskRect,
      isMasked: isMasked,
      getStats: function () {
        return {
          steps: steps,
          trees: treeCount,
          activeCells: activeCells,
          density: treeCount / activeCells,
          fires: totalFires,
          maxFire: maxFire,
          isFireActive: isFireActive,
          activeSize: currentFireSize,
          burningCount: activeLen,
          hasGlints: glints.length > 0
        };
      },
      consumeStatsDirty: function () {
        var d = statsDirty;
        statsDirty = false;
        return d;
      },
      stepFrame: stepFrame,
      advanceFires: advanceFires,
      igniteAt: igniteAt,
      strikeRandom: strikeRandom,
      reset: reset,
      getLogBins: getLogBins,
      getPowerLawFit: getPowerLawFit,
      renderSlice: renderSlice,
      clientToCell: clientToCell
    };
  }

  function formatPowerOfTen(exp) {
    var sup = { '-': '⁻', '0': '⁰', '1': '¹', '2': '²', '3': '³', '4': '⁴', '5': '⁵', '6': '⁶', '7': '⁷', '8': '⁸', '9': '⁹' };
    if (exp === 0) return '1';
    if (exp === 1) return '10';
    return '10' + String(exp).split('').map(function (c) { return sup[c] || c; }).join('');
  }

  function drawPowerLawPlot(canvas, bins, fit, stats, opts) {
    if (!canvas) return;
    var o = opts || {};
    var compact = !!o.compact;
    var pal = PALETTES[o.palette] || PALETTES.mineral;
    var rect = canvas.getBoundingClientRect();
    var cssW = Math.max(compact ? 140 : 240, Math.round(rect.width || canvas.clientWidth || (compact ? 200 : 420)));
    var cssH = Math.max(compact ? 36 : 160, Math.round(rect.height || canvas.clientHeight || (compact ? 44 : 210)));
    var dpr = Math.min(global.devicePixelRatio || 1, 2);

    if (canvas.width !== Math.round(cssW * dpr) || canvas.height !== Math.round(cssH * dpr)) {
      canvas.width = Math.round(cssW * dpr);
      canvas.height = Math.round(cssH * dpr);
    }

    var ctx = canvas.getContext('2d');
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, cssW, cssH);

    var pad = compact
      ? { top: 4, right: 4, bottom: 5, left: 2 }
      : { top: 26, right: 16, bottom: 34, left: 48 };
    var pw = cssW - pad.left - pad.right;
    var ph = cssH - pad.top - pad.bottom;

    if (!bins || bins.length === 0) {
      ctx.strokeStyle = pal.plotAxis;
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.moveTo(pad.left + 0.5, pad.top);
      ctx.lineTo(pad.left + 0.5, pad.top + ph + 0.5);
      ctx.lineTo(pad.left + pw, pad.top + ph + 0.5);
      ctx.stroke();
      if (!compact) {
        ctx.font = '11px "IBM Plex Mono", ui-monospace, monospace';
        ctx.fillStyle = pal.plotMuted;
        ctx.textAlign = 'center';
        ctx.textBaseline = 'middle';
        ctx.fillText('waiting for lightning strikes', cssW / 2, cssH / 2);
      }
      return;
    }

    var minLogX = 0;
    var maxLogX = Math.max(2, Math.ceil(Math.log10(Math.max(100, bins[bins.length - 1].meanSize))));
    var minY = Infinity, maxY = -Infinity;
    for (var i = 0; i < bins.length; i++) {
      var ly = Math.log10(bins[i].density);
      if (ly < minY) minY = ly;
      if (ly > maxY) maxY = ly;
    }
    var minLogY = Math.floor(minY) - 0.1;
    var maxLogY = Math.ceil(maxY) + 0.1;
    if (maxLogY - minLogY < 2) maxLogY = minLogY + 2;

    function sx(lx) { return pad.left + ((lx - minLogX) / (maxLogX - minLogX)) * pw; }
    function sy(ly) { return pad.top + (1 - (ly - minLogY) / (maxLogY - minLogY)) * ph; }

    if (!compact) {
      ctx.strokeStyle = pal.plotGrid;
      ctx.lineWidth = 1;
      ctx.font = '10px "IBM Plex Mono", ui-monospace, monospace';
      ctx.fillStyle = pal.plotMuted;

      ctx.textAlign = 'center';
      ctx.textBaseline = 'top';
      for (var ex = minLogX; ex <= maxLogX; ex++) {
        var gx = Math.round(sx(ex)) + 0.5;
        ctx.beginPath();
        ctx.moveTo(gx, pad.top);
        ctx.lineTo(gx, pad.top + ph);
        ctx.stroke();
        ctx.fillText(formatPowerOfTen(ex), gx, pad.top + ph + 6);
      }

      var yStart = Math.ceil(minLogY);
      var yEnd = Math.floor(maxLogY);
      var yStep = (yEnd - yStart) > 5 ? 2 : 1;
      ctx.textAlign = 'right';
      ctx.textBaseline = 'middle';
      for (var ey = yStart; ey <= yEnd; ey += yStep) {
        var gy = Math.round(sy(ey)) + 0.5;
        ctx.beginPath();
        ctx.moveTo(pad.left, gy);
        ctx.lineTo(pad.left + pw, gy);
        ctx.stroke();
        ctx.fillText(formatPowerOfTen(ey), pad.left - 7, gy);
      }

      ctx.fillStyle = pal.plotMuted;
      ctx.textAlign = 'center';
      ctx.textBaseline = 'bottom';
      ctx.fillText('cluster size s (log scale)', pad.left + pw / 2, cssH - 3);

      ctx.save();
      ctx.translate(12, pad.top + ph / 2);
      ctx.rotate(-Math.PI / 2);
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      ctx.fillText('P(s)', 0, 0);
      ctx.restore();
    }

    ctx.strokeStyle = pal.plotAxis;
    ctx.lineWidth = 1;
    ctx.beginPath();
    ctx.moveTo(pad.left + 0.5, pad.top);
    ctx.lineTo(pad.left + 0.5, pad.top + ph + 0.5);
    ctx.lineTo(pad.left + pw, pad.top + ph + 0.5);
    ctx.stroke();

    if (fit) {
      var x0 = Math.log10(fit.xMin);
      var x1 = Math.log10(fit.xMax);
      var y0 = fit.slope * x0 + fit.intercept;
      var y1 = fit.slope * x1 + fit.intercept;

      ctx.save();
      ctx.beginPath();
      ctx.rect(pad.left, pad.top, pw, ph);
      ctx.clip();

      if (!compact) {
        var cutX = Math.round(sx(x1)) + 0.5;
        ctx.strokeStyle = pal.plotGrid;
        ctx.setLineDash([3, 3]);
        ctx.beginPath();
        ctx.moveTo(cutX, pad.top);
        ctx.lineTo(cutX, pad.top + ph);
        ctx.stroke();
        ctx.setLineDash([]);
      }

      ctx.strokeStyle = pal.plotFit;
      ctx.lineWidth = compact ? 1.4 : 1.6;
      ctx.beginPath();
      ctx.moveTo(sx(x0), sy(y0));
      ctx.lineTo(sx(x1), sy(y1));
      ctx.stroke();
      ctx.restore();
    }

    var cutoffVal = stats && stats.maxFire ? stats.maxFire * 0.5 : Infinity;
    var sz = compact ? 4 : 5;
    var half = sz / 2;
    for (var k = 0; k < bins.length; k++) {
      var b = bins[k];
      var px = Math.round(sx(Math.log10(b.meanSize)));
      var py = Math.round(sy(Math.log10(b.density)));
      var inFit = fit && b.count >= 2 && b.meanSize < cutoffVal;

      if (inFit) {
        ctx.strokeStyle = pal.plotPoint;
        ctx.lineWidth = 1.25;
        ctx.fillStyle = pal.ground;
        ctx.fillRect(px - half, py - half, sz, sz);
        ctx.strokeRect(px - half + 0.5, py - half + 0.5, sz - 1, sz - 1);
      } else {
        ctx.strokeStyle = pal.plotExcluded;
        ctx.lineWidth = 1;
        ctx.strokeRect(px - half + 0.5, py - half + 0.5, sz - 1, sz - 1);
      }
    }

    if (!compact) {
      ctx.font = '10.5px "IBM Plex Mono", ui-monospace, monospace';
      ctx.textBaseline = 'top';
      ctx.textAlign = 'left';
      ctx.fillStyle = pal.plotMuted;
      ctx.fillText('Log-binned P(s)', pad.left, 7);

      ctx.textAlign = 'right';
      if (fit) {
        ctx.fillStyle = pal.plotInk;
        ctx.fillText('τ = ' + fit.tau.toFixed(2) + '   R² = ' + fit.r2.toFixed(3), cssW - pad.right, 7);
      } else {
        ctx.fillStyle = pal.plotMuted;
        ctx.fillText('sampling (< 30 fires)', cssW - pad.right, 7);
      }
    }
  }

  global.ForestFire = {
    createSim: createSim,
    drawPowerLawPlot: drawPowerLawPlot,
    PALETTES: PALETTES
  };
})(typeof window !== 'undefined' ? window : globalThis);
