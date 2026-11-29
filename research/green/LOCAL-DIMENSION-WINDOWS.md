# Runs of dimensions with a small hyperplane correction

For a binary cube of dimension \(n\), let \(G_n\) be the minimum number of ordered representations that every half-density input guarantees throughout some linear hyperplane. Write \(D_n=n-2^n/(2G_n)\) and \(K_n=D_n/\lfloor\log_2 n\rfloor\). For each fixed \(1<a<2\), the dimensions with \(K_n\le a\) have natural density zero and contain arbitrarily long intervals. In a dyadic block \([2^d,2^{d+1})\), the longest such interval has order \(d\). Thus the logarithmic scale is necessary for uniformity over the location of the interval. [Complete intervals](local-dimension-windows/Green51LongCorrectionRuns.lean) · [Finite upper bounds](local-dimension-windows/Green51LogScaleDimensionWindows.lean) · [Natural density](TYPICAL-HYPERPLANE-CORRECTION.md)

Two finite estimates give the run bounds. If \(16\le d\) and \(d+1\le T\le2d\), every dimension \(2^d+d\le n<2^d+T\) satisfies \(D_n\le T-1\). This follows by lifting the addressing example one dimension at a time. Conversely take \(X\ge2^d\), \(0\le r\le2d\) and \(2^r\ge1440(d+1)\). If \(D_n\le 2d-r-1\) throughout \([X,X+W)\), then \(W\le270(d+1)\). For a fixed normalized cutoff \(a\in(1,2)\), choose \(T\) within two units of \(ad\) to obtain the lower and upper orders. [Addressing runs](local-dimension-windows/Green51AddressDimensionRuns.lean) · [Logarithmic run bound](local-dimension-windows/Green51LogScaleDimensionWindows.lean)

The same proof counts exceptional dimensions in intervals with arbitrary starting points. For \(X\ge2^d\) and \(W>0\), the fraction with \(D_n\le2d-r-1\) is bounded by
\[
  \frac{90(d+1)}W+\frac{720(d+1)}{2^r}
                   \left(1+\frac{90(d+1)}W\right).
\]
Consequently this fraction tends to zero whenever \(W/(d+1)\to\infty\) and \((d+1)/2^r\to0\), uniformly in the starting point. Each exceptional dimension is close to \(2^t/b\) for some \(t\le T\). Multiplying numerator and denominator by \(2^{T-t}\) puts all these fractions over the common numerator \(2^T\). Bounding the spread of the remaining denominators controls how many can occur locally. [Common numerator](local-dimension-windows/Green51CommonScaleDimensions.lean) · [Denominator spread](local-dimension-windows/Green51LocalDimensionKeys.lean) · [Moving intervals](local-dimension-windows/Green51MovingDimensionWindows.lean)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51LogScaleDimensionWindows` from the pinned Formal Conjectures environment.
