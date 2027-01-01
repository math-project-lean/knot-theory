import SC25ChartEvaluation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
open Set MeasureTheory Manifold Convexity CategoryTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SC22R1

def barycentricTail (k : ℕ) (w : StdSimplex ℝ (Fin (k+1))) : IF01.Coordinates k :=
  fun i => w.weights i.succ

theorem barycentricTail_continuous (k : ℕ) : Continuous (barycentricTail k) :=
  continuous_pi (fun i => StdSimplex.continuous_weights_apply ℝ i.succ)

theorem barycentricTail_mem (k : ℕ) (w : StdSimplex ℝ (Fin (k+1))) :
    barycentricTail k w ∈ IF01.coordinateSimplex k := by
  refine ⟨fun i => w.weights_nonneg i.succ, ?_⟩
  have hsum := w.total
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_succ] at hsum
  have h0 := w.weights_nonneg (0 : Fin (k+1))
  change (∑ i : Fin k, w.weights i.succ) ≤ 1
  linarith

theorem barycentricTail_affineSimplexPoint (k : ℕ) (y : IF01.Coordinates k)
    (hy : y ∈ IF01.coordinateSimplex k) :
    barycentricTail k (affineSimplexPoint k y hy) = y := rfl

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- A literal singular simplex in the original filled cap, obtained from
one smooth coordinate map whose simplex image stays in its chart. -/
def chartSimplex (k : ℕ) (p : SC01.Filled x d n)
    (f : IF01.Coordinates k → E4) (hf : Continuous f)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo f (IF01.coordinateSimplex k) (extChartAt (𝓡∂4) p).target) :
    (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋k⦌) := by
  letI := capFilledChartedSpace x d n hn
  exact (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋k⦌)).symm
    ⟨fun w => (extChartAt (𝓡∂4) p).symm (f (barycentricTail k w)),
      (continuousOn_extChartAt_symm (I := 𝓡∂4) p).comp_continuous
        (hf.comp (barycentricTail_continuous k))
        (fun w => hm (barycentricTail_mem k w))⟩

theorem chartSimplex_apply (k : ℕ) (p : SC01.Filled x d n)
    (f : IF01.Coordinates k → E4) (hf : Continuous f)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo f (IF01.coordinateSimplex k) (extChartAt (𝓡∂4) p).target)
    (w : StdSimplex ℝ (Fin (k+1))) :
    letI := capFilledChartedSpace x d n hn;
    (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋k⦌)
      (chartSimplex x d n hn k p f hf hm)) w =
      (extChartAt (𝓡∂4) p).symm (f (barycentricTail k w)) := by
  letI := capFilledChartedSpace x d n hn
  unfold chartSimplex
  rw [Equiv.apply_symm_apply]
  rfl

theorem chartSimplex_in_source (k : ℕ) (p : SC01.Filled x d n)
    (f : IF01.Coordinates k → E4) (hf : Continuous f)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo f (IF01.coordinateSimplex k) (extChartAt (𝓡∂4) p).target)
    (w : StdSimplex ℝ (Fin (k+1))) :
    letI := capFilledChartedSpace x d n hn;
    (TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋k⦌)
      (chartSimplex x d n hn k p f hf hm)) w ∈ (extChartAt (𝓡∂4) p).source := by
  letI := capFilledChartedSpace x d n hn
  rw [chartSimplex_apply]
  exact (extChartAt (𝓡∂4) p).map_target (hm (barycentricTail_mem k w))

theorem chartSimplex_coordinate (k : ℕ) (p : SC01.Filled x d n)
    (f : IF01.Coordinates k → E4) (hf : Continuous f)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo f (IF01.coordinateSimplex k) (extChartAt (𝓡∂4) p).target)
    (w : StdSimplex ℝ (Fin (k+1))) :
    letI := capFilledChartedSpace x d n hn;
    extChartAt (𝓡∂4) p
      ((TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n)) (Opposite.op ⦋k⦌)
        (chartSimplex x d n hn k p f hf hm)) w) = f (barycentricTail k w) := by
  letI := capFilledChartedSpace x d n hn
  rw [chartSimplex_apply]
  exact (extChartAt (𝓡∂4) p).right_inv (hm (barycentricTail_mem k w))

/-- SC20 admissibility is proved from the actual coordinate extension in
the fixed chart; it is not an additional simplex-smoothness hypothesis. -/
theorem chartSimplex_smooth (k : ℕ) (p : SC01.Filled x d n)
    (f : IF01.Coordinates k → E4) (hf : ContDiff ℝ ∞ f)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo f (IF01.coordinateSimplex k) (extChartAt (𝓡∂4) p).target) :
    letI := capFilledChartedSpace x d n hn;
    SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌)
      (chartSimplex x d n hn k p f hf.continuous hm) := by
  letI := capFilledChartedSpace x d n hn
  intro w
  refine ⟨p, univ, isOpen_univ, mem_univ _, ?_,
    (fun z => f (fun i => z i.succ)), ?_, ?_⟩
  · intro z _
    exact chartSimplex_in_source x d n hn k p f hf.continuous hm z
  · intro z _
    have ht : ContDiff ℝ ∞ (fun z : Fin (k+1) → ℝ => fun i : Fin k => z i.succ) := by
      fun_prop
    exact (hf.comp ht).contMDiff.contMDiffAt
  · intro z _
    exact (chartSimplex_coordinate x d n hn k p f hf.continuous hm z).symm

def admissibleChartSimplex (k : ℕ) (p : SC01.Filled x d n)
    (f : IF01.Coordinates k → E4) (hf : ContDiff ℝ ∞ f)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo f (IF01.coordinateSimplex k) (extChartAt (𝓡∂4) p).target) :
    (SC22.actualSmoothSingular x d n hn).obj (Opposite.op ⦋k⦌) := by
  letI := capFilledChartedSpace x d n hn
  exact ⟨chartSimplex x d n hn k p f hf.continuous hm,
    chartSimplex_smooth x d n hn k p f hf hm⟩

/-- Evaluation of the constructed affine simplex by the original SC22
integral. Both its admissibility and chart readback have been proved. -/
theorem actual_affine_simplex_integral (k : ℕ) (p : SC01.Filled x d n)
    (b : E4) (L : IF01.Coordinates k →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (IF01.coordinateSimplex k)
      (extChartAt (𝓡∂4) p).target)
    (a : SC01.OmegaF x d n hn k) :
    letI := capFilledChartedSpace x d n hn;
    simplexIntegral x d n hn k
      (chartSimplex x d n hn k p (fun y => b + L y) (continuous_const.add L.continuous) hm)
      (chartSimplex_smooth x d n hn k p (fun y => b + L y)
        (contDiff_const.add L.contDiff) hm) a =
      ∫ y in IF01.coordinateSimplex k,
        ((SC01.nativeCoordinate (𝓡∂4) k a.val p (b + L y)).compContinuousLinearMap L)
          (Pi.basisFun ℝ (Fin k)) := by
  letI := capFilledChartedSpace x d n hn
  apply simplexIntegral_affine_chart x d n hn k _ _ a p b L
  · intro y hy
    exact chartSimplex_in_source x d n hn k p _ _ hm (affineSimplexPoint k y hy)
  · intro y hy
    rw [chartSimplex_coordinate, barycentricTail_affineSimplexPoint]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
