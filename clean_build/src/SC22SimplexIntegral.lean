import SC221030ActualLocalOnlyStokesLimitV3
import SC22SimplexCoefficientIntegration

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold Convexity CategoryTheory MeasureTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem actualAffineReadback_unique (m k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋m⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋m⦌) s)
    (omega : SC01.OmegaF x d n hn k)
    (a b : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : ActualAffineReadback x d n hn m k s omega a)
    (hb : ActualAffineReadback x d n hn m k s omega b) :
    EqOn a b (IF01.coordinateSimplex m) := by
  let := capFilledChartedSpace x d n hn
  intro z hz
  obtain ⟨p,U,hU,hzU,f,hf,hsrc,hread⟩ :=
    actual_local_affine_extension x d n hn m s hs z hz
  have hf' : ContDiffOn ℝ ∞ f U := fun y hy => (hf y hy).contDiffWithinAt
  exact (ha p U hU f hf' hsrc hread z hz hzU).trans
    (hb p U hU f hf' hsrc hread z hz hzU).symm

/-- The existing universal local pullback, chosen only after its existence
has been proved on every original admissible simplex. -/
def simplexCoefficient (m k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋m⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋m⦌) s)
    (omega : SC01.OmegaF x d n hn k) :
    IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ :=
  Classical.choose (actual_local_only_pullback_glued x d n hn m k s hs omega)

theorem simplexCoefficient_smooth (m k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋m⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋m⦌) s)
    (omega : SC01.OmegaF x d n hn k) :
    ContDiffOn ℝ ∞ (simplexCoefficient x d n hn m k s hs omega)
      (IF01.coordinateSimplex m) :=
  (Classical.choose_spec (actual_local_only_pullback_glued x d n hn m k s hs omega)).1

theorem simplexCoefficient_readback (m k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋m⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋m⦌) s)
    (omega : SC01.OmegaF x d n hn k) :
    ActualAffineReadback x d n hn m k s omega
      (simplexCoefficient x d n hn m k s hs omega) :=
  (Classical.choose_spec (actual_local_only_pullback_glued x d n hn m k s hs omega)).2

def simplexIntegral (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋k⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌) s)
    (omega : SC01.OmegaF x d n hn k) : ℂ :=
  coefficientIntegral k (simplexCoefficient x d n hn k k s hs omega)

theorem simplexIntegral_readback (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋k⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌) s)
    (omega : SC01.OmegaF x d n hn k)
    (a : IF01.Coordinates k → (IF01.Coordinates k) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : ActualAffineReadback x d n hn k k s omega a) :
    simplexIntegral x d n hn k s hs omega = coefficientIntegral k a := by
  apply coefficientIntegral_congr
  exact actualAffineReadback_unique x d n hn k k s hs omega _ a
    (simplexCoefficient_readback x d n hn k k s hs omega) ha

theorem actualAffineReadback_add (m k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋m⦌))
    (omega eta : SC01.OmegaF x d n hn k)
    (a b : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : ActualAffineReadback x d n hn m k s omega a)
    (hb : ActualAffineReadback x d n hn m k s eta b) :
    ActualAffineReadback x d n hn m k s (omega+eta) (a+b) := by
  let := capFilledChartedSpace x d n hn
  intro p U hU f hf hsrc hread z hz hzU
  change a z + b z = _
  rw [ha p U hU f hf hsrc hread z hz hzU,
    hb p U hU f hf hsrc hread z hz hzU]
  rfl

theorem actualAffineReadback_smul (m k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋m⦌))
    (omega : SC01.OmegaF x d n hn k) (c : ℂ)
    (a : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : ActualAffineReadback x d n hn m k s omega a) :
    ActualAffineReadback x d n hn m k s (c • omega) (c • a) := by
  let := capFilledChartedSpace x d n hn
  intro p U hU f hf hsrc hread z hz hzU
  change c • a z = _
  rw [ha p U hU f hf hsrc hread z hz hzU]
  rfl

theorem simplexIntegral_add (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋k⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌) s)
    (omega eta : SC01.OmegaF x d n hn k) :
    simplexIntegral x d n hn k s hs (omega+eta) =
      simplexIntegral x d n hn k s hs omega + simplexIntegral x d n hn k s hs eta := by
  rw [simplexIntegral_readback x d n hn k s hs (omega+eta) _
    (actualAffineReadback_add x d n hn k k s omega eta _ _
      (simplexCoefficient_readback x d n hn k k s hs omega)
      (simplexCoefficient_readback x d n hn k k s hs eta))]
  exact coefficientIntegral_add k _ _
    (simplexCoefficient_smooth x d n hn k k s hs omega)
    (simplexCoefficient_smooth x d n hn k k s hs eta)

theorem simplexIntegral_smul (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋k⦌))
    (hs : letI := capFilledChartedSpace x d n hn;
      SC20Actual.hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌) s)
    (omega : SC01.OmegaF x d n hn k) (c : ℂ) :
    simplexIntegral x d n hn k s hs (c • omega) =
      c • simplexIntegral x d n hn k s hs omega := by
  rw [simplexIntegral_readback x d n hn k s hs (c • omega) _
    (actualAffineReadback_smul x d n hn k k s omega c _
      (simplexCoefficient_readback x d n hn k k s hs omega))]
  exact coefficientIntegral_smul k c _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
