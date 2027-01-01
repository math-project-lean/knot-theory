import P029BoundaryAnalyticStokes
import SC22SimplexCoefficientIntegration

/-! Original SC22 coefficient integration specialized to the actual boundary model.
The proof follows the adopted P023 local construction with model 𝓘(ℝ, Fin 3 → ℝ);
its coefficient integral, source orientation, and signed faces remain the original ones. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
open Set Function Filter Manifold Convexity CategoryTheory MeasureTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029BoundaryAnalytic
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SC22R1 SC22 SC20Actual

section OriginalProof0

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

variable (M : Type) [TopologicalSpace M] [ChartedSpace (Fin 3 → ℝ) M] [IsManifold (𝓘(ℝ,Fin 3 → ℝ)) ∞ M]

theorem actualAffineReadback_unique (m k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋m⦌))
    (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋m⦌) s)
    (omega : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k)
    (a b : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : ActualAffineReadback M m k s omega a)
    (hb : ActualAffineReadback M m k s omega b) :
    EqOn a b (IF01.coordinateSimplex m) := by

  intro z hz
  obtain ⟨p,U,hU,hzU,f,hf,hsrc,hread⟩ :=
    actual_local_affine_extension M m s hs z hz
  have hf' : ContDiffOn ℝ ∞ f U := fun y hy => (hf y hy).contDiffWithinAt
  exact (ha p U hU f hf' hsrc hread z hz hzU).trans
    (hb p U hU f hf' hsrc hread z hz hzU).symm

/-- The existing universal local pullback, chosen only after its existence
has been proved on every original admissible simplex. -/
def simplexCoefficient (m k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋m⦌))
    (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋m⦌) s)
    (omega : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k) :
    IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ :=
  Classical.choose (actual_local_only_pullback_glued M m k s hs omega)

theorem simplexCoefficient_smooth (m k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋m⦌))
    (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋m⦌) s)
    (omega : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k) :
    ContDiffOn ℝ ∞ (simplexCoefficient M m k s hs omega)
      (IF01.coordinateSimplex m) :=
  (Classical.choose_spec (actual_local_only_pullback_glued M m k s hs omega)).1

theorem simplexCoefficient_readback (m k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋m⦌))
    (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋m⦌) s)
    (omega : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k) :
    ActualAffineReadback M m k s omega
      (simplexCoefficient M m k s hs omega) :=
  (Classical.choose_spec (actual_local_only_pullback_glued M m k s hs omega)).2

def simplexIntegral (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋k⦌))
    (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋k⦌) s)
    (omega : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k) : ℂ :=
  coefficientIntegral k (simplexCoefficient M k k s hs omega)

theorem simplexIntegral_readback (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋k⦌))
    (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋k⦌) s)
    (omega : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k)
    (a : IF01.Coordinates k → (IF01.Coordinates k) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : ActualAffineReadback M k k s omega a) :
    simplexIntegral M k s hs omega = coefficientIntegral k a := by
  apply coefficientIntegral_congr
  exact actualAffineReadback_unique M k k s hs omega _ a
    (simplexCoefficient_readback M k k s hs omega) ha

theorem actualAffineReadback_add (m k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋m⦌))
    (omega eta : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k)
    (a b : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : ActualAffineReadback M m k s omega a)
    (hb : ActualAffineReadback M m k s eta b) :
    ActualAffineReadback M m k s (omega+eta) (a+b) := by

  intro p U hU f hf hsrc hread z hz hzU
  change a z + b z = _
  rw [ha p U hU f hf hsrc hread z hz hzU,
    hb p U hU f hf hsrc hread z hz hzU]
  rfl

theorem actualAffineReadback_smul (m k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋m⦌))
    (omega : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k) (c : ℂ)
    (a : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : ActualAffineReadback M m k s omega a) :
    ActualAffineReadback M m k s (c • omega) (c • a) := by

  intro p U hU f hf hsrc hread z hz hzU
  change c • a z = _
  rw [ha p U hU f hf hsrc hread z hz hzU]
  rfl

theorem simplexIntegral_add (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋k⦌))
    (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋k⦌) s)
    (omega eta : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k) :
    simplexIntegral M k s hs (omega+eta) =
      simplexIntegral M k s hs omega + simplexIntegral M k s hs eta := by
  rw [simplexIntegral_readback M k s hs (omega+eta) _
    (actualAffineReadback_add M k k s omega eta _ _
      (simplexCoefficient_readback M k k s hs omega)
      (simplexCoefficient_readback M k k s hs eta))]
  exact coefficientIntegral_add k _ _
    (simplexCoefficient_smooth M k k s hs omega)
    (simplexCoefficient_smooth M k k s hs eta)

theorem simplexIntegral_smul (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (M))).obj (Opposite.op ⦋k⦌))
    (hs : SC20Actual.hasSmoothNeighborhood (𝓘(ℝ,Fin 3 → ℝ)) (Opposite.op ⦋k⦌) s)
    (omega : SC01.NativeSmooth (M := M) (𝓘(ℝ,Fin 3 → ℝ)) k) (c : ℂ) :
    simplexIntegral M k s hs (c • omega) =
      c • simplexIntegral M k s hs omega := by
  rw [simplexIntegral_readback M k s hs (c • omega) _
    (actualAffineReadback_smul M k k s omega c _
      (simplexCoefficient_readback M k k s hs omega))]
  exact coefficientIntegral_smul k c _


end OriginalProof0

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029BoundaryAnalytic
