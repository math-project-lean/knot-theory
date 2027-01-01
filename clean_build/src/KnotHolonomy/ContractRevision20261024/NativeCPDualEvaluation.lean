import KnotHolonomy.ContractRevision20261024.NativeCPDualGeometry
import KnotHolonomy.ContractRevision20261024.NativeComplexHomEvaluation

/-!
Apply the actual complex Hom evaluation theorem to the original CP dual,
the SAME original native reduced line and the constructed canonical Geometry.
No evaluation regularity, alternate bundle or connection is supplied as input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeCPDualEvaluation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open CPDualCharacteristicNumbers NativeCPDualGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (C : S.CharacteristicData)

theorem smooth_evaluation (f : Section S)
    (s : ASDCharacteristicNumbers.ReducedSection S.bundle (R := S.normalReduction))
    (hf : SmoothSection S C (canonicalGeometry S C) f)
    (hs : ASDCharacteristicNumbers.SmoothReducedSection S.bundle C.reducedLine s) :
    letI := S.completion.surfaceCharts
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun p => f p (s p)) := by
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  letI := C.reducedLine.fiberBundle
  letI := C.reducedLine.complexBundle
  exact NativeComplexHomEvaluation.contMDiff_eval (𝓡 2) hf hs

theorem differentiable_evaluation (f : Section S)
    (s : ASDCharacteristicNumbers.ReducedSection S.bundle (R := S.normalReduction))
    (hf : SmoothSection S C (canonicalGeometry S C) f)
    (hs : ASDCharacteristicNumbers.SmoothReducedSection S.bundle C.reducedLine s) :
    letI := S.completion.surfaceCharts
    MDifferentiable (𝓡 2) 𝓘(ℝ, ℂ) (fun p => f p (s p)) := by
  letI := S.completion.surfaceCharts
  exact (smooth_evaluation S C f s hf hs).mdifferentiable (by simp)

end KnotHolonomy.ContractRevision20261024.NativeCPDualEvaluation
