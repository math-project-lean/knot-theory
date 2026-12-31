import KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace
import KnotHolonomy.ProofExecution20261113.OriginalASDOrientationMeasuredOriginalEquationIsGaugeInvariant
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakSolutionSuppliesItsNativeReferenceOffset
import KnotHolonomy.ProofExecution20261113.OriginalASDOrientationMeasuredEquationUsesItsNativeReferenceCore

noncomputable section

open Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOriginalWeakWitnessGivesItsUnperturbedAdmission

universe u

open private metricOrientationSign_measurable from
  KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace

/-- An actual original solution supplies the finite reference offset needed for
the unperturbed extension; its weak equation and gauge invariance stay on the same Raw. -/
theorem the_same_original_weak_witness_supplies_the_full_unperturbed_admission :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let Tan := TangentSpace (𝓡 4) (M := P)
  let TanMap := Model 4 →L[ℝ] Model 4
  0 < ν → S.GeometryConditions → S.BoundaryIsFlat →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  Nonempty S.Solution → S.UnperturbedPDEAdmissionOutput := by
  intro K disk ν omega S G P Tan TanMap hν hGeom hFlat hTan hOccupied
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  have hOrientation : AEMeasurable (fun q : P =>
      if 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1)
      S.measure :=
    (metricOrientationSign_measurable G hTan).aemeasurable (μ := S.measure)
  have hEquation :=
    OriginalASDOrientationMeasuredOriginalEquationIsGaugeInvariant.the_orientation_measured_original_equation_is_invariant_under_the_same_original_gauge
      S hν hGeom hFlat hOrientation
  obtain ⟨a⟩ := hOccupied
  have hWeak := (hEquation.1 a.val).mp a.property
  obtain ⟨Fref, bref, hReference, hCoreValue⟩ :=
    OriginalASDWeakSolutionSuppliesItsNativeReferenceOffset.the_same_original_weak_solution_supplies_its_native_reference_offset
      S hν hGeom hOrientation a.val hWeak
  obtain ⟨F, hContinuous, hGraph, _, _, _⟩ :=
    OriginalASDOrientationMeasuredEquationUsesItsNativeReferenceCore.the_orientation_measured_native_reference_core_gives_its_original_pde_agreement
      S hν hGeom hFlat hOrientation Fref bref hReference hCoreValue
  exact ⟨hFlat, ⟨F, hContinuous, hGraph⟩, hEquation.1, hEquation.2⟩

#print axioms the_same_original_weak_witness_supplies_the_full_unperturbed_admission

end KnotHolonomy.ProofExecution20261113.OriginalASDOriginalWeakWitnessGivesItsUnperturbedAdmission
