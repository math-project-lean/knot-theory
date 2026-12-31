import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGraphCarriesItsOriginalWeakEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDOrientationMeasuredEquationUsesItsNativeReferenceCore
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakSolutionSuppliesItsNativeReferenceOffset

noncomputable section

open MeasureTheory
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrientationSignGivesItsOriginalWeakAgreement

universe u

/-- For the original raw data, each weak solution supplies the reference core needed to
identify it with the zero fiber of the original native graph. -/
theorem the_orientation_sign_gives_the_same_original_weak_agreement :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    0 < ν → S.GeometryConditions → S.BoundaryIsFlat →
    AEMeasurable (fun q : P =>
      if 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1)
      S.measure →
    ASDClosedGraph.OriginalPDEAgreementGoal S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro hν hGeom hFlat hOrientation x
  constructor
  · intro hSolution
    exact OriginalASDNativeGraphCarriesItsOriginalWeakEquation.the_same_original_native_graph_solution_satisfies_its_weak_equation
      S hGeom (⟨x, hSolution⟩ : S.Solution)
  · intro hWeak
    obtain ⟨Fref, bref, hRef, hBref⟩ :=
      OriginalASDWeakSolutionSuppliesItsNativeReferenceOffset.the_same_original_weak_solution_supplies_its_native_reference_offset
        S hν hGeom hOrientation x hWeak
    obtain ⟨_, _, _, _, _, hAgreement⟩ :=
      OriginalASDOrientationMeasuredEquationUsesItsNativeReferenceCore.the_orientation_measured_native_reference_core_gives_its_original_pde_agreement
        S hν hGeom hFlat hOrientation Fref bref hRef hBref
    exact (hAgreement x).mpr hWeak

#print axioms the_orientation_sign_gives_the_same_original_weak_agreement

end KnotHolonomy.ProofExecution20261113.OriginalASDOrientationSignGivesItsOriginalWeakAgreement
