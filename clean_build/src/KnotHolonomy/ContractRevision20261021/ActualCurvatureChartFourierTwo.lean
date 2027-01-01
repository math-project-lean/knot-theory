import KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartBracketRegularity
import KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
import KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureFourier
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierSmoothAdmission

/-! E21 SOURCE CANDIDATE. The SAME actual physical curvature has H2 in
every ordinary fixed chart. The original order-four input supplies a:H3
and da:H2; the SAME canonical jets supply the quadratic term, and the
SAME represented reference curvature is smooth. No curvature regularity,
old vector Lp or replacement representative is added as an input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualCurvatureChartRegularity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartSobolev
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureSmoothness

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

local instance actualChartFourierMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem actualCurvature_coefficient_localFourier_two
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (index : Fin 2 → Fin 4)
      (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension),
      nativeLocalFourierSobolev
        (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q)
        (tensorCoefficient ASDAdjoint.AdjointModel
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun x => (actualCurvature S hS u x).toContinuousMultilinearMap) q index out) 2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hm := hS.order_admissible
  let W := canonicalFamily S hS u.val
  let a := canonicalBackground S hS u.val
  let da := canonicalDerivative S hS u.val
  let Fref := referenceCurvature S u
  have ha : a = W.val 0 := rfl
  have hda : da = W.val ⟨1, by omega⟩ := rfl
  have hFrefSmooth : SmoothTensor ASDAdjoint.AdjointModel
      (fun x => (Fref x).toContinuousMultilinearMap) :=
    originalReferenceCurvature_smoothTensor S.bundle S.adjoint S.reference S.nativeAdjoint
      Fref (referenceCurvature_represents S u)
  have hFref : ∀ index out, nativeLocalFourierSobolev
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q)
      (tensorCoefficient ASDAdjoint.AdjointModel
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun x => (Fref x).toContinuousMultilinearMap) q index out) 2 := by
    intro index out
    exact nativeLocalFourierSobolev_of_contDiffOn _
      (nativeWeakChartDomain_isOpen ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q) _
      (nativeSmoothTensorCoefficient_contDiffOn ASDAdjoint.AdjointModel
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        _ hFrefSmooth q index out) 2
  have hd : ∀ index out, nativeLocalFourierSobolev
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q)
      (tensorCoefficient ASDAdjoint.AdjointModel
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis da q index out) 2 := by
    rw [hda]
    exact originalSobolev_canonical_coefficient_localFourierSobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint
      hS.volume 1 (S.order-1) u.val q 2 ⟨1, by omega⟩ (by dsimp; omega)
  have hb : ∀ index out, nativeLocalFourierSobolev
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q)
      (tensorCoefficient ASDAdjoint.AdjointModel
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (nativeTensorCommutator S.bundle a a) q index out) 2 := by
    rw [ha]
    exact originalSobolev_canonical_bracket_localFourier_two S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint hS.volume 1 (S.order-1)
      (by omega) u.val ⟨0, by omega⟩ ⟨0, by omega⟩ (by dsimp; omega) q
  exact actualWeakCurvature_localFourierSobolev S.bundle S.adjoint
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    a da Fref q 2 hFref hd hb

#print axioms actualCurvature_coefficient_localFourier_two
end KnotHolonomy.ContractRevision20261021.ActualCurvatureChartRegularity
