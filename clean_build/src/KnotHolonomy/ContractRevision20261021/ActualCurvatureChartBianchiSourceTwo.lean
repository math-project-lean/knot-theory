import KnotHolonomy.ContractRevision20261021.ActualCurvatureChartFourierTwo
import KnotHolonomy.ContractRevision20261020.NativeCurvatureLowerRegularity

/-! E21 SOURCE CANDIDATE. H2 of the SAME physical curvature's cyclic
Bianchi source follows from actual Jacobi cancellation before estimates.
Only the SAME canonical a/da, represented smooth Fref, actual metric and
reference connection occur. This source regularity is separate from the
genuine weak Bianchi equation and from the later H2-to-H3 elliptic gain. -/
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
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalChartSobolev
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureSmoothness
open KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

local instance actualChartBianchiSourceMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem actualCurvature_lowerCyclic_localFourier_two
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (i j k : Fin 4)
      (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension),
      let a := canonicalBackground S hS u.val
      let F := actualCurvature S hS u
      nativeLocalFourierSobolev
        (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q)
        (fun z => nativeCurvatureLowerCoefficient S.bundle S.adjoint S.reference S.nativeAdjoint
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis a F q i j k out z -
          nativeCurvatureLowerCoefficient S.bundle S.adjoint S.reference S.nativeAdjoint
            KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis a F q j i k out z +
          nativeCurvatureLowerCoefficient S.bundle S.adjoint S.reference S.nativeAdjoint
            KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis a F q k i j out z) 2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hm := hS.order_admissible
  intro i j k out
  dsimp only
  let W := canonicalFamily S hS u.val
  let a := canonicalBackground S hS u.val
  let da := canonicalDerivative S hS u.val
  let Fref := referenceCurvature S u
  have ha : a = W.val 0 := rfl
  have hda : da = W.val ⟨1, by omega⟩ := rfl
  have hF := actualCurvature_coefficient_localFourier_two S hS u q
  have haHs : ∀ index out, nativeLocalFourierSobolev
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q)
      (tensorCoefficient ASDAdjoint.AdjointModel
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis a q index out) 2 := by
    rw [ha]
    exact originalSobolev_canonical_coefficient_localFourierSobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint
      hS.volume 1 (S.order-1) u.val q 2 0 (by dsimp; omega)
  have hFrefSmooth : SmoothTensor ASDAdjoint.AdjointModel
      (fun x => (Fref x).toContinuousMultilinearMap) :=
    originalReferenceCurvature_smoothTensor S.bundle S.adjoint S.reference S.nativeAdjoint
      Fref (referenceCurvature_represents S u)
  have hR : ∀ index out, nativeLocalFourierSobolev
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q)
      (tensorCoefficient ASDAdjoint.AdjointModel
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (nativeTensorCommutator S.bundle a (fun x => (Fref x).toContinuousMultilinearMap))
          q index out) 2 :=
    nativeTensorCommutator_localFourier_smooth_right S.bundle S.adjoint
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      a (fun x => (Fref x).toContinuousMultilinearMap) q 2 haHs
      (nativeSmoothTensorCoefficient_contDiffOn ASDAdjoint.AdjointModel
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis _ hFrefSmooth q)
  have hD : ∀ index out, nativeLocalFourierSobolev
      (chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q)
      (tensorCoefficient ASDAdjoint.AdjointModel
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (nativeTensorCommutator S.bundle a da) q index out) 2 := by
    rw [ha,hda]
    exact originalSobolev_canonical_bracket_localFourier_two S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint hS.volume 1 (S.order-1)
      (by omega) u.val ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) q
  exact nativeActualCurvature_lowerCyclic_localFourier S.bundle S.adjoint
    S.reference S.nativeAdjoint KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    a da Fref q 2 hF hR hD i j k out

#print axioms actualCurvature_lowerCyclic_localFourier_two
end KnotHolonomy.ContractRevision20261021.ActualCurvatureChartRegularity
