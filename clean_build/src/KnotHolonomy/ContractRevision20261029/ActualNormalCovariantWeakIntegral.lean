import KnotHolonomy.ContractRevision20261029.ActualNormalCovariantMaximalWeak
import KnotHolonomy.ContractRevision20261029.ActualNormalTransposeCompactSupport

/-! The original compact-sheet oneform maximal weak equation as a full
normal-volume integral. Its literal covariant test derivative and source
vanish outside the SAME test support, so no extra support regularity is
needed for the passage from the restricted integral. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualNormalCovariantWeakIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFredholm NativeEndParameterGeometry NativeNormalCoverCovariantTensor
open ActualSupportedEndSuspension ActualNormalCovariantMaximalWeak ActualNormalTransposeCompactSupport

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk) (circle0 : Circle) (side : Bool)
  (anchor : physicalEndOpen S.completion side)

theorem actualNormalCovariantPairings_zero_off_support
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (z : Model 4) (hz : z ∉ tsupport T) :
    actualNormalCovariantTransposeIntegrand S hS s circle0 side anchor T u chi z = 0 ∧
      actualNormalFullSourceIntegrand S hS s circle0 side anchor T u w chi chiTime z = 0 := by
  have hd := actualReferenceCoverCovariantTensor_zero_of_notMem_tsupport S hS s T z hz
  have hv := image_eq_zero_of_notMem_tsupport hz
  simp only [actualNormalCovariantTransposeIntegrand,actualNormalFullSourceIntegrand,hd,hv,
    ContinuousMultilinearMap.zero_apply,inner_zero_right,mul_zero,Finset.sum_const_zero,neg_zero,and_self]

theorem exists_actualNormalCovariantMaximalWeak_integral
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ U : Set (Model 4), IsOpen U ∧ z.val ∈ U ∧
      U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart ∧
      ∀ T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
        ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
        ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
          (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
          (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
            (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
          tsupport chi ⊆ Ioi (1 : ℝ) →
          Integrable (actualNormalCovariantTransposeIntegrand S hS s circle0 side anchor T u chi) ∧
          Integrable (actualNormalFullSourceIntegrand S hS s circle0 side anchor T u w chi chiTime) ∧
          (∫ y, actualNormalCovariantTransposeIntegrand S hS s circle0 side anchor T u chi y) =
            ∫ y, actualNormalFullSourceIntegrand S hS s circle0 side anchor T u w chi chiTime y := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨U,hU,hzU,hUoff,hweak⟩ :=
    exists_actualNormalCovariantMaximalWeak S hS s circle0 side anchor z hztail
  refine ⟨U,hU,hzU,hUoff,?_⟩
  intro T hT hTc hTs u w chi chiTime hchi hchiTime hcc huw hs
  obtain ⟨hF,hG,heq⟩ := hweak T hT hTc hTs u w chi chiTime hchi hchiTime hcc huw hs
  have hF0 (y : Model 4) (hy : y ∉ tsupport T) :=
    (actualNormalCovariantPairings_zero_off_support S hS s circle0 side anchor T u w chi chiTime y hy).1
  have hG0 (y : Model 4) (hy : y ∉ tsupport T) :=
    (actualNormalCovariantPairings_zero_off_support S hS s circle0 side anchor T u w chi chiTime y hy).2
  refine ⟨hF.integrable_of_forall_notMem_eq_zero hF0,
    hG.integrable_of_forall_notMem_eq_zero hG0,?_⟩
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hF0).symm.trans
    (heq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero hG0))

#print axioms actualNormalCovariantPairings_zero_off_support
#print axioms exists_actualNormalCovariantMaximalWeak_integral
end KnotHolonomy.ContractRevision20261029.ActualNormalCovariantWeakIntegral
end
