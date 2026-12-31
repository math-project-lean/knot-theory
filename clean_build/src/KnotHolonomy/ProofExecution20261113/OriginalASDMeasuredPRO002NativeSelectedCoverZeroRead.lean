import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeSourceH1Read
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeHigherLocalRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002NativeTensorZeroRead
universe u

/-- The original finite core coefficients supply a bounded linear full-cover
zero read at every native rank and order, including target order zero.
The resulting map is the already published completed selected-cover read. -/
theorem same_native_tensor_has_the_bounded_literal_selected_cover_zero_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (p k : ℕ) (Q : Set (Model 4))
      (hQ : IsCompact Q)
      (hQU : Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart),
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel
      let Native := originalNativeSobolevSubmodule S p k
      let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let mu := ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z))).restrict Q
      ∃ J : Native →L[ℝ] Lp Fc 2 mu,
        (∀ x, J x = actualOriginalSobolevSelectedCoverLp S hGeom s hP Q hQ hQU p k x) ∧
        (∀ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k,
          J (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint p k a) =
            actualOriginalCoreSelectedCoverLp S hGeom s hP Q hQ hQU p k a) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s p k Q hQ hQU Fc Native rho mu
  let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  let ofCore : Core → Native := ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  let coeff : (Core →₀ ℝ) →ₗ[ℝ] Native := Finsupp.linearCombination ℝ ofCore
  let embed : Native →ₗ[ℝ] ASDDomains.JetSpace S.measure p k :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hSingle (a : Core) : coeff (Finsupp.single a 1) = ofCore a := by
    simp only [coeff,Finsupp.linearCombination_single,one_smul]
  have hVal (c : Core →₀ ℝ) :
      (coeff c : ASDDomains.JetSpace S.measure p k) =
        actualOriginalCoreCoefficientJetMap S p k c := by
    change embed (coeff c) = _
    simp only [coeff,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
    rfl
  have hDense : DenseRange coeff := by
    intro x
    apply closure_mono (s := Set.range ofCore) ?_
      (actual_original_ofCore_denseRange S p k x)
    rintro y ⟨a,rfl⟩
    exact ⟨Finsupp.single a 1,hSingle a⟩
  obtain ⟨B,hB,hBound⟩ := actual_original_core_coefficient_cover_norm_le S hGeom s hP Q hQ hQU
  have hNorm : ∃ C : ℝ, ∀ c : Core →₀ ℝ,
      ‖actualOriginalCoreCoefficientCoverLp S s p k hGeom hP Q hQ hQU c‖ ≤ C * ‖coeff c‖ := by
    refine ⟨B^p,?_⟩
    intro c
    have hn : ‖actualOriginalCoreCoefficientJetMap S p k c‖ = ‖coeff c‖ := by
      rw [←hVal]
      rfl
    simpa only [hn] using hBound p k c
  let J : Native →L[ℝ] Lp Fc 2 mu :=
    (actualOriginalCoreCoefficientCoverLp S s p k hGeom hP Q hQ hQU).extendOfNorm coeff
  have hCoeff (c : Core →₀ ℝ) :
      J (coeff c) = actualOriginalCoreCoefficientCoverLp S s p k hGeom hP Q hQ hQU c :=
    LinearMap.extendOfNorm_eq hDense hNorm c
  have hCore (a : Core) : J (ofCore a) =
      actualOriginalCoreSelectedCoverLp S hGeom s hP Q hQ hQU p k a := by
    exact (congrArg J (hSingle a)).symm.trans
      ((hCoeff (Finsupp.single a 1)).trans
        (actual_original_core_coefficient_cover_single S s p k hGeom hP Q hQ hQU a))
  refine ⟨J,?_,hCore⟩
  have hLip := actual_original_sobolev_selected_cover_Lp_lipschitz
    S hGeom s hP Q hQ hQU p k
  have heq : (J : Native → Lp Fc 2 mu) =
      actualOriginalSobolevSelectedCoverLp S hGeom s hP Q hQ hQU p k := by
    apply (actual_original_ofCore_denseRange S p k).equalizer J.continuous hLip.choose_spec.continuous
    funext a
    change J (ofCore a) =
      actualOriginalSobolevSelectedCoverLp S hGeom s hP Q hQ hQU p k (ofCore a)
    exact (hCore a).trans
      (actual_original_sobolev_selected_cover_Lp_ofCore S hGeom s hP Q hQ hQU p k a).symm
  exact congrFun heq

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002NativeTensorZeroRead
