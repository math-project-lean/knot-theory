import KnotHolonomy.ProofExecution20261113.OriginalASDOrderRestrictionCommutesWithTheActualNativeLinearization
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002HigherCompatibility

noncomputable section
open Set Function MeasureTheory Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCommutation
universe u v

/-- The literal low jets on the four prescribed carriers commute with the
two actual physical realizations. All four supplied equivalences are retained. -/
def SameOriginalRealizationInclusionsExpected
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) : Prop :=
    let P := ASDGeometry.Complement S.completion;
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI : MeasurableSpace P := borel P;
    let μ := S.measure;
    let m := S.order;
    let XT := fun k : ℕ => ASDLinearization.SourceSpace μ k;
    let YT := fun k : ℕ => ASDLinearization.TargetSpace μ k;
    let lowX (x : XT m) : XT 1 :=
      WithLp.toLp 2 (fun j : Fin (1 + 1) =>
        x (Fin.castLE (by
          have h := hGeom.order_admissible
          change 1 + 1 ≤ S.order + 1
          omega : 1 + 1 ≤ m + 1) j));
    let lowY (y : YT m) : YT 1 :=
      WithLp.toLp 2
        (WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
          (WithLp.ofLp y).1 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (m - 1))) j)),
         WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
          (WithLp.ofLp y).2 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (m - 1))) j)));
    ∀ (X Xm Ym : Type v)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Xm] [InnerProductSpace ℝ Xm] [CompleteSpace Xm]
      [NormedAddCommGroup Ym] [InnerProductSpace ℝ Ym] [CompleteSpace Ym],
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ;
    ∀ (SX₁ : Submodule ℝ (XT 1)) (TY₁ : Submodule ℝ (YT 1))
      (SXm : Submodule ℝ (XT m)) (TYm : Submodule ℝ (YT m))
      (IX : X ≃L[ℝ] SX₁) (IY : Y ≃L[ℝ] TY₁)
      (IXm : Xm ≃L[ℝ] SXm) (IYm : Ym ≃L[ℝ] TYm),
      (SX₁ : Set (XT 1)) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1 →
      (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1 →
      (SXm : Set (XT m)) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint m →
      (TYm : Set (YT m)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint m →
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1)
      (Pa : X →L[ℝ] Y) (Pam : Xm →L[ℝ] Ym),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric μ
        S.reference S.nativeAdjoint 1 S.weight a SX₁ TY₁
        (IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)) →
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric μ
        S.reference S.nativeAdjoint m S.weight a SXm TYm
        (IYm.toContinuousLinearMap.comp (Pam.comp IXm.symm.toContinuousLinearMap)) →
    ∃ (iX : Xm →L[ℝ] X) (iY : Ym →L[ℝ] Y),
      (∀ x : Xm, (IX (iX x) : XT 1) = lowX (IXm x : XT m)) ∧
      (∀ y : Ym, (IY (iY y) : YT 1) = lowY (IYm y : YT m)) ∧
      Function.Injective iX ∧ Function.Injective iY ∧ iY.comp Pam = Pa.comp iX

theorem same_original_realizations_have_the_literal_commuting_inclusions
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    SameOriginalRealizationInclusionsExpected.{u, v} S hGeom := by
  unfold SameOriginalRealizationInclusionsExpected
  intro P
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace P := borel P
  intro μ m XT YT lowX lowY X Xm Ym _ _ _ _ _ _ _ _ _ Y
  intro SX₁ TY₁ SXm TYm IX IY IXm IYm hSX₁ hTY₁ hSXm hTYm a Pa Pam hPa hPam
  have hm : 1 ≤ m := by
    have h := hGeom.order_admissible
    change 1 ≤ S.order
    omega
  let iX : Xm →L[ℝ] X :=
    actualOriginalSourceOrderInclusion S 1 m hm SX₁ SXm hSX₁ hSXm X Xm IX IXm
  let iY : Ym →L[ℝ] Y :=
    actualOriginalTargetOrderInclusion S 1 m hm TY₁ TYm hTY₁ hTYm Y Ym IY IYm
  refine ⟨iX, iY, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change (IX (actualOriginalSourceOrderInclusion S 1 m hm SX₁ SXm hSX₁ hSXm
      X Xm IX IXm x) : XT 1) = _
    rw [actual_original_source_order_inclusion_jet_value]
    rw [actual_original_jet_restriction_value]
  · intro y
    change (IY (actualOriginalTargetOrderInclusion S 1 m hm TY₁ TYm hTY₁ hTYm
      Y Ym IY IYm y) : YT 1) = _
    rw [actual_original_target_order_inclusion_jet_value]
    rw [actual_original_target_jet_restriction_value]
    simp only [actual_original_jet_restriction_value]
    rfl
  · exact actual_original_source_order_inclusion_injective
      S 1 m hm SX₁ SXm hSX₁ hSXm X Xm IX IXm hGeom
  · exact actual_original_target_order_inclusion_injective
      S 1 m hm TY₁ TYm hTY₁ hTYm Y Ym IY IYm hGeom
  · have hc :=
      KnotHolonomy.ProofExecution20261113.OriginalASDOrderRestrictionCommutesWithTheActualNativeLinearization.the_same_actual_native_realizations_commute_with_literal_order_inclusion
        S 1 m hm a SX₁ SXm TY₁ TYm
        (IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap))
        (IYm.toContinuousLinearMap.comp (Pam.comp IXm.symm.toContinuousLinearMap)) hPa hPam
    exact pro002_same_carrier_commutation_in_the_given_spaces IX IY IXm IYm Pa Pam
      (actualOriginalSourceCarrierRestriction S 1 m hm SX₁ SXm hSX₁ hSXm)
      (actualOriginalTargetCarrierRestriction S 1 m hm TY₁ TYm hTY₁ hTYm) hc

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCommutation
