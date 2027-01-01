import P053RawAtlasScalarDescent
import P053PhysicalPreInner
import I13OriginalGlobalPairing

/-! The original compact native test stage estimate uses only actual
same-point overlap completeness, not orientation. The global measure
is only required to be finite on compact sets. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativePhysicalWeakAction NativeCompactTestStages NativeSobolevCompletion

namespace P053.RawStageNorm
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V} {q : ℕ}
  (R : NativeOrderedTensorData A V B q) (g : NativeMetricData A)
  (L : P053.RawAtlasScalarDescent.LiftComplete A)

include L in
theorem uniform_stage_energy_all_charts
    (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i) (c : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : nativeChartStage R.toNativeLinearTransport i K,
      ∀ j y, y ∈ A.domain j →
      nativeOrderedPairing g j y ((c • s.val).val j y) ((c • s.val).val j y) ≤
        D * (stageSize R i K hK hU c s)^2 := by
  classical
  obtain ⟨H,hH,hunit⟩ := compact_metric_unit_bound g i K hK hU
  let Z := decoderTotal (V := V) (B := B) (q := q) i * H^q
  let N := Fintype.card (Fin q → Fin A.dimension)
  refine ⟨(N : ℝ)*Z^2,mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _),?_⟩
  intro s j y hy
  rw [← nativeOrderedEnergy_eq_intrinsic g j y hy ((c • s.val).val j y)]
  have he (p : Fin q → Fin A.dimension) :
      ‖((c • s.val).val j y) (fun k => Geometry.GG37.nativeMetricFrame A g j y (p k))‖ ≤
        Z * stageSize R i K hK hU c s := by
    by_cases h : A.projection j y ∈ A.projection i '' K
    · obtain ⟨z,hz,hzy⟩ := h
      obtain ⟨a,hsrc,htar,hzA,ha⟩ := L i j z y (hU hz) hy hzy
      subst i
      subst j
      subst y
      have h1 := arrow_frame_eval_bound R g a z hzA s.val c H hH.le (hunit z hz) p
      refine h1.trans ((mul_le_mul_of_nonneg_right
        (stageTensor_at R (A.sourceChart a) K hK hU c s z hz) (pow_nonneg hH.le q)).trans_eq ?_)
      dsimp [Z]
      ring
    · have hz := s.property.2 j y hy h
      change ‖(c • s.val.val j y) _‖ ≤ _
      rw [hz,smul_zero,ContinuousMultilinearMap.zero_apply,norm_zero]
      have hD : 0 ≤ decoderTotal (V := V) (B := B) (q := q) i :=
        Finset.sum_nonneg (fun a _ => ContinuousLinearMap.opNorm_nonneg (NativeChartWeakJets.actualTensorSlotDecoder (B := B) i a))
      exact mul_nonneg (mul_nonneg hD (pow_nonneg hH.le q)) (stageSize_nonneg R i K hK hU c s)
  change (∑ p : Fin q → Fin A.dimension,
    ‖((c • s.val).val j y) (fun k => Geometry.GG37.nativeMetricFrame A g j y (p k))‖^2) ≤ _
  refine (Finset.sum_le_sum (fun p _ => pow_le_pow_left₀ (norm_nonneg _) (he p) 2)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_pow]
  dsimp [N]
  ring

variable [MeasurableSpace M] [BorelSpace M]
  (C : LocalConnectionCoefficients A V)
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
local notation "F" => P053.RawAtlasScalarDescent.globalJetPairingField (R := R) L C g hA hΓ hCov 0 μ
local notation "Form" => P053.RawAtlasScalarDescent.globalFiniteJetPreInner (R := R) L C g hA hΓ hCov

theorem global_zero_stage_support (i : A.Chart) (K : Set A.Model) (c : ℝ)
    (s : nativeChartStage R.toNativeLinearTransport i K) (p : M)
    (hp : p ∉ A.projection i '' K) : F (c • s.val) (c • s.val) p = 0 := by
  obtain ⟨j,y,hy,rfl⟩ := A.covers p
  rw [P053.RawAtlasScalarDescent.globalJetPairingField_read L C g hA hΓ hCov 0 μ _ _ j y hy]
  simp only [nativeJetPairing,Nat.zero_add,Finset.sum_range_one,orderedCovariantTensorJet_zero]
  change nativeOrderedPairing g j y (c • s.val.val j y) (c • s.val.val j y) = 0
  rw [s.property.2 j y hy hp,smul_zero]
  simp [nativeOrderedPairing]

theorem global_stage_norm_bound (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hU : K ⊆ A.domain i) (c : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : nativeChartStage R.toNativeLinearTransport i K,
      ‖coreInsertion (Form 0 μ) (c • s.val)‖ ≤ D * stageSize R i K hK hU c s := by
  obtain ⟨D,hD,hbound⟩ := uniform_stage_energy_all_charts R g L i K hK hU c
  let S := A.projection i '' K
  have hS : IsCompact S := hK.image_of_continuousOn ((A.projection_continuous i).mono hU)
  let mass : ℝ := (μ S).toReal
  have hm : 0 ≤ mass := ENNReal.toReal_nonneg
  let D0 := mass*D
  have hD0 : 0 ≤ D0 := mul_nonneg hm hD
  refine ⟨Real.sqrt D0,Real.sqrt_nonneg _,?_⟩
  intro s
  let f := F (c • s.val) (c • s.val)
  let H := D*(stageSize R i K hK hU c s)^2
  have hf : Integrable f μ :=
    (P053.RawAtlasScalarDescent.globalJetPairingField_spec L C g hA hΓ hCov 0 μ _ _).2.2.1
  have he : S.indicator f = f := by
    funext p
    by_cases hp : p ∈ S
    · exact Set.indicator_of_mem hp _
    · rw [Set.indicator_of_notMem hp]
      exact (global_zero_stage_support R g L C hA hΓ hCov μ i K c s p hp).symm
  have hpoint (p : M) : f p ≤ H := by
    obtain ⟨j,y,hy,rfl⟩ := A.covers p
    rw [show f (A.projection j y) = nativeJetPairing C g (c • s.val) (c • s.val) 0 j y from
      P053.RawAtlasScalarDescent.globalJetPairingField_read L C g hA hΓ hCov 0 μ _ _ j y hy]
    simpa only [nativeJetPairing,Nat.zero_add,Finset.sum_range_one,orderedCovariantTensorJet_zero] using hbound s j y hy
  have hint : (∫ p, f p ∂μ) = ∫ p, f p ∂(μ.restrict S) := by
    rw [← integral_indicator hS.isClosed.measurableSet,he]
  have hle := integral_mono hf.restrict
    (integrableOn_const (μ := μ) (C := H) hS.measure_lt_top.ne) hpoint
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at hle
  change (∫ p, f p ∂(μ.restrict S)) ≤ mass*H at hle
  have hn : ‖coreInsertion (Form 0 μ) (c • s.val)‖^2 ≤
      (Real.sqrt D0 * stageSize R i K hK hU c s)^2 := by
    rw [coreInsertion_norm_sq]
    change (∫ p, f p ∂μ) ≤ _
    rw [hint,mul_pow,Real.sq_sqrt hD0]
    exact hle.trans_eq (by dsimp [D0,H]; ring)
  exact le_of_sq_le_sq hn (mul_nonneg (Real.sqrt_nonneg _) (stageSize_nonneg R i K hK hU c s))

#print axioms uniform_stage_energy_all_charts
#print axioms global_stage_norm_bound
end P053.RawStageNorm
