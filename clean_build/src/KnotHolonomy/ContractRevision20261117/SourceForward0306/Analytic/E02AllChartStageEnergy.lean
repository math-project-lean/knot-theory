import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02CompactMetricUnitBound
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02StageTensorBound
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction
open NativeCompactTestStages NativeFiniteJets NativeChartWeakJets
variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type*} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ} (R : NativeOrderedTensorData A V B q) (g : NativeMetricData A)

theorem transition_norm (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a) (v : V (A.sourceChart a)) :
    ‖B.transition a x v‖ = ‖v‖ := by
  have h := B.transition_inner a x hx v v
  simp only [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (B.transition a x v),norm_nonneg v]

theorem pullback_frame_metric_unit (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a) (j : Fin A.dimension) :
    let v := (A.derivative a x).symm (Geometry.GG37.nativeMetricFrame A g (A.targetChart a) (A.arrow a x) j)
    g.tensor (A.sourceChart a) x v v = 1 := by
  intro v
  rw [← g.arrow_covariant a x hx]
  simp only [v,ContinuousLinearEquiv.apply_symm_apply]
  simpa using Geometry.GG37.nativeMetricFrame_orthonormal A g (A.targetChart a) (A.arrow a x) (A.arrow_mem a x hx) j j

theorem arrow_frame_eval_bound (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport)
    (c H : ℝ) (hH : 0 ≤ H)
    (hv : ∀v, g.tensor (A.sourceChart a) x v v = 1 → ‖v‖ ≤ H)
    (p : Fin q → Fin A.dimension) :
    ‖(c • s).val (A.targetChart a) (A.arrow a x) (fun j => Geometry.GG37.nativeMetricFrame A g (A.targetChart a) (A.arrow a x) (p j))‖ ≤
      ‖(c • s).val (A.sourceChart a) x‖ * H^q := by
  rw [(c • s).property.2.1.2 a x hx,R.overlap_apply a x hx,transition_norm a x hx]
  exact ((c • s).val (A.sourceChart a) x).le_opNorm _ |>.trans
    (mul_le_mul_of_nonneg_left (by
      calc
        _ ≤ ∏ _ : Fin q,H := by
          let f := fun j : Fin q => ‖(A.derivative a x).symm (Geometry.GG37.nativeMetricFrame A g (A.targetChart a) (A.arrow a x) (p j))‖
          have aux (T : Finset (Fin q)) : ∏ j ∈ T, f j ≤ ∏ _j ∈ T,H := by
            induction T using Finset.induction_on with
            | empty => simp
            | @insert j T hj ih =>
              rw [Finset.prod_insert hj,Finset.prod_insert hj]
              exact mul_le_mul (hv _ (pullback_frame_metric_unit g a x hx (p j))) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) hH
          exact aux Finset.univ
        _ = _ := by simp) (norm_nonneg _))

variable (L : NativeAtlasLaws A) (i : A.Chart) (K : Set A.Model) (hK : IsCompact K) (hU : K ⊆ A.domain i) (c : ℝ)
include L in
theorem uniform_stage_energy_all_charts :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (s : nativeChartStage R.toNativeLinearTransport i K) (j : A.Chart) (y : A.Model), y ∈ A.domain j →
      nativeOrderedPairing g j y ((c • s.val).val j y) ((c • s.val).val j y) ≤ D * (stageSize R i K hK hU c s)^2 := by
  obtain ⟨H,hH,hunit⟩ := compact_metric_unit_bound g i K hK hU
  let Z := decoderTotal (B := B) (q := q) i * H^q
  let N := Fintype.card (Fin q → Fin A.dimension)
  refine ⟨(N:ℝ)*Z^2,mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _),?_⟩
  intro s j y hy
  rw [← nativeOrderedEnergy_eq_intrinsic (V := V) g j y hy]
  have he (p : Fin q → Fin A.dimension) :
      ‖(c • s.val).val j y (fun k => Geometry.GG37.nativeMetricFrame A g j y (p k))‖ ≤ Z * stageSize R i K hK hU c s := by
    by_cases h : A.projection j y ∈ A.projection i '' K
    · obtain ⟨x,hx,hxy⟩ := h
      obtain ⟨a,hsrc,htar,hxA,ha⟩ := L.lift_complete i j x y (hU hx) hy hxy
      subst i; subst j; subst y
      have h1 := arrow_frame_eval_bound R g a x hxA s.val c H hH.le (hunit x hx) p
      apply h1.trans
      change ‖c • s.val.val _ x‖ * H^q ≤ _
      calc
        _ ≤ (decoderTotal (B := B) (q := q) _ * stageSize R _ K hK hU c s) * H^q :=
          mul_le_mul_of_nonneg_right (stageTensor_at R _ K hK hU c s x hx) (pow_nonneg hH.le _)
        _ = _ := by dsimp [Z]; ring
    · have hz := s.property.2 j y hy h
      simp only [NativeCompactCore.smul_apply,hz,smul_zero,ContinuousMultilinearMap.zero_apply,norm_zero]
      have hD : 0 ≤ decoderTotal (B := B) (q := q) i := Finset.sum_nonneg fun a _ => (actualTensorSlotDecoder (B := B) (q := q) i a).opNorm_nonneg
      exact mul_nonneg (mul_nonneg hD (pow_nonneg hH.le _)) (stageSize_nonneg R i K hK hU c s)
  calc
    _ ≤ ∑ _ : Fin q → Fin A.dimension, (Z * stageSize R i K hK hU c s)^2 :=
      Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (he p) 2
    _ = _ := by simp [N,mul_pow]; ring
#print axioms uniform_stage_energy_all_charts
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction
