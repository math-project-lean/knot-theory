import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3HasItsActualPhysicalWeightedNeumannInverse

noncomputable section
open Set MeasureTheory
open scoped _root_.Topology ENNReal ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry

universe u

abbrev E4 := S4StereographicMetric.E4
abbrev Ball := Metric.ball (0 : E4) 1
abbrev μ : Measure E4 := (volume : Measure E4).restrict Ball

abbrev L3 (W : Type u) [NormedAddCommGroup W] := Lp W 3 μ

abbrev TestDerivative (ψ : E4 → ℝ) (i : Fin 4) (x : E4) :=
  fderiv ℝ ψ x (S4StereographicMetric.basis i)

def weak {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f d : L3 W) (i : Fin 4) : Prop :=
  ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ball →
    (∫ x : E4, ψ x • d x ∂μ) = -(∫ x : E4, TestDerivative ψ i x • f x ∂μ)

abbrev Jet (W : Type u) [NormedAddCommGroup W] :=
  L3 W × ((Fin 4 → L3 W) × (Fin 4 → Fin 4 → L3 W))

def weakJet {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] (a : Jet W) : Prop :=
  (∀ i, weak a.1 (a.2.1 i) i) ∧ ∀ i j, weak (a.2.1 i) (a.2.2 i j) j

def ExpectedActualBoundedWeakTestOperator : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W],
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : E4 → ℝ) (M : ℝ),
      AEStronglyMeasurable ψ μ → 0 ≤ M → (∀ᵐ x ∂μ, |ψ x| ≤ M) →
      ∃ T : L3 W →L[ℝ] W,
        (∀ f : L3 W, T f = ∫ x : E4, ψ x • f x ∂μ) ∧ ‖T‖ ≤ C * M

def ExpectedActualWeakSecondMixedRows : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (a : Jet W), weakJet a →
    (∀ i j, a.2.2 i j = a.2.2 j i) ∧
    ∀ i j, (fun x : E4 => a.2.2 i j x) =ᵐ[μ] fun x => a.2.2 j i x

def ExpectedActualClosedWeakSecondGraph : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W],
    ∃ X : Submodule ℝ (Jet W),
      (X : Set (Jet W)) = {a | weakJet a} ∧ IsClosed (X : Set (Jet W)) ∧
      CompleteSpace X ∧ (∀ a b : X, a.val.1 = b.val.1 → a = b) ∧
      (∀ a : X, ∀ i j, a.val.2.2 i j = a.val.2.2 j i) ∧
      ∀ a : Jet W, (∀ i, weak a.1 (a.2.1 i) i) →
        (∀ i j, weak (a.2.1 i) (a.2.2 j i) j) →
        a ∈ X

set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 4096

private instance : IsFiniteMeasure μ := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact measure_ball_lt_top

private theorem l3_integrable {W : Type u} [NormedAddCommGroup W] (f : L3 W) :
    Integrable (fun x : E4 => f x) μ :=
  (Lp.memLp f).integrable (by norm_num)

private theorem l3_norm_integral_bound {W : Type u} [NormedAddCommGroup W] (f : L3 W) :
    (∫ x : E4, ‖f x‖ ∂μ) ≤ (μ univ ^ (2 / 3 : ℝ)).toReal * ‖f‖ := by
  have hf := Lp.aestronglyMeasurable f
  have hExp : 1 / (1 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal = (2 / 3 : ℝ) := by
    norm_num
  have hLp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (by norm_num : (1 : ℝ≥0∞) ≤ 3) hf
  rw [hExp] at hLp
  have hVol : μ univ ^ (2 / 3 : ℝ) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) (measure_ne_top μ univ)
  rw [integral_norm_eq_lintegral_enorm hf, ← eLpNorm_one_eq_lintegral_enorm hf,
    Lp.norm_def, mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hVol) hLp

private theorem compact_test_bound (ψ : E4 → ℝ) (hψ : Continuous ψ) (hK : HasCompactSupport ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |ψ x| ≤ M := by
  have hCompact : IsCompact (tsupport ψ) := hK
  obtain ⟨B, hB⟩ := hCompact.exists_bound_of_continuousOn hψ.continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x
  by_cases hx : x ∈ tsupport ψ
  · exact (by simpa only [Real.norm_eq_abs] using hB x hx : |ψ x| ≤ B).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact le_max_right _ _

private theorem test_mul_integrable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : L3 W) {ψ : E4 → ℝ} {M : ℝ} (hψ : AEStronglyMeasurable ψ μ)
    (hBound : ∀ᵐ x ∂μ, |ψ x| ≤ M) : Integrable (fun x : E4 => ψ x • f x) μ :=
  (l3_integrable f).bdd_smul M hψ (by simpa only [Real.norm_eq_abs] using hBound)

set_option backward.isDefEq.respectTransparency false in
theorem the_same_bounded_weak_test_is_an_actual_continuous_linear_map :
    ExpectedActualBoundedWeakTestOperator.{u} := by
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro W _ _ _
  let c : ℝ := (μ univ ^ (2 / 3 : ℝ)).toReal
  let C : ℝ := c + 1
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hC : 0 < C := add_pos_of_nonneg_of_pos hc zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro ψ M hψ hM hBound
  have hInt (f : L3 W) : Integrable (fun x : E4 => ψ x • f x) μ :=
    test_mul_integrable f hψ hBound
  let L : L3 W →ₗ[ℝ] W :=
    { toFun := fun f => ∫ x : E4, ψ x • f x ∂μ
      map_add' := by
        intro f g
        change (∫ x : E4, ψ x • (f + g) x ∂μ) =
          (∫ x : E4, ψ x • f x ∂μ) + ∫ x : E4, ψ x • g x ∂μ
        rw [← integral_add (hInt f) (hInt g)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with x hx
        change (f + g) x = f x + g x at hx
        rw [hx, smul_add]
      map_smul' := by
        intro r f
        change (∫ x : E4, ψ x • (r • f) x ∂μ) = r • ∫ x : E4, ψ x • f x ∂μ
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul r f] with x hx
        change (r • f) x = r • f x at hx
        rw [hx, smul_comm] }
  have hL (f : L3 W) : ‖L f‖ ≤ (C * M) * ‖f‖ := by
    change ‖∫ x : E4, ψ x • f x ∂μ‖ ≤ (C * M) * ‖f‖
    calc
      _ ≤ ∫ x : E4, ‖ψ x • f x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x : E4, M * ‖f x‖ ∂μ := by
        apply integral_mono_ae (hInt f).norm ((l3_integrable f).norm.const_mul M)
        filter_upwards [hBound] with x hx
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = M * ∫ x : E4, ‖f x‖ ∂μ := integral_const_mul _ _
      _ ≤ M * (c * ‖f‖) := mul_le_mul_of_nonneg_left (l3_norm_integral_bound f) hM
      _ ≤ M * (C * ‖f‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)) hM
      _ = (C * M) * ‖f‖ := by ring
  exact ⟨L.mkContinuous (C * M) hL, fun _ => rfl,
    L.mkContinuous_norm_le (mul_nonneg hC.le hM) hL⟩

private theorem exact_test_values_unique {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (f g : L3 W)
    (h : ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ball →
      (∫ x : E4, ψ x • f x ∂μ) = ∫ x : E4, ψ x • g x ∂μ) : f = g := by
  have hInt : Integrable (fun x : E4 => f x - g x) μ := (l3_integrable f).sub (l3_integrable g)
  have hLocal : LocallyIntegrableOn (fun x : E4 => f x - g x) Ball μ :=
    hInt.locallyIntegrable.locallyIntegrableOn Ball
  have hZero : ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ball →
      (∫ x : E4, ψ x • (f x - g x) ∂μ) = 0 := by
    intro ψ hψ hK hB
    obtain ⟨M, _, hBound⟩ := compact_test_bound ψ hψ.continuous hK
    have hAE : ∀ᵐ x ∂μ, |ψ x| ≤ M := Filter.Eventually.of_forall hBound
    have hf := test_mul_integrable f hψ.continuous.aestronglyMeasurable hAE
    have hg := test_mul_integrable g hψ.continuous.aestronglyMeasurable hAE
    simp_rw [smul_sub]
    rw [integral_sub hf hg, h ψ hψ hK hB, sub_self]
  have hIn : ∀ᵐ x ∂μ, x ∈ Ball := ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hSep := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLocal hZero
  apply Lp.ext
  filter_upwards [hIn, hSep] with x hx hz
  exact sub_eq_zero.mp (hz hx)

private theorem weak_value_unique {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (f a b : L3 W) (i : Fin 4) (ha : weak f a i) (hb : weak f b i) : a = b :=
  exact_test_values_unique a b fun ψ hψ hK hB => (ha ψ hψ hK hB).trans (hb ψ hψ hK hB).symm

private theorem test_derivative_smooth {ψ : E4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin 4) :
    ContDiff ℝ ∞ (TestDerivative ψ i) :=
  (hψ.fderiv_right (by simp)).clm_apply contDiff_const

private theorem mixed_test_derivatives_agree {ψ : E4 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (i j : Fin 4) (x : E4) :
    TestDerivative (TestDerivative ψ i) j x = TestDerivative (TestDerivative ψ j) i x := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
  have hDiff : DifferentiableAt ℝ (fderiv ℝ ψ) x := hD.differentiable (by simp) x
  let ev (k : Fin 4) : (E4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (S4StereographicMetric.basis k)
  have hEval (k : Fin 4) : fderiv ℝ (TestDerivative ψ k) x =
      (ev k).comp (fderiv ℝ (fderiv ℝ ψ) x) :=
    ((ev k).hasFDerivAt.comp x hDiff.hasFDerivAt).fderiv
  have hSym : IsSymmSndFDerivAt ℝ ψ x := hψ.contDiffAt.isSymmSndFDerivAt (by simp)
  change fderiv ℝ (TestDerivative ψ i) x (S4StereographicMetric.basis j) =
    fderiv ℝ (TestDerivative ψ j) x (S4StereographicMetric.basis i)
  rw [hEval i, hEval j]
  exact hSym _ _

theorem the_same_actual_second_weak_jets_have_symmetric_mixed_rows :
    ExpectedActualWeakSecondMixedRows.{u} := by
  intro W _ _ _ a ha
  have hSym (i j : Fin 4) : a.2.2 i j = a.2.2 j i := by
    apply exact_test_values_unique
    intro ψ hψ hK hB
    have hFirst (k l : Fin 4) :=
      ha.1 k (TestDerivative ψ l) (test_derivative_smooth hψ l)
        (hK.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hB)
    calc
      (∫ x : E4, ψ x • a.2.2 i j x ∂μ) =
          -(∫ x : E4, TestDerivative ψ j x • a.2.1 i x ∂μ) := ha.2 i j ψ hψ hK hB
      _ = ∫ x : E4, TestDerivative (TestDerivative ψ j) i x • a.1 x ∂μ := by
        rw [hFirst i j, neg_neg]
      _ = ∫ x : E4, TestDerivative (TestDerivative ψ i) j x • a.1 x ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x =>
          congrArg (fun r : ℝ => r • a.1 x) (mixed_test_derivatives_agree hψ j i x)
      _ = -(∫ x : E4, TestDerivative ψ i x • a.2.1 j x ∂μ) := by
        rw [hFirst j i, neg_neg]
      _ = ∫ x : E4, ψ x • a.2.2 j i x ∂μ := (ha.2 j i ψ hψ hK hB).symm
  refine ⟨hSym, fun i j => ?_⟩
  rw [hSym i j]

private abbrev SmoothTest :=
  {ψ : E4 → ℝ // ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ball}

set_option backward.isDefEq.respectTransparency false in
theorem the_same_actual_second_weak_graph_is_closed_and_complete :
    ExpectedActualClosedWeakSecondGraph.{u} := by
  classical
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro W _ _ _
  obtain ⟨_, _, operators⟩ := the_same_bounded_weak_test_is_an_actual_continuous_linear_map.{u} W
  have hOperator (ψ : E4 → ℝ) (hs : Continuous ψ) (hk : HasCompactSupport ψ) :
      ∃ T : L3 W →L[ℝ] W, ∀ f : L3 W, T f = ∫ x : E4, ψ x • f x ∂μ := by
    obtain ⟨M, hM, hBound⟩ := compact_test_bound ψ hs hk
    obtain ⟨T, hT, _⟩ := operators ψ M hs.aestronglyMeasurable hM (Filter.Eventually.of_forall hBound)
    exact ⟨T, hT⟩
  choose T hT using fun ψ : SmoothTest => hOperator ψ.val ψ.property.1.continuous ψ.property.2.1
  choose D hD using fun (ψ : SmoothTest) (i : Fin 4) =>
    hOperator (TestDerivative ψ.val i) (test_derivative_smooth ψ.property.1 i).continuous
      (ψ.property.2.1.fderiv_apply ℝ _)
  let tail : Jet W →L[ℝ] ((Fin 4 → L3 W) × (Fin 4 → Fin 4 → L3 W)) :=
    ContinuousLinearMap.snd ℝ _ _
  let val : Jet W →L[ℝ] L3 W := ContinuousLinearMap.fst ℝ _ _
  let first (i : Fin 4) : Jet W →L[ℝ] L3 W :=
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp tail)
  let second (i j : Fin 4) : Jet W →L[ℝ] L3 W :=
    (ContinuousLinearMap.proj j).comp
      ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ _ _).comp tail))
  let R₁ (i : Fin 4) (ψ : SmoothTest) : Jet W →L[ℝ] W :=
    (T ψ).comp (first i) + (D ψ i).comp val
  let R₂ (i j : Fin 4) (ψ : SmoothTest) : Jet W →L[ℝ] W :=
    (T ψ).comp (second i j) + (D ψ j).comp (first i)
  let X : Submodule ℝ (Jet W) :=
    (⨅ i : Fin 4, ⨅ ψ : SmoothTest, (R₁ i ψ).ker) ⊓
    (⨅ i : Fin 4, ⨅ j : Fin 4, ⨅ ψ : SmoothTest, (R₂ i j ψ).ker)
  have hEval₁ (a : Jet W) (i : Fin 4) (ψ : SmoothTest) : R₁ i ψ a =
      (∫ x : E4, ψ.val x • a.2.1 i x ∂μ) + ∫ x : E4, TestDerivative ψ.val i x • a.1 x ∂μ := by
    change T ψ (a.2.1 i) + D ψ i a.1 = _
    rw [hT, hD]
  have hEval₂ (a : Jet W) (i j : Fin 4) (ψ : SmoothTest) : R₂ i j ψ a =
      (∫ x : E4, ψ.val x • a.2.2 i j x ∂μ) + ∫ x : E4, TestDerivative ψ.val j x • a.2.1 i x ∂μ := by
    change T ψ (a.2.2 i j) + D ψ j (a.2.1 i) = _
    rw [hT, hD]
  have hMem (a : Jet W) : a ∈ X ↔ weakJet a := by
    simp only [X, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      hEval₁, hEval₂]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨fun i ψ hs hk hb => eq_neg_of_add_eq_zero_left (h₁ i ⟨ψ, hs, hk, hb⟩),
        fun i j ψ hs hk hb => eq_neg_of_add_eq_zero_left (h₂ i j ⟨ψ, hs, hk, hb⟩)⟩
    · intro h
      refine ⟨fun i ψ => ?_, fun i j ψ => ?_⟩
      · rw [h.1 i ψ.val ψ.property.1 ψ.property.2.1 ψ.property.2.2, neg_add_cancel]
      · rw [h.2 i j ψ.val ψ.property.1 ψ.property.2.1 ψ.property.2.2, neg_add_cancel]
  have hClosed : IsClosed (X : Set (Jet W)) := by
    simp only [X, Submodule.coe_inf, Submodule.coe_iInf]
    exact (isClosed_iInter fun i => isClosed_iInter fun ψ => (R₁ i ψ).isClosed_ker).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun ψ => (R₂ i j ψ).isClosed_ker)
  have hComplete : CompleteSpace X := hClosed.isComplete.completeSpace_coe
  refine ⟨X, Set.ext hMem, hClosed, hComplete, ?_, ?_, ?_⟩
  · intro a b hValue
    have ha := (hMem a.val).mp a.property
    have hb := (hMem b.val).mp b.property
    have hFirst (i : Fin 4) : a.val.2.1 i = b.val.2.1 i :=
      weak_value_unique a.val.1 _ _ i (ha.1 i) (hValue.symm ▸ hb.1 i)
    have hSecond (i j : Fin 4) : a.val.2.2 i j = b.val.2.2 i j :=
      weak_value_unique (a.val.2.1 i) _ _ j (ha.2 i j) ((hFirst i).symm ▸ hb.2 i j)
    exact Subtype.ext (Prod.ext hValue (Prod.ext (funext hFirst) (funext fun i => funext (hSecond i))))
  · intro a
    exact (the_same_actual_second_weak_jets_have_symmetric_mixed_rows W a.val
      ((hMem a.val).mp a.property)).1
  · intro a ha₁ ha₂
    let b : Jet W := (a.1, a.2.1, fun i j => a.2.2 j i)
    have hb : weakJet b := ⟨ha₁, ha₂⟩
    have hSym := (the_same_actual_second_weak_jets_have_symmetric_mixed_rows W b hb).1
    have hba : b = a := Prod.ext rfl (Prod.ext rfl (funext fun i => funext fun j => hSym i j))
    exact hba ▸ (hMem b).mpr hb

#print axioms the_same_bounded_weak_test_is_an_actual_continuous_linear_map
#print axioms the_same_actual_second_weak_jets_have_symmetric_mixed_rows
#print axioms the_same_actual_second_weak_graph_is_closed_and_complete

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry
