import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry

noncomputable section
open Set MeasureTheory
open scoped ENNReal _root_.Topology ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakJetsKeepTheirActualLinearReads

universe u v

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ L3 Jet weak weakJet)

def mapL3 {U : Type u} {V : Type v} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (A : U →L[ℝ] V) :
    letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    L3 U →L[ℝ] L3 V := by
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact A.compLpL 3 μ

def mapJet {U : Type u} {V : Type v} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (A : U →L[ℝ] V) (a : Jet U) : Jet V :=
  (mapL3 A a.1, ((fun i => mapL3 A (a.2.1 i)), fun i j => mapL3 A (a.2.2 i j)))

def ExpectedActualFirstWeakRowUnique : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (f g h : L3 W) (i : Fin 4),
    weak f g i → weak f h i → g = h

def ExpectedActualLinearReadOfWeakRows : Prop :=
  ∀ (U : Type u) (V : Type v) [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (A : U →L[ℝ] V),
    (∀ f : L3 U, (fun x : E4 => mapL3 A f x) =ᵐ[μ] fun x => A (f x)) ∧
    (∀ (f g : L3 U) (i : Fin 4), weak f g i → weak (mapL3 A f) (mapL3 A g) i) ∧
    ∀ a : Jet U, weakJet a → weakJet (mapJet A a)

def ExpectedActualFixedLinearRangeKeepsWeakRows : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (P : W →L[ℝ] W),
    (∀ (f g : L3 W) (i : Fin 4), weak f g i →
      (fun x : E4 => P (f x)) =ᵐ[μ] (fun x => f x) →
      (fun x : E4 => P (g x)) =ᵐ[μ] (fun x => g x)) ∧
    ∀ a : Jet W, weakJet a →
      (fun x : E4 => P (a.1 x)) =ᵐ[μ] (fun x => a.1 x) → mapJet P a = a

def ExpectedActualConstantWeakSecondJet : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (X : Submodule ℝ (Jet W)), (X : Set (Jet W)) = {a | weakJet a} →
    ∃ (K : W →L[ℝ] X) (C : ℝ), 0 < C ∧ ‖K‖ ≤ C ∧
      ∀ w : W,
        ((fun x : E4 => (K w).val.1 x) =ᵐ[μ] fun _ => w) ∧
        (K w).val.2 = 0 ∧
        ∀ a : X, ((fun x : E4 => a.val.1 x) =ᵐ[μ] fun _ => w) → a = K w

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry
  (TestDerivative the_same_actual_second_weak_graph_is_closed_and_complete)

open private weak_value_unique compact_test_bound test_mul_integrable test_derivative_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

theorem the_same_actual_first_weak_row_has_unique_derivative :
    ExpectedActualFirstWeakRowUnique.{u} := by
  intro W _ _ _ f g h i hg hh
  exact weak_value_unique f g h i hg hh

private theorem mapL3_read {U : Type u} {V : Type v}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (A : U →L[ℝ] V) (f : L3 U) :
    (fun x : E4 => mapL3 A f x) =ᵐ[μ] fun x => A (f x) := by
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact A.coeFn_compLpL f

private theorem linear_read_test_integral {U : Type u} {V : Type v}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (A : U →L[ℝ] V) (f : L3 U) (ψ : E4 → ℝ)
    (hψ : Continuous ψ) (hK : HasCompactSupport ψ) :
    (∫ x : E4, ψ x • mapL3 A f x ∂μ) = A (∫ x : E4, ψ x • f x ∂μ) := by
  obtain ⟨M, _, hBound⟩ := compact_test_bound ψ hψ hK
  have hAE : ∀ᵐ x ∂μ, |ψ x| ≤ M := Filter.Eventually.of_forall hBound
  have hInt := test_mul_integrable f hψ.aestronglyMeasurable hAE
  calc
    (∫ x : E4, ψ x • mapL3 A f x ∂μ) = ∫ x : E4, A (ψ x • f x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [mapL3_read A f] with x hx
      change mapL3 A f x = A (f x) at hx
      rw [hx, map_smul]
    _ = A (∫ x : E4, ψ x • f x ∂μ) := A.integral_comp_comm hInt

theorem the_same_actual_linear_read_preserves_the_weak_rows :
    ExpectedActualLinearReadOfWeakRows.{u,v} := by
  intro U V _ _ _ _ _ _ A
  have hWeak (f g : L3 U) (i : Fin 4) (h : weak f g i) :
      weak (mapL3 A f) (mapL3 A g) i := by
    intro ψ hψ hK hB
    rw [linear_read_test_integral A g ψ hψ.continuous hK,
      linear_read_test_integral A f (TestDerivative ψ i)
        (test_derivative_smooth hψ i).continuous (hK.fderiv_apply ℝ _),
      h ψ hψ hK hB, map_neg]
  refine ⟨mapL3_read A, hWeak, ?_⟩
  intro a ha
  exact ⟨fun i => hWeak _ _ i (ha.1 i), fun i j => hWeak _ _ j (ha.2 i j)⟩

theorem the_same_actual_fixed_linear_range_keeps_the_weak_rows :
    ExpectedActualFixedLinearRangeKeepsWeakRows.{u} := by
  intro W _ _ _ P
  obtain ⟨hRead, hWeak, _⟩ := the_same_actual_linear_read_preserves_the_weak_rows W W P
  have hFixed (f g : L3 W) (i : Fin 4) (h : weak f g i) (hf : mapL3 P f = f) :
      mapL3 P g = g := by
    have hMap := hWeak f g i h
    rw [hf] at hMap
    exact weak_value_unique f _ _ i hMap h
  constructor
  · intro f g i h hf
    have hg := hFixed f g i h (Lp.ext ((hRead f).trans hf))
    have hReadG := hRead g
    rw [hg] at hReadG
    exact hReadG.symm
  · intro a ha hf
    have hVal : mapL3 P a.1 = a.1 := Lp.ext ((hRead a.1).trans hf)
    have hFirst (i : Fin 4) : mapL3 P (a.2.1 i) = a.2.1 i :=
      hFixed a.1 (a.2.1 i) i (ha.1 i) hVal
    have hSecond (i j : Fin 4) : mapL3 P (a.2.2 i j) = a.2.2 i j :=
      hFixed (a.2.1 i) (a.2.2 i j) j (ha.2 i j) (hFirst i)
    exact Prod.ext hVal (Prod.ext (funext hFirst) (funext fun i => funext (hSecond i)))

private theorem compact_test_derivative_integral_zero (ψ : E4 → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hK : HasCompactSupport ψ) (hB : tsupport ψ ⊆ Metric.ball (0 : E4) 1)
    (i : Fin 4) : (∫ x : E4, TestDerivative ψ i x ∂μ) = 0 := by
  have hSupport : tsupport (TestDerivative ψ i) ⊆ Metric.ball (0 : E4) 1 :=
    (tsupport_fderiv_apply_subset ℝ _).trans hB
  have hRestrict : (∫ x : E4, TestDerivative ψ i x ∂μ) =
      ∫ x : E4, TestDerivative ψ i x ∂(volume : Measure E4) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hSupport h)
  have hInt : Integrable ψ (volume : Measure E4) :=
    hψ.continuous.integrable_of_hasCompactSupport hK
  have hIntD : Integrable (TestDerivative ψ i) (volume : Measure E4) :=
    (test_derivative_smooth hψ i).continuous.integrable_of_hasCompactSupport
      (hK.fderiv_apply ℝ _)
  rw [hRestrict]
  simpa only [one_mul, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul,
    integral_zero, neg_zero] using
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure E4)) (f := fun _ : E4 => (1 : ℝ)) (g := ψ)
      (v := S4StereographicMetric.basis i)
      (by simp) (by simpa only [one_mul] using hIntD) (by simpa only [one_mul] using hInt)
      (fun _ _ => differentiableAt_const _) (fun x _ => hψ.differentiable (by simp) x)

private theorem integral_test_zero_slot {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (ψ : E4 → ℝ) : (∫ x : E4, ψ x • (0 : L3 W) x ∂μ) = 0 := by
  have hZero : (fun x : E4 => (0 : L3 W) x) =ᵐ[μ] (fun _ => (0 : W)) :=
    Lp.coeFn_zero W 3 μ
  calc
    (∫ x : E4, ψ x • (0 : L3 W) x ∂μ) = ∫ _ : E4, (0 : W) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hZero] with x hx
      rw [hx, smul_zero]
    _ = 0 := integral_zero _ _

set_option backward.isDefEq.respectTransparency false in
theorem the_same_actual_constant_field_has_its_zero_second_jet :
    ExpectedActualConstantWeakSecondJet.{u} := by
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro W _ _ _ X hX
  have hUnique : ∀ a b : X, a.val.1 = b.val.1 → a = b := by
    obtain ⟨Y, hY, _, _, hUnique, _, _⟩ :=
      the_same_actual_second_weak_graph_is_closed_and_complete W
    have hXY : X = Y := SetLike.coe_injective (hX.trans hY.symm)
    subst Y
    exact hUnique
  let J : W →L[ℝ] Jet W := (Lp.constL 3 μ ℝ : W →L[ℝ] L3 W).prod 0
  have hRead (w : W) : (fun x : E4 => (J w).1 x) =ᵐ[μ] (fun _ => w) :=
    Lp.coeFn_const 3 μ w
  have hZero (w : W) : (J w).2 = 0 := rfl
  have hMem (w : W) : J w ∈ X := by
    change J w ∈ (X : Set (Jet W))
    rw [hX]
    change weakJet (J w)
    have hFirst (i : Fin 4) : weak (J w).1 0 i := by
      intro ψ hψ hK hB
      rw [integral_test_zero_slot]
      have hEq : (∫ x : E4, TestDerivative ψ i x • (J w).1 x ∂μ) =
          ∫ x : E4, TestDerivative ψ i x • w ∂μ :=
        integral_congr_ae ((hRead w).mono fun x hx =>
          congrArg (fun z : W => TestDerivative ψ i x • z) hx)
      rw [hEq, integral_smul_const, compact_test_derivative_integral_zero ψ hψ hK hB i,
        zero_smul, neg_zero]
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · simpa only [hZero, Prod.fst_zero, Pi.zero_apply] using hFirst i
    · simp only [hZero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
      intro ψ _ _ _
      rw [integral_test_zero_slot, integral_test_zero_slot, neg_zero]
  let K : W →L[ℝ] X := J.codRestrict X hMem
  refine ⟨K, ‖K‖ + 1, add_pos_of_nonneg_of_pos (ContinuousLinearMap.opNorm_nonneg K) zero_lt_one,
    le_add_of_nonneg_right zero_le_one, ?_⟩
  intro w
  refine ⟨hRead w, hZero w, ?_⟩
  intro a ha
  exact hUnique a (K w) (Lp.ext (ha.trans (hRead w).symm))

#print axioms the_same_actual_first_weak_row_has_unique_derivative
#print axioms the_same_actual_linear_read_preserves_the_weak_rows
#print axioms the_same_actual_fixed_linear_range_keeps_the_weak_rows
#print axioms the_same_actual_constant_field_has_its_zero_second_jet

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakJetsKeepTheirActualLinearReads
