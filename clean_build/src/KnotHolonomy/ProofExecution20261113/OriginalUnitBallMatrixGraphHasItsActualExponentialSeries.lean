import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative
import KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallBilinearProductsPreserveTheirActualSecondGraph
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakJetsKeepTheirActualLinearReads

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallMatrixGraphHasItsActualExponentialSeries

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ Jet weakJet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative (Closed readClosed)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)

structure Operations (X : Submodule ℝ (Jet Matrix2)) where
  one : X
  product : X →L[ℝ] X →L[ℝ] X
  productBound : ℝ
  productBoundPositive : 0 < productBound
  normProduct : ∀ a b : X, ‖product a b‖ ≤ productBound * ‖a‖ * ‖b‖
  eval : X →L[ℝ] C(Closed, Matrix2)
  evalInjective : Function.Injective eval
  evalActual : ∀ a : X, readClosed (eval a) =ᵐ[μ] fun x => a.val.1 x
  evalOne : ∀ x : Closed, eval one x = 1
  evalProduct : ∀ (a b : X) (x : Closed), eval (product a b) x = eval a x * eval b x
  oneProduct : ∀ a : X, product one a = a
  productOne : ∀ a : X, product a one = a
  productAssoc : ∀ a b c : X, product (product a b) c = product a (product b c)

def orderedProduct {X : Submodule ℝ (Jet Matrix2)} (A : Operations X) :
    (n : ℕ) → (Fin n → X) → X
  | 0, _ => A.one
  | n + 1, a => A.product (a 0) (orderedProduct A n (Fin.tail a))

def ExpectedActualMatrixWeakGraphOperations : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  ∀ (X : Submodule ℝ (Jet Matrix2)), (X : Set (Jet Matrix2)) = {a | weakJet a} →
    ∃ A : Operations X,
      (∀ x : X, ((fun y : E4 => (A.product A.one x).val.1 y) =ᵐ[μ] fun y => x.val.1 y)) ∧
      (∀ i, ((fun y : E4 => A.one.val.2.1 i y) =ᵐ[μ] fun _ => 0)) ∧
      ∀ i j, ((fun y : E4 => A.one.val.2.2 i j y) =ᵐ[μ] fun _ => 0)

def ExpectedActualOrderedFactorialMultilinearSeries : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet Matrix2)) (A : Operations X),
    ∃ p : FormalMultilinearSeries ℝ X X,
      (∀ (n : ℕ) (a : Fin n → X), p n a = ((n.factorial : ℝ)⁻¹) • orderedProduct A n a) ∧
      (∀ n : ℕ, ‖p n‖ ≤ ‖A.one‖ * (max 1 A.productBound) ^ n / (n.factorial : ℝ)) ∧
      p.radius = ⊤

def ExpectedActualMatrixGraphExponential : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  ∀ (X : Submodule ℝ (Jet Matrix2)) [CompleteSpace X] (A : Operations X),
    ∃ (G : X → X) (p : FormalMultilinearSeries ℝ X X),
      (∀ (n : ℕ) (a : Fin n → X), p n a = ((n.factorial : ℝ)⁻¹) • orderedProduct A n a) ∧
      HasFPowerSeriesOnBall G p 0 ⊤ ∧ ContDiff ℝ ∞ G ∧ G 0 = A.one ∧
      HasFDerivAt G (ContinuousLinearMap.id ℝ X) 0 ∧
      (∀ ξ : X, HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • orderedProduct A n (fun _ => ξ)) (G ξ)) ∧
      ∀ (ξ : X) (x : Closed),
        HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (A.eval ξ x) ^ n) (A.eval (G ξ) x)

def ExpectedActualMatrixGraphExponentialNearZero : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet Matrix2)) [CompleteSpace X] (A : Operations X) (G : X → X),
    (∀ ξ : X, HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • orderedProduct A n (fun _ => ξ)) (G ξ)) →
    ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧
      ∀ ξ : X, ‖ξ‖ ≤ δ → ‖G ξ - A.one - ξ‖ ≤ C * ‖ξ‖ ^ 2


open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative
  (the_same_continuous_closed_representative_is_unique
    the_same_second_weak_graph_has_its_actual_continuous_read_map)
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (the_actual_su2_matrix_algebra_has_its_real_continuous_maps)
open OriginalUnitBallBilinearProductsPreserveTheirActualSecondGraph
  (the_same_bilinear_product_acts_on_the_actual_second_weak_graph)
open OriginalUnitBallWeakJetsKeepTheirActualLinearReads
  (the_same_actual_constant_field_has_its_zero_second_jet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (Ball L3)
open OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl (ClosedBall)
open scoped NNReal

private lemma readClosed_on_ball (f : C(Closed, Matrix2)) (x : E4) (hx : x ∈ Ball) :
    readClosed f x = f ⟨x, Metric.ball_subset_closedBall hx⟩ := by
  simp only [readClosed, dite_eq_left (Metric.ball_subset_closedBall hx : x ∈ ClosedBall)]

private lemma positive_bilinear_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : Y →L[ℝ] Y →L[ℝ] Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : Y, ‖m a b‖ ≤ C * ‖a‖ * ‖b‖ := by
  refine ⟨‖m‖ + 1, add_pos_of_nonneg_of_pos (norm_nonneg m) zero_lt_one, ?_⟩
  intro a b
  exact (m.le_opNorm₂ a b).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg a))
    (norm_nonneg b))

set_option maxHeartbeats 1600000 in
theorem the_same_weak_matrix_graph_has_its_actual_operations :
    ExpectedActualMatrixWeakGraphOperations := by
  intro X hX
  obtain ⟨m, _, _, hm, _, _, _⟩ := the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  obtain ⟨_, _, hBprod⟩ := the_same_bilinear_product_acts_on_the_actual_second_weak_graph
    Matrix2 Matrix2 Matrix2 X X X hX hX hX
  obtain ⟨T, _, hRows⟩ := hBprod m
  obtain ⟨B, hB, hBound⟩ := positive_bilinear_bound T
  obtain ⟨R, _, _, _, hRead, _, hInj⟩ :=
    the_same_second_weak_graph_has_its_actual_continuous_read_map Matrix2 X hX
  obtain ⟨K, _, _, _, hConst⟩ := the_same_actual_constant_field_has_its_zero_second_jet Matrix2 X hX
  let e : X := K (1 : Matrix2)
  have hBall : ∀ᵐ x ∂μ, x ∈ Ball := ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hReadOne : ∀ x : Closed, R e x = 1 := by
    let oneMap : C(Closed, Matrix2) := ContinuousMap.const Closed 1
    have he : R e = oneMap := by
      apply the_same_continuous_closed_representative_is_unique Matrix2
      filter_upwards [hBall, hRead e, (hConst (1 : Matrix2)).1] with x hx h₁ h₂
      exact h₁.trans (h₂.trans (readClosed_on_ball oneMap x hx).symm)
    intro x
    exact congrArg (fun f : C(Closed, Matrix2) => f x) he
  have hReadMul (a b : X) (x : Closed) : R (T a b) x = R a x * R b x := by
    let F : C(Closed, Matrix2) :=
      ⟨fun z => m (R a z) (R b z), (m.continuous.comp (R a).continuous).clm_apply (R b).continuous⟩
    have he : R (T a b) = F := by
      apply the_same_continuous_closed_representative_is_unique Matrix2
      filter_upwards [hBall, hRead (T a b), (hRows a b).1, hRead a, hRead b]
        with y hy hProd h₀ hA hB
      calc
        _ = m (a.val.1 y) (b.val.1 y) := hProd.trans h₀
        _ = m (R a ⟨y, Metric.ball_subset_closedBall hy⟩)
            (R b ⟨y, Metric.ball_subset_closedBall hy⟩) := by
          exact congrArg₂ (fun v w : Matrix2 => m v w)
            (hA.symm.trans (readClosed_on_ball (R a) y hy))
            (hB.symm.trans (readClosed_on_ball (R b) y hy))
        _ = _ := (readClosed_on_ball F y hy).symm
    exact (congrArg (fun f : C(Closed, Matrix2) => f x) he).trans (hm _ _)
  have hOneL (a : X) : T e a = a := by
    apply hInj
    apply ContinuousMap.ext
    intro x
    rw [hReadMul, hReadOne, one_mul]
  have hOneR (a : X) : T a e = a := by
    apply hInj
    apply ContinuousMap.ext
    intro x
    rw [hReadMul, hReadOne, mul_one]
  have hAssoc (a b c : X) : T (T a b) c = T a (T b c) := by
    apply hInj
    apply ContinuousMap.ext
    intro x
    simp only [hReadMul, mul_assoc]
  let A : Operations X := {
    one := e
    product := T
    productBound := B
    productBoundPositive := hB
    normProduct := hBound
    eval := R
    evalInjective := hInj
    evalActual := hRead
    evalOne := hReadOne
    evalProduct := hReadMul
    oneProduct := hOneL
    productOne := hOneR
    productAssoc := hAssoc
  }
  have hZero : e.val.2 = 0 := (hConst (1 : Matrix2)).2.1
  refine ⟨A, ?_, ?_, ?_⟩
  · intro a
    change (fun y : E4 => (T e a).val.1 y) =ᵐ[μ] fun y => a.val.1 y
    rw [hOneL]
  · intro i
    change (fun y : E4 => e.val.2.1 i y) =ᵐ[μ] fun _ => 0
    rw [hZero]
    exact Lp.coeFn_zero Matrix2 3 μ
  · intro i j
    change (fun y : E4 => e.val.2.2 i j y) =ᵐ[μ] fun _ => 0
    rw [hZero]
    exact Lp.coeFn_zero Matrix2 3 μ

private abbrev Multi (X : Submodule ℝ (Jet Matrix2)) (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => X) X

/-- Left multiplication is extended to one more ordered argument by postcomposition. -/
private def prepend {X : Submodule ℝ (Jet Matrix2)} (A : Operations X) {n : ℕ}
    (q : Multi X n) : X →L[ℝ] Multi X n :=
  LinearMap.mkContinuous
    { toFun := fun x => (A.product x).compContinuousMultilinearMap q
      map_add' := fun x y => by
        ext1 a
        change A.product (x + y) (q a) = A.product x (q a) + A.product y (q a)
        simp only [map_add, _root_.add_apply]
      map_smul' := fun c x => by
        ext1 a
        change A.product (c • x) (q a) = c • A.product x (q a)
        simp only [map_smul, _root_.smul_apply] }
    (A.productBound * ‖q‖) fun x => by
      have hx : ‖A.product x‖ ≤ A.productBound * ‖x‖ := by
        exact (A.product x).opNorm_le_bound
          (mul_nonneg A.productBoundPositive.le (norm_nonneg x)) (A.normProduct x)
      calc
        _ ≤ ‖A.product x‖ * ‖q‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ (A.productBound * ‖x‖) * ‖q‖ := mul_le_mul_of_nonneg_right hx q.opNorm_nonneg
        _ = _ := by ring

private lemma prepend_apply {X : Submodule ℝ (Jet Matrix2)} (A : Operations X) {n : ℕ}
    (q : Multi X n) (a : X) (v : Fin n → X) : prepend A q a v = A.product a (q v) := rfl

private def orderedMultilinear {X : Submodule ℝ (Jet Matrix2)} (A : Operations X) :
    (n : ℕ) → Multi X n
  | 0 => ContinuousMultilinearMap.constOfIsEmpty ℝ _ A.one
  | n + 1 => (prepend A (orderedMultilinear A n)).uncurryLeft

private lemma orderedMultilinear_apply {X : Submodule ℝ (Jet Matrix2)} (A : Operations X) :
    ∀ (n : ℕ) (a : Fin n → X), orderedMultilinear A n a = orderedProduct A n a := by
  intro n
  induction n with
  | zero => intro a; rfl
  | succ n ih =>
      intro a
      simp only [orderedMultilinear, ContinuousLinearMap.uncurryLeft_apply, prepend_apply,
        ih, orderedProduct]

private lemma orderedProduct_norm_le {X : Submodule ℝ (Jet Matrix2)} (A : Operations X) :
    ∀ (n : ℕ) (a : Fin n → X), ‖orderedProduct A n a‖ ≤
      (‖A.one‖ * (max 1 A.productBound) ^ n) * ∏ i, ‖a i‖ := by
  intro n
  induction n with
  | zero => intro a; simp [orderedProduct]
  | succ n ih =>
      intro a
      let B := max 1 A.productBound
      have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
      calc
        _ ≤ A.productBound * ‖a 0‖ * ‖orderedProduct A n (Fin.tail a)‖ :=
          A.normProduct _ _
        _ ≤ B * ‖a 0‖ * ((‖A.one‖ * B ^ n) * ∏ i : Fin n, ‖Fin.tail a i‖) := by
          gcongr
          · exact le_max_right _ _
          · exact ih _
        _ = _ := by rw [Fin.prod_univ_succ, pow_succ]; simp only [B, Fin.tail]; ring

private def factorialSeries {X : Submodule ℝ (Jet Matrix2)} (A : Operations X) :
    FormalMultilinearSeries ℝ X X :=
  fun n => ((n.factorial : ℝ)⁻¹) • orderedMultilinear A n

private lemma factorialSeries_apply {X : Submodule ℝ (Jet Matrix2)} (A : Operations X)
    (n : ℕ) (a : Fin n → X) :
    factorialSeries A n a = ((n.factorial : ℝ)⁻¹) • orderedProduct A n a := by
  simp only [factorialSeries, _root_.smul_apply, orderedMultilinear_apply]

private lemma factorialSeries_zero {X : Submodule ℝ (Jet Matrix2)} (A : Operations X)
    (a : Fin 0 → X) : factorialSeries A 0 a = A.one := by
  simp [factorialSeries_apply, orderedProduct]

private lemma factorialSeries_one {X : Submodule ℝ (Jet Matrix2)} (A : Operations X)
    (a : Fin 1 → X) : factorialSeries A 1 a = a 0 := by
  simp [factorialSeries_apply, orderedProduct, A.productOne]

private lemma factorialSeries_norm_le {X : Submodule ℝ (Jet Matrix2)} (A : Operations X)
    (n : ℕ) : ‖factorialSeries A n‖ ≤ ‖A.one‖ * (max 1 A.productBound) ^ n / (n.factorial : ℝ) := by
  have hq : ‖orderedMultilinear A n‖ ≤ ‖A.one‖ * (max 1 A.productBound) ^ n := by
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro a
    rw [orderedMultilinear_apply]
    exact orderedProduct_norm_le A n a
  calc
    ‖factorialSeries A n‖ ≤ ‖((n.factorial : ℝ)⁻¹)‖ * ‖orderedMultilinear A n‖ :=
      ContinuousMultilinearMap.opNorm_smul_le _ _
    _ = (n.factorial : ℝ)⁻¹ * ‖orderedMultilinear A n‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ (n.factorial : ℝ)⁻¹ * (‖A.one‖ * (max 1 A.productBound) ^ n) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; exact mul_comm _ _

private lemma factorialSeries_radius {X : Submodule ℝ (Jet Matrix2)} (A : Operations X) :
    (factorialSeries A).radius = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  let B := max 1 A.productBound
  have hs := (Real.summable_pow_div_factorial (B * (r : ℝ))).mul_left ‖A.one‖
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  calc
    _ ≤ (‖A.one‖ * B ^ n / (n.factorial : ℝ)) * (r : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (factorialSeries_norm_le A n) (by positivity)
    _ = ‖A.one‖ * ((B * (r : ℝ)) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring

theorem the_same_ordered_products_have_their_actual_factorial_series :
    ExpectedActualOrderedFactorialMultilinearSeries := by
  intro X A
  exact ⟨factorialSeries A, factorialSeries_apply A, factorialSeries_norm_le A,
    factorialSeries_radius A⟩

private lemma eval_ordered_const {X : Submodule ℝ (Jet Matrix2)} (A : Operations X)
    (ξ : X) (x : Closed) (n : ℕ) :
    A.eval (orderedProduct A n (fun _ => ξ)) x = (A.eval ξ x) ^ n := by
  induction n with
  | zero => simp only [orderedProduct, pow_zero, A.evalOne]
  | succ n ih =>
    rw [orderedProduct, A.evalProduct]
    change A.eval ξ x * A.eval (orderedProduct A n (fun _ => ξ)) x = _
    rw [ih, pow_succ']

theorem the_same_matrix_graph_has_its_actual_exponential : ExpectedActualMatrixGraphExponential := by
  intro X _ A
  let p := factorialSeries A
  let G := p.sum
  have hr : p.radius = ⊤ := factorialSeries_radius A
  have hpower : HasFPowerSeriesOnBall G p 0 ⊤ := by
    rw [← hr]
    exact p.hasFPowerSeriesOnBall (by rw [hr]; simp)
  have hAna : AnalyticOnNhd ℝ G Set.univ := by
    simpa only [Metric.eball_top_eq_univ] using hpower.analyticOnNhd
  have hz : G 0 = A.one :=
    (hpower.coeff_zero (fun _ => (0 : X))).symm.trans (factorialSeries_zero A _)
  have hd : HasFDerivAt G (ContinuousLinearMap.id ℝ X) 0 := by
    have he : continuousMultilinearCurryFin1 ℝ X X (p 1) = ContinuousLinearMap.id ℝ X := by
      apply ContinuousLinearMap.ext
      intro ξ
      rw [continuousMultilinearCurryFin1_apply]
      exact factorialSeries_one A _
    exact he ▸ hpower.hasFPowerSeriesAt.hasFDerivAt
  have hs (ξ : X) : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) •
      orderedProduct A n (fun _ => ξ)) (G ξ) := by
    have hmem : ξ ∈ Metric.eball (0 : X) ⊤ := by simp
    simpa only [zero_add, p, factorialSeries_apply] using hpower.hasSum hmem
  refine ⟨G, p, factorialSeries_apply A, hpower, hAna.contDiff, hz, hd, hs, ?_⟩
  intro ξ x
  let E := (ContinuousMap.evalCLM ℝ x).comp A.eval
  have h := E.hasSum (hs ξ)
  change HasSum (fun n : ℕ => E (((n.factorial : ℝ)⁻¹) • orderedProduct A n (fun _ => ξ)))
    (E (G ξ)) at h
  simpa only [map_smul, E, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
    eval_ordered_const] using h

theorem the_same_matrix_graph_exponential_has_its_actual_quadratic_remainder :
    ExpectedActualMatrixGraphExponentialNearZero := by
  intro X _ A G hSum
  let p := factorialSeries A
  have hpower : HasFPowerSeriesOnBall G p 0 ⊤ := {
    r_le := (factorialSeries_radius A).ge
    r_pos := by simp
    hasSum := fun {y} _ => by
      simpa only [zero_add, p, factorialSeries_apply] using hSum y
  }
  have hpartial (ξ : X) : p.partialSum 2 ξ = A.one + ξ := by
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, p, factorialSeries_zero,
      factorialSeries_one]
  obtain ⟨a, ha, C, hC, hbound⟩ := hpower.uniform_geometric_approx' (r' := 1) (by simp)
  refine ⟨C * a ^ 2, 1 / 2, mul_pos hC (pow_pos ha.1 2), by norm_num, ?_⟩
  intro ξ hξ
  have hmem : ξ ∈ Metric.ball (0 : X) (1 : ℝ) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hξ.trans_lt (by norm_num)
  simpa only [zero_add, NNReal.coe_one, div_one, hpartial, mul_pow, ← mul_assoc, sub_sub] using
    hbound ξ hmem 2

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallMatrixGraphHasItsActualExponentialSeries
