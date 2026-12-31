import KnotHolonomy.ProofExecution20261113.OriginalStrongOrderedWeakJetsOfTheActualVariableBilinearProductOnEverySmallerBall
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 96000000
set_option maxRecDepth 50000
set_option synthInstance.maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
open OriginalStrongOrderedWeakJetsOfTheActualVariableBilinearProductOnEverySmallerBall

namespace KnotHolonomy.ProofExecution20261113.OriginalAllSixteenActualLowerProductsGiveOneCauchySignedForcing

-- The scalar read is over the four entries of the first colour.
-- There is no sum over the three output colours.
private def contract (c d : C) : ℝ :=
  ∑ i : Fin 4, c.ofLp (0, i) * d.ofLp (0, i)

private theorem contract_add_right (c d e : C) :
    contract c (d + e) = contract c d + contract c e := by
  unfold contract
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change c.ofLp (0, i) * (d.ofLp (0, i) + e.ofLp (0, i)) = _
  exact mul_add _ _ _

private theorem contract_smul_right (c d : C) (t : ℝ) :
    contract c (t • d) = t * contract c d := by
  unfold contract
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change c.ofLp (0, i) * (t * d.ofLp (0, i)) = _
  exact mul_left_comm _ _ _

private theorem contract_comm (c d : C) : contract c d = contract d c := by
  unfold contract
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

-- This vector places the scalar in the same column of all three rows.
private def column (a : Fin 4) : C :=
  WithLp.toLp 2 (fun p : Fin 3 × Fin 4 => if p.2 = a then (1 : ℝ) else 0)

private def rightMap (a : Fin 4) (c : C) : C →ₗ[ℝ] C where
  toFun d := contract c d • column a
  map_add' d e := by
    rw [contract_add_right, add_smul]
  map_smul' t d := by
    change contract c (t • d) • column a = t • contract c d • column a
    rw [contract_smul_right, mul_smul]

private def leftMap (a : Fin 4) : C →ₗ[ℝ] C →L[ℝ] C where
  toFun c := (rightMap a c).toContinuousLinearMap
  map_add' c e := by
    apply ContinuousLinearMap.ext
    intro d
    change contract (c + e) d • column a =
      contract c d • column a + contract e d • column a
    rw [contract_comm (c + e), contract_add_right, add_smul,
      contract_comm d c, contract_comm d e]
  map_smul' t c := by
    apply ContinuousLinearMap.ext
    intro d
    change contract (t • c) d • column a = t • contract c d • column a
    rw [contract_comm (t • c), contract_smul_right, contract_comm d c, mul_smul]

private def weightedColumn (weight : Fin 4 → V → ℝ) (a : Fin 4) (z : V) :
    C →L[ℝ] C →L[ℝ] C :=
  weight a z • (leftMap a).toContinuousLinearMap

private theorem smoothColumn (U : Set V) (weight : Fin 4 → V → ℝ)
    (hw : ∀ a, ContDiffOn ℝ ∞ (weight a) U) (a : Fin 4) :
    ContDiffOn ℝ ∞ (weightedColumn weight a) U := by
  have scale (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
      ContDiffOn ℝ ∞ (fun x => weight a x • v) U := by
    exact (hw a).smul (contDiffOn_const (c := v))
  exact scale (C →L[ℝ] C →L[ℝ] C) (leftMap a).toContinuousLinearMap

private theorem readColumn (weight : Fin 4 → V → ℝ) (a : Fin 4) (z : V)
    (c d : C) (p : Fin 3 × Fin 4) :
    (weightedColumn weight a z c d).ofLp p =
      if p.2 = a then weight a z * contract c d else 0 := by
  change weight a z * (contract c d * (if p.2 = a then (1 : ℝ) else 0)) = _
  split <;> simp

private theorem sumCoordinate (v : Fin 4 → C) (p : Fin 3 × Fin 4) :
    (∑ a, v a).ofLp p = ∑ a, (v a).ofLp p := by
  exact map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 × Fin 4 => ℝ) p)
    v Finset.univ

private theorem readFourColumns (weight : Fin 4 → V → ℝ) (z : V)
    (c : Fin 4 → C) (d : C) (p : Fin 3 × Fin 4) :
    (∑ a, weightedColumn weight a z (c a) d).ofLp p =
      weight p.2 z * contract (c p.2) d := by
  rw [sumCoordinate]
  simp only [readColumn, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem readAllColumns (weight : Fin 4 → V → ℝ) (z : V)
    (c : Fin 4 → Fin 4 → C) (d : Fin 4 → C) :
    (∑ s, ∑ a, weightedColumn weight a z (c s a) (d s)) =
      (WithLp.toLp 2 (fun p : Fin 3 × Fin 4 =>
        weight p.2 z * ∑ s : Fin 4, ∑ i : Fin 4,
          (c s p.2).ofLp (0, i) * (d s).ofLp (0, i)) : C) := by
  apply PiLp.ext
  intro p
  change (∑ s, ∑ a, weightedColumn weight a z (c s a) (d s)).ofLp p =
    weight p.2 z * ∑ s : Fin 4, contract (c s p.2) (d s)
  rw [sumCoordinate, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => readFourColumns weight z (c s) (d s) p

-- Keep both pointwise statements on one full-measure set. Only the two
-- sequences consumed by this particular bilinear map need a common bound.
private theorem jointControl (O : Set V) (a b : ℕ → Slots O)
    (ha : ∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ x ∂(volume : Measure V).restrict O,
      (∀ n, ‖a n [] x‖ ≤ L) ∧ CauchySeq (fun n => a n [] x))
    (hb : ∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ x ∂(volume : Measure V).restrict O,
      (∀ n, ‖b n [] x‖ ≤ L) ∧ CauchySeq (fun n => b n [] x)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ x ∂(volume : Measure V).restrict O,
      (∀ n, ‖a n [] x‖ ≤ L ∧ ‖b n [] x‖ ≤ L) ∧
      CauchySeq (fun n => a n [] x) ∧ CauchySeq (fun n => b n [] x) := by
  obtain ⟨A, hA, hax⟩ := ha
  obtain ⟨B, _, hbx⟩ := hb
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  filter_upwards [hax, hbx] with x hx hy
  refine ⟨?_, hx.2, hy.2⟩
  intro n
  exact ⟨(hx.1 n).trans (le_max_left _ _), (hy.1 n).trans (le_max_right _ _)⟩

-- A pointwise formula, a weak identity and the Cauchy estimates all
-- refer to the same choice of L² slots on the smaller ball.
private def Realized (D : Set V) (f : ℕ → V → C) : Prop :=
  ∃ v : ℕ → Slots D,
    (∀ n, OrderedWeakJets D 2 (v n) ∧
      (fun x => v n [] x) =ᵐ[(volume : Measure V).restrict D] f n) ∧
    ∀ l : List (Fin 4), l.length ≤ 2 → CauchySeq (fun n => v n l)

private theorem cauchyFour (D : Set V) (a : Fin 4 → ℕ → Slots D)
    (l : List (Fin 4)) (h : ∀ i, CauchySeq (fun n => a i n l)) :
    CauchySeq (fun n => ∑ i : Fin 4, a i n l) := by
  choose b hb using fun i => cauchySeq_tendsto_of_complete (h i)
  have ht : Tendsto (fun n => ∑ i : Fin 4, a i n l) atTop (𝓝 (∑ i, b i)) :=
    tendsto_finsetSum _ fun i _ => hb i
  exact ht.cauchySeq

private theorem readSum (D : Set V) (a : Fin 4 → Slots D) (f : Fin 4 → V → C)
    (ha : ∀ i, (fun x => a i [] x) =ᵐ[(volume : Measure V).restrict D] f i) :
    (fun x => (∑ i, a i []) x) =ᵐ[(volume : Measure V).restrict D]
      fun x => ∑ i, f i x := by
  refine (Lp.coeFn_fun_finsetSum Finset.univ (fun i => a i [])).trans ?_
  filter_upwards [ae_all_iff.mpr ha] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

private theorem combineFour (D : Set V) (hcD : IsCompact (closure D))
    (f : Fin 4 → ℕ → V → C) (hf : ∀ i, Realized D (f i)) :
    Realized D (fun n x => ∑ i, f i n x) := by
  unfold Realized at hf
  choose a ha hseq using hf
  refine ⟨fun n l => ∑ i, a i n l, ?_, ?_⟩
  · intro n
    have hj : OrderedWeakJets D 2 (fun l => ∑ i, a i n l) :=
      same_finite_sum_of_original_twelve_coordinate_weak_jets D hcD 2
        (fun i => a i n) (fun i => (ha i n).1)
    exact ⟨hj, readSum D (fun i => a i n) (fun i => f i n)
      (fun i => (ha i n).2)⟩
  · intro l hl
    exact cauchyFour D a l (fun i => hseq i l hl)

private theorem combineProducts (D : Set V) (hcD : IsCompact (closure D))
    (weight : Fin 4 → V → ℝ)
    (h : Fin 4 → Fin 4 → ℕ → V → C) (u : Fin 4 → ℕ → V → C)
    (hprod : ∀ s a, Realized D
      (fun n x => weightedColumn weight a x (h s a n x) (u s n x))) :
    Realized D (fun n x =>
      (WithLp.toLp 2 (fun p : Fin 3 × Fin 4 =>
        weight p.2 x * ∑ s : Fin 4, ∑ i : Fin 4,
          (h s p.2 n x).ofLp (0, i) * (u s n x).ofLp (0, i)) : C)) := by
  let products := fun (s a : Fin 4) (n : ℕ) (x : V) =>
    weightedColumn weight a x (h s a n x) (u s n x)
  have hrow (s : Fin 4) : Realized D (fun n x => ∑ a, products s a n x) :=
    combineFour D hcD (products s) (hprod s)
  have hall : Realized D (fun n x => ∑ s, ∑ a, products s a n x) :=
    combineFour D hcD (fun s n x => ∑ a, products s a n x) hrow
  have heq : (fun n x => ∑ s, ∑ a, products s a n x) =
      (fun n x =>
        (WithLp.toLp 2 (fun p : Fin 3 × Fin 4 =>
          weight p.2 x * ∑ s : Fin 4, ∑ i : Fin 4,
            (h s p.2 n x).ofLp (0, i) * (u s n x).ofLp (0, i)) : C)) := by
    funext n x
    exact readAllColumns weight x (fun s a => h s a n x) (fun s => u s n x)
  rw [heq] at hall
  exact hall

theorem all_sixteen_actual_lower_products_give_one_cauchy_signed_forcing :
  ∀ (x₀ : V) (R : ℝ), 0 < R →
    Metric.closedBall x₀ R ⊆ {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    Metric.closedBall x₀ R ⊆ Metric.ball (0 : V) 1 →
    let O := Metric.ball x₀ R
    let muO := (volume : Measure V).restrict O
    ∀ (r : ℝ), 0 < r → r < R →
    let D := Metric.ball x₀ r
    let muD := (volume : Measure V).restrict D
    ∀ (H : Fin 4 → Fin 4 → ℕ → Slots O) (X : Fin 4 → ℕ → Slots O),
    let good := fun a : ℕ → Slots O =>
      (∀ n, OrderedWeakJets O 2 (a n)) ∧
      (∀ l : List (Fin 4), l.length ≤ 2 → CauchySeq (fun n => a n l)) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ x ∂muO,
        (∀ n, ‖a n [] x‖ ≤ L) ∧ CauchySeq (fun n => a n [] x)
    (∀ s a, good (H s a)) → (∀ s, good (X s)) →
    ∀ U : Set V, IsOpen U → closure O ⊆ U →
    ∀ weight : Fin 4 → V → ℝ, (∀ a, ContDiffOn ℝ ∞ (weight a) U) →
    let F := fun (n : ℕ) (x : V) =>
      (WithLp.toLp 2 (fun p : Fin 3 × Fin 4 =>
        weight p.2 x * ∑ s : Fin 4, ∑ i : Fin 4,
          (H s p.2 n [] x).ofLp (0, i) * (X s n [] x).ofLp (0, i)) : C)
    ∃ f : ℕ → Slots D,
      (∀ n, OrderedWeakJets D 2 (f n) ∧ (fun x => f n [] x) =ᵐ[muD] F n) ∧
      ∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => f n u) := by
  intro x₀ R hR hchart hunit O muO r hr hrR D muD H X good hH hX U hU hOU weight hw F
  have hcD : IsCompact (closure D) :=
    (isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  let h := fun (s a : Fin 4) (n : ℕ) (x : V) => H s a n [] x
  let u := fun (s : Fin 4) (n : ℕ) (x : V) => X s n [] x

  -- Each pair has its own bound and a.e. exceptional set on O.
  -- The two nested sums are formed only after passing to D.
  have hprod (s a : Fin 4) :
      Realized D (fun n x => weightedColumn weight a x (h s a n x) (u s n x)) := by
    have hweak (n : ℕ) :
        OrderedWeakJets O 2 (H s a n) ∧ OrderedWeakJets O 2 (X s n) :=
      ⟨(hH s a).1 n, (hX s).1 n⟩
    have hseq (l : List (Fin 4)) (hl : l.length ≤ 2) :
        CauchySeq (fun n => H s a n l) ∧ CauchySeq (fun n => X s n l) :=
      ⟨(hH s a).2.1 l hl, (hX s).2.1 l hl⟩
    have hbound : ∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ x ∂muO,
        (∀ n, ‖H s a n [] x‖ ≤ L ∧ ‖X s n [] x‖ ≤ L) ∧
        CauchySeq (fun n => H s a n [] x) ∧ CauchySeq (fun n => X s n [] x) :=
      jointControl O (H s a) (X s) (hH s a).2.2 (hX s).2.2
    exact
      smooth_variable_bilinear_products_preserve_the_full_actual_order_of_bounded_strong_color_jets_in_the_interior
        x₀ R hR hchart hunit r hr hrR 2 (H s a) (X s) hweak hseq hbound
        U hU hOU (weightedColumn weight a) (smoothColumn U weight hw a)
  have hF : Realized D F := combineProducts D hcD weight h u hprod
  exact hF

private theorem checkedExpected :
  ∀ (x₀ : V) (R : ℝ), 0 < R →
    Metric.closedBall x₀ R ⊆ {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    Metric.closedBall x₀ R ⊆ Metric.ball (0 : V) 1 →
    let O := Metric.ball x₀ R
    let muO := (volume : Measure V).restrict O
    ∀ (r : ℝ), 0 < r → r < R →
    let D := Metric.ball x₀ r
    let muD := (volume : Measure V).restrict D
    ∀ (H : Fin 4 → Fin 4 → ℕ → Slots O) (X : Fin 4 → ℕ → Slots O),
    let good := fun a : ℕ → Slots O =>
      (∀ n, OrderedWeakJets O 2 (a n)) ∧
      (∀ l : List (Fin 4), l.length ≤ 2 → CauchySeq (fun n => a n l)) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ x ∂muO,
        (∀ n, ‖a n [] x‖ ≤ L) ∧ CauchySeq (fun n => a n [] x)
    (∀ s a, good (H s a)) → (∀ s, good (X s)) →
    ∀ U : Set V, IsOpen U → closure O ⊆ U →
    ∀ weight : Fin 4 → V → ℝ, (∀ a, ContDiffOn ℝ ∞ (weight a) U) →
    let F := fun (n : ℕ) (x : V) =>
      (WithLp.toLp 2 (fun p : Fin 3 × Fin 4 =>
        weight p.2 x * ∑ s : Fin 4, ∑ i : Fin 4,
          (H s p.2 n [] x).ofLp (0, i) * (X s n [] x).ofLp (0, i)) : C)
    ∃ f : ℕ → Slots D,
      (∀ n, OrderedWeakJets D 2 (f n) ∧ (fun x => f n [] x) =ᵐ[muD] F n) ∧
      ∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => f n u) := all_sixteen_actual_lower_products_give_one_cauchy_signed_forcing

end KnotHolonomy.ProofExecution20261113.OriginalAllSixteenActualLowerProductsGiveOneCauchySignedForcing
