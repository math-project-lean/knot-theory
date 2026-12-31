import KnotHolonomy.ProofExecution20261113.OriginalTheFourActualCoupledForcingTermsHaveOneSquareFirstJetBound
import KnotHolonomy.ProofExecution20261113.OriginalTheSameSignedSymbolBoundsTheFirstTwoWeakJetsAtTheirActualOrders

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators Pointwise InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets
  (E4 C4 firstWeakJet weakFirstOrder)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (flatPrincipal)
open OriginalTheFourActualCoupledForcingTermsHaveOneSquareFirstJetBound
open OriginalTheSameSignedSymbolBoundsTheFirstTwoWeakJetsAtTheirActualOrders

namespace KnotHolonomy.ProofExecution20261113.OriginalFourCoupledInnerRowsShareOneSecondJetBudget

private abbrev mass (u : E4 → C4) : ℝ := (eLpNorm u 2 volume).toReal

private theorem four_terms (x : ℝ) :
    (∑ _j : Fin 4, x) = 4 * x := by
  simp [nsmul_eq_mul]

private theorem sum_four_le {u : Fin 4 → ℝ} {x : ℝ}
    (hu : ∀ j, u j ≤ x) :
    (∑ j, u j) ≤ 4 * x := by
  calc
    (∑ j, u j) ≤ ∑ _j : Fin 4, x := Finset.sum_le_sum fun j _ => hu j
    _ = 4 * x := four_terms x

-- For fixed first direction j the cost of P j is repeated for each k.
-- Summing j afterwards charges the undifferentiated source sixteen times.
private theorem second_derivative_sum
    {g B : ℝ} {P : Fin 4 → ℝ} {D : Fin 4 → Fin 4 → ℝ}
    (hD : ∀ j k, D j k ≤ B * (P j + g)) :
    (∑ j, ∑ k, D j k) ≤ 4 * B * ((∑ j, P j) + 4 * g) := by
  have per_direction (j : Fin 4) :
      (∑ k, D j k) ≤ 4 * B * (P j + g) := by
    rw [mul_assoc]
    exact sum_four_le (hD j)
  calc
    (∑ j, ∑ k, D j k) ≤ ∑ j, 4 * B * (P j + g) :=
      Finset.sum_le_sum fun j _ => per_direction j
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, four_terms]

-- A single output row can depend on the entire input. Isolate its
-- zeroth order cost, which only has to be paid once in the final sum.
private theorem physical_row_cost
    {w g B E W : ℝ} {P U : Fin 4 → ℝ} {D : Fin 4 → Fin 4 → ℝ}
    (hB : 0 ≤ B) (hP : 0 ≤ ∑ j, P j)
    (hU : ∀ j, U j ≤ 2 * g)
    (hD : ∀ j k, D j k ≤ B * (P j + g))
    (hsource : g + (∑ j, P j) ≤ E * W) :
    w + (∑ j, U j) + (∑ j, ∑ k, D j k) ≤
      w + (8 + 16 * B) * E * W := by
  have rest : 0 ≤ (8 + 12 * B) * (∑ j, P j) :=
    mul_nonneg (by positivity) hP
  calc
    w + (∑ j, U j) + (∑ j, ∑ k, D j k) ≤
        w + 4 * (2 * g) + 4 * B * ((∑ j, P j) + 4 * g) :=
      add_le_add (add_le_add le_rfl (sum_four_le hU)) (second_derivative_sum hD)
    _ ≤ w + 4 * (2 * g) + 4 * B * ((∑ j, P j) + 4 * g) +
        (8 + 12 * B) * (∑ j, P j) :=
      le_add_of_nonneg_right rest
    _ = w + (8 + 16 * B) * (g + ∑ j, P j) := by ring
    _ ≤ w + (8 + 16 * B) * (E * W) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsource (by positivity))
    _ = _ := by rw [mul_assoc (8 + 16 * B) E W]

-- The principal correction is subtracted after the products have been
-- summed. It is not a correction for each of the four input summands.
private theorem residual_sum
    {P r : Fin 4 → ℝ} {Y g : ℝ}
    (hr : ∀ j, r j ≤ P j + 8 * Y * g) :
    (∑ j, r j) ≤ (∑ j, P j) + 4 * (8 * Y * g) := by
  calc
    (∑ j, r j) ≤ ∑ j, (P j + 8 * Y * g) :=
      Finset.sum_le_sum fun j _ => hr j
    _ = _ := by rw [Finset.sum_add_distrib, four_terms]

private theorem differentiated_row_cost
    {g Y E W C : ℝ} {P b r : Fin 4 → ℝ}
    (hg : 0 ≤ g) (hY : 0 ≤ Y) (hP : 0 ≤ ∑ j, P j)
    (hW : 0 ≤ W) (hC : (2 + 64 * Y) * E ≤ C)
    (hb : ∀ j, b j ≤ 8 * Y * g)
    (hr : ∀ j, r j ≤ P j + 8 * Y * g)
    (hsource : g + (∑ j, P j) ≤ E * W) :
    g + (∑ j, P j) + (∑ j, b j) + (∑ j, r j) ≤ C * W := by
  have rest : 0 ≤ g + 64 * Y * (∑ j, P j) :=
    add_nonneg hg (mul_nonneg (by positivity) hP)
  calc
    g + (∑ j, P j) + (∑ j, b j) + (∑ j, r j) ≤
        g + (∑ j, P j) + 4 * (8 * Y * g) +
          ((∑ j, P j) + 4 * (8 * Y * g)) :=
      add_le_add (add_le_add le_rfl (sum_four_le hb)) (residual_sum hr)
    _ ≤ g + (∑ j, P j) + 4 * (8 * Y * g) +
        ((∑ j, P j) + 4 * (8 * Y * g)) + (g + 64 * Y * (∑ j, P j)) :=
      le_add_of_nonneg_right rest
    _ = (2 + 64 * Y) * (g + ∑ j, P j) := by ring
    _ ≤ (2 + 64 * Y) * (E * W) :=
      mul_le_mul_of_nonneg_left hsource (by positivity)
    _ = (2 + 64 * Y) * E * W := (mul_assoc _ _ _).symm
    _ ≤ C * W := mul_le_mul_of_nonneg_right hC hW

-- Each of the four coupled equations uses the same total outer cost.
-- The actual w₁ norms, in contrast, have distinct indices in this sum.
private theorem collect_four_rows
    {C Z : ℝ} (base w out : Fin 4 → ℝ)
    (hbase : 0 ≤ ∑ s, base s) (hw : ∀ l, 0 ≤ w l)
    (hC : 1 ≤ C) (hZ : 4 * Z ≤ C)
    (hout : ∀ l, out l ≤ w l + Z * ∑ s, base s) :
    (∑ l, out l) ≤ C * ∑ s, (base s + w s) := by
  have hsum : 0 ≤ ∑ l, w l := Finset.sum_nonneg fun l _ => hw l
  have hvalue : (∑ l, w l) ≤ C * ∑ l, w l := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hsum
  have houter : 4 * (Z * ∑ s, base s) ≤ C * ∑ s, base s := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hZ hbase
  calc
    (∑ l, out l) ≤ ∑ l, (w l + Z * ∑ s, base s) :=
      Finset.sum_le_sum fun l _ => hout l
    _ = (∑ l, w l) + 4 * (Z * ∑ s, base s) := by
      rw [Finset.sum_add_distrib, four_terms]
    _ ≤ C * (∑ l, w l) + C * ∑ s, base s := add_le_add hvalue houter
    _ = C * ∑ s, (base s + w s) := by
      rw [Finset.sum_add_distrib, mul_add, add_comm]

theorem four_coupled_inner_rows_share_one_second_jet_budget :
∀ (K : Set E4) (ε : ℝ) (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (σ : Fin 4 → ℝ)
    (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ),
  IsCompact K → 0 < ε → (∀ i, |σ i| = 1) →
  let S := K + Metric.closedBall (0 : E4) ε
  (∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
    A j x u s = ∑ i : Fin 2 × Fin 2,
      (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
        a (coord s) j (coord i) x) • u i) →
  (∀ k j i x, x ∈ S → |a k j i x| ≤ 1 / 32) →
  (∀ j, ContDiff ℝ ∞ (A j)) →
  ∀ (x₀ : E4) (R : ℝ), 0 < R →
    Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    K ⊆ Metric.ball x₀ R →
  ∀ L : ℝ, 0 ≤ L → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (w₀ : Fin 4 → E4 → C4) (J₀ : Fin 4 → Fin 4 → E4 → C4)
    (w₁ : Fin 4 → E4 → C4),
    (∀ s, Function.support (w₀ s) ⊆ K) → (∀ s, MemLp (w₀ s) 2 volume) →
    (∀ s j, Function.support (J₀ s j) ⊆ K) → (∀ s j, MemLp (J₀ s j) 2 volume) →
    (∀ s j, firstWeakJet (w₀ s) (J₀ s j) j) →
    (∀ l, Function.support (w₁ l) ⊆ K) → (∀ l, MemLp (w₁ l) 2 volume) →
  ∀ (H₁ : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (G₁ : Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (F₁ : Fin 4 → Fin 4 → ℕ → E4 → C4 →L[ℂ] C4),
    (∀ l s, Continuous (H₁ l s)) → (∀ l s, ∀ x ∈ K, ‖H₁ l s x‖ ≤ L) →
    (∀ l s n, ContDiff ℝ ∞ (F₁ l s n)) →
    (∀ l s, TendstoUniformlyOn (F₁ l s) (H₁ l s) atTop K) →
    (∀ l s j, MemLp (G₁ l s j) 4 volume) →
    (∀ l s j, (eLpNorm (G₁ l s j) 4 volume).toReal ≤ L) →
    (∀ l s j, Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (F₁ l s n) x (S4StereographicMetric.basis j) - G₁ l s j x)
      4 (volume.restrict K)) atTop (𝓝 0)) →
    (∀ l, weakFirstOrder A (fun _ => 0) (w₁ l) (fun x => ∑ s, H₁ l s x (w₀ s x))) →
  ∃ (U : Fin 4 → Fin 4 → E4 → C4) (D : Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U l j) ⊆ K ∧ tsupport (U l j) ⊆ K ∧
      MemLp (U l j) 2 volume ∧ firstWeakJet (w₁ l) (U l j) j) ∧
    (∀ l j k, Function.support (D l j k) ⊆ K ∧ tsupport (D l j k) ⊆ K ∧
      MemLp (D l j k) 2 volume ∧ firstWeakJet (U l j) (D l j k) k) ∧
    (∑ l, ((eLpNorm (w₁ l) 2 volume).toReal + (∑ j, (eLpNorm (U l j) 2 volume).toReal) +
      (∑ j, ∑ k, (eLpNorm (D l j k) 2 volume).toReal))) ≤
      C * (∑ s, ((eLpNorm (w₀ s) 2 volume).toReal + (∑ j, (eLpNorm (J₀ s j) 2 volume).toReal) +
        (eLpNorm (w₁ s) 2 volume).toReal)) ∧
    ∀ l,
      let g := fun x => ∑ s, H₁ l s x (w₀ s x)
      let P := fun j x => ∑ s, (H₁ l s x (J₀ s j x) + G₁ l s j x (w₀ s x))
      let b := fun j x => ∑ i : Fin 4,
        (fderiv ℝ (A i) x (S4StereographicMetric.basis j)) (U l i x)
      let r := fun j x => P j x - b j x
      let W := ∑ s, ((eLpNorm (w₀ s) 2 volume).toReal + ∑ j, (eLpNorm (J₀ s j) 2 volume).toReal)
      Function.support g ⊆ K ∧ MemLp g 2 volume ∧
      (∀ j, Function.support (P j) ⊆ K ∧ MemLp (P j) 2 volume ∧
        firstWeakJet g (P j) j) ∧
      (∀ j, Function.support (b j) ⊆ K ∧ tsupport (b j) ⊆ K ∧ MemLp (b j) 2 volume) ∧
      (∀ j, Function.support (r j) ⊆ K ∧ tsupport (r j) ⊆ K ∧ MemLp (r j) 2 volume ∧
        weakFirstOrder A (fun _ => 0) (U l j) (r j)) ∧
      (eLpNorm g 2 volume).toReal + (∑ j, (eLpNorm (P j) 2 volume).toReal) +
        (∑ j, (eLpNorm (b j) 2 volume).toReal) +
        (∑ j, (eLpNorm (r j) 2 volume).toReal) ≤ C * W := by
  intro K ε coord σ A a hK hε hσ S hrow hsmall hA x₀ R hR hbox hKB L hL
  obtain ⟨B, Y, Ac, O, hB, hY, _, _, _, _, _, _, _, _, _, solveRow⟩ :=
    the_same_signed_symbol_bounds_the_first_two_weak_jets_at_their_actual_orders
      K ε coord σ A a hK hε hσ hrow hsmall hA
  obtain ⟨E, _, _, multiplyRow⟩ :=
    four_actual_coupled_forcing_terms_have_one_square_first_jet_bound L hL
  let Z := (8 + 16 * B) * E
  let C := max 1 (max (4 * Z) ((2 + 64 * Y) * E))
  have hC : 1 ≤ C := le_max_left _ _
  have hZ : 4 * Z ≤ C :=
    (le_max_left _ ((2 + 64 * Y) * E)).trans (le_max_right _ _)
  have hEq : (2 + 64 * Y) * E ≤ C :=
    (le_max_right (4 * Z) _).trans (le_max_right _ _)
  refine ⟨C, zero_le_one.trans hC, ?_⟩
  intro w₀ J₀ w₁ s₀ m₀ sJ mJ d₀ s₁ m₁ H₁ G₁ F₁ hH cH hF tF mG cG tG hw
  let base : Fin 4 → ℝ := fun s => mass (w₀ s) + ∑ j, mass (J₀ s j)
  let W := ∑ s, base s
  have hW : 0 ≤ W :=
    Finset.sum_nonneg fun _ _ =>
      add_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  let g : Fin 4 → E4 → C4 :=
    fun l x => ∑ s, H₁ l s x (w₀ s x)
  let P : Fin 4 → Fin 4 → E4 → C4 :=
    fun l j x => ∑ s, (H₁ l s x (J₀ s j x) + G₁ l s j x (w₀ s x))
  have forcing (l : Fin 4) :
      Function.support (g l) ⊆ K ∧ MemLp (g l) 2 volume ∧
      (∀ j, Function.support (P l j) ⊆ K ∧ MemLp (P l j) 2 volume ∧
        firstWeakJet (g l) (P l j) j) ∧
      mass (g l) + (∑ j, mass (P l j)) ≤ E * W :=
    multiplyRow x₀ R hR hbox K hK hKB w₀ J₀ s₀ m₀ sJ mJ d₀
      (H₁ l) (G₁ l) (F₁ l) (hH l) (cH l) (hF l) (tF l) (mG l) (cG l) (tG l)
  have solved (l : Fin 4) :=
    solveRow (w₁ l) (g l) (P l) (s₁ l) (forcing l).1 (m₁ l)
      (forcing l).2.1 (hw l) (forcing l).2.2.1
  choose U D jets using solved
  let b : Fin 4 → Fin 4 → E4 → C4 :=
    fun l j x => ∑ i : Fin 4,
      (fderiv ℝ (A i) x (S4StereographicMetric.basis j)) (U l i x)
  let r : Fin 4 → Fin 4 → E4 → C4 :=
    fun l j x => P l j x - b l j x
  have hP (l : Fin 4) : 0 ≤ ∑ j, mass (P l j) :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  let out : Fin 4 → ℝ := fun l =>
    mass (w₁ l) + (∑ j, mass (U l j)) + (∑ j, ∑ k, mass (D l j k))
  have cost (l : Fin 4) : out l ≤ mass (w₁ l) + Z * W := by
    have hfirst (j : Fin 4) : mass (U l j) ≤ 2 * mass (g l) :=
      ((jets l).1 j).2.2.2.2
    have hsecond (j k : Fin 4) :
        mass (D l j k) ≤ B * (mass (P l j) + mass (g l)) :=
      ((jets l).2.2.2 j k).2.2.2.2
    exact physical_row_cost (w := mass (w₁ l)) (g := mass (g l))
      (P := fun j => mass (P l j)) (U := fun j => mass (U l j))
      (D := fun j k => mass (D l j k)) hB (hP l) hfirst hsecond (forcing l).2.2.2
  have total : (∑ l, out l) ≤ C * ∑ s, (base s + mass (w₁ s)) :=
    collect_four_rows base (fun l => mass (w₁ l)) out hW
      (fun _ => ENNReal.toReal_nonneg) hC hZ cost
  refine ⟨U, D, ?_, ?_, total, ?_⟩
  · intro l j
    obtain ⟨sj, tj, mj, dj, _⟩ := (jets l).1 j
    exact ⟨sj, tj, mj, dj⟩
  · intro l j k
    obtain ⟨sjk, tjk, mjk, djk, _⟩ := (jets l).2.2.2 j k
    exact ⟨sjk, tjk, mjk, djk⟩
  · intro l _g _P _b _r _W
    obtain ⟨sg, mg, jetP, costP⟩ := forcing l
    obtain ⟨_, contract, residual, _⟩ := jets l
    refine ⟨sg, mg, jetP, ?_, ?_, ?_⟩
    · intro j
      obtain ⟨sj, tj, mj, _⟩ := contract j
      exact ⟨sj, tj, mj⟩
    · intro j
      obtain ⟨sj, tj, mj, weakj, _⟩ := residual j
      exact ⟨sj, tj, mj, weakj⟩
    · have hb (j : Fin 4) : mass (b l j) ≤ 8 * Y * mass (g l) :=
        (contract j).2.2.2
      have hr (j : Fin 4) :
          mass (r l j) ≤ mass (P l j) + 8 * Y * mass (g l) :=
        (residual j).2.2.2.2
      exact differentiated_row_cost (g := mass (g l))
        (P := fun j => mass (P l j)) (b := fun j => mass (b l j))
        (r := fun j => mass (r l j)) ENNReal.toReal_nonneg hY (hP l)
        hW hEq hb hr costP

private theorem checkedExpected :
  ∀ (K : Set E4) (ε : ℝ) (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (σ : Fin 4 → ℝ)
    (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ),
  IsCompact K → 0 < ε → (∀ i, |σ i| = 1) →
  let S := K + Metric.closedBall (0 : E4) ε
  (∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
    A j x u s = ∑ i : Fin 2 × Fin 2,
      (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
        a (coord s) j (coord i) x) • u i) →
  (∀ k j i x, x ∈ S → |a k j i x| ≤ 1 / 32) →
  (∀ j, ContDiff ℝ ∞ (A j)) →
  ∀ (x₀ : E4) (R : ℝ), 0 < R →
    Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    K ⊆ Metric.ball x₀ R →
  ∀ L : ℝ, 0 ≤ L → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (w₀ : Fin 4 → E4 → C4) (J₀ : Fin 4 → Fin 4 → E4 → C4)
    (w₁ : Fin 4 → E4 → C4),
    (∀ s, Function.support (w₀ s) ⊆ K) → (∀ s, MemLp (w₀ s) 2 volume) →
    (∀ s j, Function.support (J₀ s j) ⊆ K) → (∀ s j, MemLp (J₀ s j) 2 volume) →
    (∀ s j, firstWeakJet (w₀ s) (J₀ s j) j) →
    (∀ l, Function.support (w₁ l) ⊆ K) → (∀ l, MemLp (w₁ l) 2 volume) →
  ∀ (H₁ : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (G₁ : Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (F₁ : Fin 4 → Fin 4 → ℕ → E4 → C4 →L[ℂ] C4),
    (∀ l s, Continuous (H₁ l s)) → (∀ l s, ∀ x ∈ K, ‖H₁ l s x‖ ≤ L) →
    (∀ l s n, ContDiff ℝ ∞ (F₁ l s n)) →
    (∀ l s, TendstoUniformlyOn (F₁ l s) (H₁ l s) atTop K) →
    (∀ l s j, MemLp (G₁ l s j) 4 volume) →
    (∀ l s j, (eLpNorm (G₁ l s j) 4 volume).toReal ≤ L) →
    (∀ l s j, Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (F₁ l s n) x (S4StereographicMetric.basis j) - G₁ l s j x)
      4 (volume.restrict K)) atTop (𝓝 0)) →
    (∀ l, weakFirstOrder A (fun _ => 0) (w₁ l) (fun x => ∑ s, H₁ l s x (w₀ s x))) →
  ∃ (U : Fin 4 → Fin 4 → E4 → C4) (D : Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U l j) ⊆ K ∧ tsupport (U l j) ⊆ K ∧
      MemLp (U l j) 2 volume ∧ firstWeakJet (w₁ l) (U l j) j) ∧
    (∀ l j k, Function.support (D l j k) ⊆ K ∧ tsupport (D l j k) ⊆ K ∧
      MemLp (D l j k) 2 volume ∧ firstWeakJet (U l j) (D l j k) k) ∧
    (∑ l, ((eLpNorm (w₁ l) 2 volume).toReal + (∑ j, (eLpNorm (U l j) 2 volume).toReal) +
      (∑ j, ∑ k, (eLpNorm (D l j k) 2 volume).toReal))) ≤
      C * (∑ s, ((eLpNorm (w₀ s) 2 volume).toReal + (∑ j, (eLpNorm (J₀ s j) 2 volume).toReal) +
        (eLpNorm (w₁ s) 2 volume).toReal)) ∧
    ∀ l,
      let g := fun x => ∑ s, H₁ l s x (w₀ s x)
      let P := fun j x => ∑ s, (H₁ l s x (J₀ s j x) + G₁ l s j x (w₀ s x))
      let b := fun j x => ∑ i : Fin 4,
        (fderiv ℝ (A i) x (S4StereographicMetric.basis j)) (U l i x)
      let r := fun j x => P j x - b j x
      let W := ∑ s, ((eLpNorm (w₀ s) 2 volume).toReal + ∑ j, (eLpNorm (J₀ s j) 2 volume).toReal)
      Function.support g ⊆ K ∧ MemLp g 2 volume ∧
      (∀ j, Function.support (P j) ⊆ K ∧ MemLp (P j) 2 volume ∧
        firstWeakJet g (P j) j) ∧
      (∀ j, Function.support (b j) ⊆ K ∧ tsupport (b j) ⊆ K ∧ MemLp (b j) 2 volume) ∧
      (∀ j, Function.support (r j) ⊆ K ∧ tsupport (r j) ⊆ K ∧ MemLp (r j) 2 volume ∧
        weakFirstOrder A (fun _ => 0) (U l j) (r j)) ∧
      (eLpNorm g 2 volume).toReal + (∑ j, (eLpNorm (P j) 2 volume).toReal) +
        (∑ j, (eLpNorm (b j) 2 volume).toReal) +
        (∑ j, (eLpNorm (r j) 2 volume).toReal) ≤ C * W := four_coupled_inner_rows_share_one_second_jet_budget

end KnotHolonomy.ProofExecution20261113.OriginalFourCoupledInnerRowsShareOneSecondJetBudget
