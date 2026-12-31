import KnotHolonomy.ProofExecution20261113.OriginalFourCoupledInnerRowsShareOneSecondJetBudget
import KnotHolonomy.ProofExecution20261113.OriginalTheActualFourCoupledForcingsKeepAllSecondOrderProducts
import KnotHolonomy.ProofExecution20261113.OriginalTheSignedChartRowSuppliesTheActualThirdWeakJetBound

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
open OriginalFourCoupledInnerRowsShareOneSecondJetBudget
open OriginalTheActualFourCoupledForcingsKeepAllSecondOrderProducts
open OriginalTheSignedChartRowSuppliesTheActualThirdWeakJetBound

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSmallestCutHasAllThreeJetsForTheSameCoupledSystem

private theorem derivative_budget
    {B E L T C X Y V Z : ℝ}
    (hE : 0 ≤ E) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (hfactor : T * (E * L * B) ≤ C)
    (hV : V ≤ B * X) (hZ : Z ≤ E * L * V) :
    T * Z ≤ C * (X + Y) := by
  have hsource : Z ≤ E * L * (B * X) :=
    hZ.trans (mul_le_mul_of_nonneg_left hV (mul_nonneg hE hL))
  calc
    T * Z ≤ T * (E * L * (B * X)) := mul_le_mul_of_nonneg_left hsource hT
    _ = T * (E * L * B) * X := by ring
    _ ≤ C * X := mul_le_mul_of_nonneg_right hfactor hX
    _ ≤ C * (X + Y) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hY) hC

private theorem value_budget {X C : ℝ} (w : Fin 4 → ℝ)
    (hX : 0 ≤ X) (hw : ∀ l, 0 ≤ w l) (hC : 1 ≤ C) (l : Fin 4) :
    w l ≤ C * (X + ∑ i, w i) := by
  have hsum : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  calc
    w l ≤ ∑ i, w i :=
      Finset.single_le_sum (f := w) (fun i _ => hw i) (Finset.mem_univ l)
    _ ≤ X + ∑ i, w i := le_add_of_nonneg_left hX
    _ ≤ C * (X + ∑ i, w i) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (add_nonneg hX hsum)

theorem the_smallest_cut_has_all_three_jets_for_the_same_coupled_system :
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
  ∀ w₂ : Fin 4 → E4 → C4,
    (∀ l, Function.support (w₂ l) ⊆ K) → (∀ l, MemLp (w₂ l) 2 volume) →
  ∀ (H₂ : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (G₂ : Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (T₂ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (F₂ : Fin 4 → Fin 4 → ℕ → E4 → C4 →L[ℂ] C4),
    (∀ l s, Continuous (H₂ l s)) → (∀ l s n, ContDiff ℝ ∞ (F₂ l s n)) →
    (∀ l s, TendstoUniformlyOn (F₂ l s) (H₂ l s) atTop K) →
    (∀ l s j, MemLp (G₂ l s j) 4 volume) → (∀ l s j k, MemLp (T₂ l s j k) 4 volume) →
    (∀ l s j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (F₂ l s n) x
      (S4StereographicMetric.basis j) - G₂ l s j x) 4 (volume.restrict K)) atTop (𝓝 0)) →
    (∀ l s j k, Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (fun y => fderiv ℝ (F₂ l s n) y (S4StereographicMetric.basis j)) x
        (S4StereographicMetric.basis k) - T₂ l s j k x) 4 (volume.restrict K)) atTop (𝓝 0)) →
    (∀ l s, ∀ x ∈ K, ‖H₂ l s x‖ ≤ L) →
    (∀ l s j, (eLpNorm (G₂ l s j) 4 volume).toReal ≤ L) →
    (∀ l s j k, (eLpNorm (T₂ l s j k) 4 volume).toReal ≤ L) →
    (∀ l, weakFirstOrder A (fun _ => 0) (w₂ l) (fun x => ∑ s, H₂ l s x (w₁ s x))) →
  let W := (∑ s, ((eLpNorm (w₀ s) 2 volume).toReal + (∑ j, (eLpNorm (J₀ s j) 2 volume).toReal) +
    (eLpNorm (w₁ s) 2 volume).toReal)) + ∑ l, (eLpNorm (w₂ l) 2 volume).toReal
  (∀ l, (eLpNorm (w₂ l) 2 volume).toReal ≤ C * W) ∧
  ∃ (U : Fin 4 → Fin 4 → E4 → C4) (D : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U l j) ⊆ K ∧ MemLp (U l j) 2 volume ∧
      firstWeakJet (w₂ l) (U l j) j ∧ (eLpNorm (U l j) 2 volume).toReal ≤ C * W) ∧
    (∀ l j k, Function.support (D l j k) ⊆ K ∧ MemLp (D l j k) 2 volume ∧
      firstWeakJet (U l j) (D l j k) k ∧ (eLpNorm (D l j k) 2 volume).toReal ≤ C * W) ∧
    ∀ l j k i, Function.support (Q l j k i) ⊆ K ∧ MemLp (Q l j k i) 2 volume ∧
      firstWeakJet (D l j k) (Q l j k i) i ∧
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ C * W := by
  intro K ε coord σ A a hK hε hσ S hrow hsmall hA x₀ R hR hbox hKB L hL
  obtain ⟨B, _, firstSystem⟩ :=
    four_coupled_inner_rows_share_one_second_jet_budget
      K ε coord σ A a hK hε hσ hrow hsmall hA x₀ R hR hbox hKB L hL
  obtain ⟨E, hE, secondProduct⟩ :=
    actual_four_coupled_forcings_keep_all_second_order_products
  obtain ⟨T, hT, thirdRow⟩ :=
    the_signed_chart_row_supplies_the_actual_third_weak_jet_bound
      K ε coord σ A a hK hε hσ hrow hsmall hA
  let C := max 1 (T * (E * L * B))
  have hC₁ : 1 ≤ C := le_max_left _ _
  have hC : 0 ≤ C := zero_le_one.trans hC₁
  have hfactor : T * (E * L * B) ≤ C := le_max_right _ _
  refine ⟨C, hC, ?_⟩
  intro w₀ J₀ w₁ s₀ m₀ sJ mJ d₀ s₁ m₁ H₁ G₁ F₁ hH cH hF tF mG cG tG hw
    w₂ s₂ m₂ H₂ G₂ T₂ F₂ hH₂ hF₂ tF₂ mG₂ mT₂ tG₂ tT₂ cH₂ cG₂ cT₂ hw₂ W
  obtain ⟨V, J, jetV, jetJ, cost₁, _⟩ :=
    firstSystem w₀ J₀ w₁ s₀ m₀ sJ mJ d₀ s₁ m₁ H₁ G₁ F₁ hH cH hF tF mG cG tG hw
  have hbase :
      0 ≤ ∑ s, ((eLpNorm (w₀ s) 2 volume).toReal +
        (∑ j, (eLpNorm (J₀ s j) 2 volume).toReal) + (eLpNorm (w₁ s) 2 volume).toReal) :=
    Finset.sum_nonneg fun _ _ =>
      add_nonneg (add_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg
  have hlast : 0 ≤ ∑ l, (eLpNorm (w₂ l) 2 volume).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  constructor
  · exact value_budget (fun l => (eLpNorm (w₂ l) 2 volume).toReal)
      hbase (fun _ => ENNReal.toReal_nonneg) hC₁
  -- Both cross terms use the same first jets chosen for the middle cut.
  -- J s j k is the k derivative of V s j, as is T₂ l s j k for G₂ l s j.
  · have one (l : Fin 4) :
        ∃ (U : Fin 4 → E4 → C4) (D : Fin 4 → Fin 4 → E4 → C4)
          (Q : Fin 4 → Fin 4 → Fin 4 → E4 → C4),
          (∀ j, Function.support (U j) ⊆ K ∧ MemLp (U j) 2 volume ∧
            firstWeakJet (w₂ l) (U j) j ∧ (eLpNorm (U j) 2 volume).toReal ≤ C * W) ∧
          (∀ j k, Function.support (D j k) ⊆ K ∧ MemLp (D j k) 2 volume ∧
            firstWeakJet (U j) (D j k) k ∧ (eLpNorm (D j k) 2 volume).toReal ≤ C * W) ∧
          ∀ j k i, Function.support (Q j k i) ⊆ K ∧ MemLp (Q j k i) 2 volume ∧
            firstWeakJet (D j k) (Q j k i) i ∧
            (eLpNorm (Q j k i) 2 volume).toReal ≤ C * W := by
      let g := fun x => ∑ s, H₂ l s x (w₁ s x)
      let P := fun j x => ∑ s, (H₂ l s x (V s j x) + G₂ l s j x (w₁ s x))
      let Z := fun j k x => ∑ s, ((H₂ l s x (J s j k x) + G₂ l s k x (V s j x)) +
        (G₂ l s j x (V s k x) + T₂ l s j k x (w₁ s x)))
      obtain ⟨sg, sP, sZ, mg, mP, mZ, dP, dZ, cost₂⟩ :=
        secondProduct x₀ R hR hbox K w₁ V J (H₂ l) (G₂ l) (T₂ l) (F₂ l) L hK hKB
          s₁ (fun s j => (jetV s j).1) (fun s j k => (jetJ s j k).1)
          m₁ (fun s j => (jetV s j).2.2.1) (fun s j k => (jetJ s j k).2.2.1)
          (fun s j => (jetV s j).2.2.2) (fun s j k => (jetJ s j k).2.2.2)
          (hH₂ l) (hF₂ l) (tF₂ l) (mG₂ l) (mT₂ l) (tG₂ l) (tT₂ l)
          hL (cH₂ l) (cG₂ l) (cT₂ l)
      obtain ⟨U, D, Q, jetU, jetD, jetQ⟩ :=
        thirdRow (w₂ l) g P Z (s₂ l) sg (m₂ l) mg (hw₂ l)
          (fun j => ⟨sP j, mP j, dP j⟩)
          (fun j k => ⟨sZ j k, mZ j k, dZ j k⟩)
      have bound := derivative_budget hE hL hT.le hbase hlast hC hfactor cost₁ cost₂
      refine ⟨U, D, Q, ?_, ?_, ?_⟩
      · intro j
        obtain ⟨sj, mj, dj, cj⟩ := jetU j
        exact ⟨sj, mj, dj, cj.trans bound⟩
      · intro j k
        obtain ⟨sjk, mjk, djk, cjk⟩ := jetD j k
        exact ⟨sjk, mjk, djk, cjk.trans bound⟩
      · intro j k i
        obtain ⟨sjki, mjki, djki, cjki⟩ := jetQ j k i
        exact ⟨sjki, mjki, djki, cjki.trans bound⟩
    choose U D Q jets using one
    exact ⟨U, D, Q, fun l => (jets l).1, fun l => (jets l).2.1, fun l => (jets l).2.2⟩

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
  ∀ w₂ : Fin 4 → E4 → C4,
    (∀ l, Function.support (w₂ l) ⊆ K) → (∀ l, MemLp (w₂ l) 2 volume) →
  ∀ (H₂ : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (G₂ : Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (T₂ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (F₂ : Fin 4 → Fin 4 → ℕ → E4 → C4 →L[ℂ] C4),
    (∀ l s, Continuous (H₂ l s)) → (∀ l s n, ContDiff ℝ ∞ (F₂ l s n)) →
    (∀ l s, TendstoUniformlyOn (F₂ l s) (H₂ l s) atTop K) →
    (∀ l s j, MemLp (G₂ l s j) 4 volume) → (∀ l s j k, MemLp (T₂ l s j k) 4 volume) →
    (∀ l s j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (F₂ l s n) x
      (S4StereographicMetric.basis j) - G₂ l s j x) 4 (volume.restrict K)) atTop (𝓝 0)) →
    (∀ l s j k, Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (fun y => fderiv ℝ (F₂ l s n) y (S4StereographicMetric.basis j)) x
        (S4StereographicMetric.basis k) - T₂ l s j k x) 4 (volume.restrict K)) atTop (𝓝 0)) →
    (∀ l s, ∀ x ∈ K, ‖H₂ l s x‖ ≤ L) →
    (∀ l s j, (eLpNorm (G₂ l s j) 4 volume).toReal ≤ L) →
    (∀ l s j k, (eLpNorm (T₂ l s j k) 4 volume).toReal ≤ L) →
    (∀ l, weakFirstOrder A (fun _ => 0) (w₂ l) (fun x => ∑ s, H₂ l s x (w₁ s x))) →
  let W := (∑ s, ((eLpNorm (w₀ s) 2 volume).toReal + (∑ j, (eLpNorm (J₀ s j) 2 volume).toReal) +
    (eLpNorm (w₁ s) 2 volume).toReal)) + ∑ l, (eLpNorm (w₂ l) 2 volume).toReal
  (∀ l, (eLpNorm (w₂ l) 2 volume).toReal ≤ C * W) ∧
  ∃ (U : Fin 4 → Fin 4 → E4 → C4) (D : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U l j) ⊆ K ∧ MemLp (U l j) 2 volume ∧
      firstWeakJet (w₂ l) (U l j) j ∧ (eLpNorm (U l j) 2 volume).toReal ≤ C * W) ∧
    (∀ l j k, Function.support (D l j k) ⊆ K ∧ MemLp (D l j k) 2 volume ∧
      firstWeakJet (U l j) (D l j k) k ∧ (eLpNorm (D l j k) 2 volume).toReal ≤ C * W) ∧
    ∀ l j k i, Function.support (Q l j k i) ⊆ K ∧ MemLp (Q l j k i) 2 volume ∧
      firstWeakJet (D l j k) (Q l j k i) i ∧
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ C * W := the_smallest_cut_has_all_three_jets_for_the_same_coupled_system

end KnotHolonomy.ProofExecution20261113.OriginalTheSmallestCutHasAllThreeJetsForTheSameCoupledSystem
