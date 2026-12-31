import KnotHolonomy.ProofExecution20261113.OriginalTwoFixedInnerCutsRetainOnePhysicalThirdOrderConstant
import KnotHolonomy.ProofExecution20261113.OriginalThreePhysicalCutsGiveAUniformFourRowSystemAcrossTheAxis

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
open OriginalTwoFixedInnerCutsRetainOnePhysicalThirdOrderConstant
open OriginalThreePhysicalCutsGiveAUniformFourRowSystemAcrossTheAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCoupledDeletedAxisRowHasThreeJetsWithNoForcingAssumption

private abbrev Op := C4 →L[ℂ] C4

private def correction (A : Fin 4 → E4 → Op) (ρ : E4 → ℝ) (x : E4) : Op :=
  ∑ i : Fin 4, fderiv ℝ ρ x (S4StereographicMetric.basis i) • A i x

-- These operators have to be fixed before the unknown coefficient matrix.
private theorem smooth_correction {A : Fin 4 → E4 → Op} {ρ : E4 → ℝ}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (correction A ρ) := by
  have hd (i : Fin 4) : ContDiff ℝ ∞
      (fun x => fderiv ℝ ρ x (S4StereographicMetric.basis i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (S4StereographicMetric.basis i)).contDiff.comp
      (hρ.fderiv_right (by simp))
  unfold correction
  exact ContDiff.sum (f := fun (i : Fin 4) (x : E4) =>
    fderiv ℝ ρ x (S4StereographicMetric.basis i) • A i x)
    (fun i _ => (hd i).smul (hA i))

private theorem sum_four {f : Fin 4 → ℝ} {c : ℝ} (hf : ∀ i, f i ≤ c) :
    (∑ i, f i) ≤ 4 * c := by
  calc
    (∑ i, f i) ≤ ∑ _i : Fin 4, c := Finset.sum_le_sum (fun i _ => hf i)
    _ = 4 * c := by simp [Finset.sum_const, nsmul_eq_mul]

-- Three values and the four first derivatives of the outer value in
-- each of four rows. The L² masses of the inputs are taken on U.
private theorem combined_cost (a c d : Fin 4 → ℝ) (j : Fin 4 → Fin 4 → ℝ)
    (B C E : ℝ) (hC : 0 ≤ C)
    (ha : ∀ l, a l ≤ B * E)
    (hc : ∀ l, c l ≤ B * E)
    (hd : ∀ l, d l ≤ B * E)
    (hj : ∀ l i, j l i ≤ B * E) :
    C * ((∑ s, (a s + (∑ i, j s i) + c s)) + ∑ l, d l) ≤
      (C * (28 * B)) * E := by
  have hbase : (∑ s, (a s + (∑ i, j s i) + c s)) ≤
      4 * (B * E + 4 * (B * E) + B * E) :=
    sum_four (fun l => add_le_add (add_le_add (ha l) (sum_four (hj l))) (hc l))
  calc
    _ ≤ C * (4 * (B * E + 4 * (B * E) + B * E) + 4 * (B * E)) :=
      mul_le_mul_of_nonneg_left (add_le_add hbase (sum_four hd)) hC
    _ = (C * (28 * B)) * E := by ring

theorem the_coupled_deleted_axis_row_has_three_jets_with_no_forcing_assumption :
∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (coord : (Fin 2 × Fin 2) ≃ Fin 4) (σ : Fin 4 → ℝ)
    (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
    (x₀ : E4), x₀ ∈ U → IsOpen U → (∀ i, ContDiff ℝ ∞ (A i)) →
    (∀ i, |σ i| = 1) →
    (∀ j x, x ∈ U → ∀ (u : C4) (s : Fin 2 × Fin 2),
      A j x u s = ∑ i : Fin 2 × Fin 2,
        (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
          a (coord s) j (coord i) x) • u i) →
    (∀ k j i, ContinuousAt (a k j i) x₀) →
    (∀ k j i, a k j i x₀ = 0) →
    ∀ R : ℝ, 0 < R →
    Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    ∃ r : ℝ, 0 < r ∧ 8 * r < R ∧
    Metric.closedBall x₀ (8 * r) ⊆ U ∧
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    EqOn θ 1 (Metric.closedBall x₀ r) ∧
    tsupport θ ⊆ Metric.ball x₀ (2 * r) ∧
    ∃ K : Set E4, IsCompact K ∧ K ⊆ Metric.ball x₀ R ∧
    K ⊆ Metric.closedBall x₀ (8 * r) ∧
    ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (H : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (G : Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (F : Fin 4 → Fin 4 → ℕ → E4 → C4 →L[ℂ] C4),
    (∀ l s, Continuous (H l s)) → (∀ l s n, ContDiff ℝ ∞ (F l s n)) →
    (∀ l s, TendstoUniformlyOn (F l s) (H l s) atTop K) →
    (∀ l s j, MemLp (G l s j) 4 volume) → (∀ l s j k, MemLp (T l s j k) 4 volume) →
    (∀ l s j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (F l s n) x
      (S4StereographicMetric.basis j) - G l s j x) 4 (volume.restrict K)) atTop (𝓝 0)) →
    (∀ l s j k, Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (fun y => fderiv ℝ (F l s n) y (S4StereographicMetric.basis j)) x
        (S4StereographicMetric.basis k) - T l s j k x) 4 (volume.restrict K)) atTop (𝓝 0)) →
    (∀ l s, ∀ x ∈ K, ‖H l s x‖ ≤ D) →
    (∀ l s j, (eLpNorm (G l s j) 4 volume).toReal ≤ D) →
    (∀ l s j k, (eLpNorm (T l s j k) 4 volume).toReal ≤ D) →
    (∀ l s x, x ∈ U → ‖H l s x‖ ≤ D) →
    ∀ v : Fin 4 → E4 → C4, (∀ s, MemLp (v s) 2 (volume.restrict U)) →
    let f := fun (l : Fin 4) (x : E4) => ∑ s : Fin 4, H l s x (v s x)
    let E := ∑ s : Fin 4, (eLpNorm (v s) 2 (volume.restrict U)).toReal
    (∀ (l : Fin 4) (φ : E4 → C4), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U \ Z →
      let adj := fun x : E4 =>
        -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
          (S4StereographicMetric.basis i)) + (0 : C4 →L[ℂ] C4).adjoint (φ x)
      Integrable (fun x => inner ℂ (φ x) (f l x)) ∧
      Integrable (fun x => inner ℂ (adj x) (v l x)) ∧
      (∫ x, inner ℂ (φ x) (f l x)) = ∫ x, inner ℂ (adj x) (v l x)) →
    let w₂ := fun (l : Fin 4) (x : E4) => θ x • v l x
    (∀ l, Function.support (w₂ l) ⊆ K ∧ MemLp (w₂ l) 2 volume ∧
      (eLpNorm (w₂ l) 2 volume).toReal ≤ C * E) ∧
  ∃ (U₁ : Fin 4 → Fin 4 → E4 → C4) (D₂ : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U₁ l j) ⊆ K ∧ MemLp (U₁ l j) 2 volume ∧
      firstWeakJet (w₂ l) (U₁ l j) j ∧ (eLpNorm (U₁ l j) 2 volume).toReal ≤ C * E) ∧
    (∀ l j k, Function.support (D₂ l j k) ⊆ K ∧ MemLp (D₂ l j k) 2 volume ∧
      firstWeakJet (U₁ l j) (D₂ l j k) k ∧ (eLpNorm (D₂ l j k) 2 volume).toReal ≤ C * E) ∧
    ∀ l j k i, Function.support (Q l j k i) ⊆ K ∧ MemLp (Q l j k i) 2 volume ∧
      firstWeakJet (D₂ l j k) (Q l j k i) i ∧
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ C * E := by
  intro split normal Z U A coord σ a x₀ hx hU hA hσ hrow ha hz R hR hbox
  obtain ⟨r, hr, hrR, hsub, _, χ, _, _, _, hχs, _, _,
    η, θ, hη, _, _, _, _, hθ, hθc, hθone, hθs, _,
    _, _, _, _, hK, hKR, hSrow, hSsmall, outer⟩ :=
    three_physical_cuts_give_a_uniform_four_row_system_across_the_axis
      split U A coord σ a x₀ hx hU hA hσ hrow ha hz R hR hbox
  let K := tsupport χ
  have hK8 : K ⊆ Metric.closedBall x₀ (8 * r) :=
    hχs.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith)))
  refine ⟨r, hr, hrR, hsub, θ, hθ, hθc, hθone, hθs, K, hK, hKR, hK8, ?_⟩
  intro D hD
  obtain ⟨B, hB, cuts⟩ := outer D hD
  obtain ⟨C, hC, solve⟩ :=
    two_fixed_inner_cuts_retain_one_physical_third_order_constant
      K r coord σ A a hK hr hσ hSrow hSsmall hA x₀ R hR hbox hKR
      η θ (correction A η) (correction A θ) hη hθ
      (smooth_correction hA hη) (smooth_correction hA hθ) D hD
  refine ⟨C * (28 * B), by positivity, ?_⟩
  intro H G T F hc hf hu mg mt tg tt bH bG bT hHU v hv f E he w₂
  obtain ⟨_, _, J₀, rows⟩ := cuts H hc hHU v hv he
  let w₀ := fun (l : Fin 4) (x : E4) => χ x • v l x
  let w₁ := fun (l : Fin 4) (x : E4) => η x • v l x
  have jet (l j : Fin 4) :
      firstWeakJet (w₀ l) (J₀ l j) j ∧ Function.support (J₀ l j) ⊆ K ∧
      tsupport (J₀ l j) ⊆ K ∧ MemLp (J₀ l j) 2 volume ∧
      (eLpNorm (J₀ l j) 2 volume).toReal ≤ B * E := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, jets⟩ := rows l
    exact jets j
  have s₂ (l : Fin 4) : Function.support (w₂ l) ⊆ K := (rows l).2.2.1
  have m₂ (l : Fin 4) : MemLp (w₂ l) 2 volume := (rows l).2.2.2.2.2.1
  obtain ⟨cw, U₁, D₂, Q, ju, jd, jq⟩ :=
    solve H G T F hc hf hu mg mt tg tt bH bG bT
      w₀ J₀ w₁ (fun l => (rows l).1) (fun l => (rows l).2.2.2.1)
      (fun l j => (jet l j).2.1) (fun l j => (jet l j).2.2.2.1)
      (fun l j => (jet l j).1)
      (fun l => (rows l).2.1) (fun l => (rows l).2.2.2.2.1)
      (fun l => (rows l).2.2.2.2.2.2.2.2.2.1)
      w₂ s₂ m₂ (fun l => (rows l).2.2.2.2.2.2.2.2.2.2.1)
  have cost := combined_cost
    (fun l => (eLpNorm (w₀ l) 2 volume).toReal)
    (fun l => (eLpNorm (w₁ l) 2 volume).toReal)
    (fun l => (eLpNorm (w₂ l) 2 volume).toReal)
    (fun l j => (eLpNorm (J₀ l j) 2 volume).toReal)
    B C E hC (fun l => (rows l).2.2.2.2.2.2.1)
    (fun l => (rows l).2.2.2.2.2.2.2.1)
    (fun l => (rows l).2.2.2.2.2.2.2.2.1)
    (fun l j => (jet l j).2.2.2.2)
  refine ⟨fun l => ⟨s₂ l, m₂ l, (cw l).trans cost⟩, U₁, D₂, Q, ?_, ?_, ?_⟩
  · intro l j
    obtain ⟨hs, hm, hw, hb⟩ := ju l j
    exact ⟨hs, hm, hw, hb.trans cost⟩
  · intro l j k
    obtain ⟨hs, hm, hw, hb⟩ := jd l j k
    exact ⟨hs, hm, hw, hb.trans cost⟩
  · intro l j k i
    obtain ⟨hs, hm, hw, hb⟩ := jq l j k i
    exact ⟨hs, hm, hw, hb.trans cost⟩

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (coord : (Fin 2 × Fin 2) ≃ Fin 4) (σ : Fin 4 → ℝ)
    (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
    (x₀ : E4), x₀ ∈ U → IsOpen U → (∀ i, ContDiff ℝ ∞ (A i)) →
    (∀ i, |σ i| = 1) →
    (∀ j x, x ∈ U → ∀ (u : C4) (s : Fin 2 × Fin 2),
      A j x u s = ∑ i : Fin 2 × Fin 2,
        (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
          a (coord s) j (coord i) x) • u i) →
    (∀ k j i, ContinuousAt (a k j i) x₀) →
    (∀ k j i, a k j i x₀ = 0) →
    ∀ R : ℝ, 0 < R →
    Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    ∃ r : ℝ, 0 < r ∧ 8 * r < R ∧
    Metric.closedBall x₀ (8 * r) ⊆ U ∧
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    EqOn θ 1 (Metric.closedBall x₀ r) ∧
    tsupport θ ⊆ Metric.ball x₀ (2 * r) ∧
    ∃ K : Set E4, IsCompact K ∧ K ⊆ Metric.ball x₀ R ∧
    K ⊆ Metric.closedBall x₀ (8 * r) ∧
    ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (H : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (G : Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4)
    (F : Fin 4 → Fin 4 → ℕ → E4 → C4 →L[ℂ] C4),
    (∀ l s, Continuous (H l s)) → (∀ l s n, ContDiff ℝ ∞ (F l s n)) →
    (∀ l s, TendstoUniformlyOn (F l s) (H l s) atTop K) →
    (∀ l s j, MemLp (G l s j) 4 volume) → (∀ l s j k, MemLp (T l s j k) 4 volume) →
    (∀ l s j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (F l s n) x
      (S4StereographicMetric.basis j) - G l s j x) 4 (volume.restrict K)) atTop (𝓝 0)) →
    (∀ l s j k, Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (fun y => fderiv ℝ (F l s n) y (S4StereographicMetric.basis j)) x
        (S4StereographicMetric.basis k) - T l s j k x) 4 (volume.restrict K)) atTop (𝓝 0)) →
    (∀ l s, ∀ x ∈ K, ‖H l s x‖ ≤ D) →
    (∀ l s j, (eLpNorm (G l s j) 4 volume).toReal ≤ D) →
    (∀ l s j k, (eLpNorm (T l s j k) 4 volume).toReal ≤ D) →
    (∀ l s x, x ∈ U → ‖H l s x‖ ≤ D) →
    ∀ v : Fin 4 → E4 → C4, (∀ s, MemLp (v s) 2 (volume.restrict U)) →
    let f := fun (l : Fin 4) (x : E4) => ∑ s : Fin 4, H l s x (v s x)
    let E := ∑ s : Fin 4, (eLpNorm (v s) 2 (volume.restrict U)).toReal
    (∀ (l : Fin 4) (φ : E4 → C4), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U \ Z →
      let adj := fun x : E4 =>
        -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
          (S4StereographicMetric.basis i)) + (0 : C4 →L[ℂ] C4).adjoint (φ x)
      Integrable (fun x => inner ℂ (φ x) (f l x)) ∧
      Integrable (fun x => inner ℂ (adj x) (v l x)) ∧
      (∫ x, inner ℂ (φ x) (f l x)) = ∫ x, inner ℂ (adj x) (v l x)) →
    let w₂ := fun (l : Fin 4) (x : E4) => θ x • v l x
    (∀ l, Function.support (w₂ l) ⊆ K ∧ MemLp (w₂ l) 2 volume ∧
      (eLpNorm (w₂ l) 2 volume).toReal ≤ C * E) ∧
  ∃ (U₁ : Fin 4 → Fin 4 → E4 → C4) (D₂ : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U₁ l j) ⊆ K ∧ MemLp (U₁ l j) 2 volume ∧
      firstWeakJet (w₂ l) (U₁ l j) j ∧ (eLpNorm (U₁ l j) 2 volume).toReal ≤ C * E) ∧
    (∀ l j k, Function.support (D₂ l j k) ⊆ K ∧ MemLp (D₂ l j k) 2 volume ∧
      firstWeakJet (U₁ l j) (D₂ l j k) k ∧ (eLpNorm (D₂ l j k) 2 volume).toReal ≤ C * E) ∧
    ∀ l j k i, Function.support (Q l j k i) ⊆ K ∧ MemLp (Q l j k i) 2 volume ∧
      firstWeakJet (D₂ l j k) (Q l j k i) i ∧
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ C * E := the_coupled_deleted_axis_row_has_three_jets_with_no_forcing_assumption

end KnotHolonomy.ProofExecution20261113.OriginalTheCoupledDeletedAxisRowHasThreeJetsWithNoForcingAssumption
