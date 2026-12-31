import KnotHolonomy.ProofExecution20261113.OriginalOneCompactCutGivesTheExactWeakSignedRowAcrossTheAxis
import KnotHolonomy.ProofExecution20261113.OriginalEveryCompactWeakSignedRowHasItsControlledPhysicalFirstJet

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
  (E4 C4 firstWeakJet weakFirstOrder actualFirstOrder)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (flatPrincipal)
open OriginalEveryCompactWeakSignedRowHasItsControlledPhysicalFirstJet
open OriginalOneCompactCutGivesTheExactWeakSignedRowAcrossTheAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLocalSignedAxisRowHasAnActualUniformFirstJet

private theorem test_where_one {χ : E4 → ℝ} {O : Set E4} {v j : E4 → C4}
    {i : Fin 4} (hj : firstWeakJet (fun x => χ x • v x) j i)
    (hone : EqOn χ 1 O) (φ : E4 → C4) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ O) :
    (∫ x, inner ℂ (φ x) (j x)) =
      -(∫ x, inner ℂ (fderiv ℝ φ x (S4StereographicMetric.basis i)) (v x)) := by
  rw [hj φ hφ hc]
  apply congrArg Neg.neg
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ O
  · have hχ : χ x = 1 := hone hx
    simp only [hχ, one_smul]
  · have hz : fderiv ℝ φ x (S4StereographicMetric.basis i) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y
        (S4StereographicMetric.basis i)) (fun hy => hx (hs
          (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i) hy)))
    simp [hz]

theorem the_local_signed_axis_row_has_an_actual_uniform_first_jet :
∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (H : E4 → C4 →L[ℂ] C4) (χ : E4 → ℝ),
    IsOpen U → (∀ i, ContDiff ℝ ∞ (A i)) → Continuous H →
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
    ∀ (ε : ℝ) (coord : (Fin 2 × Fin 2) ≃ Fin 4) (σ : Fin 4 → ℝ)
      (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ),
    0 < ε → (∀ i, |σ i| = 1) →
    let S := tsupport χ + Metric.closedBall (0 : E4) ε
    (∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
      A j x u s = ∑ i : Fin 2 × Fin 2,
        (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
          a (coord s) j (coord i) x) • u i) →
    (∀ k j i x, x ∈ S → |a k j i x| ≤ 1 / 32) →
    let bounds := fun L : ℝ => ∀ x ∈ tsupport χ, ‖χ x‖ ≤ L ∧ ‖H x‖ ≤ L ∧
      ∀ i : Fin 4, ‖fderiv ℝ χ x (S4StereographicMetric.basis i)‖ ≤ L ∧ ‖A i x‖ ≤ L
    (∃ L : ℝ, 0 ≤ L ∧ bounds L) ∧
    ∀ L : ℝ, 0 ≤ L → bounds L →
    ∃ C : ℝ, 0 ≤ C ∧ C = 1 + L + 5 * L ^ 2 ∧
    ∀ (v g : E4 → C4), MemLp v 2 (volume.restrict U) → MemLp g 2 (volume.restrict U) →
    (∀ φ : E4 → C4, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U \ Z →
      let adj := fun x : E4 =>
        -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
          (S4StereographicMetric.basis i)) + (0 : C4 →L[ℂ] C4).adjoint (φ x)
      Integrable (fun x => inner ℂ (φ x) (g x + H x (v x))) ∧
      Integrable (fun x => inner ℂ (adj x) (v x)) ∧
      (∫ x, inner ℂ (φ x) (g x + H x (v x))) = ∫ x, inner ℂ (adj x) (v x)) →
    let w := fun x => χ x • v x
    let f := fun x => χ x • (g x + H x (v x)) +
      ∑ i : Fin 4, fderiv ℝ χ x (S4StereographicMetric.basis i) • A i x (v x)
    Function.support w ⊆ tsupport χ ∧ Function.support f ⊆ tsupport χ ∧
    MemLp w 2 volume ∧ MemLp f 2 volume ∧ weakFirstOrder A (fun _ => 0) w f ∧
    (eLpNorm f 2 volume).toReal ≤ C * ((eLpNorm g 2 (volume.restrict U)).toReal +
      (eLpNorm v 2 (volume.restrict U)).toReal) ∧
    ∃ J : Fin 4 → E4 → C4,
      (∀ i, firstWeakJet w (J i) i) ∧
      (∀ i, Function.support (J i) ⊆ tsupport χ) ∧
      (∀ i, tsupport (J i) ⊆ tsupport χ) ∧
      (∀ i, MemLp (J i) 2 volume) ∧
      (∀ i, (eLpNorm (J i) 2 volume).toReal ≤ 2 * C *
        ((eLpNorm g 2 (volume.restrict U)).toReal +
          (eLpNorm v 2 (volume.restrict U)).toReal)) ∧
      ∀ O : Set E4, IsOpen O → O ⊆ U → EqOn χ 1 O →
        ∀ (i : Fin 4) (φ : E4 → C4), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ O →
          (∫ x, inner ℂ (φ x) (J i x)) =
            -(∫ x, inner ℂ (fderiv ℝ φ x (S4StereographicMetric.basis i)) (v x)) := by
  intro split normal Z U A H χ hU hA hH hχ hc hsub ε coord σ a hε hσ S hrow hsmall bounds
  obtain ⟨hex, hcut⟩ := one_compact_cut_gives_the_exact_weak_signed_row_across_the_axis
    split U A H χ hU hA hH hχ hc hsub
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hjet⟩ :=
    every_compact_weak_signed_row_has_its_controlled_physical_first_jet
      (tsupport χ) ε coord σ A a hc hε hσ hrow hsmall hA
  refine ⟨hex, ?_⟩
  intro L hL hb
  obtain ⟨C, hC, heq, hdata⟩ := hcut L hL hb
  refine ⟨C, hC, heq, ?_⟩
  intro v g hv hg hweak w f
  obtain ⟨hsw, hsf, hw, hf, hglobal, hcost⟩ := hdata v g hv hg hweak
  obtain ⟨_, _, J, _, _, _, _, hsup, hts, hm, _, hj, _, _, hnorm⟩ :=
    hjet w f hsw hsf hw hf hglobal
  refine ⟨hsw, hsf, hw, hf, hglobal, hcost, J, hj, hsup, hts, hm, ?_, ?_⟩
  · intro i
    have h := hnorm i (hm i) hf
    rw [Lp.norm_toLp, Lp.norm_toLp] at h
    rw [mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left hcost (by norm_num))
  · intro O _ _ hone i φ hφ hp hs
    exact test_where_one (χ := χ) (v := v) (hj i) hone φ hφ hp hs

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (H : E4 → C4 →L[ℂ] C4) (χ : E4 → ℝ),
    IsOpen U → (∀ i, ContDiff ℝ ∞ (A i)) → Continuous H →
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
    ∀ (ε : ℝ) (coord : (Fin 2 × Fin 2) ≃ Fin 4) (σ : Fin 4 → ℝ)
      (a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ),
    0 < ε → (∀ i, |σ i| = 1) →
    let S := tsupport χ + Metric.closedBall (0 : E4) ε
    (∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
      A j x u s = ∑ i : Fin 2 × Fin 2,
        (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
          a (coord s) j (coord i) x) • u i) →
    (∀ k j i x, x ∈ S → |a k j i x| ≤ 1 / 32) →
    let bounds := fun L : ℝ => ∀ x ∈ tsupport χ, ‖χ x‖ ≤ L ∧ ‖H x‖ ≤ L ∧
      ∀ i : Fin 4, ‖fderiv ℝ χ x (S4StereographicMetric.basis i)‖ ≤ L ∧ ‖A i x‖ ≤ L
    (∃ L : ℝ, 0 ≤ L ∧ bounds L) ∧
    ∀ L : ℝ, 0 ≤ L → bounds L →
    ∃ C : ℝ, 0 ≤ C ∧ C = 1 + L + 5 * L ^ 2 ∧
    ∀ (v g : E4 → C4), MemLp v 2 (volume.restrict U) → MemLp g 2 (volume.restrict U) →
    (∀ φ : E4 → C4, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U \ Z →
      let adj := fun x : E4 =>
        -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
          (S4StereographicMetric.basis i)) + (0 : C4 →L[ℂ] C4).adjoint (φ x)
      Integrable (fun x => inner ℂ (φ x) (g x + H x (v x))) ∧
      Integrable (fun x => inner ℂ (adj x) (v x)) ∧
      (∫ x, inner ℂ (φ x) (g x + H x (v x))) = ∫ x, inner ℂ (adj x) (v x)) →
    let w := fun x => χ x • v x
    let f := fun x => χ x • (g x + H x (v x)) +
      ∑ i : Fin 4, fderiv ℝ χ x (S4StereographicMetric.basis i) • A i x (v x)
    Function.support w ⊆ tsupport χ ∧ Function.support f ⊆ tsupport χ ∧
    MemLp w 2 volume ∧ MemLp f 2 volume ∧ weakFirstOrder A (fun _ => 0) w f ∧
    (eLpNorm f 2 volume).toReal ≤ C * ((eLpNorm g 2 (volume.restrict U)).toReal +
      (eLpNorm v 2 (volume.restrict U)).toReal) ∧
    ∃ J : Fin 4 → E4 → C4,
      (∀ i, firstWeakJet w (J i) i) ∧
      (∀ i, Function.support (J i) ⊆ tsupport χ) ∧
      (∀ i, tsupport (J i) ⊆ tsupport χ) ∧
      (∀ i, MemLp (J i) 2 volume) ∧
      (∀ i, (eLpNorm (J i) 2 volume).toReal ≤ 2 * C *
        ((eLpNorm g 2 (volume.restrict U)).toReal +
          (eLpNorm v 2 (volume.restrict U)).toReal)) ∧
      ∀ O : Set E4, IsOpen O → O ⊆ U → EqOn χ 1 O →
        ∀ (i : Fin 4) (φ : E4 → C4), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ O →
          (∫ x, inner ℂ (φ x) (J i x)) =
            -(∫ x, inner ℂ (fderiv ℝ φ x (S4StereographicMetric.basis i)) (v x)) := the_local_signed_axis_row_has_an_actual_uniform_first_jet

end KnotHolonomy.ProofExecution20261113.OriginalTheLocalSignedAxisRowHasAnActualUniformFirstJet
