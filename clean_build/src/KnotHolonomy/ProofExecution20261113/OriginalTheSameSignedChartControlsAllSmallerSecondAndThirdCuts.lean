import KnotHolonomy.ProofExecution20261113.OriginalOneCenteredSignedChartSuppliesAllTheActualBufferedInnerCuts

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
open OriginalOneCenteredSignedChartSuppliesAllTheActualBufferedInnerCuts

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameSignedChartControlsAllSmallerSecondAndThirdCuts

private theorem nested_cut (x₀ : E4) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ η : E4 → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      EqOn η 1 (Metric.closedBall x₀ s) ∧
      tsupport η ⊆ Metric.ball x₀ t ∧
      ∀ x, 0 ≤ η x ∧ η x ≤ 1 := by
  let b : ContDiffBump x₀ := ⟨s, (s + t) / 2, hs, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, ?_, ?_⟩
  · intro x hx
    exact b.one_of_mem_closedBall hx
  · rw [b.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change (s + t) / 2 < t; linarith)
  · exact fun x => ⟨b.nonneg, b.le_one⟩

private theorem support_of_plateau
    {η χ : E4 → ℝ} {x₀ : E4} {s : ℝ}
    (hs : tsupport η ⊆ Metric.ball x₀ s)
    (hone : EqOn χ 1 (Metric.closedBall x₀ s)) :
    tsupport η ⊆ tsupport χ := by
  intro x hx
  have hχ : χ x = 1 := hone (Metric.ball_subset_closedBall (hs hx))
  exact subset_tsupport χ (show χ x ≠ 0 by rw [hχ]; exact one_ne_zero)

private theorem smaller_buffer
    {ξ χ : E4 → ℝ} {x₀ : E4} {r : ℝ}
    (hs : tsupport ξ ⊆ tsupport χ)
    (hb : tsupport χ + Metric.closedBall (0 : E4) r ⊆
      Metric.closedBall x₀ (8 * r)) :
    tsupport ξ + Metric.closedBall (0 : E4) r ⊆
      Metric.closedBall x₀ (8 * r) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact hb ⟨x, hs hx, y, hy, rfl⟩

theorem the_same_signed_chart_controls_all_smaller_second_and_third_cuts :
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
    ∃ r : ℝ, 0 < r ∧ r < R ∧
    Metric.closedBall x₀ (8 * r) ⊆ U ∧
    (∀ k j i x, x ∈ Metric.closedBall x₀ (8 * r) → |a k j i x| ≤ 1 / 32) ∧
    ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    EqOn χ 1 (Metric.closedBall x₀ (3 * r)) ∧
    tsupport χ ⊆ Metric.ball x₀ (5 * r) ∧
    (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
    tsupport χ + Metric.closedBall (0 : E4) r ⊆ Metric.closedBall x₀ (8 * r) ∧
    ∃ η θ : E4 → ℝ,
    ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
    EqOn η 1 (Metric.closedBall x₀ (2 * r)) ∧
    tsupport η ⊆ Metric.ball x₀ (3 * r) ∧
    (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
    ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    EqOn θ 1 (Metric.closedBall x₀ r) ∧
    tsupport θ ⊆ Metric.ball x₀ (2 * r) ∧
    (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
    tsupport θ ⊆ tsupport η ∧ tsupport η ⊆ tsupport χ ∧
    (∀ ξ : E4 → ℝ, ξ = χ ∨ ξ = η ∨ ξ = θ →
      let S := tsupport ξ + Metric.closedBall (0 : E4) r
      S ⊆ Metric.closedBall x₀ (8 * r) ∧ S ⊆ U ∧
      (∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
        A j x u s = ∑ i : Fin 2 × Fin 2,
          (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
            a (coord s) j (coord i) x) • u i) ∧
      (∀ k j i x, x ∈ S → |a k j i x| ≤ 1 / 32)) ∧
    ∀ D : ℝ, 0 ≤ D →
    ∃ L C : ℝ, 0 ≤ L ∧ D ≤ L ∧ 0 ≤ C ∧ C = 1 + L + 5 * L ^ 2 ∧
    ∀ H : E4 → C4 →L[ℂ] C4, Continuous H →
    (∀ x ∈ Metric.closedBall x₀ (8 * r), ‖H x‖ ≤ D) →
    (∀ x ∈ tsupport χ, ‖χ x‖ ≤ L ∧ ‖H x‖ ≤ L ∧
      ∀ i : Fin 4, ‖fderiv ℝ χ x (S4StereographicMetric.basis i)‖ ≤ L ∧ ‖A i x‖ ≤ L) ∧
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
        ∀ (i : Fin 4) (φ : E4 → C4), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (tsupport φ ⊆ tsupport η ∨ tsupport φ ⊆ tsupport θ) →
          (∫ x, inner ℂ (φ x) (J i x)) =
            -(∫ x, inner ℂ (fderiv ℝ φ x (S4StereographicMetric.basis i)) (v x)) ∧
          ∀ (ψ : E4 → ℝ) (j : E4 → C4),
            EqOn ψ 1 (tsupport φ) → firstWeakJet (fun x => ψ x • v x) j i →
            (∫ x, inner ℂ (φ x) (J i x)) = ∫ x, inner ℂ (φ x) (j x) := by
  intro split normal Z U A coord σ a x₀ hx₀ hU hA hσ hrow hc hz R hR
  obtain ⟨r, hr, hrR, hsub, hsmall, χ, hχ, hcomp, hone, hχs, hχrange, hb, hdata⟩ :=
    one_centered_signed_chart_supplies_all_the_actual_buffered_inner_cuts
      split U A coord σ a x₀ hx₀ hU hA hσ hrow hc hz R hR
  obtain ⟨η, hη, hηc, hηone, hηs, hηrange⟩ :=
    nested_cut x₀ (s := 2 * r) (t := 3 * r) (by positivity) (by linarith)
  obtain ⟨θ, hθ, hθc, hθone, hθs, hθrange⟩ :=
    nested_cut x₀ (t := 2 * r) hr (by linarith)
  have hθη := support_of_plateau hθs hηone
  have hηχ := support_of_plateau hηs hone
  refine ⟨r, hr, hrR, hsub, hsmall, χ, hχ, hcomp, hone, hχs, hχrange, hb,
    η, θ, hη, hηc, hηone, hηs, hηrange, hθ, hθc, hθone, hθs, hθrange,
    hθη, hηχ, ?_, ?_⟩
  · intro ξ hξ S
    have hξs : tsupport ξ ⊆ tsupport χ := by
      rcases hξ with rfl | rfl | rfl
      · exact Subset.rfl
      · exact hηχ
      · exact hθη.trans hηχ
    have hS : S ⊆ Metric.closedBall x₀ (8 * r) := smaller_buffer hξs hb
    have hSU := hS.trans hsub
    exact ⟨hS, hSU, fun j x hx => hrow j x (hSU hx),
      fun k j i x hx => hsmall k j i x (hS hx)⟩
  · intro D hD
    obtain ⟨L, C, hL, hDL, hC, heq, huniform⟩ := hdata D hD
    refine ⟨L, C, hL, hDL, hC, heq, ?_⟩
    intro H hH hHD
    obtain ⟨hbound, hsolve⟩ := huniform H hH hHD
    refine ⟨hbound, ?_⟩
    intro v g hv hg hweak w f
    obtain ⟨hsw, hsf, hw, hf, hglobal, hcost, J, hj, hsup, hts, hm, hnorm, htest⟩ :=
      hsolve v g hv hg hweak
    refine ⟨hsw, hsf, hw, hf, hglobal, hcost, J, hj, hsup, hts, hm, hnorm, ?_⟩
    intro i φ hφ hp hsφ
    have hs : tsupport φ ⊆ tsupport η := hsφ.elim id (fun h => h.trans hθη)
    exact htest i φ hφ hp (hs.trans hηs)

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
    ∃ r : ℝ, 0 < r ∧ r < R ∧
    Metric.closedBall x₀ (8 * r) ⊆ U ∧
    (∀ k j i x, x ∈ Metric.closedBall x₀ (8 * r) → |a k j i x| ≤ 1 / 32) ∧
    ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    EqOn χ 1 (Metric.closedBall x₀ (3 * r)) ∧
    tsupport χ ⊆ Metric.ball x₀ (5 * r) ∧
    (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
    tsupport χ + Metric.closedBall (0 : E4) r ⊆ Metric.closedBall x₀ (8 * r) ∧
    ∃ η θ : E4 → ℝ,
    ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
    EqOn η 1 (Metric.closedBall x₀ (2 * r)) ∧
    tsupport η ⊆ Metric.ball x₀ (3 * r) ∧
    (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
    ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    EqOn θ 1 (Metric.closedBall x₀ r) ∧
    tsupport θ ⊆ Metric.ball x₀ (2 * r) ∧
    (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
    tsupport θ ⊆ tsupport η ∧ tsupport η ⊆ tsupport χ ∧
    (∀ ξ : E4 → ℝ, ξ = χ ∨ ξ = η ∨ ξ = θ →
      let S := tsupport ξ + Metric.closedBall (0 : E4) r
      S ⊆ Metric.closedBall x₀ (8 * r) ∧ S ⊆ U ∧
      (∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
        A j x u s = ∑ i : Fin 2 × Fin 2,
          (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
            a (coord s) j (coord i) x) • u i) ∧
      (∀ k j i x, x ∈ S → |a k j i x| ≤ 1 / 32)) ∧
    ∀ D : ℝ, 0 ≤ D →
    ∃ L C : ℝ, 0 ≤ L ∧ D ≤ L ∧ 0 ≤ C ∧ C = 1 + L + 5 * L ^ 2 ∧
    ∀ H : E4 → C4 →L[ℂ] C4, Continuous H →
    (∀ x ∈ Metric.closedBall x₀ (8 * r), ‖H x‖ ≤ D) →
    (∀ x ∈ tsupport χ, ‖χ x‖ ≤ L ∧ ‖H x‖ ≤ L ∧
      ∀ i : Fin 4, ‖fderiv ℝ χ x (S4StereographicMetric.basis i)‖ ≤ L ∧ ‖A i x‖ ≤ L) ∧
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
        ∀ (i : Fin 4) (φ : E4 → C4), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (tsupport φ ⊆ tsupport η ∨ tsupport φ ⊆ tsupport θ) →
          (∫ x, inner ℂ (φ x) (J i x)) =
            -(∫ x, inner ℂ (fderiv ℝ φ x (S4StereographicMetric.basis i)) (v x)) ∧
          ∀ (ψ : E4 → ℝ) (j : E4 → C4),
            EqOn ψ 1 (tsupport φ) → firstWeakJet (fun x => ψ x • v x) j i →
            (∫ x, inner ℂ (φ x) (J i x)) = ∫ x, inner ℂ (φ x) (j x) := the_same_signed_chart_controls_all_smaller_second_and_third_cuts

end KnotHolonomy.ProofExecution20261113.OriginalTheSameSignedChartControlsAllSmallerSecondAndThirdCuts
