import KnotHolonomy.ProofExecution20261113.OriginalTheSameSignedChartControlsAllSmallerSecondAndThirdCuts
import KnotHolonomy.ProofExecution20261113.OriginalOneInhomogeneousCutKeepsEveryActualCoupledSource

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
open OriginalTheSameSignedChartControlsAllSmallerSecondAndThirdCuts
open OriginalOneInhomogeneousCutKeepsEveryActualCoupledSource

namespace KnotHolonomy.ProofExecution20261113.OriginalThreePhysicalCutsGiveAUniformFourRowSystemAcrossTheAxis

private theorem physical_cost {U : Set E4}
    {v : Fin 4 → E4 → C4} {f : E4 → C4} {B T C : ℝ}
    (hB : 0 ≤ B) (hC : 2 * B * (T + 1) ≤ C)
    (l : Fin 4)
    (hf : (eLpNorm f 2 (volume.restrict U)).toReal ≤
      T * ∑ s : Fin 4, (eLpNorm (v s) 2 (volume.restrict U)).toReal) :
    2 * B * ((eLpNorm f 2 (volume.restrict U)).toReal +
      (eLpNorm (v l) 2 (volume.restrict U)).toReal) ≤
      C * ∑ s : Fin 4, (eLpNorm (v s) 2 (volume.restrict U)).toReal := by
  let E := ∑ s : Fin 4, (eLpNorm (v s) 2 (volume.restrict U)).toReal
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hv : (eLpNorm (v l) 2 (volume.restrict U)).toReal ≤ E :=
    Finset.single_le_sum
      (f := fun s => (eLpNorm (v s) 2 (volume.restrict U)).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ l)
  have hsum : (eLpNorm f 2 (volume.restrict U)).toReal +
      (eLpNorm (v l) 2 (volume.restrict U)).toReal ≤ (T + 1) * E := by
    rw [add_mul, one_mul]
    exact add_le_add hf hv
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * B by positivity)
  rw [← mul_assoc (2 * B)] at hmul
  exact hmul.trans (mul_le_mul_of_nonneg_right hC hE)

theorem three_physical_cuts_give_a_uniform_four_row_system_across_the_axis :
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
    EqOn χ 1 (tsupport η) ∧ EqOn η 1 (tsupport θ) ∧
    let K := tsupport χ
    let S := K + Metric.closedBall (0 : E4) r
    IsCompact K ∧ K ⊆ Metric.ball x₀ R ∧
    (∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
      A j x u s = ∑ i : Fin 2 × Fin 2,
        (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
          a (coord s) j (coord i) x) • u i) ∧
    (∀ k j i x, x ∈ S → |a k j i x| ≤ 1 / 32) ∧
    ∀ D : ℝ, 0 ≤ D →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ H : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4,
    (∀ l s, Continuous (H l s)) → (∀ l s x, x ∈ U → ‖H l s x‖ ≤ D) →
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
    let b := fun (ρ : E4 → ℝ) (x : E4) =>
      ∑ i : Fin 4, fderiv ℝ ρ x (S4StereographicMetric.basis i) • A i x
    let L := fun (ρ : E4 → ℝ) (l s : Fin 4) (x : E4) =>
      ρ x • H l s x + (if l = s then b ρ x else 0)
    let w := fun (ρ : E4 → ℝ) (l : Fin 4) (x : E4) => ρ x • v l x
    let cost := C * E
    (ContDiff ℝ ∞ (b η) ∧ tsupport (b η) ⊆ tsupport η ∧ HasCompactSupport (b η)) ∧
    (ContDiff ℝ ∞ (b θ) ∧ tsupport (b θ) ⊆ tsupport θ ∧ HasCompactSupport (b θ)) ∧
    ∃ J₀ : Fin 4 → Fin 4 → E4 → C4, ∀ l,
      Function.support (w χ l) ⊆ K ∧ Function.support (w η l) ⊆ K ∧
      Function.support (w θ l) ⊆ K ∧
      MemLp (w χ l) 2 volume ∧ MemLp (w η l) 2 volume ∧ MemLp (w θ l) 2 volume ∧
      (eLpNorm (w χ l) 2 volume).toReal ≤ cost ∧
      (eLpNorm (w η l) 2 volume).toReal ≤ cost ∧
      (eLpNorm (w θ l) 2 volume).toReal ≤ cost ∧
      weakFirstOrder A (fun _ => 0) (w η l) (fun x => ∑ s : Fin 4, L η l s x (w χ s x)) ∧
      weakFirstOrder A (fun _ => 0) (w θ l) (fun x => ∑ s : Fin 4, L θ l s x (w η s x)) ∧
      ∀ j, firstWeakJet (w χ l) (J₀ l j) j ∧ Function.support (J₀ l j) ⊆ K ∧
        tsupport (J₀ l j) ⊆ K ∧ MemLp (J₀ l j) 2 volume ∧
        (eLpNorm (J₀ l j) 2 volume).toReal ≤ cost := by
  intro split normal Z U A coord σ a x₀ hx₀ hU hA hσ hrow hc hz R hR _hbox
  obtain ⟨r, hr, hrr, hsub, hsmall, χ, hχ, hχc, hχone, hχs, hχrange, hb,
    η, θ, hη, hηc, hηone, hηs, hηrange, hθ, hθc, hθone, hθs, hθrange,
    hθη, hηχ, hbuffers, outer⟩ :=
    the_same_signed_chart_controls_all_smaller_second_and_third_cuts
      split U A coord σ a x₀ hx₀ hU hA hσ hrow hc hz (R / 8) (by positivity)
  have hrR : 8 * r < R := by linarith
  have hχη : EqOn χ 1 (tsupport η) :=
    fun _ hx => hχone (Metric.ball_subset_closedBall (hηs hx))
  have hηθ : EqOn η 1 (tsupport θ) :=
    fun _ hx => hηone (Metric.ball_subset_closedBall (hθs hx))
  have hK8 : tsupport χ ⊆ Metric.closedBall x₀ (8 * r) :=
    hχs.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith)))
  have hKR := hK8.trans (Metric.closedBall_subset_ball hrR)
  obtain ⟨_, _, hSrow, hSsmall⟩ := hbuffers χ (Or.inl rfl)
  refine ⟨r, hr, hrR, hsub, hsmall, χ, hχ, hχc, hχone, hχs, hχrange, hb,
    η, θ, hη, hηc, hηone, hηs, hηrange, hθ, hθc, hθone, hθs, hθrange,
    hθη, hηχ, hχη, hηθ, ?_⟩
  intro K S
  refine ⟨hχc, hKR, hSrow, hSsmall, ?_⟩
  intro D hD

  -- The same principal row and the same three geometric cuts serve every
  -- component. The auxiliary potential in the outer estimate is zero.
  have hχU := hK8.trans hsub
  have hηU := hηχ.trans hχU
  have hθU := hθη.trans hηU
  obtain ⟨_, B, _, _, hB, _, solveOuter⟩ := outer 0 le_rfl
  obtain ⟨Cχ, hCχ, solveχ⟩ :=
    one_inhomogeneous_cut_keeps_every_actual_coupled_source
      split U A χ 1 hU hA hχ hχc hχU (fun _ _ => rfl) D hD
  obtain ⟨Cη, _, solveη⟩ :=
    one_inhomogeneous_cut_keeps_every_actual_coupled_source
      split U A η χ hU hA hη hηc hηU hχη D hD
  obtain ⟨Cθ, _, solveθ⟩ :=
    one_inhomogeneous_cut_keeps_every_actual_coupled_source
      split U A θ η hU hA hθ hθc hθU hηθ D hD
  let C := max (max Cχ Cη) (max Cθ (2 * B * (Cχ + 1)))
  have hχle : Cχ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hηle : Cη ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hθle : Cθ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hJle : 2 * B * (Cχ + 1) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hCχ.trans hχle, ?_⟩
  intro H hH hHD v hv f E he b L w cost
  obtain ⟨_, _, _, rowχ⟩ := solveχ H hH hHD v hv he
  obtain ⟨hdη, hsη, hcη, rowη⟩ := solveη H hH hHD v hv he
  obtain ⟨hdθ, hsθ, hcθ, rowθ⟩ := solveθ H hH hHD v hv he
  refine ⟨⟨hdη, hsη, hcη⟩, ⟨hdθ, hsθ, hcθ⟩, ?_⟩
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hcost {c : ℝ} (hle : c ≤ C) : c * E ≤ cost :=
    mul_le_mul_of_nonneg_right hle hE
  have hzero : ∀ x ∈ Metric.closedBall x₀ (8 * r), ‖(0 : C4 →L[ℂ] C4)‖ ≤ 0 := by
    intro _ _
    simp
  have outerRow := (solveOuter (fun _ => 0) continuous_const hzero).2
  have jets (l : Fin 4) :
      ∃ J : Fin 4 → E4 → C4, ∀ j, firstWeakJet (w χ l) (J j) j ∧
        Function.support (J j) ⊆ K ∧ tsupport (J j) ⊆ K ∧ MemLp (J j) 2 volume ∧
        (eLpNorm (J j) 2 volume).toReal ≤ cost := by
    obtain ⟨hmf, hnf, _⟩ := rowχ l
    obtain ⟨_, _, _, _, _, _, J, hj, hs, ht, hm, hn, _⟩ :=
      outerRow (v l) (f l) (hv l) hmf (by
        simp only [_root_.zero_apply, add_zero]
        exact he l)
    have htotal := physical_cost (U := U) (v := v) (f := f l) hB hJle l hnf
    exact ⟨J, fun j => ⟨hj j, hs j, ht j, hm j, (hn j).trans htotal⟩⟩
  choose J₀ hJ using jets
  refine ⟨J₀, ?_⟩
  intro l
  obtain ⟨_, _, hs0, _, hm0, _, hn0, _, _⟩ := rowχ l
  obtain ⟨_, _, hs1, _, hm1, _, hn1, _, hw1⟩ := rowη l
  obtain ⟨_, _, hs2, _, hm2, _, hn2, _, hw2⟩ := rowθ l
  exact ⟨hs0, hs1.trans hηχ, hs2.trans (hθη.trans hηχ),
    hm0, hm1, hm2, hn0.trans (hcost hχle), hn1.trans (hcost hηle),
    hn2.trans (hcost hθle), hw1, hw2, hJ l⟩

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
    EqOn χ 1 (tsupport η) ∧ EqOn η 1 (tsupport θ) ∧
    let K := tsupport χ
    let S := K + Metric.closedBall (0 : E4) r
    IsCompact K ∧ K ⊆ Metric.ball x₀ R ∧
    (∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
      A j x u s = ∑ i : Fin 2 × Fin 2,
        (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
          a (coord s) j (coord i) x) • u i) ∧
    (∀ k j i x, x ∈ S → |a k j i x| ≤ 1 / 32) ∧
    ∀ D : ℝ, 0 ≤ D →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ H : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4,
    (∀ l s, Continuous (H l s)) → (∀ l s x, x ∈ U → ‖H l s x‖ ≤ D) →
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
    let b := fun (ρ : E4 → ℝ) (x : E4) =>
      ∑ i : Fin 4, fderiv ℝ ρ x (S4StereographicMetric.basis i) • A i x
    let L := fun (ρ : E4 → ℝ) (l s : Fin 4) (x : E4) =>
      ρ x • H l s x + (if l = s then b ρ x else 0)
    let w := fun (ρ : E4 → ℝ) (l : Fin 4) (x : E4) => ρ x • v l x
    let cost := C * E
    (ContDiff ℝ ∞ (b η) ∧ tsupport (b η) ⊆ tsupport η ∧ HasCompactSupport (b η)) ∧
    (ContDiff ℝ ∞ (b θ) ∧ tsupport (b θ) ⊆ tsupport θ ∧ HasCompactSupport (b θ)) ∧
    ∃ J₀ : Fin 4 → Fin 4 → E4 → C4, ∀ l,
      Function.support (w χ l) ⊆ K ∧ Function.support (w η l) ⊆ K ∧
      Function.support (w θ l) ⊆ K ∧
      MemLp (w χ l) 2 volume ∧ MemLp (w η l) 2 volume ∧ MemLp (w θ l) 2 volume ∧
      (eLpNorm (w χ l) 2 volume).toReal ≤ cost ∧
      (eLpNorm (w η l) 2 volume).toReal ≤ cost ∧
      (eLpNorm (w θ l) 2 volume).toReal ≤ cost ∧
      weakFirstOrder A (fun _ => 0) (w η l) (fun x => ∑ s : Fin 4, L η l s x (w χ s x)) ∧
      weakFirstOrder A (fun _ => 0) (w θ l) (fun x => ∑ s : Fin 4, L θ l s x (w η s x)) ∧
      ∀ j, firstWeakJet (w χ l) (J₀ l j) j ∧ Function.support (J₀ l j) ⊆ K ∧
        tsupport (J₀ l j) ⊆ K ∧ MemLp (J₀ l j) 2 volume ∧
        (eLpNorm (J₀ l j) 2 volume).toReal ≤ cost := three_physical_cuts_give_a_uniform_four_row_system_across_the_axis

end KnotHolonomy.ProofExecution20261113.OriginalThreePhysicalCutsGiveAUniformFourRowSystemAcrossTheAxis
