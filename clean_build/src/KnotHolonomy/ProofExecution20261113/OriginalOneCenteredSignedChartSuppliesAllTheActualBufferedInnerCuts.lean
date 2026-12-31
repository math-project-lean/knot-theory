import KnotHolonomy.ProofExecution20261113.OriginalTheLocalSignedAxisRowHasAnActualUniformFirstJet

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
open OriginalTheLocalSignedAxisRowHasAnActualUniformFirstJet

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCenteredSignedChartSuppliesAllTheActualBufferedInnerCuts

private theorem small_near_center
    {x₀ : E4} {b : E4 → ℝ}
    (hc : ContinuousAt b x₀) (hz : b x₀ = 0) :
    ∀ᶠ x in 𝓝 x₀, |b x| ≤ 1 / 32 := by
  have h : |b x₀| < 1 / 32 := by
    rw [hz, abs_zero]
    norm_num
  exact (hc.abs.eventually (gt_mem_nhds h)).mono fun _ hx => le_of_lt hx

private theorem centered_radius
    {U : Set E4} {x₀ : E4}
    {a : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hc : ∀ k j i, ContinuousAt (a k j i) x₀)
    (hz : ∀ k j i, a k j i x₀ = 0)
    (R : ℝ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧
      Metric.closedBall x₀ (8 * r) ⊆ U ∧
      ∀ k j i x, x ∈ Metric.closedBall x₀ (8 * r) →
        |a k j i x| ≤ 1 / 32 := by
  let V := {x : E4 | ∀ k j i, |a k j i x| ≤ 1 / 32}
  have hV : V ∈ 𝓝 x₀ := by
    change ∀ᶠ x in 𝓝 x₀, ∀ k j i, |a k j i x| ≤ 1 / 32
    refine eventually_all.mpr fun k => eventually_all.mpr fun j =>
      eventually_all.mpr fun i => ?_
    exact small_near_center (hc k j i) (hz k j i)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hx₀) hV)
  let r := min (R / 2) (δ / 16)
  have hr : 0 < r := lt_min (half_pos hR) (by positivity)
  have hrR : r < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hrδ : r ≤ δ / 16 := min_le_right _ _
  have hsub : Metric.closedBall x₀ (8 * r) ⊆ U ∩ V :=
    (Metric.closedBall_subset_ball (by linarith : 8 * r < δ)).trans hδsub
  exact ⟨r, hr, hrR, fun _ hx => (hsub hx).1,
    fun k j i _ hx => (hsub hx).2 k j i⟩

private theorem outer_cut (x₀ : E4) (r : ℝ) (hr : 0 < r) :
    ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      EqOn χ 1 (Metric.closedBall x₀ (3 * r)) ∧
      tsupport χ ⊆ Metric.ball x₀ (5 * r) ∧
      ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
  let b : ContDiffBump x₀ :=
    ⟨3 * r, 4 * r, by positivity, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, ?_, ?_⟩
  · intro x hx
    exact b.one_of_mem_closedBall hx
  · rw [b.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change 4 * r < 5 * r; linarith)
  · exact fun x => ⟨b.nonneg, b.le_one⟩

private theorem buffered_subset
    {x₀ : E4} {r : ℝ} {K : Set E4}
    (hr : 0 < r) (hK : K ⊆ Metric.ball x₀ (5 * r)) :
    K + Metric.closedBall (0 : E4) r ⊆ Metric.closedBall x₀ (8 * r) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hdx := Metric.mem_ball.mp (hK hx)
  have hdy := Metric.mem_closedBall.mp hy
  have hsum : dist (x + y) (x₀ + 0) ≤ dist x x₀ + dist y 0 :=
    dist_add_add_le _ _ _ _
  rw [add_zero] at hsum
  exact Metric.mem_closedBall.mpr (hsum.trans (by linarith))

private theorem outer_subsets
    {x₀ : E4} {r : ℝ} {χ : E4 → ℝ}
    (hr : 0 < r) (hs : tsupport χ ⊆ Metric.ball x₀ (5 * r))
    (hone : EqOn χ 1 (Metric.closedBall x₀ (3 * r))) :
    tsupport χ ⊆ Metric.closedBall x₀ (8 * r) ∧
    Metric.ball x₀ (3 * r) ⊆ Metric.closedBall x₀ (8 * r) ∧
    EqOn χ 1 (Metric.ball x₀ (3 * r)) := by
  refine ⟨?_, ?_, hone.mono Metric.ball_subset_closedBall⟩
  · intro x hx
    have h := Metric.mem_ball.mp (hs hx)
    exact Metric.mem_closedBall.mpr (by linarith)
  · intro x hx
    have h := Metric.mem_ball.mp hx
    exact Metric.mem_closedBall.mpr (by linarith)

private theorem uniform_bounds
    {A : Fin 4 → E4 → C4 →L[ℂ] C4} {χ : E4 → ℝ}
    {B : Set E4} (hs : tsupport χ ⊆ B)
    {L₀ : ℝ}
    (hb : ∀ x ∈ tsupport χ, ‖χ x‖ ≤ L₀ ∧
      ‖(0 : C4 →L[ℂ] C4)‖ ≤ L₀ ∧
      ∀ i : Fin 4,
        ‖fderiv ℝ χ x (S4StereographicMetric.basis i)‖ ≤ L₀ ∧
        ‖A i x‖ ≤ L₀)
    (D : ℝ) (hD : 0 ≤ D) :
    ∃ L : ℝ, 0 ≤ L ∧ D ≤ L ∧
    ∀ H : E4 → C4 →L[ℂ] C4, (∀ x ∈ B, ‖H x‖ ≤ D) →
      ∀ x ∈ tsupport χ, ‖χ x‖ ≤ L ∧ ‖H x‖ ≤ L ∧
        ∀ i : Fin 4,
          ‖fderiv ℝ χ x (S4StereographicMetric.basis i)‖ ≤ L ∧
          ‖A i x‖ ≤ L := by
  let L := max L₀ D
  have h₀ : L₀ ≤ L := le_max_left _ _
  have h₁ : D ≤ L := le_max_right _ _
  refine ⟨L, hD.trans h₁, h₁, ?_⟩
  intro H hH x hx
  obtain ⟨hχ, _, hi⟩ := hb x hx
  refine ⟨hχ.trans h₀, (hH x (hs hx)).trans h₁, ?_⟩
  intro i
  exact ⟨(hi i).1.trans h₀, (hi i).2.trans h₀⟩

private theorem other_cut_pairing {χ : E4 → ℝ} {v j : E4 → C4}
    {i : Fin 4} (hj : firstWeakJet (fun x => χ x • v x) j i)
    (φ : E4 → C4) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hone : EqOn χ 1 (tsupport φ)) :
    (∫ x, inner ℂ (φ x) (j x)) =
      -(∫ x, inner ℂ (fderiv ℝ φ x (S4StereographicMetric.basis i)) (v x)) := by
  rw [hj φ hφ hc]
  apply congrArg Neg.neg
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ tsupport φ
  · have hχ : χ x = 1 := hone hx
    simp only [hχ, one_smul]
  · have hz : fderiv ℝ φ x (S4StereographicMetric.basis i) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y
        (S4StereographicMetric.basis i)) (fun hy => hx
          (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i) hy))
    simp [hz]

theorem one_centered_signed_chart_supplies_all_the_actual_buffered_inner_cuts :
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
          tsupport φ ⊆ Metric.ball x₀ (3 * r) →
          (∫ x, inner ℂ (φ x) (J i x)) =
            -(∫ x, inner ℂ (fderiv ℝ φ x (S4StereographicMetric.basis i)) (v x)) ∧
          ∀ (ψ : E4 → ℝ) (j : E4 → C4),
            EqOn ψ 1 (tsupport φ) → firstWeakJet (fun x => ψ x • v x) j i →
            (∫ x, inner ℂ (φ x) (J i x)) = ∫ x, inner ℂ (φ x) (j x) := by
  intro split normal Z U A coord σ a x₀ hx₀ hU hA hσ hrow hc hz R hR
  obtain ⟨r, hr, hrR, hsub, hsmall⟩ :=
    centered_radius hU hx₀ hc hz R hR
  obtain ⟨χ, hχ, hcompact, hone, hs, hχrange⟩ := outer_cut x₀ r hr
  have hbuffer := buffered_subset hr hs
  obtain ⟨hK, hO, hχO⟩ := outer_subsets hr hs hone
  have hKU : tsupport χ ⊆ U := hK.trans hsub
  have hOU : Metric.ball x₀ (3 * r) ⊆ U := hO.trans hsub
  let S := tsupport χ + Metric.closedBall (0 : E4) r
  have hS : S ⊆ U := hbuffer.trans hsub
  have hrowS :
      ∀ j x, x ∈ S → ∀ (u : C4) (s : Fin 2 × Fin 2),
        A j x u s = ∑ i : Fin 2 × Fin 2,
          (flatPrincipal (coord s) j (coord i) * σ j * σ (coord i) +
            a (coord s) j (coord i) x) • u i := by
    intro j x hx
    exact hrow j x (hS hx)
  have hsmallS :
      ∀ k j i x, x ∈ S → |a k j i x| ≤ 1 / 32 := by
    intro k j i x hx
    exact hsmall k j i x (hbuffer hx)
  refine ⟨r, hr, hrR, hsub, hsmall, χ, hχ, hcompact, hone, hs, hχrange,
    hbuffer, ?_⟩
  -- Freeze the bounds for the principal row and cutoff before H is chosen.
  obtain ⟨L₀, _, hb₀⟩ :=
    (the_local_signed_axis_row_has_an_actual_uniform_first_jet
      split U A (fun _ => 0) χ hU hA continuous_const hχ hcompact hKU
      r coord σ a hr hσ hrowS hsmallS).1
  intro D hD
  obtain ⟨L, hL, hDL, hb⟩ :=
    uniform_bounds (A := A) (χ := χ) (L₀ := L₀) hK hb₀ D hD
  let C := 1 + L + 5 * L ^ 2
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨L, C, hL, hDL, hC, rfl, ?_⟩
  intro H hH hHD
  have hbound := hb H hHD
  refine ⟨hbound, ?_⟩
  obtain ⟨C', _, hC', hsolve⟩ :=
    (the_local_signed_axis_row_has_an_actual_uniform_first_jet
      split U A H χ hU hA hH hχ hcompact hKU
      r coord σ a hr hσ hrowS hsmallS).2 L hL hbound
  have heq : C' = C := hC'
  rw [heq] at hsolve
  intro v g hv hg hweak w f
  obtain ⟨hsw, hsf, hw, hf, hglobal, hcost, J, hj, hsup, hts, hm, hnorm, htest⟩ :=
    hsolve v g hv hg hweak
  refine ⟨hsw, hsf, hw, hf, hglobal, hcost, J, hj, hsup, hts, hm, hnorm, ?_⟩
  intro i φ hφ hp hsφ
  have hpair := htest (Metric.ball x₀ (3 * r)) Metric.isOpen_ball hOU hχO
    i φ hφ hp hsφ
  refine ⟨hpair, ?_⟩
  intro ψ j hψ hj'
  exact hpair.trans
    (other_cut_pairing (χ := ψ) (v := v) hj' φ hφ hp hψ).symm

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
          tsupport φ ⊆ Metric.ball x₀ (3 * r) →
          (∫ x, inner ℂ (φ x) (J i x)) =
            -(∫ x, inner ℂ (fderiv ℝ φ x (S4StereographicMetric.basis i)) (v x)) ∧
          ∀ (ψ : E4 → ℝ) (j : E4 → C4),
            EqOn ψ 1 (tsupport φ) → firstWeakJet (fun x => ψ x • v x) j i →
            (∫ x, inner ℂ (φ x) (J i x)) = ∫ x, inner ℂ (φ x) (j x) := one_centered_signed_chart_supplies_all_the_actual_buffered_inner_cuts

end KnotHolonomy.ProofExecution20261113.OriginalOneCenteredSignedChartSuppliesAllTheActualBufferedInnerCuts
