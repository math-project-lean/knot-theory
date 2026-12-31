import KnotHolonomy.ProofExecution20261113.OriginalDeletedAxisSignedWeakRowsExtendWithTheirExactAdjoint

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
open OriginalDeletedAxisSignedWeakRowsExtendWithTheirExactAdjoint
open private dx dx_smooth testAdj testAdj_smooth testAdj_compact
  integrable_pair adjoint_apply_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCompactCutGivesTheExactWeakSignedRowAcrossTheAxis

private abbrev Op := C4 →L[ℂ] C4
private abbrev Row := Fin 4 → E4 → Op
private abbrev Field := E4 → C4

private def boundedOnCut (A : Row) (H : E4 → Op) (χ : E4 → ℝ) (L : ℝ) : Prop :=
  ∀ x ∈ tsupport χ, ‖χ x‖ ≤ L ∧ ‖H x‖ ≤ L ∧
    ∀ i, ‖dx χ i x‖ ≤ L ∧ ‖A i x‖ ≤ L

private theorem common_bound {A : Row} {H : E4 → Op} {χ : E4 → ℝ}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hH : Continuous H)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ L : ℝ, 0 ≤ L ∧ boundedOnCut A H χ L := by
  let q := fun (i : Fin 4) (x : E4) => ‖dx χ i x‖ + ‖A i x‖
  let p := fun x => ‖χ x‖ + ‖H x‖ + ∑ i, q i x
  have hp : Continuous p :=
    (hχ.continuous.norm.add hH.norm).add (continuous_finsetSum _ fun i _ =>
      (dx_smooth hχ i).continuous.norm.add (hA i).continuous.norm)
  obtain ⟨R, hR⟩ := hc.bddAbove_image hp.continuousOn
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro x hx
  have hb : p x ≤ max R 0 := (hR ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hq (i : Fin 4) : 0 ≤ q i x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hs : 0 ≤ ∑ i, q i x := Finset.sum_nonneg fun i _ => hq i
  have ht : ‖χ x‖ + ‖H x‖ ≤ max R 0 := (le_add_of_nonneg_right hs).trans hb
  refine ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans ht,
    (le_add_of_nonneg_left (norm_nonneg _)).trans ht, ?_⟩
  intro i
  have hi : q i x ≤ ∑ j, q j x :=
    Finset.single_le_sum (f := fun j => q j x) (fun j _ => hq j) (Finset.mem_univ i)
  have hu : q i x ≤ max R 0 := hi.trans ((le_add_of_nonneg_left
    (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans hb)
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hu,
    (le_add_of_nonneg_left (norm_nonneg _)).trans hu⟩

private def source (A : Row) (H : E4 → Op) (χ : E4 → ℝ) (v g : Field) : Field :=
  fun x => χ x • (g x + H x (v x)) +
    ∑ i, dx χ i x • A i x (v x)

private theorem outside_cut {χ : E4 → ℝ} {x : E4} (hx : x ∉ tsupport χ) :
    χ x = 0 ∧ ∀ i, dx χ i x = 0 := by
  refine ⟨image_eq_zero_of_notMem_tsupport hx, fun i => ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => hx (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i) h)

private theorem cut_support (A : Row) (H : E4 → Op) (χ : E4 → ℝ) (v g : Field) :
    Function.support (fun x => χ x • v x) ⊆ tsupport χ ∧
    Function.support (source A H χ v g) ⊆ tsupport χ := by
  constructor
  · intro x hx
    by_contra hn
    exact hx (by simp [(outside_cut hn).1])
  · intro x hx
    by_contra hn
    obtain ⟨hz, hd⟩ := outside_cut hn
    exact hx (by simp [source, hz, hd])

private theorem source_measurable {A : Row} {H : E4 → Op} {χ : E4 → ℝ}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hH : Continuous H)
    (hχ : ContDiff ℝ ∞ χ) {v g : Field}
    (hv : MemLp v 2 volume) (hg : MemLp g 2 volume) :
    AEStronglyMeasurable (source A H χ v g) volume := by
  let F := fun p : E4 × C4 × C4 =>
    χ p.1 • (p.2.2 + H p.1 p.2.1) +
      ∑ i, dx χ i p.1 • A i p.1 p.2.1
  have hv' : Continuous (fun p : E4 × C4 × C4 => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hg' : Continuous (fun p : E4 × C4 × C4 => p.2.2) :=
    continuous_snd.comp continuous_snd
  have hF : Continuous F := by
    apply Continuous.add
    · exact (hχ.continuous.comp continuous_fst).smul
        (hg'.add ((hH.comp continuous_fst).clm_apply hv'))
    · apply continuous_finsetSum
      intro i _
      exact ((dx_smooth hχ i).continuous.comp continuous_fst).smul
        (((hA i).continuous.comp continuous_fst).clm_apply hv')
  exact hF.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk
    (hv.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))

private theorem source_bound {A : Row} {H : E4 → Op} {χ : E4 → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hb : boundedOnCut A H χ L) (v g : Field) (x : E4) :
    ‖source A H χ v g x‖ ≤ (1 + L + 5 * L ^ 2) * (‖g x‖ + ‖v x‖) := by
  by_cases hx : x ∈ tsupport χ
  · obtain ⟨hχ, hH, ha⟩ := hb x hx
    have op (M : Op) (hm : ‖M‖ ≤ L) : ‖M (v x)‖ ≤ L * ‖v x‖ :=
      (M.le_opNorm _).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
    have hmain : ‖χ x • (g x + H x (v x))‖ ≤ L * (‖g x‖ + L * ‖v x‖) := by
      rw [norm_smul]
      exact mul_le_mul hχ ((norm_add_le _ _).trans
        (add_le_add le_rfl (op _ hH))) (norm_nonneg _) hL
    have hi (i : Fin 4) : ‖dx χ i x • A i x (v x)‖ ≤ L * (L * ‖v x‖) := by
      rw [norm_smul]
      exact mul_le_mul (ha i).1 (op _ (ha i).2) (norm_nonneg _) hL
    have hs : ‖∑ i, dx χ i x • A i x (v x)‖ ≤ 4 * (L * (L * ‖v x‖)) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hi i).trans ?_)
      simp
    refine (norm_add_le _ _).trans ((add_le_add hmain hs).trans ?_)
    nlinarith [norm_nonneg (g x), norm_nonneg (v x), mul_nonneg hL (norm_nonneg (v x)),
      mul_nonneg (sq_nonneg L) (norm_nonneg (g x))]
  · have hz : source A H χ v g x = 0 :=
      not_ne_iff.mp fun h => hx ((cut_support A H χ v g).2 h)
    rw [hz, norm_zero]
    positivity

private theorem global_cost {A : Row} {H : E4 → Op} {χ : E4 → ℝ}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hH : Continuous H) (hχ : ContDiff ℝ ∞ χ)
    {L : ℝ} (hL : 0 ≤ L) (hb : boundedOnCut A H χ L)
    {v g : Field} (hv : MemLp v 2 volume) (hg : MemLp g 2 volume) :
    MemLp (fun x => χ x • v x) 2 volume ∧ MemLp (source A H χ v g) 2 volume ∧
    (eLpNorm (source A H χ v g) 2 volume).toReal ≤ (1 + L + 5 * L ^ 2) *
      ((eLpNorm g 2 volume).toReal + (eLpNorm v 2 volume).toReal) := by
  have hw : MemLp (fun x => χ x • v x) 2 volume := by
    refine hv.of_le_mul (c := L)
      (hχ.continuous.aestronglyMeasurable.smul hv.aestronglyMeasurable) ?_
    apply Eventually.of_forall
    intro x
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases hx : x ∈ tsupport χ
    · exact (hb x hx).1
    · rw [(outside_cut hx).1, norm_zero]
      exact hL
  let p : E4 → ℝ := (fun x => ‖g x‖) + (fun x => ‖v x‖)
  let C := 1 + L + 5 * L ^ 2
  have hC : 0 ≤ C := by unfold C; positivity
  have hp : MemLp p 2 volume := hg.norm.add hv.norm
  have hs := source_measurable hA hH hχ hv hg
  have hle : ∀ᵐ x ∂volume, ‖source A H χ v g x‖ ≤ C * ‖p x‖ := by
    apply Eventually.of_forall
    intro x
    simp only [p, Pi.add_apply, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact source_bound hL hb v g x
  refine ⟨hw, hp.of_le_mul hs hle, ?_⟩
  have hmul := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hs hle 2)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hmul
  refine hmul.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hadd : eLpNorm p 2 volume ≤ eLpNorm g 2 volume + eLpNorm v 2 volume := by
    rw [← eLpNorm_norm g hg.aestronglyMeasurable, ← eLpNorm_norm v hv.aestronglyMeasurable]
    exact eLpNorm_add_le (by norm_num)
  rw [← ENNReal.toReal_add hg.eLpNorm_ne_top hv.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hg.eLpNorm_ne_top, hv.eLpNorm_ne_top⟩) hadd

private theorem local_cost {A : Row} {H : E4 → Op} {χ : E4 → ℝ}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hH : Continuous H) (hχ : ContDiff ℝ ∞ χ)
    {L : ℝ} (hL : 0 ≤ L) (hb : boundedOnCut A H χ L)
    {U : Set E4} (hU : IsOpen U) (hsub : tsupport χ ⊆ U)
    {v g : Field} (hv : MemLp v 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    MemLp (fun x => χ x • v x) 2 volume ∧ MemLp (source A H χ v g) 2 volume ∧
    (eLpNorm (source A H χ v g) 2 volume).toReal ≤ (1 + L + 5 * L ^ 2) *
      ((eLpNorm g 2 (volume.restrict U)).toReal +
        (eLpNorm v 2 (volume.restrict U)).toReal) := by
  have hw : (fun x => χ x • U.indicator v x) = (fun x => χ x • v x) := by
    funext x
    by_cases hx : x ∈ U
    · simp [hx]
    · simp [(outside_cut (mt (@hsub x) hx)).1]
  have hf : source A H χ (U.indicator v) (U.indicator g) = source A H χ v g := by
    funext x
    by_cases hx : x ∈ U
    · simp [source, hx]
    · obtain ⟨hz, hd⟩ := outside_cut (mt (@hsub x) hx)
      simp [source, hz, hd]
  have h := global_cost hA hH hχ hL hb
    ((memLp_indicator_iff_restrict hU.measurableSet).mpr hv)
    ((memLp_indicator_iff_restrict hU.measurableSet).mpr hg)
  rw [hw, hf, eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet] at h
  exact h

private theorem move_real (r : ℝ) (u z : C4) :
    inner ℂ (r • u) z = inner ℂ u (r • z) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left, inner_smul_real_right]

private theorem adjoint_product {A : Row} {χ : E4 → ℝ} {φ : Field}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hχ : ContDiff ℝ ∞ χ)
    (hφ : ContDiff ℝ ∞ φ) (x : E4) :
    testAdj A (fun _ => 0) (fun y => χ y • φ y) x =
      χ x • testAdj A (fun _ => 0) φ x -
        ∑ i, dx χ i x • (A i x).adjoint (φ x) := by
  have hi (i : Fin 4) :
      dx (fun y => (A i y).adjoint (χ y • φ y)) i x =
      χ x • dx (fun y => (A i y).adjoint (φ y)) i x +
        dx χ i x • (A i x).adjoint (φ x) := by
    have he : (fun y => (A i y).adjoint (χ y • φ y)) =
        (fun y => χ y • (A i y).adjoint (φ y)) := by
      funext y
      rw [ContinuousLinearMap.map_smul_of_tower]
    rw [he]
    unfold dx
    rw [fderiv_fun_smul (hχ.differentiable (by simp) x)
      ((adjoint_apply_smooth (hA i) hφ).differentiable (by simp) x)]
    rfl
  simp only [testAdj, hi, Finset.sum_add_distrib, ← Finset.smul_sum,
    map_zero, zero_apply, add_zero, smul_neg]
  abel

private theorem pointwise_balance {A : Row} {χ : E4 → ℝ} {φ : Field}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hχ : ContDiff ℝ ∞ χ)
    (hφ : ContDiff ℝ ∞ φ) (H : E4 → Op) (v g : Field) (x : E4) :
    inner ℂ (φ x) (source A H χ v g x) -
      inner ℂ (testAdj A (fun _ => 0) φ x) (χ x • v x) =
    inner ℂ (χ x • φ x) (g x + H x (v x)) -
      inner ℂ (testAdj A (fun _ => 0) (fun y => χ y • φ y) x) (v x) := by
  have hterm (i : Fin 4) :
      inner ℂ (dx χ i x • (A i x).adjoint (φ x)) (v x) =
      inner ℂ (φ x) (dx χ i x • A i x (v x)) := by
    rw [move_real, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.map_smul_of_tower]
  rw [adjoint_product hA hχ hφ, inner_sub_left, sum_inner]
  unfold source
  rw [inner_add_right, inner_sum]
  simp only [hterm, move_real]
  abel

private theorem cut_tests {U Z : Set E4} {A : Row} {χ : E4 → ℝ}
    {H : E4 → Op} {v g : Field}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hsub : tsupport χ ⊆ U)
    (hw : MemLp (fun x => χ x • v x) 2 volume) (hf : MemLp (source A H χ v g) 2 volume)
    (hrow : ∀ φ : E4 → C4, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U \ Z →
      let adj := fun x : E4 =>
        -(∑ i : Fin 4, fderiv ℝ (fun y => (A i y).adjoint (φ y)) x
          (S4StereographicMetric.basis i)) + (0 : C4 →L[ℂ] C4).adjoint (φ x)
      Integrable (fun x => inner ℂ (φ x) (g x + H x (v x))) ∧
      Integrable (fun x => inner ℂ (adj x) (v x)) ∧
      (∫ x, inner ℂ (φ x) (g x + H x (v x))) = ∫ x, inner ℂ (adj x) (v x))
    (φ : Field) (hφ : ContDiff ℝ ∞ φ) (hp : HasCompactSupport φ)
    (hs : tsupport φ ⊆ univ \ Z) :
    Integrable (fun x => inner ℂ (φ x) (source A H χ v g x)) ∧
    Integrable (fun x => inner ℂ (testAdj A (fun _ => 0) φ x) (χ x • v x)) ∧
    (∫ x, inner ℂ (φ x) (source A H χ v g x)) =
      ∫ x, inner ℂ (testAdj A (fun _ => 0) φ x) (χ x • v x) := by
  let ψ := fun x => χ x • φ x
  have hcψ : HasCompactSupport ψ :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left χ φ)
  have hsψ : tsupport ψ ⊆ U \ Z := fun _ hx =>
    ⟨hsub (tsupport_smul_subset_left χ φ hx), (hs (tsupport_smul_subset_right χ φ hx)).2⟩
  obtain ⟨hi, hj, he⟩ := hrow ψ (hχ.smul hφ) hcψ hsψ
  have h1 := integrable_pair (hφ.continuous.memLp_of_hasCompactSupport hp) hf
  have h2 := integrable_pair
    ((testAdj_smooth hA (B := fun _ => 0) contDiff_const hφ).continuous.memLp_of_hasCompactSupport
      (testAdj_compact A (fun _ => 0) hp)) hw
  refine ⟨h1, h2, sub_eq_zero.mp ?_⟩
  rw [← integral_sub h1 h2]
  have hzero := sub_eq_zero.mpr he
  rw [← integral_sub hi hj] at hzero
  refine Eq.trans (integral_congr_ae ?_) hzero
  exact Eventually.of_forall (pointwise_balance hA hχ hφ H v g)

theorem one_compact_cut_gives_the_exact_weak_signed_row_across_the_axis :
∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (H : E4 → C4 →L[ℂ] C4) (χ : E4 → ℝ),
    IsOpen U → (∀ i, ContDiff ℝ ∞ (A i)) → Continuous H →
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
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
      (eLpNorm v 2 (volume.restrict U)).toReal) := by
  intro split normal Z U A H χ hU hA hH hχ hc hsub bounds
  refine ⟨common_bound hA hH hχ hc, ?_⟩
  intro L hL hb
  refine ⟨1 + L + 5 * L ^ 2, by positivity, rfl, ?_⟩
  intro v g hv hg hrow w f
  obtain ⟨hw, hf, hcost⟩ := local_cost hA hH hχ hL hb hU hsub hv hg
  obtain ⟨hsw, hsf⟩ := cut_support A H χ v g
  refine ⟨hsw, hsf, hw, hf, ?_, hcost⟩
  exact (deleted_axis_signed_weak_rows_extend_with_their_exact_adjoint
    split A (fun _ => 0) hA continuous_const w f hw hf
    (cut_tests (Z := Z) hA hχ hc hsub hw hf hrow)).2.2.2

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (A : Fin 4 → E4 → C4 →L[ℂ] C4)
    (H : E4 → C4 →L[ℂ] C4) (χ : E4 → ℝ),
    IsOpen U → (∀ i, ContDiff ℝ ∞ (A i)) → Continuous H →
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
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
      (eLpNorm v 2 (volume.restrict U)).toReal) := one_compact_cut_gives_the_exact_weak_signed_row_across_the_axis

end KnotHolonomy.ProofExecution20261113.OriginalOneCompactCutGivesTheExactWeakSignedRowAcrossTheAxis
