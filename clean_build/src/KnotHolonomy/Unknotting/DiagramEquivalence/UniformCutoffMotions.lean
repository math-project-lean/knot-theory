import KnotHolonomy.Unknotting.DiagramEquivalence.CompactParametricMotion
import KnotHolonomy.Unknotting.DiagramEquivalence.TripleCutoffMotion

/-!
# One joint cutoff-inserting family for the complete fixed time interval

Both vertical units are genuinely jointly smooth and positive on an actual
open time strip. One spacetime chart and one compact-track flow extension
supply the actual family, joint inverse, and common compact support.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.UniformCutoffMotions
open PlanarMovieJets Reidemeister CompactParametricMotion

def timeBand : Set ℝ := Ioo (-(1/2) : ℝ) (1/2)
def cutoffInterval : Set ℝ := Icc (-(1/4) : ℝ) (1/4)

/-- Actual nonzero denominator on the outer source region of the RIII unit. -/
theorem riii_denominator_ne {τ x : ℝ} (hτ : |τ| < 1/2) (hx : 1 ≤ |x|) : x+τ ≠ 0 := by
  intro hz
  have he : x = -τ := by linarith
  rw [he,abs_neg] at hx
  linarith

/-- Genuine joint RIII smoothness on the larger OPEN time strip. -/
theorem riii_unit_contDiffAt {p : ℝ × ℝ} (ht : |p.1| < 1/2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => TripleCutoffMotion.cutoffUnit q.1 q.2) p := by
  by_cases hx : |p.2| < 1
  · have hn : ∀ᶠ q in 𝓝 p, |q.2| < 1 :=
      (isOpen_lt continuous_snd.abs continuous_const).mem_nhds hx
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hn] with q hq
    exact TripleCutoffMotion.cutoffUnit_one q.1 hq.le
  · exact contDiffAt_const.add
      ((contDiffAt_fst.mul ((cutoff_smooth.contDiffAt.comp p contDiffAt_snd).sub
        contDiffAt_const)).div (contDiffAt_snd.add contDiffAt_fst)
          (riii_denominator_ne ht (le_of_not_gt hx)))

theorem riii_unit_pos (τ x : ℝ) (ht : |τ| < 1/2) : 0 < TripleCutoffMotion.cutoffUnit τ x := by
  by_cases hx : |x| ≤ 1
  · rw [TripleCutoffMotion.cutoffUnit_one τ hx]
    norm_num
  · have hx' : 1 < |x| := lt_of_not_ge hx
    have hd := riii_denominator_ne ht hx'.le
    have hb : |τ*cutoff x| ≤ (1/2 : ℝ) := by
      rw [abs_mul,abs_of_nonneg (cutoff_nonneg x)]
      calc |τ| * cutoff x ≤ (1/2 : ℝ)*cutoff x := mul_le_mul_of_nonneg_right ht.le (cutoff_nonneg x)
           _ ≤ 1/2 := by nlinarith [cutoff_le_one x]
    obtain ⟨htlo,hthi⟩ := abs_lt.mp ht
    obtain ⟨hblo,hbhi⟩ := abs_le.mp hb
    rw [TripleCutoffMotion.cutoffUnit_eq_ratio hd]
    rcases lt_abs.mp hx' with hp | hn
    · apply div_pos <;> linarith
    · apply div_pos_of_neg_of_neg <;> linarith

/-- Genuine joint RII smoothness; the actual quotient is constant around
its possible poles, and smooth on the outer source region. -/
theorem rii_unit_contDiffAt {p : ℝ × ℝ} (ht : |p.1| < 1/2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => TangencyMoveLocalization.cutoffUnit q.1 q.2) p := by
  by_cases hx : |p.2| < 1
  · have hn : ∀ᶠ q in 𝓝 p, |q.2| < 1 :=
      (isOpen_lt continuous_snd.abs continuous_const).mem_nhds hx
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hn] with q hq
    exact TangencyMoveLocalization.cutoffUnit_one hq.le
  · have hx2 : (1 : ℝ) ≤ p.2^2 := by nlinarith [sq_abs p.2,le_of_not_gt hx]
    have hd : p.2^2-p.1 ≠ 0 := by
      have hp := (abs_lt.mp ht).2
      linarith
    exact contDiffAt_const.add
      ((contDiffAt_fst.mul (contDiffAt_const.sub (cutoff_smooth.contDiffAt.comp p contDiffAt_snd))).div
        ((contDiffAt_snd.pow 2).sub contDiffAt_fst) hd)

theorem rii_unit_pos (τ x : ℝ) (ht : |τ| < 1/2) : 0 < TangencyMoveLocalization.cutoffUnit τ x := by
  by_cases hx : |x| ≤ 1
  · rw [TangencyMoveLocalization.cutoffUnit_one hx]
    norm_num
  · have hx2 : (1 : ℝ) ≤ x^2 := by nlinarith [sq_abs x,lt_of_not_ge hx]
    have htup : τ < 1/2 := (abs_lt.mp ht).2
    have hd : 0 < x^2-τ := by linarith
    have hb : τ*cutoff x ≤ (1/2 : ℝ) := by
      calc τ*cutoff x ≤ (1/2 : ℝ)*cutoff x := mul_le_mul_of_nonneg_right htup.le (cutoff_nonneg x)
           _ ≤ 1/2 := by nlinarith [cutoff_le_one x]
    have hn : 0 < x^2-τ*cutoff x := by linarith
    have he : TangencyMoveLocalization.cutoffUnit τ x = (x^2-τ*cutoff x)/(x^2-τ) := by
      unfold TangencyMoveLocalization.cutoffUnit
      field_simp [hd.ne']
      ring
    rw [he]
    exact div_pos hn hd

/-- The actual joint vertical scaling in spacetime. -/
def verticalForward (v : ℝ × ℝ → ℝ) (p : ℝ × Plane) : ℝ × Plane :=
  (p.1,![p.2 0,v (p.1,p.2 0)*p.2 1])
def verticalInverse (v : ℝ × ℝ → ℝ) (p : ℝ × Plane) : ℝ × Plane :=
  (p.1,![p.2 0,p.2 1/v (p.1,p.2 0)])

theorem verticalWeight_contDiffOn (v : ℝ × ℝ → ℝ)
    (hv : ContDiffOn ℝ ∞ v (timeBand ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Plane => v (p.1,p.2 0)) (timeBand ×ˢ univ) := by
  have hm : ContDiff ℝ ∞ (fun p : ℝ × Plane => (p.1,p.2 0)) :=
    contDiff_fst.prodMk ((ContinuousLinearMap.proj 0 : Plane →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  exact hv.comp hm.contDiffOn (fun p hp => ⟨hp.1,mem_univ _⟩)

theorem verticalForward_contDiffOn (v : ℝ × ℝ → ℝ)
    (hv : ContDiffOn ℝ ∞ v (timeBand ×ˢ univ)) :
    ContDiffOn ℝ ∞ (verticalForward v) (timeBand ×ˢ univ) := by
  apply contDiffOn_fst.prodMk
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact ((ContinuousLinearMap.proj 0 : Plane →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
  · exact (verticalWeight_contDiffOn v hv).mul
      (((ContinuousLinearMap.proj 1 : Plane →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn)

theorem verticalInverse_contDiffOn (v : ℝ × ℝ → ℝ)
    (hv : ContDiffOn ℝ ∞ v (timeBand ×ˢ univ)) (hp : ∀ t ∈ timeBand, ∀ x, 0 < v (t,x)) :
    ContDiffOn ℝ ∞ (verticalInverse v) (timeBand ×ˢ univ) := by
  apply contDiffOn_fst.prodMk
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact ((ContinuousLinearMap.proj 0 : Plane →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
  · exact (((ContinuousLinearMap.proj 1 : Plane →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn).div
      (verticalWeight_contDiffOn v hv) (fun p hq => (hp p.1 hq.1 (p.2 0)).ne')

/-- A genuine open spacetime chart on an open strip containing the whole
fixed time interval; both actual directions are jointly smooth. -/
def verticalSpacetime (v : ℝ × ℝ → ℝ)
    (hv : ContDiffOn ℝ ∞ v (timeBand ×ˢ univ)) (hp : ∀ t ∈ timeBand, ∀ x, 0 < v (t,x)) :
    OpenPartialHomeomorph (ℝ × Plane) (ℝ × Plane) where
  toFun := verticalForward v
  invFun := verticalInverse v
  source := timeBand ×ˢ univ
  target := timeBand ×ˢ univ
  map_source' := fun p hq => ⟨hq.1,mem_univ _⟩
  map_target' := fun p hq => ⟨hq.1,mem_univ _⟩
  left_inv' := by
    intro p hq
    apply Prod.ext
    · rfl
    · ext i
      fin_cases i
      · rfl
      · change (v (p.1,p.2 0)*p.2 1)/v (p.1,p.2 0) = p.2 1
        exact mul_div_cancel_left₀ _ (hp p.1 hq.1 (p.2 0)).ne'
  right_inv' := by
    intro p hq
    apply Prod.ext
    · rfl
    · ext i
      fin_cases i
      · rfl
      · change v (p.1,p.2 0)*(p.2 1/v (p.1,p.2 0)) = p.2 1
        exact mul_div_cancel₀ _ (hp p.1 hq.1 (p.2 0)).ne'
  open_source := isOpen_Ioo.prod isOpen_univ
  open_target := isOpen_Ioo.prod isOpen_univ
  continuousOn_toFun := (verticalForward_contDiffOn v hv).continuousOn
  continuousOn_invFun := (verticalInverse_contDiffOn v hv hp).continuousOn

/-- One actual supported ambient family realizes the vertical unit on every
point of a prescribed compact set throughout the entire fixed interval. -/
theorem exists_uniform_vertical_motion (v : ℝ × ℝ → ℝ)
    (hv : ContDiffOn ℝ ∞ v (timeBand ×ˢ univ)) (hp : ∀ t ∈ timeBand, ∀ x, 0 < v (t,x))
    (hz : ∀ x, v (0,x) = 1) (K : Set Plane) (hK : IsCompact K) :
    ∃ (ρ : ℝ → Plane ≃ₘ[ℝ] Plane) (L : Set Plane),
      IsCompact L ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => ρ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => (ρ p.1).symm p.2) ∧
      (∀ x, ρ 0 x = x) ∧ (∀ t x, x ∉ L → ρ t x = x) ∧
      (∀ t ∈ cutoffInterval, ∀ z ∈ K, ρ t z = ![z 0,v (t,z 0)*z 1]) ∧
      ∀ t, ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane,
        (∀ s : unitInterval, ∀ x, x ∉ L → Φ (s,x) = x) ∧ ∀ x, Φ.final x = ρ t x := by
  let A := verticalSpacetime v hv hp
  have hsource : Icc (-(1/4) : ℝ) (1/4) ×ˢ K ⊆ A.source := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,mem_univ _⟩
  obtain ⟨ρ,L,hL,_,hs,hi,hzero,hfix,hmove,hpath⟩ := exists_compact_interval_motion A
    (verticalForward_contDiffOn v hv) (verticalInverse_contDiffOn v hv hp)
    (fun p _ => rfl) (-(1/4)) (1/4) (by constructor <;> norm_num) K hK hsource
    univ isOpen_univ (fun p _ => mem_univ _)
  refine ⟨ρ,L,hL,hs,hi,hzero,hfix,?_,hpath⟩
  intro t ht z hzk
  have hm := hmove t ht z hzk
  have hA0 : (A (0,z)).2 = z := by
    ext i
    fin_cases i <;> simp [A,verticalSpacetime,verticalForward,hz]
  rw [hA0] at hm
  exact hm


/-- Joint raw RII model map, including the complete fixed time interval. -/
theorem rii_uncut_joint (i : Fin 2) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => TangencyMoveLocalization.uncutModel p.1 i p.2) := by
  fin_cases i <;> apply contDiff_pi.mpr <;> intro j <;> fin_cases j <;>
    simp [TangencyMoveLocalization.uncutModel] <;> fun_prop

/-- Joint raw RIII model map, including the critical triple time. -/
theorem riii_uncut_joint (i : Fin 3) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => TripleCutoffMotion.uncutModel p.1 i p.2) := by
  fin_cases i <;> apply contDiff_pi.mpr <;> intro j <;> fin_cases j <;>
    simp [TripleCutoffMotion.uncutModel] <;> fun_prop

/-- One genuinely jointly smooth RII cutoff family on all closed model
attachment arcs and all fixed times, with one compact support and actual
identity-starting diffeotopies for every real-time endpoint. -/
theorem exists_uniform_rii_cutoff_motion :
    ∃ (ρ : ℝ → Plane ≃ₘ[ℝ] Plane) (L : Set Plane),
      IsCompact L ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => ρ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => (ρ p.1).symm p.2) ∧
      (∀ x, ρ 0 x = x) ∧ (∀ t x, x ∉ L → ρ t x = x) ∧
      (∀ τ ∈ cutoffInterval, ∀ (i : Fin 2) s, s ∈ Icc (-10 : ℝ) 10 →
        ρ τ (TangencyMoveLocalization.uncutModel τ i s) = riiTemplate τ i s) ∧
      ∀ t, ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane,
        (∀ s : unitInterval, ∀ x, x ∉ L → Φ (s,x) = x) ∧ ∀ x, Φ.final x = ρ t x := by
  let v : ℝ × ℝ → ℝ := fun p => TangencyMoveLocalization.cutoffUnit p.1 p.2
  have hv : ContDiffOn ℝ ∞ v (timeBand ×ˢ univ) :=
    fun p hp => (rii_unit_contDiffAt (abs_lt.mpr hp.1)).contDiffWithinAt
  have hp : ∀ t ∈ timeBand, ∀ x, 0 < v (t,x) :=
    fun t ht x => rii_unit_pos t x (abs_lt.mpr ht)
  have hz : ∀ x, v (0,x) = 1 := by intro x; simp [v,TangencyMoveLocalization.cutoffUnit]
  let B : Set (ℝ × ℝ) := cutoffInterval ×ˢ Icc (-10 : ℝ) 10
  let W : Fin 2 → ℝ × ℝ → Plane := fun i p => TangencyMoveLocalization.uncutModel p.1 i p.2
  let K : Set Plane := W 0 '' B ∪ W 1 '' B
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hK : IsCompact K := (hB.image (rii_uncut_joint 0).continuous).union
    (hB.image (rii_uncut_joint 1).continuous)
  obtain ⟨ρ,L,hL,hs,hi,hzero,hfix,hmove,hpath⟩ := exists_uniform_vertical_motion v hv hp hz K hK
  refine ⟨ρ,L,hL,hs,hi,hzero,hfix,?_,hpath⟩
  intro τ ht i s hs
  have hm : TangencyMoveLocalization.uncutModel τ i s ∈ K := by
    fin_cases i
    · exact Or.inl ⟨(τ,s),⟨ht,hs⟩,rfl⟩
    · exact Or.inr ⟨(τ,s),⟨ht,hs⟩,rfl⟩
  have he := hmove τ ht _ hm
  exact he.trans (TangencyMoveLocalization.cutoff_scale_model τ ht.2 i s)

/-- One genuinely jointly smooth RIII cutoff family on all three closed
model attachment arcs and all fixed times, with one compact support and
actual identity-starting diffeotopies for every real-time endpoint. -/
theorem exists_uniform_riii_cutoff_motion :
    ∃ (ρ : ℝ → Plane ≃ₘ[ℝ] Plane) (L : Set Plane),
      IsCompact L ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => ρ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => (ρ p.1).symm p.2) ∧
      (∀ x, ρ 0 x = x) ∧ (∀ t x, x ∉ L → ρ t x = x) ∧
      (∀ τ ∈ cutoffInterval, ∀ (i : Fin 3) s, s ∈ Icc (-10 : ℝ) 10 →
        ρ τ (TripleCutoffMotion.uncutModel τ i s) = riiiTemplate τ i s) ∧
      ∀ t, ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane,
        (∀ s : unitInterval, ∀ x, x ∉ L → Φ (s,x) = x) ∧ ∀ x, Φ.final x = ρ t x := by
  let v : ℝ × ℝ → ℝ := fun p => TripleCutoffMotion.cutoffUnit p.1 p.2
  have hv : ContDiffOn ℝ ∞ v (timeBand ×ˢ univ) :=
    fun p hp => (riii_unit_contDiffAt (abs_lt.mpr hp.1)).contDiffWithinAt
  have hp : ∀ t ∈ timeBand, ∀ x, 0 < v (t,x) :=
    fun t ht x => riii_unit_pos t x (abs_lt.mpr ht)
  have hz : ∀ x, v (0,x) = 1 := by intro x; simp [v,TripleCutoffMotion.cutoffUnit]
  let B : Set (ℝ × ℝ) := cutoffInterval ×ˢ Icc (-10 : ℝ) 10
  let W : Fin 3 → ℝ × ℝ → Plane := fun i p => TripleCutoffMotion.uncutModel p.1 i p.2
  let K : Set Plane := (W 0 '' B ∪ W 1 '' B) ∪ W 2 '' B
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hK : IsCompact K := ((hB.image (riii_uncut_joint 0).continuous).union
    (hB.image (riii_uncut_joint 1).continuous)).union (hB.image (riii_uncut_joint 2).continuous)
  obtain ⟨ρ,L,hL,hs,hi,hzero,hfix,hmove,hpath⟩ := exists_uniform_vertical_motion v hv hp hz K hK
  refine ⟨ρ,L,hL,hs,hi,hzero,hfix,?_,hpath⟩
  intro τ ht i s hs
  have hm : TripleCutoffMotion.uncutModel τ i s ∈ K := by
    fin_cases i
    · exact Or.inl (Or.inl ⟨(τ,s),⟨ht,hs⟩,rfl⟩)
    · exact Or.inl (Or.inr ⟨(τ,s),⟨ht,hs⟩,rfl⟩)
    · exact Or.inr ⟨(τ,s),⟨ht,hs⟩,rfl⟩
  have he := hmove τ ht _ hm
  exact he.trans (TripleCutoffMotion.cutoff_scale_model τ (abs_le.mpr ht) i s)
end KnotHolonomy.Unknotting.DiagramEquivalence.UniformCutoffMotions

