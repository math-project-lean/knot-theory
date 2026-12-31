import KnotHolonomy.Handoff20261011.TargetPushOffSeparation

/-! Uniform opposite-side separation of the actual SOURCE normal variation.
The proof uses actual ambient normal-form charts on the diagonal, the original
embedding off the diagonal, and compactness of the full carrier pair. No tube,
separation conclusion, or index hypothesis is supplied as input. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ContractRevision20261024.SourceOppositeSideSeparation
open KnotHolonomy.Geometry KnotHolonomy.Family
open DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Handoff20261011.TargetSeifertPairing
open KnotHolonomy.Handoff20261011.TargetPushOffSeparation
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOppositeSideSeparation.LAST.txt" "SOURCE_OPPOSITE_START_NOT_PASS")
  Lean.logInfo "SOURCE_OPPOSITE_START_NOT_PASS"

variable (m : ℕ) (hm : 0 < m)
local instance : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
local instance : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm
local instance : CompactSpace (PositiveCarrier m hm) := positiveCarrier_compactSpace m hm

/-- One actual defining coordinate, with the SAME sign on all nearby normal fibers. -/
theorem rawNormalOffset_local_signed_readout (p : PositiveCarrier m hm) :
    ∃ a : PositiveAtlasIndex m hm, ∃ c : ℝ, ∃ U ∈ 𝓝 p, ∃ δ : ℝ, 0 < δ ∧
      ∀ q ∈ U,
        c * chartNormalReadout m hm a 0 q = 0 ∧
        StrictMonoOn (fun t : ℝ => c * chartNormalReadout m hm a t q) (Ioo (-δ) δ) := by
  let a := positiveSelectedIndex m hm p
  have hp : (p : Space) ∈ positiveWorldOpen m hm a := positiveSelectedIndex_mem_worldOpen m hm p
  let c : ℝ := chartNormalSlope m hm a 0 p
  have hc : c ≠ 0 := by
    simpa only [c, chartNormalSlope, rawNormalOffset_zero] using
      ambientChart_normal_derivative_ne_zero m hm a p hp
  have hraw : ContinuousAt (fun z : ℝ × PositiveCarrier m hm => rawNormalOffset m hm z.1 z.2)
      (0, p) := (rawNormalOffset_joint_contMDiff m hm).continuous.continuousAt
  have hsource : ∀ᶠ z : ℝ × PositiveCarrier m hm in 𝓝 (0, p),
      rawNormalOffset m hm z.1 z.2 ∈ positiveWorldOpen m hm a := by
    apply hraw.eventually
    change positiveWorldOpen m hm a ∈ 𝓝 (rawNormalOffset m hm 0 p)
    rw [rawNormalOffset_zero]
    exact (positiveWorldOpen_isOpen m hm a).mem_nhds hp
  have hpos : ∀ᶠ z : ℝ × PositiveCarrier m hm in 𝓝 (0, p),
      0 < c * chartNormalSlope m hm a z.1 z.2 := by
    have hC : ContinuousAt (fun z : ℝ × PositiveCarrier m hm => c * chartNormalSlope m hm a z.1 z.2) (0, p) :=
      continuousAt_const.mul (chartNormalSlope_continuousAt_zero m hm a p hp)
    apply hC.eventually (eventually_gt_nhds _)
    exact mul_self_pos.mpr hc
  obtain ⟨A, hA, U, hU, hAU⟩ := mem_nhds_prod_iff.mp (hsource.and hpos)
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.mp hA
  refine ⟨a, c, U, hU, δ, hδ, ?_⟩
  intro q hq
  let D : Set ℝ := Ioo (-δ) δ
  have htime : ∀ t ∈ D, t ∈ A := by
    intro t ht
    apply hδA
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using (abs_lt.mpr ht : |t| < δ)
  have hwindow : ∀ t ∈ D,
      rawNormalOffset m hm t q ∈ positiveWorldOpen m hm a ∧
        0 < c * chartNormalSlope m hm a t q :=
    fun t ht => hAU (show (t, q) ∈ A ×ˢ U from ⟨htime t ht, hq⟩)
  let g : ℝ → ℝ := fun t => c * chartNormalReadout m hm a t q
  have hg : ∀ t ∈ D, HasDerivAt g (c * chartNormalSlope m hm a t q) t :=
    fun t ht => (chartNormalReadout_hasDerivAt m hm a t q (hwindow t ht).1).const_mul c
  have hmono : StrictMonoOn g D := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    intro t ht
    have htD : t ∈ D := interior_subset ht
    rw [(hg t htD).deriv]
    exact (hwindow t htD).2
  have hzero : (0 : ℝ) ∈ D := ⟨neg_neg_of_pos hδ, hδ⟩
  have hfirst0 : chartNormalReadout m hm a 0 q = 0 :=
    (((positiveAmbientChart_spec m hm a).2.2 _ (hwindow 0 hzero).1).mp
      (by simpa only [rawNormalOffset_zero] using q.property)).1
  exact ⟨by rw [hfirst0, mul_zero], hmono⟩

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOppositeSideSeparation.LAST.txt" "SOURCE_OPPOSITE_LOCAL_SIGNED_READOUT_NOT_PASS")
  Lean.logInfo "SOURCE_OPPOSITE_LOCAL_SIGNED_READOUT_NOT_PASS"

/-- The SAME chart readout separates any two nearby fibers on opposite sides. -/
theorem rawNormalOffset_diagonal_local_opposite (p : PositiveCarrier m hm) :
    ∃ U ∈ 𝓝 (p,p), ∃ δ : ℝ, 0 < δ ∧
      ∀ q ∈ U, ∀ s t : ℝ, |s| < δ → |t| < δ →
        0 ≤ s → t ≤ 0 → t < s →
          rawNormalOffset m hm s q.1 ≠ rawNormalOffset m hm t q.2 := by
  obtain ⟨a,c,U,hU,δ,hδ,hread⟩ := rawNormalOffset_local_signed_readout m hm p
  refine ⟨U ×ˢ U, prod_mem_nhds hU hU, δ, hδ, ?_⟩
  intro q hq s t hs ht hs0 ht0 hts heq
  have hp := hread q.1 hq.1
  have hq' := hread q.2 hq.2
  have hz : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ,hδ⟩
  have hsD : s ∈ Ioo (-δ) δ := abs_lt.mp hs
  have htD : t ∈ Ioo (-δ) δ := abs_lt.mp ht
  have hv : c * chartNormalReadout m hm a s q.1 =
      c * chartNormalReadout m hm a t q.2 := by
    unfold chartNormalReadout
    rw [heq]
  rcases lt_or_eq_of_le hs0 with hpos | hzS
  · have hleft := hp.2 hz hsD hpos
    have hright := hq'.2.monotoneOn htD hz ht0
    dsimp only at hleft
    rw [hp.1] at hleft
    rw [hq'.1] at hright
    exact (not_lt_of_ge hright) (hv ▸ hleft)
  · have hneg : t < 0 := by simpa only [← hzS] using hts
    have hright := hq'.2 htD hz hneg
    dsimp only at hright
    rw [hq'.1] at hright
    have hleft : c * chartNormalReadout m hm a s q.1 = 0 := by rw [← hzS]; exact hp.1
    rw [← hv,hleft] at hright
    exact (lt_irrefl (0 : ℝ)) hright

/-- Away from the diagonal, joint continuity and the original embedding suffice. -/
theorem rawNormalOffset_offDiagonal_local (p q : PositiveCarrier m hm) (hne : p ≠ q) :
    ∃ U ∈ 𝓝 (p,q), ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ U, ∀ s t : ℝ, |s| < δ → |t| < δ →
        rawNormalOffset m hm s y.1 ≠ rawNormalOffset m hm t y.2 := by
  let Z := (ℝ × ℝ) × (PositiveCarrier m hm × PositiveCarrier m hm)
  let f : Z → Space := fun z => rawNormalOffset m hm z.1.1 z.2.1
  let g : Z → Space := fun z => rawNormalOffset m hm z.1.2 z.2.2
  have hf : Continuous f := (rawNormalOffset_joint_contMDiff m hm).continuous.comp
    ((continuous_fst.fst).prodMk (continuous_snd.fst))
  have hg : Continuous g := (rawNormalOffset_joint_contMDiff m hm).continuous.comp
    ((continuous_fst.snd).prodMk (continuous_snd.snd))
  have hdist : 0 < dist (f ((0,0),(p,q))) (g ((0,0),(p,q))) := by
    simp only [f,g,rawNormalOffset_zero,dist_pos]
    exact fun h => hne (Subtype.ext h)
  have he : ∀ᶠ z : Z in 𝓝 ((0,0),(p,q)), f z ≠ g z := by
    have h := (hf.dist hg).continuousAt.eventually (eventually_gt_nhds hdist)
    filter_upwards [h] with z hz
    exact (dist_pos.mp hz)
  obtain ⟨A,hA,U,hU,hAU⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨A1,hA1,A2,hA2,hAA⟩ := mem_nhds_prod_iff.mp hA
  obtain ⟨d1,hd1,hd1A⟩ := Metric.mem_nhds_iff.mp hA1
  obtain ⟨d2,hd2,hd2A⟩ := Metric.mem_nhds_iff.mp hA2
  refine ⟨U,hU,min d1 d2,lt_min hd1 hd2,?_⟩
  intro y hy s t hs ht
  refine hAU (a := ((s,t),y)) ⟨hAA ⟨?_,?_⟩,hy⟩
  · apply hd1A
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using lt_of_lt_of_le hs (min_le_left d1 d2)
  · apply hd2A
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using lt_of_lt_of_le ht (min_le_right d1 d2)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOppositeSideSeparation.LAST.txt" "SOURCE_OPPOSITE_LOCAL_SEPARATION_NOT_PASS")
  Lean.logInfo "SOURCE_OPPOSITE_LOCAL_SEPARATION_NOT_PASS"

private theorem finite_positive_common_bound {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 < r i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ r i := by
  classical
  revert hr
  induction s using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨1, zero_lt_one, by simp⟩
  | @insert i s hi ih =>
      intro hr
      obtain ⟨δ,hδ,hδs⟩ := ih (fun j hj => hr j (Finset.mem_insert_of_mem hj))
      refine ⟨min (r i) δ,lt_min (hr i (Finset.mem_insert_self _ _)) hδ,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with hji | hjs
      · subst j; exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (hδs j hjs)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOppositeSideSeparation.LAST.txt" "SOURCE_OPPOSITE_UNIFORM_START_NOT_PASS")
  Lean.logInfo "SOURCE_OPPOSITE_UNIFORM_START_NOT_PASS"

/-- Uniform opposite-side separation on the ACTUAL whole compact carrier. -/
theorem rawNormalOffset_uniform_opposite_separation :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q : PositiveCarrier m hm, ∀ s t : ℝ,
      |s| < δ → |t| < δ → 0 ≤ s → t ≤ 0 → t < s →
        rawNormalOffset m hm s p ≠ rawNormalOffset m hm t q := by
  classical
  let C := PositiveCarrier m hm
  have hlocal : ∀ x : C × C, ∃ U ∈ 𝓝 x, ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ U, ∀ s t : ℝ, |s| < δ → |t| < δ →
        0 ≤ s → t ≤ 0 → t < s →
          rawNormalOffset m hm s y.1 ≠ rawNormalOffset m hm t y.2 := by
    rintro ⟨p,q⟩
    by_cases heq : p = q
    · subst q
      exact rawNormalOffset_diagonal_local_opposite m hm p
    · obtain ⟨U,hU,δ,hδ,h⟩ := rawNormalOffset_offDiagonal_local m hm p q heq
      exact ⟨U,hU,δ,hδ,fun y hy s t hs ht _ _ _ => h y hy s t hs ht⟩
  choose U hU r hr hP using hlocal
  obtain ⟨s,_,hcover⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => hU x)
  obtain ⟨δ,hδ,hδr⟩ := finite_positive_common_bound s r (fun x _ => hr x)
  refine ⟨δ,hδ,?_⟩
  intro p q u v hu hv hu0 hv0 huv
  obtain ⟨x,hxs,hy⟩ := mem_iUnion₂.mp (hcover (mem_univ (p,q)))
  exact hP x (p,q) hy u v (lt_of_lt_of_le hu (hδr x hxs))
    (lt_of_lt_of_le hv (hδr x hxs)) hu0 hv0 huv

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOppositeSideSeparation.LAST.txt" "SOURCE_OPPOSITE_SOURCE_EOF_NOT_PASS")
  Lean.logInfo "SOURCE_OPPOSITE_SOURCE_EOF_NOT_PASS"

end KnotHolonomy.ContractRevision20261024.SourceOppositeSideSeparation
