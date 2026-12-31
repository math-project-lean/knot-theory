import KnotHolonomy.Geometry.ImmersedDiskFiniteness
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 650000

open Set Function Filter Topology
open scoped ContDiff
open KnotHolonomy.Unknotting.KnotType (Representative)
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.ImmersedDiskFiniteness
open KnotHolonomy.Topology.CompactDoublePoints (orderedDoublePairs)

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffLocalizesAtItsActualCrossings

variable {K : Representative}

/-- The total derivative uses the existing time velocity and the derivative of
the literal time-zero map. No two-variable injectivity is part of the input. -/
private theorem jointDerivative_injective (d : ImmersedDisk K)
    (G : ℝ → E2 → E4) (hzero : G 0 = d.map) (y : E2) (hy : y ∈ closedD2)
    (hs : ContDiffAt ℝ ∞ (fun z : ℝ × E2 => G z.1 z.2) (0,y))
    (hv : ∃ w : E4, HasDerivAt (fun t => G t y) w 0 ∧
      w ∉ LinearMap.range (fderiv ℝ d.map y).toLinearMap) :
    Injective (fderiv ℝ (fun z : ℝ × E2 => G z.1 z.2) (0,y)) := by
  let A := fderiv ℝ (fun z : ℝ × E2 => G z.1 z.2) (0,y)
  have hA : HasFDerivAt (fun z : ℝ × E2 => G z.1 z.2) A (0,y) :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hspace : ∀ u : E2, A (0,u) = fderiv ℝ d.map y u := by
    intro u
    have hc := hA.comp y (hasFDerivAt_prodMk_right (0 : ℝ) y)
    change HasFDerivAt (G 0) _ y at hc
    rw [hzero] at hc
    exact congrArg (fun f : E2 →L[ℝ] E4 => f u) hc.fderiv.symm
  obtain ⟨w, hw, hnot⟩ := hv
  have htime : A (1,0) = w := by
    have hi : HasDerivAt (fun t : ℝ => (t,y)) (1,0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y)
    have hh := HasFDerivAt.comp_hasDerivAt (l := fun z : ℝ × E2 => G z.1 z.2)
      (l' := A) (f := fun t : ℝ => (t,y)) 0 hA hi
    change HasDerivAt (fun t => G t y) (A (1,0)) 0 at hh
    exact hh.unique hw
  have hsplit (s : ℝ) (u : E2) : A (s,u) = s • w + fderiv ℝ d.map y u := by
    have hpair : (s,u) = s • ((1 : ℝ),(0 : E2)) + ((0 : ℝ),u) := by simp
    rw [← hspace, ← htime, ← map_smul, ← map_add, ← hpair]
  apply (injective_iff_map_eq_zero A).2
  rintro ⟨s,u⟩ hk
  change A (s,u) = 0 at hk
  have hs0 : s = 0 := by
    by_contra hne
    have heq : s • w = fderiv ℝ d.map y (-u) := by
      rw [hsplit, add_eq_zero_iff_eq_neg, ← map_neg] at hk
      exact hk
    apply hnot
    refine ⟨s⁻¹ • (-u), ?_⟩
    change fderiv ℝ d.map y (s⁻¹ • (-u)) = w
    rw [map_smul, ← heq, smul_smul, inv_mul_cancel₀ hne, one_smul]
  subst s
  have hu : u = 0 := d.regular y hy (by
    rw [hspace] at hk
    simpa only [map_zero] using hk)
  subst u
  rfl

private theorem open_joint_injective (d : ImmersedDisk K)
    (G : ℝ → E2 → E4) (hzero : G 0 = d.map) (y : E2) (hy : y ∈ closedD2)
    (hs : ContDiffAt ℝ ∞ (fun z : ℝ × E2 => G z.1 z.2) (0,y))
    (hv : ∃ w : E4, HasDerivAt (fun t => G t y) w 0 ∧
      w ∉ LinearMap.range (fderiv ℝ d.map y).toLinearMap) :
    ∃ U : Set (ℝ × E2), IsOpen U ∧ (0,y) ∈ U ∧
      InjOn (fun z : ℝ × E2 => G z.1 z.2) U :=
  exists_open_injOn_of_hasStrictFDerivAt (hs.hasStrictFDerivAt (by simp))
    (jointDerivative_injective d G hzero y hy hs hv)

private theorem compact_pairs : IsCompact (closedD2 ×ˢ closedD2) :=
  closedD2_isCompact.prod closedD2_isCompact

/-- Neighborhoods of each diagonal center and the compact product are used on
the two free parameters (time, separation). Off the diagonal the separation
condition itself is eventually impossible. -/
private theorem uniform_near_diagonal (d : ImmersedDisk K)
    (G : ℝ → E2 → E4) (hzero : G 0 = d.map)
    (hlocal : ∀ y ∈ closedD2, ∃ U : Set (ℝ × E2), IsOpen U ∧ (0,y) ∈ U ∧
      InjOn (fun z : ℝ × E2 => G z.1 z.2) U) :
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t : ℝ, 0 < t → t < ε →
      ∀ y ∈ closedD2, ∀ z ∈ closedD2, dist y z < δ → d.map y ≠ G t z := by
  let P : (ℝ × ℝ) → (E2 × E2) → Prop := fun a p =>
    0 < a.1 → dist p.1 p.2 < a.2 → d.map p.1 ≠ G a.1 p.2
  have he : ∀ᶠ a in 𝓝 ((0 : ℝ),(0 : ℝ)), ∀ p ∈ closedD2 ×ˢ closedD2, P a p := by
    apply compact_pairs.eventually_forall_of_forall_eventually (P := P)
    rintro ⟨y,z⟩ hp
    by_cases h : y = z
    · subst z
      obtain ⟨U,hU,hy,hInj⟩ := hlocal y hp.1
      have hL : ∀ᶠ a : (ℝ × ℝ) × (E2 × E2) in 𝓝 ((0,0),(y,y)),
          ((0 : ℝ),a.2.1) ∈ U :=
        ((continuous_const.prodMk (continuous_fst.comp continuous_snd)).continuousAt :
          ContinuousAt (fun a : (ℝ × ℝ) × (E2 × E2) => ((0 : ℝ),a.2.1))
            ((0,0),(y,y))).eventually (hU.mem_nhds hy)
      have hR : ∀ᶠ a : (ℝ × ℝ) × (E2 × E2) in 𝓝 ((0,0),(y,y)),
          (a.1.1,a.2.2) ∈ U :=
        (((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.comp continuous_snd)).continuousAt :
          ContinuousAt (fun a : (ℝ × ℝ) × (E2 × E2) => (a.1.1,a.2.2))
            ((0,0),(y,y))).eventually (hU.mem_nhds hy)
      filter_upwards [hL,hR] with a ha hb ht _ heq
      have heq' : G 0 a.2.1 = G a.1.1 a.2.2 := by simpa only [hzero] using heq
      exact ht.ne' (congrArg Prod.fst (hInj ha hb heq')).symm
    · have hdist : Continuous (fun a : (ℝ × ℝ) × (E2 × E2) =>
          dist a.2.1 a.2.2) :=
        (continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd)
      have hδ : Continuous (fun a : (ℝ × ℝ) × (E2 × E2) => a.1.2) :=
        continuous_snd.comp continuous_fst
      have hgap : ∀ᶠ a : (ℝ × ℝ) × (E2 × E2) in 𝓝 ((0,0),(y,z)),
          a.1.2 < dist a.2.1 a.2.2 :=
        hδ.continuousAt.eventually_lt hdist.continuousAt (dist_pos.mpr h)
      filter_upwards [hgap] with a ha _ hlt
      exact False.elim (lt_asymm ha hlt)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r,hr,r/2,half_pos hr,?_⟩
  intro t ht htr y hy z hz hsep
  have hm : (t,r/2) ∈ Metric.ball ((0 : ℝ),(0 : ℝ)) r := by
    rw [Metric.mem_ball,Prod.dist_eq, max_lt_iff,Real.dist_eq,Real.dist_eq,
      sub_zero,sub_zero, abs_of_pos ht, abs_of_pos (half_pos hr)]
    exact ⟨htr,half_lt_self hr⟩
  exact hball hm (y,z) ⟨hy,hz⟩ ht hsep

private theorem localize (d : ImmersedDisk K)
    (G : ℝ → E2 → E4) (hzero : G 0 = d.map)
    (hG : ∀ y ∈ closedD2, ContDiffAt ℝ ∞ (fun z : ℝ × E2 => G z.1 z.2) (0,y))
    (δ : ℝ) (hδ : 0 < δ) (U : Set (E2 × E2)) (hU : IsOpen U)
    (hcover : ∀ p ∈ orderedDoublePairs (closedDiskMap d.map), closedPairCoe p ∈ U) :
    ∃ ε > (0 : ℝ), ∀ t : ℝ, 0 < t → t < ε →
      ∀ y ∈ closedD2, ∀ z ∈ closedD2, δ ≤ dist y z →
        d.map y = G t z → (y,z) ∈ U := by
  let P : ℝ → (E2 × E2) → Prop := fun t p =>
    δ ≤ dist p.1 p.2 → d.map p.1 = G t p.2 → p ∈ U
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ closedD2 ×ˢ closedD2, P t p := by
    apply compact_pairs.eventually_forall_of_forall_eventually (P := P)
    rintro ⟨y,z⟩ hp
    by_cases hsep : dist y z < δ
    · have hcont : Continuous (fun a : ℝ × (E2 × E2) => dist a.2.1 a.2.2) :=
        (continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd)
      have hn : ∀ᶠ a : ℝ × (E2 × E2) in 𝓝 (0,(y,z)), dist a.2.1 a.2.2 < δ :=
        hcont.continuousAt.eventually_lt continuousAt_const hsep
      filter_upwards [hn] with a ha hge _
      exact (not_lt_of_ge hge ha).elim
    · by_cases heq : d.map y = d.map z
      · have hpU : (y,z) ∈ U := by
          let q : ClosedDisk × ClosedDisk := (⟨y,hp.1⟩,⟨z,hp.2⟩)
          have hq : q ∈ orderedDoublePairs (closedDiskMap d.map) := by
            refine ⟨?_,heq⟩
            intro hab
            have hyz : y = z := congrArg Subtype.val hab
            exact hsep (by rw [hyz,dist_self]; exact hδ)
          exact hcover q hq
        have hn := (continuous_snd.continuousAt :
          ContinuousAt (fun a : ℝ × (E2 × E2) => a.2) (0,(y,z))).eventually
            (hU.mem_nhds hpU)
        filter_upwards [hn] with a ha _ _
        exact ha
      · have hL : ContinuousAt (fun a : ℝ × (E2 × E2) => d.map a.2.1) (0,(y,z)) :=
          d.smooth.continuous.continuousAt.comp
            ((continuous_fst.comp continuous_snd).continuousAt)
        have hInp : ContinuousAt (fun a : ℝ × (E2 × E2) => (a.1,a.2.2)) (0,(y,z)) :=
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
        have hOuter : ContinuousAt (fun a : ℝ × E2 => G a.1 a.2) (0,z) :=
          (hG z hp.2).continuousAt
        have hR : ContinuousAt (fun a : ℝ × (E2 × E2) => G a.1 a.2.2) (0,(y,z)) :=
          ContinuousAt.comp (f := fun a : ℝ × (E2 × E2) => (a.1,a.2.2))
            (g := fun a : ℝ × E2 => G a.1 a.2) (x := (0,(y,z))) hOuter hInp
        have hdiff : ContinuousAt (fun a : ℝ × (E2 × E2) =>
            d.map a.2.1 - G a.1 a.2.2) (0,(y,z)) := hL.sub hR
        have hAt : d.map y - G 0 z ≠ 0 := sub_ne_zero.mpr (by simpa only [hzero] using heq)
        have hn : ∀ᶠ a : ℝ × (E2 × E2) in 𝓝 (0,(y,z)), d.map a.2.1 - G a.1 a.2.2 ≠ 0 :=
          hdiff.eventually_ne hAt
        filter_upwards [hn] with a ha _ hEq
        exact (ha (sub_eq_zero.mpr hEq)).elim
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ε,hε,?_⟩
  intro t ht htε y hy z hz hsep heq
  have hm : t ∈ Metric.ball (0 : ℝ) ε := by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
  exact hball hm (y,z) ⟨hy,hz⟩ hsep heq

/-- The zero-time ordered locus is finite, and the same family has no
near-diagonal collisions at sufficiently small positive time. Every open
ambient neighborhood of the exact ordered locus then contains all collisions
for a small enough positive time. No additional map or choice of disk enters. -/
theorem the_same_normal_push_off_collisions_localize
    (d : ImmersedDisk K) (G : ℝ → E2 → E4) (_hzero : G 0 = d.map)
    (_hG : ∀ y ∈ closedD2, ContDiffAt ℝ ∞ (fun z : ℝ × E2 => G z.1 z.2) (0,y))
    (_hvelocity : ∀ y ∈ closedD2, ∃ w : E4, HasDerivAt (fun t => G t y) w 0 ∧
      w ∉ LinearMap.range (fderiv ℝ d.map y).toLinearMap) :
    (orderedDoublePairs (closedDiskMap d.map)).Finite ∧
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      (∀ t : ℝ, 0 < t → t < ε → ∀ y ∈ closedD2, ∀ z ∈ closedD2,
        dist y z < δ → d.map y ≠ G t z) ∧
      ∀ U : Set (E2 × E2), IsOpen U →
        (∀ p ∈ orderedDoublePairs (closedDiskMap d.map), closedPairCoe p ∈ U) →
        ∃ η > (0 : ℝ), η ≤ ε ∧ ∀ t : ℝ, 0 < t → t < η →
          ∀ y ∈ closedD2, ∀ z ∈ closedD2, d.map y = G t z → (y,z) ∈ U := by
  have hfinite := orderedDoublePairs_closedDiskMap_finite K d.map d.smooth d.regular
    d.boundary_eq d.interior_mem d.transverse
  obtain ⟨ε,hε,δ,hδ,hex⟩ := uniform_near_diagonal d G _hzero
    (fun y hy => open_joint_injective d G _hzero y hy (_hG y hy) (_hvelocity y hy))
  refine ⟨hfinite,ε,hε,δ,hδ,hex,?_⟩
  intro U hU hcover
  obtain ⟨η,hη,hLoc⟩ := localize d G _hzero _hG δ hδ U hU hcover
  refine ⟨min ε η,lt_min hε hη,min_le_left _ _,?_⟩
  intro t ht htη y hy z hz heq
  exact hLoc t ht (htη.trans_le (min_le_right _ _)) y hy z hz
    (le_of_not_gt (fun h => hex t ht (htη.trans_le (min_le_left _ _)) y hy z hz h heq)) heq

end KnotHolonomy.ProofExecution20261113.OriginalDiskPushOffLocalizesAtItsActualCrossings

