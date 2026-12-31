import KnotHolonomy.ProofExecution20261113.OriginalTheActualKnotPoleIsOneSmoothChartForTheWholeOpenCylinder
import Pro002Resume.OriginalEndInverseSmoothness

noncomputable section

open Set Function Filter Manifold
open scoped _root_.Topology Manifold ContDiff EuclideanSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open Pro002Resume.OriginalEndSmoothMap

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false

open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalTheActualKnotPoleIsOneSmoothChartForTheWholeOpenCylinder
open Pro002Resume.OriginalEndInverseSmoothness

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameUncutClockGivesTheActualSmoothInverseOnBothEnds

universe u

private theorem openRegion {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) :
    IsOpen (nativeEndRegion G e) := by
  have he : Topology.IsOpenEmbedding (ASDGeometry.openEndMap (d := disk) e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  exact (he.isOpenMap _
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))).preimage
      continuous_subtype_val

/-- The given time read determines the inverse on every point of the
physical region, even when no regularity is specified outside it. -/
theorem the_same_uncut_clock_gives_the_actual_smooth_inverse_on_both_ends :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
      (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := EndBase K e
    let T := ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let I := 𝓘(ℝ, F)
    let B := Y × T
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let Λ := fun p : B => (p.2.val, σ p.1)
    let D := Ioi (1 : ℝ) ×ˢ range σ
    let j := actualEndMap G e
    Injective σ ∧ IsOpen (range σ) ∧
    ContMDiff (𝓡 3) (𝓡 3) ∞ σ ∧
    ContMDiff Completion.ambientEndModel I ∞ Λ ∧
    ∃ τ : Model 3 → Y,
      LeftInverse τ σ ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ τ (range σ) ∧
      let κ := fun z : F =>
        (τ z.2, (⟨max 1 z.1, by
          change 0 < max (1 : ℝ) z.1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
      ContMDiffOn I Completion.ambientEndModel ∞ κ D ∧
      ContMDiffOn I (𝓡 4) ∞ (j ∘ κ) D ∧
      (∀ z ∈ D, Λ (κ z) = z) ∧
      (∀ p : B, 1 < p.2.val → κ (Λ p) = p) ∧
      let U := nativeEndRegion G e
      let r := fun q : NativeP S =>
        ((θ q).2, (⟨max 1 (θ q).1, by
          change 0 < max (1 : ℝ) (θ q).1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
      let ξ := Λ ∘ r
      let Φ := j ∘ κ
      IsOpen U ∧
      ContMDiffOn (𝓡 4) Completion.ambientEndModel ∞ r U ∧
      ContMDiffOn (𝓡 4) I ∞ ξ U ∧
      (∀ q ∈ U, ξ q = ((θ q).1, σ (θ q).2) ∧ ξ q ∈ D ∧ Φ (ξ q) = q) ∧
      (∀ z ∈ D, Φ z ∈ U ∧ ξ (Φ z) = z) ∧
      ∀ p : B, 1 < p.2.val → j p ∈ U ∧ r (j p) = p := by
  intro K disk ν omega S e c hc θ hθ G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Y T F I B σ Λ D j
  obtain ⟨hi, ho, hs, hΛ, τ, hleft, hτ, hκ, hΦ, hD, hB⟩ :=
    the_actual_knot_pole_is_one_smooth_chart_for_the_whole_open_cylinder G e
  refine ⟨hi, ho, hs, hΛ, τ, hleft, hτ, ?_⟩
  intro κ
  refine ⟨hκ, hΦ, hD, hB, ?_⟩
  intro U r ξ Φ
  have hU : IsOpen U := openRegion G e
  let liftTime : NativeEndTime → T := fun t =>
    ⟨t.val, by
      change (0 : ℝ) < t.val
      exact lt_trans zero_lt_one t.property⟩
  let liftEnd : NativeEndCylinder K e → B := fun x => (x.1, liftTime x.2)
  have htcont : Continuous liftTime :=
    continuous_subtype_val.subtype_mk _
  have hlcont : Continuous liftEnd :=
    continuous_fst.prodMk (htcont.comp continuous_snd)
  have hpoint : ∀ x, (c x).val = j (liftEnd x) := by
    intro x
    exact Subtype.ext (hc.1 x)
  have hread : ∀ x, r (c x).val = liftEnd x := by
    intro x
    apply Prod.ext
    · exact congrArg Prod.snd (hθ x)
    · apply Subtype.ext
      change max 1 (θ (c x).val).1 = x.2.val
      rw [hθ x]
      exact max_eq_right (show (1 : ℝ) < x.2.val from x.2.property).le
  have hpre : ∀ q ∈ U, ∃ x, (c x).val = q := by
    intro q hq
    exact ⟨c.symm ⟨q, hq⟩, congrArg Subtype.val (c.apply_symm_apply ⟨q, hq⟩)⟩
  have hcont : ContinuousOn r U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : U.domRestrict r = liftEnd ∘ c.symm := by
      funext q
      change r q.val = liftEnd (c.symm q)
      exact (congrArg (fun w : ↥U => r w.val) (c.apply_symm_apply q)).symm.trans
        (hread (c.symm q))
    rw [heq]
    exact hlcont.comp c.symm.continuous
  have hback : ∀ q ∈ U, j (r q) = q := by
    intro q hq
    obtain ⟨x, rfl⟩ := hpre q hq
    rw [hread x]
    exact (hpoint x).symm
  have hforward : ∀ p : B, 1 < p.2.val → j p ∈ U ∧ r (j p) = p := by
    intro p hp
    let x : NativeEndCylinder K e := (p.1, ⟨p.2.val, hp⟩)
    have hx : (c x).val = j p := hpoint x
    rw [← hx]
    exact ⟨(c x).property, hread x⟩
  have hr : ContMDiffOn (𝓡 4) Completion.ambientEndModel ∞ r U := by
    intro q hq
    have hnear : j ∘ r =ᶠ[𝓝 q] id :=
      Filter.eventually_of_mem (hU.mem_nhds hq) fun w hw => hback w hw
    have hcomp : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (j ∘ r) q :=
      contMDiffAt_id.congr_of_eventuallyEq hnear
    have hqcont : ContinuousAt r q := hcont.continuousAt (hU.mem_nhds hq)
    exact (actual_end_map_detects_smoothness_at (𝓡 4) G e r q hqcont hcomp).contMDiffWithinAt
  have hξ : ContMDiffOn (𝓡 4) I ∞ ξ U :=
    hΛ.comp_contMDiffOn hr
  refine ⟨hU, hr, hξ, ?_, ?_, hforward⟩
  · intro q hq
    have ht : (1 : ℝ) < (θ q).1 := by
      obtain ⟨x, hx⟩ := hpre q hq
      rw [← hx, hθ x]
      exact x.2.property
    have heq : ξ q = ((θ q).1, σ (θ q).2) :=
      Prod.ext (max_eq_right ht.le) rfl
    have hmem : ξ q ∈ D := by
      rw [heq]
      exact ⟨ht, mem_range_self _⟩
    have hrt : (1 : ℝ) < (r q).2.val := hmem.1
    refine ⟨heq, hmem, ?_⟩
    change j (κ (Λ (r q))) = q
    have hcancel : κ (Λ (r q)) = r q := hB (r q) hrt
    rw [hcancel]
    exact hback q hq
  · intro z hz
    have htime : (1 : ℝ) < (κ z).2.val := by
      have heq : (κ z).2.val = z.1 := congrArg Prod.fst (hD z hz)
      rw [heq]
      exact hz.1
    obtain ⟨hmem, hinv⟩ := hforward (κ z) htime
    refine ⟨hmem, ?_⟩
    change Λ (r (j (κ z))) = z
    rw [hinv]
    exact hD z hz

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
      (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := EndBase K e
    let T := ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let I := 𝓘(ℝ, F)
    let B := Y × T
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let Λ := fun p : B => (p.2.val, σ p.1)
    let D := Ioi (1 : ℝ) ×ˢ range σ
    let j := actualEndMap G e
    Injective σ ∧ IsOpen (range σ) ∧
    ContMDiff (𝓡 3) (𝓡 3) ∞ σ ∧
    ContMDiff Completion.ambientEndModel I ∞ Λ ∧
    ∃ τ : Model 3 → Y,
      LeftInverse τ σ ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ τ (range σ) ∧
      let κ := fun z : F =>
        (τ z.2, (⟨max 1 z.1, by
          change 0 < max (1 : ℝ) z.1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
      ContMDiffOn I Completion.ambientEndModel ∞ κ D ∧
      ContMDiffOn I (𝓡 4) ∞ (j ∘ κ) D ∧
      (∀ z ∈ D, Λ (κ z) = z) ∧
      (∀ p : B, 1 < p.2.val → κ (Λ p) = p) ∧
      let U := nativeEndRegion G e
      let r := fun q : NativeP S =>
        ((θ q).2, (⟨max 1 (θ q).1, by
          change 0 < max (1 : ℝ) (θ q).1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
      let ξ := Λ ∘ r
      let Φ := j ∘ κ
      IsOpen U ∧
      ContMDiffOn (𝓡 4) Completion.ambientEndModel ∞ r U ∧
      ContMDiffOn (𝓡 4) I ∞ ξ U ∧
      (∀ q ∈ U, ξ q = ((θ q).1, σ (θ q).2) ∧ ξ q ∈ D ∧ Φ (ξ q) = q) ∧
      (∀ z ∈ D, Φ z ∈ U ∧ ξ (Φ z) = z) ∧
      ∀ p : B, 1 < p.2.val → j p ∈ U ∧ r (j p) = p := the_same_uncut_clock_gives_the_actual_smooth_inverse_on_both_ends.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameUncutClockGivesTheActualSmoothInverseOnBothEnds
