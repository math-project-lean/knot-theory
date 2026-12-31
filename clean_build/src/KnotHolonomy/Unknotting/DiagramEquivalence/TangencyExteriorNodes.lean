import KnotHolonomy.Unknotting.DiagramEquivalence.CriticalFibreIsolation
import KnotHolonomy.Unknotting.DiagramEquivalence.ExteriorCrossingTracking
import KnotHolonomy.Unknotting.DiagramEquivalence.TangencyNormalizedMotion

/-!
# Actual exterior crossing labels around a coherent RII tangency

The critical tangent pair is excluded from a constructed compact source
exterior. Actual generic separation proves regularity, transversality and
absence of triple fibres on that exterior. The genuine IFT constructs finite
labels and their node paths. Fixed coarse source windows and the actual raw
quadratic equation classify every nearby double pair, including the annulus.
Supported source extension and shared exterior freezing remain later work.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TangencyExteriorNodes
open PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation PlanarMovieFiniteness
open CriticalFibreIsolation ExteriorCrossingTracking TangencyBranchNormalForm
open TangencyMoveLocalization TangencySourceArcs CommonTangencyCoordinates TangencyNormalizedMotion UniformCutoffMotions

local instance : DecidableEq Circle := Classical.decEq Circle

/-- The actual unordered two-source support of the given angular tangency. -/
def anglePairSupport (x : AngleConfig 2) : Finset Circle :=
  {Circle.exp (x.2 0),Circle.exp (x.2 1)}

/-- The actual angular zero test gives the actual geometric tangency event. -/
theorem anglePairEvent {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (x : AngleConfig 2) (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0) :
    TangencyEvent H a x.1 (anglePairSupport x) := by
  have hpq : Circle.exp (x.2 0) ≠ Circle.exp (x.2 1) :=
    fun he => (by norm_num : (0 : Fin 2) ≠ 1) (hx.2 he)
  have hc : planeFamily H a x.1 (Circle.exp (x.2 0)) =
      planeFamily H a x.1 (Circle.exp (x.2 1)) := by
    apply sub_eq_zero.mp
    have hh := congrArg Prod.fst hz
    change planeJet H 0 (a,(x.1,x.2 0))-planeJet H 0 (a,(x.1,x.2 1)) = 0 at hh
    simpa only [planeJet_zero] using hh
  have hd : detPlane (circleVelocity H a x.1 (Circle.exp (x.2 0)))
      (circleVelocity H a x.1 (Circle.exp (x.2 1))) = 0 := by
    rw [circleVelocity_exp hH a x.1 (x.2 0),circleVelocity_exp hH a x.1 (x.2 1)]
    have hh := congrArg Prod.snd hz
    exact hh
  exact ⟨Circle.exp (x.2 0),Circle.exp (x.2 1),hpq,rfl,hc,hd⟩

private theorem frame_linearIndependent {u v : Plane} (hd : detPlane u v ≠ 0) :
    LinearIndependent ℝ ![u,v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp [Fin.sum_univ_succ] at h0 h1
  have ha : c 0*detPlane u v = 0 := by
    dsimp [detPlane]
    linear_combination v 1*h0-v 0*h1
  have hb : c 1*detPlane u v = 0 := by
    dsimp [detPlane]
    linear_combination u 0*h1-u 1*h0
  fin_cases i
  · exact (mul_eq_zero.mp ha).resolve_right hd
  · exact (mul_eq_zero.mp hb).resolve_right hd

/-- Immersion is derived only off the actual critical support. -/
theorem tangency_slice_regular_off_support {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {S : Finset Circle} (hS : TangencyEvent H a t S) (p : Circle) (hp : p ∉ S) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (planeFamily H a t) p := by
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ (planeFamily H a t) :=
    (planeFamily_contMDiff hH a).comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨θ,rfl⟩ := Circle.exp_surjective p
  apply circle_isDiffImmersionAt_of_angular_hasDerivAt hs
    (v := planeJet H 1 (a,(t,θ)))
  · simpa only [Function.comp_def,planeJet_zero] using planeJet_hasDerivAt hH 0 a t θ
  · rw [← circleVelocity_exp hH a t θ]
    exact velocity_ne_zero_off_support hH t ht hg (e := .tangency S) hS hp

/-- Exterior actual double pairs are transverse; the central pair remains tangent. -/
theorem tangency_slice_transverse_off_support {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {S : Finset Circle} (hS : TangencyEvent H a t S)
    (c : OrderedDouble (planeFamily H a t)) (hc : c.val.1 ∉ S) :
    LinearIndependent ℝ ![angularTangent (planeFamily H a t) c.val.1,
      angularTangent (planeFamily H a t) c.val.2] :=
  frame_linearIndependent (tangent_ne_zero_off_support hH t ht hg (e := .tangency S)
    hS hc c.property.1 c.property.2)

/-- Actual source/plane families before cutoff; no fibres are changed. -/
def precutCurve {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)}
    (C : Coordinates R x.2) (q : ℝ × Circle) : Plane :=
  eventPoint H a x+C.Ψ q.1 (planeFamily H a (x.1+q.1) (C.ρ q.1 q.2)-eventPoint H a x)

theorem precutCurve_smooth {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} (C : Coordinates R x.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ (precutCurve C) := by
  have hmovie : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞
      (fun q : ℝ × Circle => planeFamily H a (x.1+q.1) (C.ρ q.1 q.2)) :=
    (planeFamily_contMDiff hH a).comp
      ((contMDiff_const.add contMDiff_fst).prodMk C.source_smooth)
  exact contMDiff_const.add (C.plane_smooth.contMDiff.comp
    (contMDiff_fst.prodMk_space (hmovie.sub contMDiff_const)))

@[simp] theorem precutCurve_zero {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} (C : Coordinates R x.2)
    (z : Circle) : precutCurve C (0,z) = planeFamily H a x.1 z := by
  simp only [precutCurve,add_zero,C.source_zero,C.plane_zero]
  abel

theorem precutCurve_literal {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} (C : Coordinates R x.2)
    {t : ℝ} (ht : |t| ≤ C.δ) (i : Fin 2) {s : ℝ} (hs : |s| ≤ 10) :
    precutCurve C (t,(C.arcs i).chart s) = eventPoint H a x+C.e (rawModel R.scale t i (C.r*s)) := by
  obtain ⟨_,_,_,_,_,_,hTransport,hImage⟩ := C.closed_model i t s ht hs
  have hActual : coordinateBranch R i t (C.r*s) =
      planeFamily H a (x.1+t) (C.ρ t ((C.arcs i).chart s))-eventPoint H a x := by
    rw [hTransport]
    fin_cases i <;> rfl
  exact congrArg (fun z : Plane => eventPoint H a x+z) (hActual ▸ hImage)

theorem precutCurve_fibre_iff {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} (C : Coordinates R x.2)
    (t : ℝ) (z w : Circle) :
    precutCurve C (t,z) = precutCurve C (t,w) ↔
      planeFamily H a (x.1+t) (C.ρ t z) = planeFamily H a (x.1+t) (C.ρ t w) := by
  constructor
  · intro h
    have hh := (C.Ψ t).injective (add_left_cancel h)
    simpa only [sub_add_cancel] using congrArg (fun v : Plane => v+eventPoint H a x) hh
  · intro h
    unfold precutCurve
    rw [h]

/-- The SAME actual buffered normalizer acts by one actual cutoff conjugation. -/
def normalizedCurve {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) (τ : ℝ) (z : Circle) : Plane :=
  N.planeMotion τ (planeFamily H a (x.1+R.scale*d^2*τ) (N.sourceMotion τ z))

theorem normalizedCurve_eq_precut {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) (τ : ℝ) (z : Circle) :
    normalizedCurve N τ z = N.chart
      (N.cutoffMotion τ (N.chart.symm (precutCurve C (R.scale*d^2*τ,z)))) := by
  rw [normalizedCurve,N.planeMotion_formula,N.sourceMotion_eq]
  rfl

theorem normalizedCurve_fibre_iff_precut {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) (τ : ℝ) (z w : Circle) :
    normalizedCurve N τ z = normalizedCurve N τ w ↔
      precutCurve C (R.scale*d^2*τ,z) = precutCurve C (R.scale*d^2*τ,w) := by
  rw [normalizedCurve_eq_precut,normalizedCurve_eq_precut]
  constructor
  · intro h
    exact N.chart.symm.injective ((N.cutoffMotion τ).injective (N.chart.injective h))
  · intro h
    rw [h]

/-- Distinct raw tangency points have different branches, equal horizontal
coordinate, and the actual quadratic equality q²=t/scale. -/
theorem raw_collision_capture (c r t : ℝ) (hr : r ≠ 0)
    (i j : Fin 2) (s u : ℝ) (hne : (i,s) ≠ (j,u))
    (heq : rawModel c t i (r*s) = rawModel c t j (r*u)) :
    i ≠ j ∧ r*s = r*u ∧ (r*s)^2 = t/c := by
  have hq : r*s = r*u := by
    have hh := congrArg Prod.fst heq
    fin_cases i <;> fin_cases j <;> simpa [rawModel] using hh
  have hsu : s = u := mul_left_cancel₀ hr hq
  have hij : i ≠ j := by
    intro hij
    exact hne (Prod.ext hij hsu)
  refine ⟨hij,hq,?_⟩
  subst u
  fin_cases i <;> fin_cases j <;> simp_all [rawModel] <;> linarith

/-- The fixed coarse window is determined by the actual central image. -/
def innerWindow {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} (C : Coordinates R x.2)
    (r : ℝ) : Set Circle := {z | dist (precutCurve C (0,z)) (eventPoint H a x) < r/4}

/-- All raw identities and bounds used in the genuine intermediate annulus. -/
def RawLocalCollision {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} (C : Coordinates R x.2)
    (t : ℝ) (z w : Circle) : Prop :=
  ∃ (i j : Fin 2) (s u : ℝ), |s| < 10 ∧ |u| < 10 ∧
    z = (C.arcs i).chart s ∧ w = (C.arcs j).chart u ∧
    i ≠ j ∧ C.r*s = C.r*u ∧ (C.r*s)^2 = t/R.scale

/-- Actual finite labels, partner involution and tracking on a constructed
compact exterior, with complete classification of all nearby double pairs. -/
structure CoarseTracking {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} (C : Coordinates R x.2) where
  inner : Set Circle
  inner_open : IsOpen inner
  support_subset : (anglePairSupport x : Set Circle) ⊆ inner
  inner_subset_outer : inner ⊆ {z | Reidemeister.covered C.arcs z}
  tracking : Tracking (precutCurve C) 0 innerᶜ
  timeRadius : ℝ
  timeRadius_pos : 0 < timeRadius
  capture : ∀ t, |t| < timeRadius → ∀ z w, z ≠ w →
    precutCurve C (t,z) = precutCurve C (t,w) →
    RawLocalCollision C t z w ∨ ∃ c, z = tracking.node c t ∧ w = tracking.node c.swap t
  tracking_time : ∀ t, |t| < timeRadius → t ∈ tracking.domain

/-- Actual full critical fibre isolation places both partners of any pair
meeting the fixed inner window inside the fixed coarse source arcs. Quadratic
raw collisions control this entire annulus, while genuine exterior IFT labels
capture every remaining pair. No critical Diagram is an input. -/
theorem exists_coarse_tracking {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 2)
    (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0)
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} (C : Coordinates R x.2) :
    Nonempty (CoarseTracking C) := by
  classical
  let S := anglePairSupport x
  have hS : TangencyEvent H a x.1 S := anglePairEvent hH x hx hz
  have hp0 : Circle.exp (x.2 0) ∈ S := by simp [S,anglePairSupport]
  have hbase : (fun z => precutCurve C (0,z)) = planeFamily H a x.1 := funext (precutCurve_zero C)
  have hΓ := precutCurve_smooth hH C
  have hvalue : ∀ p ∈ S, precutCurve C (0,p) = eventPoint H a x := by
    intro p hp
    rw [precutCurve_zero]
    have hm : p ∈ {z | planeFamily H a x.1 z = planeFamily H a x.1 (Circle.exp (x.2 0))} := by
      rw [tangency_fibre_eq_support hH hg.base x.1 hx.1 hS hp0]
      exact hp
    exact hm
  obtain ⟨r,hr,hiso⟩ := LocalMoveCollars.exists_uniform_arc_isolation
    (precutCurve C) hΓ.continuous (0 : ℝ) (eventPoint H a x) C.arcs (by
      intro z hzvalue
      have hzS : z ∈ S := by
        have heq : planeFamily H a x.1 z = planeFamily H a x.1 (Circle.exp (x.2 0)) := by
          simpa only [precutCurve_zero,eventPoint] using hzvalue
        have hm : z ∈ {p | planeFamily H a x.1 p = planeFamily H a x.1 (Circle.exp (x.2 0))} := heq
        rw [tangency_fibre_eq_support hH hg.base x.1 hx.1 hS hp0] at hm
        exact hm
      have hzPair : z = Circle.exp (x.2 0) ∨ z = Circle.exp (x.2 1) := by
        simpa [S,anglePairSupport] using hzS
      rcases hzPair with rfl | rfl
      · exact ⟨0,0,by norm_num,C.arcs_center 0⟩
      · exact ⟨1,0,by norm_num,C.arcs_center 1⟩)
  let inner := innerWindow C r
  have hinner : IsOpen inner :=
    (hΓ.continuous.comp (continuous_const.prodMk continuous_id)).dist continuous_const |>.isOpen_preimage _ isOpen_Iio
  have hSin : (S : Set Circle) ⊆ inner := by
    intro p hp
    change dist (precutCurve C (0,p)) (eventPoint H a x) < r/4
    rw [hvalue p hp,dist_self]
    linarith
  have houter : inner ⊆ {z | Reidemeister.covered C.arcs z} := by
    intro z hz
    apply hiso 0 (by simpa using hr) z
    change dist (precutCurve C (0,z)) (eventPoint H a x) < r
    change dist (precutCurve C (0,z)) (eventPoint H a x) < r/4 at hz
    linarith
  have hK : IsCompact innerᶜ := hinner.isClosed_compl.isCompact
  have hKoff : innerᶜ ⊆ (S : Set Circle)ᶜ := fun p hp hs => hp (hSin hs)
  obtain ⟨T⟩ := ExteriorCrossingTracking.exists_tracking hΓ hK
    (fun p hp => by rw [hbase]; exact tangency_slice_regular_off_support hH hg hx.1 hS p (hKoff hp))
    (fun c hp hq => by
      let d : OrderedDouble (planeFamily H a x.1) := ⟨c.val,by simpa only [precutCurve_zero] using c.property⟩
      simpa only [hbase] using tangency_slice_transverse_off_support hH hg hx.1 hS d (hKoff hp))
    (by
      intro p hp q hq v hv hpq hpv
      simp only [precutCurve_zero] at hpq hpv
      by_cases h1 : p = q
      · exact Or.inl h1
      by_cases h2 : p = v
      · exact Or.inr (Or.inl h2)
      by_cases h3 : q = v
      · exact Or.inr (Or.inr h3)
      exact (no_triple_off_support hH x.1 hx.1 hg (e := .tangency S) hS
        (hKoff hp) h1 h2 h3 hpq hpv).elim)
  have hdiff : Continuous (fun q : ℝ × Circle => dist (precutCurve C q) (precutCurve C (0,q.2))) :=
    hΓ.continuous.dist (hΓ.continuous.comp (continuous_const.prodMk continuous_snd))
  have huniform : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z : Circle,
      dist (precutCurve C (t,z)) (precutCurve C (0,z)) < r/2 := by
    have hh := isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun (t : ℝ) (z : Circle) => dist (precutCurve C (t,z)) (precutCurve C (0,z)) < r/2)
      (fun z (_ : z ∈ (univ : Set Circle)) => hdiff.continuousAt.preimage_mem_nhds
        (isOpen_Iio.mem_nhds (by change dist (precutCurve C (0,z)) (precutCurve C (0,z)) < r/2; rw [dist_self]; linarith)))
    filter_upwards [hh] with t ht
    exact fun z => ht z (mem_univ _)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ T.domain ∧ |t| < r ∧ |t| ≤ C.δ ∧
      ∀ z : Circle, dist (precutCurve C (t,z)) (precutCurve C (0,z)) < r/2 := by
    filter_upwards [T.open_domain.mem_nhds T.base_mem,huniform,
      Metric.ball_mem_nhds (0 : ℝ) (lt_min hr C.δ_pos)] with t ht hu hb
    have ha : |t| < min r C.δ := by simpa [Metric.mem_ball,Real.dist_eq] using hb
    exact ⟨ht,lt_of_lt_of_le ha (min_le_left _ _),(lt_of_lt_of_le ha (min_le_right _ _)).le,hu⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨{
    inner := inner, inner_open := hinner, support_subset := hSin, inner_subset_outer := houter,
    tracking := T, timeRadius := ε, timeRadius_pos := hε, capture := ?_, tracking_time := ?_ }⟩
  · intro t ht z w hzw heq
    have h := hball (by simpa [Metric.mem_ball,Real.dist_eq] using ht)
    by_cases hin : z ∈ inner ∨ w ∈ inner
    · have himage : ∀ p ∈ inner, dist (precutCurve C (t,p)) (eventPoint H a x) < r := by
        intro p hp
        change dist (precutCurve C (0,p)) (eventPoint H a x) < r/4 at hp
        calc dist (precutCurve C (t,p)) (eventPoint H a x)
              ≤ dist (precutCurve C (t,p)) (precutCurve C (0,p))+dist (precutCurve C (0,p)) (eventPoint H a x) := dist_triangle _ _ _
             _ < r/2+r/4 := add_lt_add (h.2.2.2 p) hp
             _ < r := by linarith
      have hzimg : dist (precutCurve C (t,z)) (eventPoint H a x) < r := by
        rcases hin with hz | hw
        · exact himage z hz
        · rw [heq]; exact himage w hw
      have hwimg : dist (precutCurve C (t,w)) (eventPoint H a x) < r := by rw [← heq]; exact hzimg
      obtain ⟨i,s,hs,hsz⟩ := hiso t (by simpa [Real.dist_eq] using h.2.1) z hzimg
      obtain ⟨j,u,hu,huw⟩ := hiso t (by simpa [Real.dist_eq] using h.2.1) w hwimg
      have hsa : |s| < 10 := abs_lt.mpr hs
      have hua : |u| < 10 := abs_lt.mpr hu
      have heRaw : rawModel R.scale t i (C.r*s) = rawModel R.scale t j (C.r*u) := by
        apply C.e.injective
        apply add_left_cancel (a := eventPoint H a x)
        change eventPoint H a x+C.e (rawModel R.scale t i (C.r*s)) =
          eventPoint H a x+C.e (rawModel R.scale t j (C.r*u))
        rw [← precutCurve_literal C h.2.2.1 i hsa.le,← precutCurve_literal C h.2.2.1 j hua.le,hsz,huw]
        exact heq
      have hpair : (i,s) ≠ (j,u) := by
        intro he
        have hi : i = j := congrArg Prod.fst he
        have hs' : s = u := congrArg Prod.snd he
        apply hzw
        calc z = (C.arcs i).chart s := hsz.symm
             _ = (C.arcs j).chart u := by rw [hi,hs']
             _ = w := huw
      have hb := raw_collision_capture R.scale C.r t C.r_pos.ne' i j s u hpair heRaw
      exact Or.inl ⟨i,j,s,u,hsa,hua,hsz.symm,huw.symm,hb.1,hb.2.1,hb.2.2⟩
    · exact Or.inr (T.capture t h.1 z (fun hz => hin (Or.inl hz)) w (fun hw => hin (Or.inr hw)) hzw heq)
  · intro t ht
    exact (hball (by simpa [Metric.mem_ball,Real.dist_eq] using ht)).1

/-- Each designated actual source is in the unordered critical support. -/
theorem angle_mem_support (x : AngleConfig 2) (i : Fin 2) :
    Circle.exp (x.2 i) ∈ anglePairSupport x := by
  fin_cases i <;> simp [anglePairSupport]

/-- A raw central local collision is exactly the designated critical pair. -/
theorem RawLocalCollision.base_sources {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {z w : Circle} (h : RawLocalCollision C 0 z w) :
    z ∈ anglePairSupport x ∧ w ∈ anglePairSupport x := by
  obtain ⟨i,j,s,u,hs,hu,hz,hw,hij,hq,hq2⟩ := h
  have hzero : C.r*s = 0 := by simp only [zero_div] at hq2; nlinarith [sq_nonneg (C.r*s)]
  have hs0 : s = 0 := (mul_eq_zero.mp hzero).resolve_left C.r_pos.ne'
  have hu0 : u = 0 := (mul_eq_zero.mp (hq.symm.trans hzero)).resolve_left C.r_pos.ne'
  rw [hz,hw,hs0,hu0,C.arcs_center,C.arcs_center]
  exact ⟨angle_mem_support x i,angle_mem_support x j⟩

/-- EVERY noncritical actual central pair lies in the fixed compact exterior;
its membership is a consequence of the all-pair alternative, not an input. -/
theorem CoarseTracking.central_exterior_mem {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    (E : CoarseTracking C) (c : OrderedDouble (fun z => precutCurve C (0,z)))
    (hc : c.val.1 ∉ anglePairSupport x) : c.val.1 ∈ E.innerᶜ ∧ c.val.2 ∈ E.innerᶜ := by
  rcases E.capture 0 (by simpa using E.timeRadius_pos) c.val.1 c.val.2 c.property.1 c.property.2 with h | h
  · exact (hc h.base_sources.1).elim
  · obtain ⟨d,hd,hds⟩ := h
    rw [E.tracking.node_base] at hd hds
    rw [hd,hds]
    exact ⟨d.property.1.1,d.property.1.2⟩

/-- Literal actual ordered noncritical pairs of the original central slice. -/
def actualExteriorPairs (H : Homotopy) (a : Param) (x : AngleConfig 2) : Set (Circle × Circle) :=
  {p | p.1 ∉ anglePairSupport x ∧ p.1 ≠ p.2 ∧ planeFamily H a x.1 p.1 = planeFamily H a x.1 p.2}

/-- Actual label completeness at the central slice is proved exactly. -/
theorem CoarseTracking.exterior_eq_doublePairs {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    (E : CoarseTracking C) : actualExteriorPairs H a x =
      doublePairs (fun z => precutCurve C (0,z)) E.innerᶜ := by
  ext p
  constructor
  · intro hp
    let c : OrderedDouble (fun z => precutCurve C (0,z)) :=
      ⟨p,hp.2.1,by simpa only [precutCurve_zero] using hp.2.2⟩
    exact ⟨E.central_exterior_mem c hp.1,c.property⟩
  · intro hp
    exact ⟨fun hs => hp.1.1 (E.support_subset hs),hp.2.1,
      by simpa only [precutCurve_zero] using hp.2.2⟩

theorem CoarseTracking.actual_exterior_finite {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    (E : CoarseTracking C) : (actualExteriorPairs H a x).Finite := by
  rw [E.exterior_eq_doublePairs]
  exact E.tracking.labels_finite

/-- The actual first-source labels are injective; the canonical swap supplies partners. -/
theorem CoarseTracking.labels_first_injective {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    (E : CoarseTracking C) : Injective (fun c : DoubleLabel (fun z => precutCurve C (0,z)) E.innerᶜ => c.val.1) := by
  simpa only [E.tracking.node_base] using E.tracking.node_injective 0 E.tracking.base_mem

/-- The only non-exterior normalized double pairs lie in the changing core. -/
def NormalizedLocalCollision {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) (τ : ℝ) (z w : Circle) : Prop :=
  ∃ (i j : Fin 2) (s u : ℝ), i ≠ j ∧ |s| ≤ 1/2 ∧ |u| ≤ 1/2 ∧ s = u ∧ s^2 = τ ∧
    z = (N.arcs i).chart s ∧ w = (N.arcs j).chart u

/-- Actual signed time scaling cancels the SAME raw scale, so the whole
intermediate annulus is excluded by |s|≤1/2, even when R.scale is negative. -/
theorem RawLocalCollision.normalized {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) {τ : ℝ} (ht : τ ∈ cutoffInterval) {z w : Circle}
    (h : RawLocalCollision C (R.scale*d^2*τ) z w) : NormalizedLocalCollision N τ z w := by
  obtain ⟨i,j,s,u,hs,hu,hz,hw,hij,hq,hq2⟩ := h
  let p := (C.r*s)/d
  let v := (C.r*u)/d
  have hpv : p = v := congrArg (fun q : ℝ => q/d) hq
  have hSquare : (C.r*s)^2 = d^2*τ := by
    rw [hq2]
    field_simp [R.scale_ne_zero]
  have hp2 : p^2 = τ := by
    dsimp [p]
    rw [div_pow,hSquare]
    field_simp [N.scale_pos.ne']
  have hp : |p| ≤ 1/2 := by nlinarith [sq_abs p,abs_nonneg p,ht.2]
  have hv : |v| ≤ 1/2 := hpv ▸ hp
  refine ⟨i,j,p,v,hij,hp,hv,hpv,hp2,?_,?_⟩
  · rw [hz,N.arcs_formula]
    congr 1
    dsimp [p]
    field_simp [N.scale_pos.ne',C.r_pos.ne']
  · rw [hw,N.arcs_formula]
    congr 1
    dsimp [v]
    field_simp [N.scale_pos.ne',C.r_pos.ne']

/-- Complete actual normalized pair alternative, for the SAME supplied N/E. -/
theorem CoarseTracking.normalized_capture {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    (E : CoarseTracking C) {d : ℝ} (N : NormalizedData R C d)
    (htime : |R.scale| *d^2/4 < E.timeRadius) (τ : ℝ) (ht : τ ∈ cutoffInterval)
    (z w : Circle) (hne : z ≠ w) (heq : normalizedCurve N τ z = normalizedCurve N τ w) :
    NormalizedLocalCollision N τ z w ∨ ∃ c,
      z = E.tracking.node c (R.scale*d^2*τ) ∧ w = E.tracking.node c.swap (R.scale*d^2*τ) := by
  have hτ : |R.scale*d^2*τ| < E.timeRadius := by
    calc |R.scale*d^2*τ| = |R.scale| *d^2*|τ| := by simp only [abs_mul,abs_pow,sq_abs]
         _ ≤ |R.scale| *d^2*(1/4) := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity)
         _ < E.timeRadius := by simpa only [div_eq_mul_inv,one_mul] using htime
  have hpre := (normalizedCurve_fibre_iff_precut N τ z w).mp heq
  rcases E.capture _ hτ z w hne hpre with h | h
  · exact Or.inl (h.normalized N ht)
  · exact Or.inr h

/-- A fixed actual compact source protection lies strictly inside the coarse
inner window. It covers all shrunken normalized source coordinates |s|≤8,
and the finitely many actual exterior nodes avoid it at uniform small time. -/
structure ProtectedTracking {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    (E : CoarseTracking C) where
  L : Set Circle
  L_compact : IsCompact L
  L_closed : IsClosed L
  support_interior : (anglePairSupport x : Set Circle) ⊆ interior L
  L_subset_inner : L ⊆ E.inner
  sourceRadius : ℝ
  sourceRadius_pos : 0 < sourceRadius
  protected_arcs : ∀ d, |d| < sourceRadius → ∀ (i : Fin 2) s, |s| ≤ 8 →
    (C.arcs i).chart ((d/C.r)*s) ∈ interior L
  nodeRadius : ℝ
  nodeRadius_pos : 0 < nodeRadius
  node_domain : ∀ t, |t| < nodeRadius → t ∈ E.tracking.domain
  node_avoid : ∀ t, |t| < nodeRadius → ∀ c, E.tracking.node c t ∉ L

/-- The actual finite critical support, open inner window and actual finite
IFT trajectories construct the protected compact buffer; no support-avoidance
certificate is supplied as a premise. -/
theorem exists_protected_tracking {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    (E : CoarseTracking C) : Nonempty (ProtectedTracking E) := by
  classical
  obtain ⟨L,hL,hLc,hSL,hLin⟩ := exists_compact_closed_between (Finset.finite_toSet (anglePairSupport x)).isCompact
    E.inner_open E.support_subset
  have hEach : ∀ i : Fin 2, ∀ᶠ d in 𝓝 (0 : ℝ), ∀ s ∈ Icc (-8 : ℝ) 8,
      (C.arcs i).chart ((d/C.r)*s) ∈ interior L := by
    intro i
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have hzero : (0 : ℝ) ∈ (C.arcs i).chart.source := by rw [(C.arcs i).source_eq]; norm_num
    have hScalar : Continuous (fun q : ℝ × ℝ => (q.1/C.r)*q.2) := by fun_prop
    have hc : ContinuousAt (fun q : ℝ × ℝ => (C.arcs i).chart ((q.1/C.r)*q.2)) (0,s) := by
      have ht : Tendsto (fun q : ℝ × ℝ => (q.1/C.r)*q.2) (𝓝 ((0 : ℝ),s)) (𝓝 (0 : ℝ)) := by
        simpa only [zero_div,zero_mul] using (hScalar.continuousAt (x := ((0 : ℝ),s))).tendsto
      simpa only [ContinuousAt,Function.comp_def,zero_div,zero_mul] using
        ((C.arcs i).chart.continuousAt hzero).tendsto.comp ht
    exact hc.preimage_mem_nhds (isOpen_interior.mem_nhds (by
      simpa only [zero_div,zero_mul,C.arcs_center] using hSL (angle_mem_support x i)))
  have hArcs : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ (i : Fin 2) s, |s| ≤ 8 →
      (C.arcs i).chart ((d/C.r)*s) ∈ interior L := by
    filter_upwards [Filter.eventually_all.mpr hEach] with d hd
    exact fun i s hs => hd i s (abs_le.mp hs)
  obtain ⟨η,hη,hηball⟩ := Metric.mem_nhds_iff.mp hArcs
  let : Fintype (DoubleLabel (fun z => precutCurve C (0,z)) E.innerᶜ) := E.tracking.labels_finite.fintype
  have hNodes : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ c, E.tracking.node c t ∉ L := by
    apply Filter.eventually_all.mpr
    intro c
    have hc : ContinuousAt (E.tracking.node c) 0 :=
      (E.tracking.node_smooth c).continuousOn.continuousAt (E.tracking.open_domain.mem_nhds E.tracking.base_mem)
    have hb : E.tracking.node c 0 ∉ L := by
      rw [E.tracking.node_base]
      exact fun hp => c.property.1.1 (hLin hp)
    exact hc.preimage_mem_nhds (hLc.isOpen_compl.mem_nhds hb)
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ E.tracking.domain ∧ ∀ c, E.tracking.node c t ∉ L := by
    filter_upwards [E.tracking.open_domain.mem_nhds E.tracking.base_mem,hNodes] with t ht hn
    exact ⟨ht,hn⟩
  obtain ⟨ν,hν,hνball⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨{
    L := L,L_compact := hL,L_closed := hLc,support_interior := hSL,L_subset_inner := hLin,
    sourceRadius := η,sourceRadius_pos := hη,protected_arcs := ?_,
    nodeRadius := ν,nodeRadius_pos := hν,node_domain := ?_,node_avoid := ?_ }⟩
  · intro d hd
    exact hηball (by simpa [Metric.mem_ball,Real.dist_eq] using hd)
  · intro t ht
    exact (hνball (by simpa [Metric.mem_ball,Real.dist_eq] using ht)).1
  · intro t ht
    exact (hνball (by simpa [Metric.mem_ball,Real.dist_eq] using ht)).2

/-- The SAME final normalized source box is genuinely protected by L. -/
theorem ProtectedTracking.normalized_arcs {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {E : CoarseTracking C} (P : ProtectedTracking E) {d : ℝ} (N : NormalizedData R C d)
    (hd : |d| < P.sourceRadius) (i : Fin 2) (s : ℝ) (hs : |s| ≤ 8) :
    (N.arcs i).chart s ∈ interior P.L := by
  rw [N.arcs_formula]
  exact P.protected_arcs d hd i s hs

/-- Closed normalized times satisfy the actual signed quadratic clock bound. -/
theorem normalized_clock_bound (c d τ : ℝ) (ht : τ ∈ cutoffInterval) :
    |c*d^2*τ| ≤ |c| *d^2/4 := by
  calc |c*d^2*τ| = |c| *d^2*|τ| := by simp only [abs_mul,abs_pow,sq_abs]
       _ ≤ |c| *d^2*(1/4) := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity)
       _ = |c| *d^2/4 := by ring

/-- The actual exterior labels remain within their proved IFT time domain. -/
theorem CoarseTracking.normalized_tracking_time {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    (E : CoarseTracking C) (d τ : ℝ) (ht : τ ∈ cutoffInterval)
    (hTime : |R.scale| *d^2/4 < E.timeRadius) : R.scale*d^2*τ ∈ E.tracking.domain :=
  E.tracking_time _ ((normalized_clock_bound R.scale d τ ht).trans_lt hTime)

/-- Every actual normalized exterior node avoids the fixed protected L. -/
theorem ProtectedTracking.normalized_node_avoid {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {E : CoarseTracking C} (P : ProtectedTracking E) (d τ : ℝ) (ht : τ ∈ cutoffInterval)
    (hTime : |R.scale| *d^2/4 < P.nodeRadius) (c) :
    E.tracking.node c (R.scale*d^2*τ) ∉ P.L :=
  P.node_avoid _ ((normalized_clock_bound R.scale d τ ht).trans_lt hTime) c

/-- Every local normalized double pair is inside the actual protected source buffer. -/
theorem NormalizedLocalCollision.sources_protected {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {E : CoarseTracking C} (P : ProtectedTracking E) {d : ℝ} (N : NormalizedData R C d)
    (hd : |d| < P.sourceRadius) {τ : ℝ} {z w : Circle} (h : NormalizedLocalCollision N τ z w) :
    z ∈ interior P.L ∧ w ∈ interior P.L := by
  obtain ⟨i,j,s,u,hij,hs,hu,hsu,hs2,hz,hw⟩ := h
  rw [hz,hw]
  exact ⟨P.normalized_arcs N hd i s (hs.trans (by norm_num)),
    P.normalized_arcs N hd j u (hu.trans (by norm_num))⟩

/-- Actual RII geometry constructs all witnesses before scale selection.
All sufficiently small d retain the SAME R/C, actual finite tracking labels,
fixed protected buffer and complete normalized local-or-exterior alternative. -/
theorem generic_rii_exterior_nodes {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 2)
    (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0) :
    ∃ (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)) (C : Coordinates R x.2)
      (E : CoarseTracking C) (P : ProtectedTracking E),
      ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d < ε →
      ∃ N : NormalizedData R C d,
        |R.scale| *d^2/4 < E.timeRadius ∧ |R.scale| *d^2/4 < P.nodeRadius ∧
        (∀ (i : Fin 2) s, |s| ≤ 8 → (N.arcs i).chart s ∈ interior P.L) ∧
        ∀ τ ∈ cutoffInterval, ∀ z w, z ≠ w → normalizedCurve N τ z = normalizedCurve N τ w →
          NormalizedLocalCollision N τ z w ∨ ∃ c,
            z = E.tracking.node c (R.scale*d^2*τ) ∧ w = E.tracking.node c.swap (R.scale*d^2*τ) := by
  obtain ⟨R,C,_,_⟩ := generic_rii_common_coordinates hH hg.base x hx hz
  obtain ⟨E⟩ := exists_coarse_tracking hH hg x hx hz C
  obtain ⟨P⟩ := exists_protected_tracking E
  obtain ⟨εN,hεN,hN⟩ := TangencyNormalizedMotion.exists_all_small_scales R C
  let T := min E.timeRadius P.nodeRadius
  have hT : 0 < T := lt_min E.timeRadius_pos P.nodeRadius_pos
  have hc : 0 < |R.scale|+1 := by positivity
  let ε := min εN (min P.sourceRadius (min 1 (T/(|R.scale|+1))))
  have hε : 0 < ε := lt_min hεN (lt_min P.sourceRadius_pos (lt_min (by norm_num) (div_pos hT hc)))
  refine ⟨R,C,E,P,ε,hε,?_⟩
  intro d hd hde
  have hdN : d < εN := hde.trans_le (min_le_left _ _)
  have hdP : d < P.sourceRadius := hde.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd1 : d ≤ 1 := (hde.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le
  have hdT : d < T/(|R.scale|+1) :=
    hde.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hprod : d*(|R.scale|+1) < T := (lt_div_iff₀ hc).mp hdT
  have hd2 : d^2 ≤ d := by nlinarith
  have hclock : |R.scale| *d^2/4 < T := by
    have hsq := mul_le_mul_of_nonneg_left hd2 (abs_nonneg R.scale)
    nlinarith [abs_nonneg R.scale]
  have hEt : |R.scale| *d^2/4 < E.timeRadius := hclock.trans_le (min_le_left _ _)
  have hPt : |R.scale| *d^2/4 < P.nodeRadius := hclock.trans_le (min_le_right _ _)
  obtain ⟨N⟩ := hN d hd hdN
  refine ⟨N,hEt,hPt,?_,?_⟩
  · exact fun i s hs => P.normalized_arcs N (by simpa only [abs_of_pos hd] using hdP) i s hs
  · exact fun τ ht z w hzw heq => E.normalized_capture N hEt τ ht z w hzw heq


end KnotHolonomy.Unknotting.DiagramEquivalence.TangencyExteriorNodes






