import KnotHolonomy.Unknotting.DiagramEquivalence.CriticalFibreIsolation
import KnotHolonomy.Unknotting.DiagramEquivalence.ExteriorCrossingTracking
import KnotHolonomy.Unknotting.DiagramEquivalence.RelativeCirclePointMotion
import KnotHolonomy.Unknotting.DiagramEquivalence.TripleDiskIsolation
import KnotHolonomy.Unknotting.DiagramEquivalence.RawTripleCollisionBounds
import KnotHolonomy.Unknotting.DiagramEquivalence.RelativeCrossingStability

/-!
# Actual exterior labels at an isolated generic triple

The central slice need not be a Diagram. Genuine generic separation excludes
simultaneous cusps and tangencies, so all actual central double pairs are
transverse and finite. The actual triple support is then removed to construct
finite exterior labels and their actual local implicit-function tracking.

Completeness for a shrinking normalized selected exterior and supported source
tracking remain explicit later steps, rather than assumptions of this module.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TripleExteriorNodes

open PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation PlanarMovieFiniteness
  CriticalFibreIsolation ExteriorCrossingTracking

local instance : DecidableEq Circle := Classical.decEq Circle

/-- The three actual source points of the given angular event. -/
def angleTripleSupport (x : AngleConfig 3) : Finset Circle :=
  Finset.univ.image (fun i => Circle.exp (x.2 i))

/-- The actual zero test gives the actual unordered triple support. -/
theorem angleTripleEvent {H : Homotopy} {a : Param} (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a, x) = 0) :
    TripleEvent H a x.1 (angleTripleSupport x) := by
  classical
  have hi : Injective (fun i : Fin 3 => Circle.exp (x.2 i)) := hx.2
  have h01 : planeFamily H a x.1 (Circle.exp (x.2 0)) =
      planeFamily H a x.1 (Circle.exp (x.2 1)) := by
    apply sub_eq_zero.mp
    have h := congrArg Prod.fst hz
    change planeJet H 0 (a, (x.1, x.2 0)) - planeJet H 0 (a, (x.1, x.2 1)) = 0 at h
    simpa only [planeJet_zero] using h
  have h02 : planeFamily H a x.1 (Circle.exp (x.2 0)) =
      planeFamily H a x.1 (Circle.exp (x.2 2)) := by
    apply sub_eq_zero.mp
    have h := congrArg Prod.snd hz
    change planeJet H 0 (a, (x.1, x.2 0)) - planeJet H 0 (a, (x.1, x.2 2)) = 0 at h
    simpa only [planeJet_zero] using h
  constructor
  · rw [angleTripleSupport, Finset.card_image_of_injective _ hi]
    norm_num
  · refine ⟨planeFamily H a x.1 (Circle.exp (x.2 0)), ?_⟩
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    fin_cases i
    · rfl
    · exact h01.symm
    · exact h02.symm

/-- A cusp cannot coexist with the designated actual triple. -/
theorem triple_slice_velocity_ne_zero {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {S : Finset Circle} (hS : TripleEvent H a t S) (p : Circle) :
    circleVelocity H a t p ≠ 0 := by
  intro hp
  exact cusp_triple_impossible hH hg t ht hp hS

/-- The critical triple slice is an actual global differential immersion. -/
theorem triple_slice_isDiffImmersion {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {S : Finset Circle} (hS : TripleEvent H a t S) (p : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (planeFamily H a t) p := by
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ (planeFamily H a t) :=
    (planeFamily_contMDiff hH a).comp (contMDiff_const.prodMk contMDiff_id)
  apply circle_isDiffImmersionAt_of_nonzero_angular_deriv hs
    (velocity := fun θ => planeJet H 1 (a, (t, θ)))
  · intro θ
    simpa only [Function.comp_def, planeJet_zero] using planeJet_hasDerivAt hH 0 a t θ
  · intro θ
    simpa only [circleVelocity_exp hH] using
      triple_slice_velocity_ne_zero hH hg ht hS (Circle.exp θ)

private theorem frame_linearIndependent {u v : Plane} (hd : detPlane u v ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp [Fin.sum_univ_succ] at h0 h1
  have ha : c 0 * detPlane u v = 0 := by
    dsimp [detPlane]
    linear_combination v 1 * h0 - v 0 * h1
  have hb : c 1 * detPlane u v = 0 := by
    dsimp [detPlane]
    linear_combination u 0 * h1 - u 1 * h0
  fin_cases i
  · exact (mul_eq_zero.mp ha).resolve_right hd
  · exact (mul_eq_zero.mp hb).resolve_right hd

/-- Every actual central double pair is transverse, including the six ordered
pairs in the triple fibre. No global no-triple hypothesis is used. -/
theorem triple_slice_transverse {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {S : Finset Circle} (hS : TripleEvent H a t S)
    (c : OrderedDouble (planeFamily H a t)) :
    LinearIndependent ℝ ![angularTangent (planeFamily H a t) c.val.1,
      angularTangent (planeFamily H a t) c.val.2] := by
  have hd : detPlane (circleVelocity H a t c.val.1) (circleVelocity H a t c.val.2) ≠ 0 := by
    intro hd
    exact tangency_triple_impossible hH hg t ht
      ⟨c.val.1, c.val.2, c.property.1, rfl, c.property.2, hd⟩ hS
  exact frame_linearIndependent hd

/-- All actual central ordered pairs are finite despite the triple fibre. -/
theorem finite_critical_double_pairs {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {S : Finset Circle} (hS : TripleEvent H a t S) :
    (orderedDouble (planeFamily H a t)).Finite := by
  have hf := ExteriorCrossingTracking.finite_doublePairs (planeFamily_contMDiff hH a)
    (K := (univ : Set Circle)) isCompact_univ
    (fun p _ => triple_slice_isDiffImmersion hH hg ht hS p)
    (fun c _ _ => triple_slice_transverse hH hg ht hS c)
  simpa [doublePairs] using hf

/-- The actual ordered exterior pairs; the triple support is excluded. -/
def exteriorPairs (H : Homotopy) (a : Param) (t : ℝ) (S : Finset Circle) :
    Set (Circle × Circle) := doublePairs (planeFamily H a t) (S : Set Circle)ᶜ

abbrev ExteriorLabel (H : Homotopy) (a : Param) (t : ℝ) (S : Finset Circle) :=
  DoubleLabel (planeFamily H a t) (S : Set Circle)ᶜ

/-- Both sources of a noncritical pair avoid the entire actual triple support. -/
theorem exterior_partner_off_support {H : Homotopy} {a : Param}
    (hg : GoodTests H a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {S : Finset Circle} (hS : TripleEvent H a t S)
    (c : OrderedDouble (planeFamily H a t)) (hc : c.val.1 ∉ S) :
    c.val.2 ∉ S := by
  intro hsecond
  have hfirst : c.val.1 ∈ {z | planeFamily H a t z = planeFamily H a t c.val.2} := c.property.2
  rw [riii_fibre_eq_support hg t ht hS hsecond] at hfirst
  exact hc hfirst

/-- Exterior finiteness is a consequence of actual generic geometry. -/
theorem finite_exterior_double_pairs {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {S : Finset Circle} (hS : TripleEvent H a t S) :
    (exteriorPairs H a t S).Finite :=
  (finite_critical_double_pairs hH hg ht hS).subset (fun _ h => h.2)

/-- Every actual exterior source has only one partner; hence first-source
labels are injective. The partner involution is DoubleLabel.swapEquiv. -/
theorem exterior_first_injective {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {S : Finset Circle} (hS : TripleEvent H a t S) :
    Injective (fun c : ExteriorLabel H a t S => c.val.1) := by
  apply DoubleLabel.fst_injective
  intro p hp q hq r hr hpq hpr
  by_cases h1 : p = q
  · exact Or.inl h1
  by_cases h2 : p = r
  · exact Or.inr (Or.inl h2)
  by_cases h3 : q = r
  · exact Or.inr (Or.inr h3)
  exact (no_triple_off_support hH t ht hg (e := .triple S) hS hp h1 h2 h3 hpq hpr).elim

/-- One actual compact buffer avoids the triple support and contains every
exterior node in its interior. Genuine local IFT tracking is constructed on
that buffer; a critical global Diagram is never an input. -/
theorem exists_exterior_tracking_buffer {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {S : Finset Circle} (hS : TripleEvent H a t S) :
    ∃ K : Set Circle, IsCompact K ∧ K ⊆ (S : Set Circle)ᶜ ∧
      (∀ c : OrderedDouble (planeFamily H a t), c.val.1 ∉ S →
        c.val.1 ∈ interior K ∧ c.val.2 ∈ interior K) ∧
      Nonempty (Tracking (fun q : ℝ × Circle => planeFamily H a q.1 q.2) t K) := by
  classical
  let N : Set Circle := Prod.fst '' exteriorPairs H a t S
  have hN : N.Finite := (finite_exterior_double_pairs hH hg ht hS).image Prod.fst
  have hNU : N ⊆ (S : Set Circle)ᶜ := by
    rintro p ⟨c, hc, rfl⟩
    exact hc.1.1
  obtain ⟨K, hK, hKclosed, hNK, hKU⟩ :=
    exists_compact_closed_between hN.isCompact (Finset.isClosed S).isOpen_compl hNU
  have hnodes : ∀ c : OrderedDouble (planeFamily H a t), c.val.1 ∉ S →
      c.val.1 ∈ interior K ∧ c.val.2 ∈ interior K := by
    intro c hc
    have hc2 := exterior_partner_off_support hg.base ht hS c hc
    exact ⟨hNK ⟨c.val, ⟨⟨hc, hc2⟩, c.property⟩, rfl⟩,
      hNK ⟨(c.val.2, c.val.1), ⟨⟨hc2, hc⟩, c.property.1.symm, c.property.2.symm⟩, rfl⟩⟩
  refine ⟨K, hK, hKU, hnodes, ?_⟩
  apply ExteriorCrossingTracking.exists_tracking (planeFamily_contMDiff hH a) hK
  · intro p hp
    exact triple_slice_isDiffImmersion hH hg ht hS p
  · intro c hp hq
    exact triple_slice_transverse hH hg ht hS c
  · intro p hp q hq r hr hpq hpr
    by_cases h1 : p = q
    · exact Or.inl h1
    by_cases h2 : p = r
    · exact Or.inr (Or.inl h2)
    by_cases h3 : q = r
    · exact Or.inr (Or.inr h3)
    exact (no_triple_off_support hH t ht hg (e := .triple S) hS
      (hKU hp) h1 h2 h3 hpq hpr).elim


open CommonTripleCoordinates TripleBranchNormalForm TripleBufferedMotion TripleDiskIsolation

/-- The genuine jointly smooth, common-coordinate family before the final
cutoff. Source coordinates are fixed, and its fibres are actual movie fibres. -/
def precutCurve {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U)
    (q : ℝ × Circle) : Plane :=
  D.planeMotion q.1 (planeFamily H a (x.1+q.1) (D.sourceMotion q.1 q.2))

theorem precutCurve_smooth {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} {x : AngleConfig 3} {U : Set PlanarMovieJets.Plane}
    (D : CoordinateData H a x (basePoint H a x) U) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ (precutCurve D) := by
  have hmovie : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞
      (fun q : ℝ × Circle => planeFamily H a (x.1+q.1) (D.sourceMotion q.1 q.2)) :=
    (planeFamily_contMDiff hH a).comp
      ((contMDiff_const.add contMDiff_fst).prodMk D.sourceMotion_smooth)
  exact D.planeMotion_smooth.contMDiff.comp (contMDiff_fst.prodMk_space hmovie)

@[simp] theorem precutCurve_zero {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U)
    (z : Circle) : precutCurve D (0,z) = planeFamily H a x.1 z := by
  simp only [precutCurve, add_zero, D.sourceMotion_zero, D.planeMotion_zero]

theorem precutCurve_literal {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U)
    {t : ℝ} (ht : |t| < D.timeRadius) (i : Fin 3) {s : ℝ} (hs : |s| < 10) :
    precutCurve D (t,(D.fixedArcs i).chart s) =
      D.planeChart (tripleModel t i (D.radius*s)) :=
  D.literal_identity ht i hs

/-- Source and ambient diffeomorphisms retain the genuine original fibres. -/
theorem precutCurve_fibre_iff {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U)
    (t : ℝ) (z w : Circle) :
    precutCurve D (t,z) = precutCurve D (t,w) ↔
      planeFamily H a (x.1+t) (D.sourceMotion t z) =
        planeFamily H a (x.1+t) (D.sourceMotion t w) :=
  (D.planeMotion t).injective.eq_iff

/-- The SAME buffered normalizer acts on the pre-cut family by its actual
cutoff conjugation; no second normal-form witness is selected. -/
theorem normalizedCurve_eq_precut {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ} (B : BufferedData D δ) (τ : ℝ) (z : Circle) :
    normalizedCurve B τ z = B.core.chart
      (B.core.cutoffMotion τ (B.core.chart.symm (precutCurve D (δ*τ,z)))) := by
  rw [normalizedCurve, B.core.planeMotion_formula, B.core.sourceMotion_eq]
  rfl

/-- The actual global cutoff changes no source fibre whatsoever. -/
theorem normalizedCurve_fibre_iff_precut {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ} (B : BufferedData D δ) (τ : ℝ) (z w : Circle) :
    normalizedCurve B τ z = normalizedCurve B τ w ↔
      precutCurve D (δ*τ,z) = precutCurve D (δ*τ,w) := by
  rw [normalizedCurve_eq_precut, normalizedCurve_eq_precut]
  constructor
  · intro h
    exact B.core.chart.symm.injective ((B.core.cutoffMotion τ).injective (B.core.chart.injective h))
  · intro h
    rw [h]

/-- The fixed source neighborhood used for coarse exterior tracking. -/
def innerWindow {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U)
    (r : ℝ) : Set Circle :=
  {z | dist (precutCurve D (0,z)) (basePoint H a x) < r/4}

/-- Literal uncut local collision data, with the genuine raw source bound. -/
def RawLocalCollision {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U)
    (t : ℝ) (z w : Circle) : Prop :=
  ∃ (i j : Fin 3) (s u : ℝ), |s| < 10 ∧ |u| < 10 ∧
    z = (D.fixedArcs i).chart s ∧ w = (D.fixedArcs j).chart u ∧
    i ≠ j ∧ |D.radius*s| ≤ |t| ∧ |D.radius*u| ≤ |t|

/-- A fixed coarse source window and actual finite exterior tracking, with
complete nearby fibre classification into raw local pairs or actual nodes. -/
structure CoarseTracking {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U) where
  inner : Set Circle
  inner_open : IsOpen inner
  support_subset : (angleTripleSupport x : Set Circle) ⊆ inner
  tracking : Tracking (precutCurve D) 0 innerᶜ
  timeRadius : ℝ
  timeRadius_pos : 0 < timeRadius
  capture : ∀ t, |t| < timeRadius → ∀ z w, z ≠ w →
    precutCurve D (t,z) = precutCurve D (t,w) →
    RawLocalCollision D t z w ∨
      ∃ c, z = tracking.node c t ∧ w = tracking.node c.swap t
  tracking_time : ∀ t, |t| < timeRadius → t ∈ tracking.domain

/-- Actual critical fibre isolation first puts both partners in fixed coarse
arcs. Raw linear intersections then control the entire intervening annulus;
all other pairs are captured by actual exterior IFT tracking. -/
theorem exists_coarse_tracking {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U) :
    Nonempty (CoarseTracking D) := by
  classical
  let S := angleTripleSupport x
  have hS : TripleEvent H a x.1 S := angleTripleEvent x hx hz
  have hp0 : Circle.exp (x.2 0) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have hbase : (fun z => precutCurve D (0,z)) = planeFamily H a x.1 :=
    funext (precutCurve_zero D)
  have hΓ := precutCurve_smooth hH D
  have hvalue : ∀ p ∈ S, precutCurve D (0,p) = basePoint H a x := by
    intro p hp
    obtain ⟨_, y, hy⟩ := hS
    rw [precutCurve_zero]
    exact (hy p hp).trans (hy (Circle.exp (x.2 0)) hp0).symm
  obtain ⟨r, hr, hiso⟩ := LocalMoveCollars.exists_uniform_arc_isolation
    (precutCurve D) hΓ.continuous (0 : ℝ) (basePoint H a x) D.fixedArcs (by
      intro z hzvalue
      have hzS : z ∈ S := by
        have heq : planeFamily H a x.1 z = planeFamily H a x.1 (Circle.exp (x.2 0)) := by
          simpa only [precutCurve_zero, basePoint] using hzvalue
        have hm : z ∈ {p | planeFamily H a x.1 p = planeFamily H a x.1 (Circle.exp (x.2 0))} := heq
        rw [riii_fibre_eq_support hg.base x.1 hx.1 hS hp0] at hm
        exact hm
      obtain ⟨i, _, hzi⟩ := Finset.mem_image.mp hzS
      exact ⟨i, 0, by norm_num, (D.fixedArcs_base i).trans hzi⟩)
  let inner := innerWindow D r
  have hinner : IsOpen inner :=
    (hΓ.continuous.comp (continuous_const.prodMk continuous_id)).dist continuous_const |>.isOpen_preimage _ isOpen_Iio
  have hSin : (S : Set Circle) ⊆ inner := by
    intro p hp
    change dist (precutCurve D (0,p)) (basePoint H a x) < r/4
    rw [hvalue p hp, dist_self]
    linarith
  have hK : IsCompact innerᶜ := hinner.isClosed_compl.isCompact
  have hKoff : innerᶜ ⊆ (S : Set Circle)ᶜ := fun p hp hs => hp (hSin hs)
  obtain ⟨T⟩ := ExteriorCrossingTracking.exists_tracking hΓ hK
    (fun p hp => by rw [hbase]; exact triple_slice_isDiffImmersion hH hg hx.1 hS p)
    (fun c hp hq => by
      let d : OrderedDouble (planeFamily H a x.1) := ⟨c.val, by simpa only [precutCurve_zero] using c.property⟩
      simpa only [hbase] using triple_slice_transverse hH hg hx.1 hS d)
    (by
      intro p hp q hq v hv hpq hpv
      simp only [precutCurve_zero] at hpq hpv
      by_cases h1 : p = q
      · exact Or.inl h1
      by_cases h2 : p = v
      · exact Or.inr (Or.inl h2)
      by_cases h3 : q = v
      · exact Or.inr (Or.inr h3)
      exact (no_triple_off_support hH x.1 hx.1 hg (e := .triple S) hS
        (hKoff hp) h1 h2 h3 hpq hpv).elim)
  have hdiff : Continuous (fun q : ℝ × Circle =>
      dist (precutCurve D q) (precutCurve D (0,q.2))) :=
    hΓ.continuous.dist (hΓ.continuous.comp (continuous_const.prodMk continuous_snd))
  have huniform : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z : Circle,
      dist (precutCurve D (t,z)) (precutCurve D (0,z)) < r/2 := by
    have hh := isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun (t : ℝ) (z : Circle) => dist (precutCurve D (t,z)) (precutCurve D (0,z)) < r/2)
      (fun z (_ : z ∈ (univ : Set Circle)) =>
        hdiff.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (by change dist (precutCurve D (0,z)) (precutCurve D (0,z)) < r/2; rw [dist_self]; linarith)))
    filter_upwards [hh] with t ht
    exact fun z => ht z (mem_univ _)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ T.domain ∧ |t| < r ∧ |t| < D.timeRadius ∧
      ∀ z : Circle, dist (precutCurve D (t,z)) (precutCurve D (0,z)) < r/2 := by
    filter_upwards [T.open_domain.mem_nhds T.base_mem, huniform,
      Metric.ball_mem_nhds (0 : ℝ) (lt_min hr D.timeRadius_pos)] with t ht hu hb
    have ha : |t| < min r D.timeRadius := by simpa [Metric.mem_ball, Real.dist_eq] using hb
    exact ⟨ht, lt_of_lt_of_le ha (min_le_left _ _), lt_of_lt_of_le ha (min_le_right _ _), hu⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨{ inner := inner
            inner_open := hinner
            support_subset := hSin
            tracking := T
            timeRadius := ε
            timeRadius_pos := hε
            capture := ?_
            tracking_time := ?_ }⟩
  · intro t ht z w hzw heq
    have h := hball (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
    by_cases hin : z ∈ inner ∨ w ∈ inner
    · have himage : ∀ p ∈ inner, dist (precutCurve D (t,p)) (basePoint H a x) < r := by
        intro p hp
        change dist (precutCurve D (0,p)) (basePoint H a x) < r/4 at hp
        calc
          dist (precutCurve D (t,p)) (basePoint H a x)
              ≤ dist (precutCurve D (t,p)) (precutCurve D (0,p)) +
                dist (precutCurve D (0,p)) (basePoint H a x) := dist_triangle _ _ _
          _ < r/2 + r/4 := add_lt_add (h.2.2.2 p) hp
          _ < r := by linarith
      have hzimg : dist (precutCurve D (t,z)) (basePoint H a x) < r := by
        rcases hin with hz | hw
        · exact himage z hz
        · rw [heq]; exact himage w hw
      have hwimg : dist (precutCurve D (t,w)) (basePoint H a x) < r := by
        rw [← heq]; exact hzimg
      obtain ⟨i, s, hs, hsz⟩ := hiso t (by simpa [Real.dist_eq] using h.2.1) z hzimg
      obtain ⟨j, u, hu, huw⟩ := hiso t (by simpa [Real.dist_eq] using h.2.1) w hwimg
      have hsa : |s| < 10 := abs_lt.mpr hs
      have hua : |u| < 10 := abs_lt.mpr hu
      have heRaw : tripleModel t i (D.radius*s) = tripleModel t j (D.radius*u) := by
        apply D.planeChart.injective
        change D.planeChart (tripleModel t i (D.radius*s)) = D.planeChart (tripleModel t j (D.radius*u))
        rw [← precutCurve_literal D h.2.2.1 i hsa, ← precutCurve_literal D h.2.2.1 j hua,
          hsz, huw]
        exact heq
      have hpair : (i,s) ≠ (j,u) := by
        intro he
        have hi : i = j := congrArg Prod.fst he
        have hs' : s = u := congrArg Prod.snd he
        apply hzw
        calc
          z = (D.fixedArcs i).chart s := hsz.symm
          _ = (D.fixedArcs j).chart u := by rw [hi, hs']
          _ = w := huw
      have hb := RawTripleCollisionBounds.scaled_collision_capture t D.radius
        (ne_of_gt D.radius_pos) i j s u hpair heRaw
      exact Or.inl ⟨i, j, s, u, hsa, hua, hsz.symm, huw.symm, hb.1, hb.2.1, hb.2.2⟩
    · exact Or.inr (T.capture t h.1 z (fun hz => hin (Or.inl hz))
        w (fun hw => hin (Or.inr hw)) hzw heq)
  · intro t ht
    exact (hball (by simpa [Metric.mem_ball, Real.dist_eq] using ht)).1

/-- The actual plateau clock for one normalized local move. -/
def quarterTime (ℓ : ℝ) : ℝ := -(1/4) + (1/2)*Real.smoothTransition ℓ

theorem quarterTime_smooth : ContDiff ℝ ∞ quarterTime :=
  contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)

theorem quarterTime_mem (ℓ : ℝ) : quarterTime ℓ ∈ UniformCutoffMotions.cutoffInterval := by
  have hlo := Real.smoothTransition.nonneg ℓ
  have hhi := Real.smoothTransition.le_one ℓ
  change -(1/4) ≤ quarterTime ℓ ∧ quarterTime ℓ ≤ 1/4
  dsimp [quarterTime]
  constructor <;> linarith

theorem quarterTime_left {ℓ : ℝ} (hℓ : ℓ ≤ 0) : quarterTime ℓ = quarterTime 0 := by
  simp [quarterTime, Real.smoothTransition.zero_of_nonpos hℓ, Real.smoothTransition.zero]

theorem quarterTime_right {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : quarterTime ℓ = quarterTime 1 := by
  simp [quarterTime, Real.smoothTransition.one_of_one_le hℓ, Real.smoothTransition.one]

/-- The SAME actual normalized movie with an all-real stationary clock. -/
def stationaryCurve {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ} (B : BufferedData D δ) (q : ℝ × Circle) : Plane :=
  normalizedCurve B (quarterTime q.1) q.2

/-- The literal changing source core. -/
def localCore {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ} (B : BufferedData D δ) : Set Circle :=
  {z | ∃ (i : Fin 3) (s : ℝ), |s| < 3/2 ∧ z = (B.core.arcs i).chart s}

def selectedExterior {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ} (B : BufferedData D δ) : Set Circle := (localCore B)ᶜ

/-- This actual compact source box contains the requested target-shaped radius
seven protected set, but does not include the whole final ten-parameter arcs. -/
def closedSourceBox {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ} (B : BufferedData D δ) : Set Circle :=
  ⋃ i : Fin 3, (B.core.arcs i).chart '' Icc (-8 : ℝ) 8

theorem localCore_isOpen {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ} (B : BufferedData D δ) : IsOpen (localCore B) := by
  have he : localCore B = ⋃ i : Fin 3, (B.core.arcs i).chart '' Ioo (-(3/2) : ℝ) (3/2) := by
    ext z
    simp only [localCore, mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨i,s,hs,rfl⟩
      exact ⟨i,s,abs_lt.mp hs,rfl⟩
    · rintro ⟨i,s,hs,rfl⟩
      exact ⟨i,s,abs_lt.mpr hs,rfl⟩
  rw [he]
  apply isOpen_iUnion
  intro i
  apply (B.core.arcs i).chart.isOpen_image_of_subset_source isOpen_Ioo
  intro s hs
  rw [(B.core.arcs i).source_eq]
  constructor <;> linarith [hs.1, hs.2]

theorem selectedExterior_isCompact {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ} (B : BufferedData D δ) : IsCompact (selectedExterior B) :=
  (localCore_isOpen B).isClosed_compl.isCompact

theorem closedSourceBox_isCompact {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ} (B : BufferedData D δ) : IsCompact (closedSourceBox B) := by
  apply isCompact_iUnion
  intro i
  apply isCompact_Icc.image_of_continuousOn
  apply (B.core.arcs i).smooth.continuousOn.mono
  intro s hs
  rw [(B.core.arcs i).source_eq]
  constructor <;> linarith [hs.1,hs.2]

theorem localCore_subset_closedSourceBox {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ} (B : BufferedData D δ) : localCore B ⊆ closedSourceBox B := by
  rintro z ⟨i,s,hs,rfl⟩
  apply mem_iUnion.mpr
  refine ⟨i,s,?_,rfl⟩
  have hh := abs_lt.mp hs
  constructor <;> linarith [hh.1,hh.2]

/-- A raw local pair at physical time delta*tau lies in the genuine normalized
quarter core of the SAME final source arcs. -/
theorem RawLocalCollision.in_normalized_core {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ} (B : BufferedData D δ) {τ : ℝ} (hτ : τ ∈ UniformCutoffMotions.cutoffInterval)
    {z w : Circle} (h : RawLocalCollision D (δ*τ) z w) :
    z ∈ localCore B ∧ w ∈ localCore B := by
  obtain ⟨i,j,s,u,hs,hu,hz,hw,hij,hbs,hbu⟩ := h
  have hδ := B.core.scale_pos
  have hτa : |τ| ≤ 1/4 := abs_le.mpr hτ
  have hparam : ∀ v : ℝ, |D.radius*v| ≤ |δ*τ| → |(D.radius/δ)*v| ≤ 1/4 := by
    intro v hv
    rw [show (D.radius/δ)*v = (D.radius*v)/δ by ring, abs_div, abs_of_pos hδ]
    apply (div_le_iff₀ hδ).mpr
    rw [abs_mul δ τ, abs_of_pos hδ] at hv
    have hh := mul_le_mul_of_nonneg_left hτa hδ.le
    nlinarith
  have hscale : ∀ v : ℝ, (δ/D.radius)*((D.radius/δ)*v) = v := by
    intro v
    field_simp [ne_of_gt D.radius_pos, ne_of_gt hδ]
  constructor
  · refine ⟨i,(D.radius/δ)*s,?_,?_⟩
    · have hh := hparam s hbs
      linarith
    · rw [B.core.arcs_formula, hscale]
      exact hz
  · refine ⟨j,(D.radius/δ)*u,?_,?_⟩
    · have hh := hparam u hbu
      linarith
    · rw [B.core.arcs_formula, hscale]
      exact hw

abbrev CoarseLabel {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    (T : CoarseTracking D) := DoubleLabel (fun z => precutCurve D (0,z)) T.innerᶜ

/-- Concrete exterior paths with the actual plateau clock. -/
def exteriorNode {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    (T : CoarseTracking D) (δ ℓ : ℝ) (c : CoarseLabel T) : Circle :=
  T.tracking.node c (δ*quarterTime ℓ)

/-- Actual supported node motion and all-pair selected completeness. Its
transversality field records the true pre-cut tangents; ambient cutoff
transport is a separate chain-rule consequence. -/
structure NodeMotion {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    (T : CoarseTracking D) {δ : ℝ} (B : BufferedData D δ) where
  clock_inside : ∀ ℓ, δ*quarterTime ℓ ∈ T.tracking.domain
  node_smooth : ∀ c : CoarseLabel T, ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (fun ℓ => exteriorNode T δ ℓ c)
  node_injective : ∀ ℓ, Injective (exteriorNode T δ ℓ)
  node_double : ∀ ℓ c, exteriorNode T δ ℓ c ≠ exteriorNode T δ ℓ c.swap ∧
    stationaryCurve B (ℓ,exteriorNode T δ ℓ c) = stationaryCurve B (ℓ,exteriorNode T δ ℓ c.swap)
  node_raw_transverse : ∀ ℓ c, LinearIndependent ℝ
    ![angularTangent (fun z => precutCurve D (δ*quarterTime ℓ,z)) (exteriorNode T δ ℓ c),
      angularTangent (fun z => precutCurve D (δ*quarterTime ℓ,z)) (exteriorNode T δ ℓ c.swap)]
  sourceMotion : ℝ → RelativeCirclePointMotion.CircleDiffeomorphism
  source_smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) (𝓡 1) ∞
    (fun q : ℝ × Circle => sourceMotion q.1 q.2)
  source_inverse_smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) (𝓡 1) ∞
    (fun q : ℝ × Circle => (sourceMotion q.1).symm q.2)
  source_zero : ∀ z, sourceMotion 0 z = z
  source_left : ∀ ℓ, ℓ ≤ 0 → sourceMotion ℓ = sourceMotion 0
  source_right : ∀ ℓ, 1 ≤ ℓ → sourceMotion ℓ = sourceMotion 1
  source_track : ∀ ℓ c, sourceMotion ℓ (exteriorNode T δ 0 c) = exteriorNode T δ ℓ c
  fixedNeighborhood : Set Circle
  fixedNeighborhood_open : IsOpen fixedNeighborhood
  sourceBox_subset : closedSourceBox B ⊆ fixedNeighborhood
  source_fixed : ∀ ℓ z, z ∈ fixedNeighborhood → sourceMotion ℓ z = z
  complete : ∀ ℓ z, z ∈ selectedExterior B → ∀ w, sourceMotion ℓ z ≠ w →
    stationaryCurve B (ℓ,sourceMotion ℓ z) = stationaryCurve B (ℓ,w) →
      ∃ c, sourceMotion ℓ z = exteriorNode T δ ℓ c ∧ w = exteriorNode T δ ℓ c.swap

/-- Actual finite path continuity separates the exterior nodes from a fixed
critical neighborhood. The SAME shrinking source box then avoids those nodes,
and the actual relative circle flow constructs one smooth supported family.
All selected fibre completeness follows from the proved coarse collision split. -/
theorem exists_supported_node_motion {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    (T : CoarseTracking D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ, 0 < δ → δ < ε → ∀ B : BufferedData D δ, Nonempty (NodeMotion T B) := by
  classical
  let S := angleTripleSupport x
  let : Fintype (CoarseLabel T) := T.tracking.labels_finite.fintype
  obtain ⟨L,hL,hLclosed,hSL,hLin⟩ :=
    exists_compact_closed_between S.finite_toSet.isCompact T.inner_open T.support_subset
  have hnode0 : ∀ c : CoarseLabel T, T.tracking.node c 0 ∉ L := by
    intro c hc
    rw [T.tracking.node_base c] at hc
    exact c.property.1.1 (hLin hc)
  have hnodecont : ∀ c : CoarseLabel T, ContinuousAt (T.tracking.node c) 0 := fun c =>
    (T.tracking.node_smooth c).continuousOn.continuousAt (T.tracking.open_domain.mem_nhds T.tracking.base_mem)
  have havoid : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ c : CoarseLabel T, T.tracking.node c t ∉ L :=
    Filter.eventually_all.mpr fun c =>
      (hnodecont c).preimage_mem_nhds (hLclosed.isOpen_compl.mem_nhds (hnode0 c))
  obtain ⟨ηN,hηN,hNball⟩ := Metric.mem_nhds_iff.mp havoid
  have harccont : ∀ i : Fin 3, ContinuousAt (D.fixedArcs i).chart 0 := by
    intro i
    apply (D.fixedArcs i).smooth.continuousOn.continuousAt
    apply (D.fixedArcs i).chart.open_source.mem_nhds
    rw [(D.fixedArcs i).source_eq]
    norm_num
  have harc0 : ∀ i : Fin 3, (D.fixedArcs i).chart 0 ∈ interior L := by
    intro i
    apply hSL
    rw [D.fixedArcs_base]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have harcs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : Fin 3, (D.fixedArcs i).chart s ∈ interior L :=
    Filter.eventually_all.mpr fun i =>
      (harccont i).preimage_mem_nhds (isOpen_interior.mem_nhds (harc0 i))
  obtain ⟨ηA,hηA,hAball⟩ := Metric.mem_nhds_iff.mp harcs
  let ε := min (4*T.timeRadius) (min (4*ηN) (ηA*D.radius/8))
  have hε : 0 < ε := lt_min (mul_pos (by norm_num) T.timeRadius_pos)
    (lt_min (mul_pos (by norm_num) hηN) (div_pos (mul_pos hηA D.radius_pos) (by norm_num)))
  refine ⟨ε,hε,?_⟩
  intro δ hδ hδε B
  have hδT : δ < 4*T.timeRadius := lt_of_lt_of_le hδε (min_le_left _ _)
  have hδN : δ < 4*ηN := lt_of_lt_of_le hδε ((min_le_right _ _).trans (min_le_left _ _))
  have hδA : δ < ηA*D.radius/8 := lt_of_lt_of_le hδε ((min_le_right _ _).trans (min_le_right _ _))
  have hquarter : ∀ ℓ, |quarterTime ℓ| ≤ 1/4 := fun ℓ => abs_le.mpr (quarterTime_mem ℓ)
  have htime : ∀ ℓ, |δ*quarterTime ℓ| < T.timeRadius := by
    intro ℓ
    rw [abs_mul,abs_of_pos hδ]
    have hh := mul_le_mul_of_nonneg_left (hquarter ℓ) hδ.le
    nlinarith
  have htimeN : ∀ ℓ, |δ*quarterTime ℓ| < ηN := by
    intro ℓ
    rw [abs_mul,abs_of_pos hδ]
    have hh := mul_le_mul_of_nonneg_left (hquarter ℓ) hδ.le
    nlinarith
  have hin : ∀ ℓ, δ*quarterTime ℓ ∈ T.tracking.domain := fun ℓ => T.tracking_time _ (htime ℓ)
  have hclock : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun ℓ => δ*quarterTime ℓ) :=
    (contDiff_const.mul quarterTime_smooth).contMDiff
  have hs : ∀ c : CoarseLabel T, ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (fun ℓ => exteriorNode T δ ℓ c) := by
    intro c
    apply contMDiffOn_univ.mp
    exact (T.tracking.node_smooth c).comp hclock.contMDiffOn (fun ℓ _ => hin ℓ)
  have hi : ∀ ℓ, Injective (exteriorNode T δ ℓ) := fun ℓ => T.tracking.node_injective _ (hin ℓ)
  have hboxL : closedSourceBox B ⊆ L := by
    intro z hz
    obtain ⟨i,s,hs,hz⟩ := mem_iUnion.mp hz
    subst z
    apply interior_subset
    rw [B.core.arcs_formula]
    apply (hAball ?_) i
    have hsa : |s| ≤ 8 := abs_le.mpr hs
    have hratio : 0 < δ/D.radius := div_pos hδ D.radius_pos
    have hb : |(δ/D.radius)*s| < ηA := by
      rw [abs_mul,abs_of_pos hratio]
      calc
        δ/D.radius*|s| ≤ δ/D.radius*8 := mul_le_mul_of_nonneg_left hsa hratio.le
        _ = (8*δ)/D.radius := by ring
        _ < ηA := (div_lt_iff₀ D.radius_pos).mpr (by nlinarith)
    simpa [Metric.mem_ball,Real.dist_eq,abs_div] using hb
  have hnL : ∀ ℓ c, exteriorNode T δ ℓ c ∉ L := by
    intro ℓ c
    exact (hNball (by simpa [Metric.mem_ball,Real.dist_eq] using htimeN ℓ)) c
  have hav : ∀ ℓ ∈ Icc (0 : ℝ) 1, ∀ c, exteriorNode T δ ℓ c ∉ closedSourceBox B :=
    fun ℓ _ c hc => hnL ℓ c (hboxL hc)
  have hl : ∀ ℓ, ℓ ≤ 0 → exteriorNode T δ ℓ = exteriorNode T δ 0 := by
    intro ℓ hℓ
    funext c
    simp only [exteriorNode,quarterTime_left hℓ]
  have hr : ∀ ℓ, 1 ≤ ℓ → exteriorNode T δ ℓ = exteriorNode T δ 1 := by
    intro ℓ hℓ
    funext c
    simp only [exteriorNode,quarterTime_right hℓ]
  obtain ⟨ρ,hρ,hρi,hρ0,hρl,hρr,htrack,V,hV,hboxV,hfix⟩ :=
    RelativeCirclePointMotion.exists_relative_circleFamily hs (fun ℓ _ => hi ℓ)
      (closedSourceBox B) (closedSourceBox_isCompact B).isClosed hav hl hr
  refine ⟨{ clock_inside := hin
            node_smooth := hs
            node_injective := hi
            node_double := ?_
            node_raw_transverse := ?_
            sourceMotion := ρ
            source_smooth := hρ
            source_inverse_smooth := hρi
            source_zero := hρ0
            source_left := hρl
            source_right := hρr
            source_track := htrack
            fixedNeighborhood := V
            fixedNeighborhood_open := hV
            sourceBox_subset := hboxV
            source_fixed := hfix
            complete := ?_ }⟩
  · intro ℓ c
    have hh := T.tracking.node_double _ (hin ℓ) c
    refine ⟨hh.1,?_⟩
    exact (normalizedCurve_fibre_iff_precut B (quarterTime ℓ) _ _).mpr hh.2
  · intro ℓ c
    exact T.tracking.node_transverse _ (hin ℓ) c
  · intro ℓ z hz w hzw heq
    have heΓ : precutCurve D (δ*quarterTime ℓ,ρ ℓ z) = precutCurve D (δ*quarterTime ℓ,w) :=
      (normalizedCurve_fibre_iff_precut B (quarterTime ℓ) _ _).mp heq
    rcases T.capture _ (htime ℓ) _ _ hzw heΓ with hlocal | hnode
    · have hzcore := (hlocal.in_normalized_core B (quarterTime_mem ℓ)).1
      have hzbox := localCore_subset_closedSourceBox B hzcore
      have hself : ρ ℓ z = z := (ρ ℓ).injective (hfix ℓ (ρ ℓ z) (hboxV hzbox))
      rw [hself] at hzcore
      exact False.elim (hz hzcore)
    · exact hnode

/-- Generic actual RIII data construct one finite exterior label package and
one supported jointly smooth source family on every sufficiently small SAME
buffered scale. Completeness and protected support are derived conclusions. -/
theorem generic_supported_exterior_nodes {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U) :
    ∃ T : CoarseTracking D, ∃ ε : ℝ, 0 < ε ∧ ∀ δ, 0 < δ → δ < ε →
      ∀ B : BufferedData D δ, Nonempty (NodeMotion T B) := by
  obtain ⟨T⟩ := exists_coarse_tracking hH hg x hx hz D
  obtain ⟨ε,hε,hm⟩ := exists_supported_node_motion T
  exact ⟨T,ε,hε,hm⟩

/-- The actual derivative of a genuine plane diffeomorphism is injective. -/
theorem planeDiffeomorph_fderiv_injective (e : Plane ≃ₘ[ℝ] Plane) (y : Plane) :
    Injective (fderiv ℝ e y) := by
  let L := fderiv ℝ e y
  let M := fderiv ℝ e.symm (e y)
  have he : HasFDerivAt e L y := (e.contMDiff.contDiff.differentiable (by simp) y).hasFDerivAt
  have hi : HasFDerivAt e.symm M (e y) :=
    (e.symm.contMDiff.contDiff.differentiable (by simp) (e y)).hasFDerivAt
  have hid : HasFDerivAt (e.symm ∘ e) (ContinuousLinearMap.id ℝ Plane) y := by
    convert (hasFDerivAt_id y) using 1
    funext z
    exact e.symm_apply_apply z
  have hML : M.comp L = ContinuousLinearMap.id ℝ Plane := (hi.comp y he).unique hid
  have hleft : ∀ v : Plane, M (L v) = v := by
    intro v
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using congrArg (fun f => f v) hML
  intro v w hvw
  rw [← hleft v,← hleft w,hvw]

/-- The target chain rule acts on the genuine angular derivative. -/
theorem angularTangent_target_diffeomorph {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ,Plane) ∞ γ) (e : Plane ≃ₘ[ℝ] Plane) (z : Circle) :
    angularTangent (e ∘ γ) z = (fderiv ℝ e (γ z)) (angularTangent γ z) := by
  have he : HasFDerivAt e (fderiv ℝ e (γ z)) (γ (z*Circle.exp 0)) := by
    simpa using (e.contMDiff.contDiff.differentiable (by simp) (γ z)).hasFDerivAt
  have hd := he.comp_hasDerivAt 0 (DiagramStability.angular_hasDerivAt hγ z)
  exact hd.deriv

/-- A genuine global target diffeomorphism preserves actual pair transversality. -/
theorem transverse_target_diffeomorph {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ,Plane) ∞ γ) (e : Plane ≃ₘ[ℝ] Plane)
    (z w : Circle) (heq : γ z = γ w)
    (hli : LinearIndependent ℝ ![angularTangent γ z,angularTangent γ w]) :
    LinearIndependent ℝ ![angularTangent (e ∘ γ) z,angularTangent (e ∘ γ) w] := by
  rw [angularTangent_target_diffeomorph hγ,angularTangent_target_diffeomorph hγ,← heq]
  let L := fderiv ℝ e (γ z)
  have hm := hli.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr (planeDiffeomorph_fderiv_injective e (γ z)))
  convert hm using 1
  funext i
  fin_cases i <;> rfl

/-- One actual diffeomorphism performs the SAME final cutoff conjugation. -/
def postcutDiffeomorph {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ} (B : BufferedData D δ) (τ : ℝ) : Plane ≃ₘ[ℝ] Plane :=
  B.core.chart.symm.trans ((B.core.cutoffMotion τ).trans B.core.chart)

/-- The exposed normalized node tangents are genuine transverse tangents. -/
theorem NodeMotion.normalized_transverse {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ H)
    {a : Param} {x : AngleConfig 3} {U : Set PlanarMovieJets.Plane}
    {D : CoordinateData H a x (basePoint H a x) U} {T : CoarseTracking D}
    {δ : ℝ} {B : BufferedData D δ} (N : NodeMotion T B) (ℓ : ℝ) (c : CoarseLabel T) :
    LinearIndependent ℝ
      ![angularTangent (fun z => stationaryCurve B (ℓ,z)) (exteriorNode T δ ℓ c),
        angularTangent (fun z => stationaryCurve B (ℓ,z)) (exteriorNode T δ ℓ c.swap)] := by
  have hγ : ContMDiff (𝓡 1) 𝓘(ℝ,Plane) ∞ (fun z => precutCurve D (δ*quarterTime ℓ,z)) :=
    (precutCurve_smooth hH D).comp (contMDiff_const.prodMk contMDiff_id)
  have heq := (T.tracking.node_double _ (N.clock_inside ℓ) c).2
  have hfun : (fun z => stationaryCurve B (ℓ,z)) =
      postcutDiffeomorph B (quarterTime ℓ) ∘ (fun z => precutCurve D (δ*quarterTime ℓ,z)) := by
    funext z
    exact normalizedCurve_eq_precut B (quarterTime ℓ) z
  rw [hfun]
  exact transverse_target_diffeomorph hγ _ _ _ heq (N.node_raw_transverse ℓ c)

/-- The actual plateau normalized family is jointly smooth. -/
theorem stationaryCurve_smooth {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ H)
    {a : Param} {x : AngleConfig 3} {U : Set PlanarMovieJets.Plane}
    {D : CoordinateData H a x (basePoint H a x) U} {δ : ℝ} (B : BufferedData D δ) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Plane) ∞ (stationaryCurve B) := by
  have hmovie : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Plane) ∞
      (fun q : ℝ × Circle => planeFamily H a (x.1+δ*q.1) (B.core.sourceMotion q.1 q.2)) :=
    (planeFamily_contMDiff hH a).comp
      ((contMDiff_const.add (contMDiff_const.mul contMDiff_fst)).prodMk B.core.sourceMotion_smooth)
  have hn : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Plane) ∞
      (fun q : ℝ × Circle => normalizedCurve B q.1 q.2) :=
    B.core.planeMotion_smooth.contMDiff.comp (contMDiff_fst.prodMk_space hmovie)
  exact hn.comp ((quarterTime_smooth.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

/-- Global normalized regularity and actual supported exterior motion are
constructed simultaneously on a uniform sufficiently small physical scale. -/
theorem generic_supported_exterior_nodes_regular {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    {U : Set PlanarMovieJets.Plane} (D : CoordinateData H a x (basePoint H a x) U) :
    ∃ T : CoarseTracking D, ∃ ε : ℝ, 0 < ε ∧ ∀ δ, 0 < δ → δ < ε →
      ∀ B : BufferedData D δ, ∃ _N : NodeMotion T B, ∀ ℓ z,
        IsDiffImmersionAt (𝓡 1) 𝓘(ℝ,Plane) (fun w => stationaryCurve B (ℓ,w)) z := by
  have hS := angleTripleEvent x hx hz
  have hshift : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Plane) ∞
      (fun q : ℝ × Circle => planeFamily H a (x.1+q.1) q.2) :=
    (planeFamily_contMDiff hH a).comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)
  have hreg := RelativeCrossingStability.eventually_regular hshift
    (p₀ := (0 : ℝ)) (fun z => by simpa only [add_zero] using triple_slice_isDiffImmersion hH hg hx.1 hS z)
  obtain ⟨η,hη,hregball⟩ := Metric.mem_nhds_iff.mp hreg
  obtain ⟨T,ε,hε,hm⟩ := generic_supported_exterior_nodes hH hg x hx hz D
  refine ⟨T,min ε (4*η),lt_min hε (mul_pos (by norm_num) hη),?_⟩
  intro δ hδ hδmin B
  obtain ⟨N⟩ := hm δ hδ (lt_of_lt_of_le hδmin (min_le_left _ _)) B
  refine ⟨N,?_⟩
  intro ℓ z
  have hδε : δ < 4*η := lt_of_lt_of_le hδmin (min_le_right _ _)
  have ht : |δ*quarterTime ℓ| < η := by
    rw [abs_mul,abs_of_pos hδ]
    have hh := mul_le_mul_of_nonneg_left (abs_le.mpr (quarterTime_mem ℓ)) hδ.le
    nlinarith
  have htm : δ*quarterTime ℓ ∈ Metric.ball (0 : ℝ) η := by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
  have hf := hregball htm (B.core.sourceMotion (quarterTime ℓ) z)
  have hs := ((B.core.sourceMotion (quarterTime ℓ)).isLocalDiffeomorph z).isDiffImmersionAt (by simp)
  have hp := ((B.core.planeMotion (quarterTime ℓ)).isLocalDiffeomorph
    (planeFamily H a (x.1+δ*quarterTime ℓ) (B.core.sourceMotion (quarterTime ℓ) z))).isDiffImmersionAt (by simp)
  exact hp.comp (f := fun w => planeFamily H a (x.1+δ*quarterTime ℓ) (B.core.sourceMotion (quarterTime ℓ) w)) (hf.comp hs)

@[simp] theorem quarterTime_zero : quarterTime 0 = Reidemeister.beforeTime := by
  norm_num [quarterTime,Reidemeister.beforeTime,Real.smoothTransition.zero]

@[simp] theorem quarterTime_one : quarterTime 1 = Reidemeister.afterTime := by
  norm_num [quarterTime,Reidemeister.afterTime,Real.smoothTransition.one]

theorem stationaryCurve_left {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ} (B : BufferedData D δ) {ℓ : ℝ} (hℓ : ℓ ≤ 0) (z : Circle) :
    stationaryCurve B (ℓ,z) = stationaryCurve B (0,z) := by
  simp only [stationaryCurve,quarterTime_left hℓ]

theorem stationaryCurve_right {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {δ : ℝ} (B : BufferedData D δ) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (z : Circle) :
    stationaryCurve B (ℓ,z) = stationaryCurve B (1,z) := by
  simp only [stationaryCurve,quarterTime_right hℓ]

/-- Actual original-movie nodes, with the source-coordinate change undone. -/
def originalExteriorNode {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    (T : CoarseTracking D) (δ ℓ : ℝ) (c : CoarseLabel T) : Circle :=
  D.sourceMotion (δ*quarterTime ℓ) (exteriorNode T δ ℓ c)

/-- The normalized label is literally the original node pulled back by the
SAME actual source diffeomorphism; there is no independent chart selection. -/
theorem originalExteriorNode_inverse {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    (T : CoarseTracking D) (δ ℓ : ℝ) (c : CoarseLabel T) :
    (D.sourceMotion (δ*quarterTime ℓ)).symm (originalExteriorNode T δ ℓ c) = exteriorNode T δ ℓ c :=
  (D.sourceMotion (δ*quarterTime ℓ)).symm_apply_apply _

theorem NodeMotion.original_node_double {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {T : CoarseTracking D} {δ : ℝ} {B : BufferedData D δ} (N : NodeMotion T B)
    (ℓ : ℝ) (c : CoarseLabel T) :
    originalExteriorNode T δ ℓ c ≠ originalExteriorNode T δ ℓ c.swap ∧
      planeFamily H a (x.1+δ*quarterTime ℓ) (originalExteriorNode T δ ℓ c) =
        planeFamily H a (x.1+δ*quarterTime ℓ) (originalExteriorNode T δ ℓ c.swap) := by
  have hh := T.tracking.node_double _ (N.clock_inside ℓ) c
  refine ⟨fun h => hh.1 ((D.sourceMotion (δ*quarterTime ℓ)).injective h),?_⟩
  exact (precutCurve_fibre_iff D (δ*quarterTime ℓ) _ _).mp hh.2

theorem NodeMotion.original_node_smooth {H : Homotopy} {a : Param} {x : AngleConfig 3}
    {U : Set PlanarMovieJets.Plane} {D : CoordinateData H a x (basePoint H a x) U}
    {T : CoarseTracking D} {δ : ℝ} {B : BufferedData D δ} (N : NodeMotion T B)
    (c : CoarseLabel T) : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (fun ℓ => originalExteriorNode T δ ℓ c) :=
  D.sourceMotion_smooth.comp
    (((contDiff_const.mul quarterTime_smooth).contMDiff).prodMk (N.node_smooth c))
end KnotHolonomy.Unknotting.DiagramEquivalence.TripleExteriorNodes










