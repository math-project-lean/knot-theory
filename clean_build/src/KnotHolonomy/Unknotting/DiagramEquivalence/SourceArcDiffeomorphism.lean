import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramMoves
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extension of an actual source-coordinate diffeomorphism

A real diffeomorphism fixing `|s| ≥ 1` is conjugated through an actual
`Reidemeister.SourceArc`, and extended by the identity on the rest of the circle.
The compact coordinate core supplies the boundary collar used in the smoothness
proof. No global extension or isotopy is assumed.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence.SourceArcDiffeomorphism

attribute [local instance] Classical.propDecidable

abbrev RealDiffeomorphism := ℝ ≃ₘ[ℝ] ℝ
abbrev CircleDiffeomorphism := Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle

/-- The literal compact core of the given coordinate arc. -/
def core (a : Reidemeister.SourceArc) : Set Circle := a.chart '' Icc (-1 : ℝ) 1

theorem core_isCompact (a : Reidemeister.SourceArc) : IsCompact (core a) := by
  apply isCompact_Icc.image_of_continuousOn
  exact a.chart.continuousOn.mono (by
    intro s hs
    rw [a.source_eq]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)

theorem core_subset_target (a : Reidemeister.SourceArc) : core a ⊆ a.chart.target := by
  rintro x ⟨s, hs, rfl⟩
  apply a.chart.map_source
  rw [a.source_eq]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Literal conjugation on the open target and identity elsewhere. -/
def extendFun (a : Reidemeister.SourceArc) (f : ℝ → ℝ) (x : Circle) : Circle :=
  if x ∈ a.chart.target then a.chart (f (a.chart.symm x)) else x

theorem extendFun_chart (a : Reidemeister.SourceArc) (f : ℝ → ℝ)
    (s : ℝ) (hs : s ∈ a.chart.source) :
    extendFun a f (a.chart s) = a.chart (f s) := by
  simp only [extendFun, ite_eq_left (a.chart.map_source hs), a.chart.left_inv hs]

theorem extendFun_fixed (a : Reidemeister.SourceArc) (f : ℝ → ℝ)
    (x : Circle) (hx : x ∉ a.chart.target) : extendFun a f x = x := by
  simp only [extendFun, ite_eq_right hx]

/-- The compact core contains every possible nonidentity point. -/
theorem extendFun_fixed_off_core (a : Reidemeister.SourceArc) (f : ℝ → ℝ)
    (hfix : ∀ s, 1 ≤ |s| → f s = s) (x : Circle) (hx : x ∉ core a) :
    extendFun a f x = x := by
  by_cases ht : x ∈ a.chart.target
  · have hs : 1 ≤ |a.chart.symm x| := by
      by_contra hn
      have hb : |a.chart.symm x| < 1 := lt_of_not_ge hn
      apply hx
      exact ⟨a.chart.symm x, (abs_le.mp hb.le), a.chart.right_inv ht⟩
    simp only [extendFun, ite_eq_left ht, hfix _ hs, a.chart.right_inv ht]
  · exact extendFun_fixed a f x ht

/-- Smoothness across the arc boundary follows from the open complement of
its compact core. Inside the target it follows from actual chart composition. -/
theorem extendFun_contMDiff (a : Reidemeister.SourceArc) (f : ℝ → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f)
    (hm : MapsTo f a.chart.source a.chart.source)
    (hfix : ∀ s, 1 ≤ |s| → f s = s) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (extendFun a f) := by
  intro x
  by_cases ht : x ∈ a.chart.target
  · have hi : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ a.chart.symm x :=
      (a.inverse_smooth x ht).contMDiffAt (a.chart.open_target.mem_nhds ht)
    have hs := hm (a.chart.map_target ht)
    have ho : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ a.chart (f (a.chart.symm x)) :=
      (a.smooth _ hs).contMDiffAt (a.chart.open_source.mem_nhds hs)
    apply (ho.comp x (hf.contMDiffAt.comp x hi)).congr_of_eventuallyEq
    filter_upwards [a.chart.open_target.mem_nhds ht] with y hy
    simp only [extendFun, ite_eq_left hy, comp_apply]
  · have hc : x ∉ core a := fun hx => ht (core_subset_target a hx)
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [(core_isCompact a).isClosed.isOpen_compl.mem_nhds hc] with y hy
    exact extendFun_fixed_off_core a f hfix y hy

/-- Fixing the real collar fixes it for the actual inverse too. -/
theorem symm_fixed (e : RealDiffeomorphism) (hfix : ∀ s, 1 ≤ |s| → e s = s)
    (s : ℝ) (hs : 1 ≤ |s|) : e.symm s = s := by
  apply e.injective
  change e (e.symm s) = e s
  rw [e.apply_symm_apply, hfix s hs]

/-- A continuous injective real map fixing both collars preserves order. -/
theorem strictMono (e : RealDiffeomorphism) (hfix : ∀ s, 1 ≤ |s| → e s = s) :
    StrictMono e := by
  rcases e.contMDiff.continuous.strictMono_of_inj e.injective with hm | ha
  · exact hm
  · have hb := ha (by norm_num : (-1 : ℝ) < 1)
    rw [hfix (-1) (by norm_num), hfix 1 (by norm_num)] at hb
    norm_num at hb

/-- A compactly supported real source change preserves the literal chart
source; injectivity excludes escape to a fixed exterior point. -/
theorem mapsTo_source (a : Reidemeister.SourceArc) (e : RealDiffeomorphism)
    (hfix : ∀ s, 1 ≤ |s| → e s = s) : MapsTo e a.chart.source a.chart.source := by
  intro s hs
  by_cases he : 1 ≤ |e s|
  · have hsame : e s = s := e.injective (hfix (e s) he)
    simpa only [hsame] using hs
  · rw [a.source_eq]
    have hb := abs_lt.mp (lt_of_not_ge he)
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- The pointwise inverse is the same literal construction from `e.symm`. -/
theorem extendFun_inverse (a : Reidemeister.SourceArc) (e : RealDiffeomorphism)
    (hfix : ∀ s, 1 ≤ |s| → e s = s) (x : Circle) :
    extendFun a e.symm (extendFun a e x) = x := by
  by_cases ht : x ∈ a.chart.target
  · have hs := a.chart.map_target ht
    have he := mapsTo_source a e hfix hs
    simp only [extendFun, ite_eq_left ht, ite_eq_left (a.chart.map_source he),
      a.chart.left_inv he, e.symm_apply_apply, a.chart.right_inv ht]
  · rw [extendFun_fixed a e x ht, extendFun_fixed a e.symm x ht]

/-- Actual global circle diffeomorphism constructed from the given real map. -/
def extend (a : Reidemeister.SourceArc) (e : RealDiffeomorphism)
    (hfix : ∀ s, 1 ≤ |s| → e s = s) : CircleDiffeomorphism where
  toEquiv := {
    toFun := extendFun a e
    invFun := extendFun a e.symm
    left_inv := extendFun_inverse a e hfix
    right_inv := by
      intro x
      exact
        extendFun_inverse a e.symm (symm_fixed e hfix) x }
  contMDiff_toFun := extendFun_contMDiff a e e.contMDiff (mapsTo_source a e hfix) hfix
  contMDiff_invFun := extendFun_contMDiff a e.symm e.symm.contMDiff
    (mapsTo_source a e.symm (symm_fixed e hfix)) (symm_fixed e hfix)

/-- Exact conjugation at every point of the actual source interval. -/
theorem extend_chart (a : Reidemeister.SourceArc) (e : RealDiffeomorphism)
    (hfix : ∀ s, 1 ≤ |s| → e s = s) (s : ℝ) (hs : s ∈ Ioo (-10 : ℝ) 10) :
    extend a e hfix (a.chart s) = a.chart (e s) :=
  extendFun_chart a e s (by simpa only [a.source_eq] using hs)

/-- The global change fixes the exterior of the actual arc. -/
theorem extend_fixed (a : Reidemeister.SourceArc) (e : RealDiffeomorphism)
    (hfix : ∀ s, 1 ≤ |s| → e s = s) (x : Circle) (hx : x ∉ a.chart.target) :
    extend a e hfix x = x := extendFun_fixed a e x hx

/-- The inverse is conjugation through the same actual arc. -/
theorem extend_symm_chart (a : Reidemeister.SourceArc) (e : RealDiffeomorphism)
    (hfix : ∀ s, 1 ≤ |s| → e s = s) (s : ℝ) (hs : s ∈ Ioo (-10 : ℝ) 10) :
    (extend a e hfix).symm (a.chart s) = a.chart (e.symm s) :=
  extendFun_chart a e.symm s (by simpa only [a.source_eq] using hs)

/-- All actual nonidentity points lie in one explicit compact source core. -/
theorem extend_fixed_off_core (a : Reidemeister.SourceArc) (e : RealDiffeomorphism)
    (hfix : ∀ s, 1 ≤ |s| → e s = s) (x : Circle) (hx : x ∉ core a) :
    extend a e hfix x = x := extendFun_fixed_off_core a e hfix x hx

/-- The target is preserved by the actual extension. -/
theorem extend_mem_target (a : Reidemeister.SourceArc) (e : RealDiffeomorphism)
    (hfix : ∀ s, 1 ≤ |s| → e s = s) (x : Circle) (hx : x ∈ a.chart.target) :
    extend a e hfix x ∈ a.chart.target := by
  change extendFun a e x ∈ a.chart.target
  simp only [extendFun, ite_eq_left hx]
  exact a.chart.map_source (mapsTo_source a e hfix (a.chart.map_target hx))

/-- The same fixed compact core makes a family jointly smooth, including at
all points on the boundary of the actual open arc. -/
theorem extendFun_family_contMDiff (a : Reidemeister.SourceArc) (f : ℝ → ℝ → ℝ)
    (hf : ContDiff ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2))
    (hm : ∀ t, MapsTo (f t) a.chart.source a.chart.source)
    (hfix : ∀ t s, 1 ≤ |s| → f t s = s) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun q : ℝ × Circle => extendFun a (f q.1) q.2) := by
  intro q
  by_cases ht : q.2 ∈ a.chart.target
  · have hi : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ a.chart.symm q.2 :=
      (a.inverse_smooth q.2 ht).contMDiffAt (a.chart.open_target.mem_nhds ht)
    have hp : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun p : ℝ × Circle => (p.1, a.chart.symm p.2)) q :=
      contMDiffAt_fst.prodMk_space (hi.comp q contMDiffAt_snd)
    have hs := hm q.1 (a.chart.map_target ht)
    have ho : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ a.chart (f q.1 (a.chart.symm q.2)) :=
      (a.smooth _ hs).contMDiffAt (a.chart.open_source.mem_nhds hs)
    apply (ho.comp q (hf.contMDiff.contMDiffAt.comp q hp)).congr_of_eventuallyEq
    filter_upwards [(a.chart.open_target.preimage continuous_snd).mem_nhds ht] with p hp
    change p.2 ∈ a.chart.target at hp
    simp only [extendFun, ite_eq_left hp, comp_apply]
  · have hc : q.2 ∉ core a := fun hx => ht (core_subset_target a hx)
    apply contMDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [((core_isCompact a).isClosed.isOpen_compl.preimage
      continuous_snd).mem_nhds hc] with p hp
    exact extendFun_fixed_off_core a (f p.1) (hfix p.1) p.2 hp

/-- Extend every actual real-time slice through the same actual source arc. -/
def extendFamily (a : Reidemeister.SourceArc) (ρ : ℝ → RealDiffeomorphism)
    (hfix : ∀ t s, 1 ≤ |s| → ρ t s = s) : ℝ → CircleDiffeomorphism :=
  fun t => extend a (ρ t) (hfix t)

/-- Actual joint smoothness of the constructed circle family. -/
theorem extendFamily_contMDiff (a : Reidemeister.SourceArc) (ρ : ℝ → RealDiffeomorphism)
    (hfix : ∀ t s, 1 ≤ |s| → ρ t s = s)
    (hρ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ρ p.1 p.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun q : ℝ × Circle => extendFamily a ρ hfix q.1 q.2) :=
  extendFun_family_contMDiff a (fun t => ρ t) hρ
    (fun t => mapsTo_source a (ρ t) (hfix t)) hfix

/-- Actual joint smoothness of the inverse family, proved through the same
compact boundary collar rather than inferred from slice smoothness. -/
theorem extendFamily_symm_contMDiff (a : Reidemeister.SourceArc) (ρ : ℝ → RealDiffeomorphism)
    (hfix : ∀ t s, 1 ≤ |s| → ρ t s = s)
    (hρi : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (ρ p.1).symm p.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun q : ℝ × Circle => (extendFamily a ρ hfix q.1).symm q.2) :=
  extendFun_family_contMDiff a (fun t => (ρ t).symm) hρi
    (fun t => mapsTo_source a (ρ t).symm (symm_fixed (ρ t) (hfix t)))
    (fun t => symm_fixed (ρ t) (hfix t))

end KnotHolonomy.Unknotting.DiagramEquivalence.SourceArcDiffeomorphism




