import KnotHolonomy.Dots.Development.ImmersedCobordism.DoubleSheetExtension

/-! # The actual double fiber and compact isolation from every other disk sheet -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The entire closed-disk fiber of an actual double image has exactly its two
interior preimages. Boundary preimages are excluded by the literal collar/norm. -/
theorem closed_double_fiber (d : ImmersedDisk K) {p q x : E2}
    (hp : p ∈ interiorD2) (hq : q ∈ interiorD2) (hne : p ≠ q) (hpq : d.map p = d.map q)
    (hx : x ∈ closedD2) (hxp : d.map x = d.map p) : x = p ∨ x = q := by
  have hxi := interior_of_closed_preimage d hp hx hxp
  rcases d.noTriple p hp q hq x hxi hpq hxp.symm with h | h | h
  · exact (hne h).elim
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- Compactness isolates the actual two-preimage fiber in any proved open source
neighborhood containing both preimages. -/
theorem exists_two_sheet_ambient_isolation (d : ImmersedDisk K) {p q : E2}
    (hp : p ∈ interiorD2) (hq : q ∈ interiorD2) (hne : p ≠ q) (hpq : d.map p = d.map q)
    {U : Set E2} (hU : IsOpen U) (hpU : p ∈ U) (hqU : q ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ closedD2,
      d.map x ∈ Metric.ball (d.map p) ε → x ∈ U := by
  have hc : IsCompact (closedD2 \ U) := (isCompact_closedBall (0 : E2) 1).diff hU
  have hi : IsClosed (d.map '' (closedD2 \ U)) := (hc.image d.smooth.continuous).isClosed
  have hy : d.map p ∉ d.map '' (closedD2 \ U) := by
    rintro ⟨x, hx, heq⟩
    rcases closed_double_fiber d hp hq hne hpq hx.1 heq with rfl | rfl
    · exact hx.2 hpU
    · exact hx.2 hqU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hi.isOpen_compl.mem_nhds hy)
  refine ⟨ε, hε, ?_⟩
  intro x hx hnear
  by_contra hn
  exact hsub hnear ⟨x, ⟨hx, hn⟩, rfl⟩

/-- The first actual source patch inside the coordinate chart and the actual open disk. -/
def firstSheetPatch (e : OpenPartialHomeomorph E4 E4) (p : E2) : Set E2 :=
  (fun x => sourcePlane (x - p)) ⁻¹' e.source ∩ interiorD2

def secondSheetPatch (e : OpenPartialHomeomorph E4 E4) (q : E2) : Set E2 :=
  (fun x => secondPlane (x - q)) ⁻¹' e.source ∩ interiorD2

theorem firstSheetPatch_isOpen (e : OpenPartialHomeomorph E4 E4) (p : E2) : IsOpen (firstSheetPatch e p) :=
  (e.open_source.preimage (sourcePlane.continuous.comp (continuous_id.sub continuous_const))).inter Metric.isOpen_ball

theorem secondSheetPatch_isOpen (e : OpenPartialHomeomorph E4 E4) (q : E2) : IsOpen (secondSheetPatch e q) :=
  (e.open_source.preimage (secondPlane.continuous.comp (continuous_id.sub continuous_const))).inter Metric.isOpen_ball

/-- The two actual chart patches are disjoint, by the literal two-plane identities
and chart injectivity, not by an assumed sheet-separation certificate. -/
theorem double_sheet_patches_disjoint (d : ImmersedDisk K) {p q : E2} (hne : p ≠ q)
    (e : OpenPartialHomeomorph E4 E4)
    (hfirst : ∀ u, e (sourcePlane u) = d.map (p + u))
    (hsecond : ∀ u, e (secondPlane u) = d.map (q + u)) :
    Disjoint (firstSheetPatch e p) (secondSheetPatch e q) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have him : e (sourcePlane (x - p)) = e (secondPlane (x - q)) := by
    rw [hfirst, hsecond]
    congr 1; abel
  have hcoords := e.injOn hx.1 hy.1 him
  obtain ⟨hp0, hq0⟩ := (sourcePlane_eq_secondPlane_iff _ _).mp hcoords
  exact hne ((sub_eq_zero.mp hp0).symm.trans (sub_eq_zero.mp hq0))

/-- The actual chart excludes every other sheet of the compact closed disk.
Every retained preimage has the literal inverse coordinate in one of the two
standard coordinate planes. The frozen determinant sign is preserved. -/
theorem exists_isolated_double_sheet_chart (d : ImmersedDisk K) {p q : E2}
    (hp : p ∈ interiorD2) (hq : q ∈ interiorD2) (hne : p ≠ q) (hpq : d.map p = d.map q) :
    ∃ e : OpenPartialHomeomorph E4 E4,
      (∀ v, e v = doubleSheetExtension d p q v) ∧
      (0 : E4) ∈ e.source ∧ ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      e.target ⊆ Metric.ball (0 : E4) 1 ∧
      (∀ u, e (sourcePlane u) = d.map (p + u)) ∧
      (∀ u, e (secondPlane u) = d.map (q + u)) ∧
      (∀ v ∈ e.source,
        0 < doublePointDeterminant d.map p q * LinearMap.det (fderiv ℝ e v).toLinearMap) ∧
      (∀ x ∈ closedD2, d.map x ∈ e.target →
        (sourcePlane (x - p) ∈ e.source ∧ e.symm (d.map x) = sourcePlane (x - p)) ∨
        (secondPlane (x - q) ∈ e.source ∧ e.symm (d.map x) = secondPlane (x - q))) := by
  obtain ⟨e₀, he₀, h0, hs, hi, ht, hf, hg, hsign⟩ := exists_double_sheet_chart d hp hq hne hpq
  let W := firstSheetPatch e₀ p ∪ secondSheetPatch e₀ q
  have hW : IsOpen W := (firstSheetPatch_isOpen e₀ p).union (secondSheetPatch_isOpen e₀ q)
  have hpW : p ∈ W := Or.inl ⟨by simpa using h0, hp⟩
  have hqW : q ∈ W := Or.inr ⟨by simpa using h0, hq⟩
  obtain ⟨ε, hε, hiso⟩ := exists_two_sheet_ambient_isolation d hp hq hne hpq hW hpW hqW
  let U : Set E4 := e₀ ⁻¹' Metric.ball (d.map p) ε
  have hU : IsOpen U := Metric.isOpen_ball.preimage hs.continuous
  let e := e₀.restrOpen U hU
  have h00 : e₀ 0 = d.map p := by simpa using hf (0 : E2)
  have h0U : (0 : E4) ∈ U := by
    change e₀ 0 ∈ Metric.ball (d.map p) ε
    rw [h00]
    exact Metric.mem_ball_self hε
  have hfirst : ∀ u, e (sourcePlane u) = d.map (p + u) := hf
  have hsecond : ∀ u, e (secondPlane u) = d.map (q + u) := hg
  refine ⟨e, he₀, ⟨h0, h0U⟩, hs, hi.mono inter_subset_left,
    fun y hy => ht hy.1, hfirst, hsecond, fun v hv => hsign v hv.1, ?_⟩
  intro x hx hxt
  have hnear : d.map x ∈ Metric.ball (d.map p) ε := by
    have hh := (e.map_target hxt).2
    change e (e.symm (d.map x)) ∈ Metric.ball (d.map p) ε at hh
    rwa [e.right_inv hxt] at hh
  have hxp : p + (x - p) = x := by abel
  have hxq : q + (x - q) = x := by abel
  rcases hiso x hx hnear with hleft | hright
  · have hsource : sourcePlane (x - p) ∈ e.source := by
      refine ⟨hleft.1, ?_⟩
      change e₀ (sourcePlane (x - p)) ∈ Metric.ball (d.map p) ε
      rwa [hf, hxp]
    refine Or.inl ⟨hsource, ?_⟩
    have hh := e.left_inv hsource
    rwa [hfirst, hxp] at hh
  · have hsource : secondPlane (x - q) ∈ e.source := by
      refine ⟨hright.1, ?_⟩
      change e₀ (secondPlane (x - q)) ∈ Metric.ball (d.map p) ε
      rwa [hg, hxq]
    refine Or.inr ⟨hsource, ?_⟩
    have hh := e.left_inv hsource
    rwa [hsecond, hxq] at hh

end KnotHolonomy.Dots.Development.ImmersedCobordism
