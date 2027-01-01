import P040DG11RegularZeroFiniteness

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry DG11R1005
variable {X : Type} [TopologicalSpace X]

/-- Shrink in the already prescribed source chart and neighbourhood. The
closed ball and its entire straight derivative homotopy remain in that
same actual window. -/
theorem RegularZeroCoordinates.closedBall_in {Z : Set X} {p : X}
    (c : RegularZeroCoordinates Z p) (hp : p ∈ Z)
    (U : Set X) (Uopen : IsOpen U) (pU : p ∈ U) :
    ∃ r : ℝ, 0 < r ∧
      closedBall (0:E4) r ⊆ c.chart.target ∩ c.window ∧
      c.chart.symm '' closedBall (0:E4) r ⊆ U ∧
      ∀ v ∈ closedBall (0:E4) r, v ≠ 0 → ∀ t : I,
        c.derivative v + (t:ℝ) • (c.normal v - c.derivative v) ≠ 0 := by
  let W := (c.chart.target ∩ c.chart.symm ⁻¹' U) ∩ c.window
  have Wo : IsOpen W :=
    (c.chart.symm.continuousOn.isOpen_inter_preimage c.chart.open_target Uopen).inter c.window_open
  have c0 : c.chart.symm 0 = p := by
    rw [← c.centered]
    exact c.chart.left_inv c.point_source
  have zt : (0:E4) ∈ c.chart.target := c.centered ▸ c.chart.map_source c.point_source
  have zW : (0:E4) ∈ W := ⟨⟨zt,by simpa only [Set.mem_preimage,c0] using pU⟩,c.zero_window⟩
  have nz : c.normal 0 = 0 := by
    have pw : c.chart p ∈ c.window := c.centered.symm ▸ c.zero_window
    simpa only [c.centered] using (c.zeros p c.point_source pw).mpr hp
  obtain ⟨s,hs,sub,avoid⟩ := DG11R996.regular_zero_same_window_homotopy
    c.normal 0 W Wo zW c.derivative nz c.has_derivative
  have inside : closedBall (0:E4) (s/2) ⊆ ball (0:E4) s := by
    intro v hv
    exact (mem_closedBall.mp hv).trans_lt (half_lt_self hs)
  refine ⟨s/2,half_pos hs,?_,?_,?_⟩
  · intro v hv
    exact ⟨(sub (inside hv)).1.1,(sub (inside hv)).2⟩
  · rintro q ⟨v,hv,rfl⟩
    exact (sub (inside hv)).1.2
  · intro v hv ne t
    simpa only [sub_zero] using avoid v (inside hv) ne t t.property

/-- Compact transverse zeros produce a finite family of pairwise disjoint
closed balls in the ORIGINAL prescribed source charts. -/
theorem compact_regular_closed_balls [T2Space X] (Z : Set X) (compact : IsCompact Z)
    (c : ∀ p : Z, RegularZeroCoordinates Z p.val) :
    Z.Finite ∧ ∃ r : Z → ℝ,
      (∀ p, 0 < r p) ∧
      (∀ p, closedBall (0:E4) (r p) ⊆ (c p).chart.target ∩ (c p).window) ∧
      (∀ p, ∀ v ∈ closedBall (0:E4) (r p), v ≠ 0 → ∀ t : I,
        (c p).derivative v + (t:ℝ) • ((c p).normal v - (c p).derivative v) ≠ 0) ∧
      (∀ p q : Z, p ≠ q →
        Disjoint ((c p).chart.symm '' closedBall (0:E4) (r p))
          ((c q).chart.symm '' closedBall (0:E4) (r q))) := by
  classical
  have fin := compact_regular_zeros_finite Z compact c
  obtain ⟨U,hU,sep⟩ := fin.t2_separation
  choose r hr inside sub avoid using fun p : Z =>
    (c p).closedBall_in p.property (U p.val) (hU p.val).2 (hU p.val).1
  refine ⟨fin,r,hr,inside,avoid,?_⟩
  intro p q ne
  exact (sep p.property q.property (fun e => ne (Subtype.ext e))).mono (sub p) (sub q)

/-- The chosen actual chart inverse, restricted to its genuine ball. -/
def RegularZeroCoordinates.ballMap {Z : Set X} {p : X}
    (c : RegularZeroCoordinates Z p) (r : ℝ)
    (inside : ball (0:E4) r ⊆ c.chart.target) : C(ball (0:E4) r,X) :=
  ⟨fun v => c.chart.symm v, (c.chart.symm.continuousOn.mono inside).domRestrict⟩

theorem RegularZeroCoordinates.ballMap_center {Z : Set X} {p : X}
    (c : RegularZeroCoordinates Z p) (r : ℝ) (hr : 0 < r)
    (inside : ball (0:E4) r ⊆ c.chart.target) :
    c.ballMap r inside ⟨0,mem_ball_self hr⟩ = p := by
  change c.chart.symm 0 = p
  rw [← c.centered]
  exact c.chart.left_inv c.point_source

/-- No point of the named ball other than its centre maps to the zero set.
This is proved from its actual normal derivative, not assumed as an
isolation or count certificate. -/
theorem RegularZeroCoordinates.ballMap_hits {Z : Set X} {p : X}
    (c : RegularZeroCoordinates Z p) (hp : p ∈ Z) (r : ℝ) (hr : 0 < r)
    (inside : ball (0:E4) r ⊆ c.chart.target ∩ c.window)
    (avoid : ∀ v ∈ ball (0:E4) r, v ≠ 0 → ∀ t : I,
      c.derivative v + (t:ℝ) • (c.normal v - c.derivative v) ≠ 0) :
    ∀ v, c.ballMap r (fun _ h => (inside h).1) v ∈ Z ↔
      v = (⟨0,mem_ball_self hr⟩ : ball (0:E4) r) := by
  intro v
  constructor
  · intro hv
    have vt := (inside v.property).1
    have source := c.chart.map_target vt
    have zero : c.normal (v:E4) = 0 := by
      have h := (c.zeros (c.chart.symm v) source (by
        rw [c.chart.right_inv vt]
        exact (inside v.property).2)).mpr hv
      simpa only [c.chart.right_inv vt] using h
    apply Subtype.ext
    by_contra ne
    have h := avoid v v.property ne 1
    have nonzero : c.normal (v:E4) ≠ 0 := by simpa using h
    exact nonzero zero
  · intro hv
    subst v
    simpa only [c.ballMap_center r hr (fun _ h => (inside h).1)] using hp

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
