import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramStability
import KnotHolonomy.Unknotting.DiagramEquivalence.CirclePointMotion
import KnotHolonomy.Unknotting.DiagramEquivalence.PlaneGraphIsotopy
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Actual local constancy of the independent diagram FreeEquiv class

The geometric Tracking is converted into an actual free equivalence. A genuine
circle diffeotopy follows the smoothly moving distinct crossing preimages.
Forward source reparametrization fixes the old fibre relation for every real
time. The actual plane graph isotopy theorem then constructs a uniformly
compactly supported plane diffeotopy. Endpoint over/under equality is proved
through the constructed label bijection, supplying a genuine PlanarMotion.

A stationary smooth path inside a small parameter ball gives the local theorem.
The circle motion is evaluated at smoothTime t while the parameter path is
evaluated at smoothTransition t: the two clocks match, including the deliberate
second smoothTransition already contained in the stationary straight path.
The final wrapper also constructs Tracking from joint smoothness and the actual
base Diagram, so local FreeEquiv is a conclusion throughout.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Unknotting.DiagramEquivalence.DiagramLocalConstancy
open DiagramStability

/-- The actual stationary smooth clock with values in the closed unit interval. -/
def smoothTime (t : ℝ) : unitInterval :=
  ⟨Real.smoothTransition t, Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

@[simp] theorem smoothTime_zero : smoothTime 0 = 0 := by
  apply Subtype.ext
  exact Real.smoothTransition.zero

@[simp] theorem smoothTime_one : smoothTime 1 = 1 := by
  apply Subtype.ext
  exact Real.smoothTransition.one

theorem smoothTime_left {t : ℝ} (ht : t ≤ 0) : smoothTime t = 0 := by
  apply Subtype.ext
  exact Real.smoothTransition.zero_of_nonpos ht

theorem smoothTime_right {t : ℝ} (ht : 1 ≤ t) : smoothTime t = 1 := by
  apply Subtype.ext
  exact Real.smoothTransition.one_of_one_le ht

theorem smoothTime_contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ smoothTime := by
  apply contMDiff_iff_comp_subtypeVal_Icc.mpr
  exact ⟨Real.smoothTransition.continuous.subtype_mk _, Real.smoothTransition.contDiff.contMDiff⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {D : Diagram} {F : P × Circle → Plane} {p₀ : P}

/-- The constructed finite smooth node trajectories are carried by an actual
identity-starting circle diffeotopy. -/
theorem exists_tracking_source_motion (T : Tracking D F p₀)
    (a : ℝ → P) (ha : ContDiff ℝ ∞ a) (hinto : ∀ t, a t ∈ T.domain)
    (ha₀ : a 0 = p₀) (hleft : ∀ t, t ≤ 0 → a t = a 0)
    (hright : ∀ t, 1 ≤ t → a t = a 1) :
    ∃ Φ : TauCeti.Diffeotopy (𝓡 1) ∞ Circle,
      ∀ (t : unitInterval) (c : OrderedDouble D.curve), Φ (t, c.val.1) = T.node c (a (t : ℝ)) := by
  classical
  let : Fintype (OrderedDouble D.curve) := D.finite_double.fintype
  let e : Fin (Fintype.card (OrderedDouble D.curve)) ≃ OrderedDouble D.curve :=
    (Fintype.equivFin (OrderedDouble D.curve)).symm
  let q : ℝ → Fin (Fintype.card (OrderedDouble D.curve)) → Circle := fun t i => T.node (e i) (a t)
  have hs (i) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => q t i) :=
    (T.node_smooth (e i)).comp_contMDiff ha.contMDiff hinto
  have hi (t : ℝ) : Injective (q t) := (T.node_injective (a t) (hinto t)).comp e.injective
  have hl (t : ℝ) (ht : t ≤ 0) : q t = q 0 := by
    funext i
    change T.node (e i) (a t) = T.node (e i) (a 0)
    rw [hleft t ht]
  have hr (t : ℝ) (ht : 1 ≤ t) : q t = q 1 := by
    funext i
    change T.node (e i) (a t) = T.node (e i) (a 1)
    rw [hright t ht]
  obtain ⟨Φ, hΦ⟩ := CirclePointMotion.exists_circlePointDiffeotopy hs hi hl hr
  refine ⟨Φ, ?_⟩
  intro t c
  have h := hΦ t (e.symm c)
  simpa only [q, Equiv.apply_symm_apply, ha₀, T.node_base] using h

/-- Reparametrize by the forward source motion to keep the base crossing
preimages fixed. The second smooth clock synchronizes all-real time. -/
def frozenDiagram (T : Tracking D F p₀)
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (a : ℝ → P) (hinto : ∀ t, a t ∈ T.domain)
    (Φ : TauCeti.Diffeotopy (𝓡 1) ∞ Circle) (t : ℝ) : Diagram :=
  (T.diagramAt hF (a (Real.smoothTransition t)) (hinto _)).reparam (Φ.timeSlice (smoothTime t))

@[simp] theorem frozenDiagram_curve (T : Tracking D F p₀)
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (a : ℝ → P) (hinto : ∀ t, a t ∈ T.domain)
    (Φ : TauCeti.Diffeotopy (𝓡 1) ∞ Circle) (t : ℝ) (x : Circle) :
    (frozenDiagram T hF a hinto Φ t).curve x =
      F (a (Real.smoothTransition t), Φ (smoothTime t, x)) := rfl

/-- Every real-time frozen curve has exactly the base diagram's fibres. -/
theorem frozenDiagram_fibres (T : Tracking D F p₀)
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (a : ℝ → P) (hinto : ∀ t, a t ∈ T.domain)
    (Φ : TauCeti.Diffeotopy (𝓡 1) ∞ Circle)
    (hΦ : ∀ (t : unitInterval) (c : OrderedDouble D.curve), Φ (t, c.val.1) = T.node c (a (t : ℝ)))
    (t : ℝ) (x y : Circle) :
    (frozenDiagram T hF a hinto Φ t).curve x = (frozenDiagram T hF a hinto Φ t).curve y ↔
      D.curve x = D.curve y := by
  let u := smoothTime t
  let p := a (Real.smoothTransition t)
  have hm (c : OrderedDouble D.curve) : Φ (u, c.val.1) = T.node c p := hΦ u c
  by_cases hxy : x = y
  · simp only [hxy]
  have hne : Φ (u, x) ≠ Φ (u, y) := fun h => hxy ((Φ.timeSlice u).injective h)
  constructor
  · intro h
    obtain ⟨c, hx, hy⟩ := (T.exact_pairs p (hinto _) _ _).mp ⟨hne, h⟩
    have hx' : x = c.val.1 := (Φ.timeSlice u).injective (hx.trans (hm c).symm)
    have hy' : y = c.val.2 := (Φ.timeSlice u).injective (hy.trans (hm (swapDouble c)).symm)
    simpa only [hx', hy'] using c.property.2
  · intro h
    let c : OrderedDouble D.curve := ⟨(x, y), hxy, h⟩
    have hc := (T.exact_pairs p (hinto _) _ _).mpr ⟨c, rfl, rfl⟩
    change F (p, Φ (u, x)) = F (p, Φ (u, y))
    simpa only [← hm c, ← hm (swapDouble c), swapDouble_fst, c] using hc.2

/-- The base ordered pair represented by an actual frozen collision. -/
def frozenBaseDouble (T : Tracking D F p₀)
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (a : ℝ → P) (hinto : ∀ t, a t ∈ T.domain)
    (Φ : TauCeti.Diffeotopy (𝓡 1) ∞ Circle)
    (hΦ : ∀ (t : unitInterval) (c : OrderedDouble D.curve), Φ (t, c.val.1) = T.node c (a (t : ℝ)))
    (t : ℝ) (c : OrderedDouble (frozenDiagram T hF a hinto Φ t).curve) : OrderedDouble D.curve :=
  ⟨c.val, c.property.1, (frozenDiagram_fibres T hF a hinto Φ hΦ t _ _).mp c.property.2⟩

/-- Freezing the moving nodes preserves the original over/under label exactly. -/
theorem frozenDiagram_over (T : Tracking D F p₀)
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (a : ℝ → P) (hinto : ∀ t, a t ∈ T.domain)
    (Φ : TauCeti.Diffeotopy (𝓡 1) ∞ Circle)
    (hΦ : ∀ (t : unitInterval) (c : OrderedDouble D.curve), Φ (t, c.val.1) = T.node c (a (t : ℝ)))
    (t : ℝ) (c : OrderedDouble (frozenDiagram T hF a hinto Φ t).curve) :
    (frozenDiagram T hF a hinto Φ t).over c = D.over (frozenBaseDouble T hF a hinto Φ hΦ t c) := by
  let u := smoothTime t
  let p := a (Real.smoothTransition t)
  let e := T.orderedDoubleEquiv p (hinto _)
  let d := DiagramReparametrization.reparamDouble (T.diagramAt hF p (hinto _)) (Φ.timeSlice u) c
  let b := frozenBaseDouble T hF a hinto Φ hΦ t c
  change D.over (e.symm d) = D.over b
  apply congrArg D.over
  apply e.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  apply Prod.ext
  · exact hΦ u b
  · exact hΦ u (swapDouble b)

/-- A stationary smooth path inside the proved tracking neighborhood gives an
actual free diagram equivalence, through constructed source and plane motions. -/
theorem freeEquiv_along_stationary_path (T : Tracking D F p₀)
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hbase : ∀ x, F (p₀, x) = D.curve x)
    (a : ℝ → P) (ha : ContDiff ℝ ∞ a) (hinto : ∀ t, a t ∈ T.domain)
    (ha₀ : a 0 = p₀) (hleft : ∀ t, t ≤ 0 → a t = a 0)
    (hright : ∀ t, 1 ≤ t → a t = a 1) :
    FreeEquiv D (T.diagramAt hF (a 1) (hinto 1)) := by
  obtain ⟨Φ, hΦ⟩ := exists_tracking_source_motion T a ha hinto ha₀ hleft hright
  let E : ℝ → Diagram := frozenDiagram T hF a hinto Φ
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞
      (fun q : ℝ × Circle => (E q.1).curve q.2) := by
    have hclock : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, P) ∞
        (fun q : ℝ × Circle => a (Real.smoothTransition q.1)) :=
      ((ha.comp Real.smoothTransition.contDiff).contMDiff).comp contMDiff_fst
    have hsource : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
        (fun q : ℝ × Circle => Φ (smoothTime q.1, q.2)) :=
      Φ.contMDiff.comp ((smoothTime_contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    exact hF.comp (hclock.prodMk hsource)
  have hfibre : ∀ t s x y, (E t).curve x = (E t).curve y ↔ (E s).curve x = (E s).curve y := by
    intro t s x y
    exact (frozenDiagram_fibres T hF a hinto Φ hΦ t x y).trans
      (frozenDiagram_fibres T hF a hinto Φ hΦ s x y).symm
  have hl : ∀ t, t ≤ 0 → (E t).curve = (E 0).curve := by
    intro t ht
    funext x
    simp only [E, frozenDiagram_curve, smoothTime_left ht, smoothTime_zero,
      Real.smoothTransition.zero_of_nonpos ht, Real.smoothTransition.zero]
  have hr : ∀ t, 1 ≤ t → (E t).curve = (E 1).curve := by
    intro t ht
    funext x
    simp only [E, frozenDiagram_curve, smoothTime_right ht, smoothTime_one,
      Real.smoothTransition.one_of_one_le ht, Real.smoothTransition.one]
  have hcurve₀ : ∀ x, (E 0).curve x = D.curve x := by
    intro x
    simpa only [E, frozenDiagram_curve, Real.smoothTransition.zero, smoothTime_zero,
      TauCeti.Diffeotopy.apply_zero, ha₀] using hbase x
  let r₀ : SourceReparametrization D (E 0) :=
    { change := Diffeomorph.refl (𝓡 1) Circle ∞
      curve_eq := hcurve₀
      over_eq := by
        intro c
        rw [frozenDiagram_over T hF a hinto Φ hΦ 0 c]
        apply congrArg D.over
        apply Subtype.ext
        rfl }
  obtain ⟨Ψ, K, hK, hfix, hmove⟩ := PlaneGraphIsotopy.exists_planeDiffeotopy_of_fixed_fibres E hs hfibre hl hr
  have hplaneCurve : ∀ x, (E 1).curve x = Ψ.final ((E 0).curve x) := by
    intro x
    simpa [TauCeti.Diffeotopy.final_apply] using (hmove 1 x).symm
  let rplane : PlanarMotion (E 0) (E 1) :=
    { motion := Ψ
      support := K
      support_compact := hK
      fixed_off_support := hfix
      curve_eq := hplaneCurve
      over_eq := by
        intro c
        rw [frozenDiagram_over T hF a hinto Φ hΦ 1 c,
          frozenDiagram_over T hF a hinto Φ hΦ 0 (planarDouble (E 0) (E 1) Ψ.final hplaneCurve c)]
        apply congrArg D.over
        apply Subtype.ext
        rfl }
  have hend : FreeEquiv (T.diagramAt hF (a 1) (hinto 1)) (E 1) := by
    simpa only [E, frozenDiagram, Real.smoothTransition.one, smoothTime_one] using
      (T.diagramAt hF (a 1) (hinto 1)).freeEquiv_reparam (Φ.timeSlice 1)
  exact (FreeStep.source r₀).freeEquiv.trans ((FreeStep.planar rplane).freeEquiv.trans hend.symm)

/-- Smoothly stationary straight interpolation of two actual parameters. -/
def parameterPath (p₀ p : P) (t : ℝ) : P := p₀ + Real.smoothTransition t • (p - p₀)

theorem parameterPath_contDiff (p₀ p : P) : ContDiff ℝ ∞ (parameterPath p₀ p) :=
  contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)

@[simp] theorem parameterPath_zero (p₀ p : P) : parameterPath p₀ p 0 = p₀ := by
  simp [parameterPath, Real.smoothTransition.zero]

@[simp] theorem parameterPath_one (p₀ p : P) : parameterPath p₀ p 1 = p := by
  simp [parameterPath, Real.smoothTransition.one]

theorem parameterPath_left (p₀ p : P) (t : ℝ) (ht : t ≤ 0) :
    parameterPath p₀ p t = parameterPath p₀ p 0 := by
  simp [parameterPath, Real.smoothTransition.zero_of_nonpos ht, Real.smoothTransition.zero]

theorem parameterPath_right (p₀ p : P) (t : ℝ) (ht : 1 ≤ t) :
    parameterPath p₀ p t = parameterPath p₀ p 1 := by
  simp [parameterPath, Real.smoothTransition.one_of_one_le ht, Real.smoothTransition.one]

theorem parameterPath_mem_ball {p₀ p : P} {r : ℝ} (hp : dist p p₀ < r) (t : ℝ) :
    parameterPath p₀ p t ∈ Metric.ball p₀ r := by
  have hd : dist (parameterPath p₀ p t) p₀ = Real.smoothTransition t * dist p p₀ := by
    simp [parameterPath, dist_eq_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg t)]
  rw [Metric.mem_ball, hd]
  exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one t) dist_nonneg).trans_lt
    (by simpa using hp)

/-- A sufficiently small actual parameter ball has a constant FreeEquiv class.
The equivalence is built from actual source and compactly supported plane motions. -/
theorem exists_radius_freeEquiv (T : Tracking D F p₀)
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hbase : ∀ x, F (p₀, x) = D.curve x) :
    ∃ r : ℝ, 0 < r ∧ ∀ p, dist p p₀ < r →
      ∃ hp : p ∈ T.domain, FreeEquiv D (T.diagramAt hF p hp) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (T.open_domain.mem_nhds T.base_mem)
  refine ⟨r, hr, ?_⟩
  intro p hp
  have hinto : ∀ t, parameterPath p₀ p t ∈ T.domain :=
    fun t => hball (parameterPath_mem_ball hp t)
  have he := freeEquiv_along_stationary_path T hF hbase (parameterPath p₀ p)
    (parameterPath_contDiff p₀ p) hinto (parameterPath_zero p₀ p)
    (parameterPath_left p₀ p) (parameterPath_right p₀ p)
  exact ⟨hball hp, by simpa only [parameterPath_one] using he⟩

/-- The actual transported diagram class is locally constant at the base parameter. -/
theorem eventually_freeEquiv (T : Tracking D F p₀)
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hbase : ∀ x, F (p₀, x) = D.curve x) :
    ∀ᶠ p in 𝓝 p₀, ∃ hp : p ∈ T.domain, FreeEquiv D (T.diagramAt hF p hp) := by
  obtain ⟨r, hr, h⟩ := exists_radius_freeEquiv T hF hbase
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ hr) (fun p hp => h p hp)

/-- Unconditional local free equivalence: the geometric Tracking itself is
constructed from the actual jointly smooth family and the base diagram. -/
theorem exists_tracking_locally_freeEquiv [FiniteDimensional ℝ P] (D : Diagram) {F : P × Circle → Plane} {p₀ : P}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hbase : ∀ x, F (p₀, x) = D.curve x) :
    ∃ T : Tracking D F p₀, ∀ᶠ p in 𝓝 p₀,
      ∃ hp : p ∈ T.domain, FreeEquiv D (T.diagramAt hF p hp) := by
  obtain ⟨T⟩ := DiagramStability.exists_tracking D hF hbase
  exact ⟨T, eventually_freeEquiv T hF hbase⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.DiagramLocalConstancy



