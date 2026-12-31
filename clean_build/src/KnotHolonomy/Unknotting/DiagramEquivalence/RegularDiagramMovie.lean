import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramLocalConstancy
import KnotHolonomy.Unknotting.DiagramEquivalence.HeightIndependence
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Actual free equivalence along a spatial movie with regular planar diagrams

Every time slice is an actual spatial embedding and its actual projection is
witnessed by a regular Diagram whose over/under choices agree with the actual
third coordinate. Near each time the finitely many tracked height gaps keep
their signs. Constructed local diagram equivalences then make the diagram
quotient locally constant on the connected unit interval.

Regular planar diagram witnesses at all times are an explicit geometric
hypothesis. This is the regular-interval step, not a Reidemeister completeness
theorem and not an assumption that over/under choices stay constant.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Unknotting.DiagramEquivalence.RegularDiagramMovie
open DiagramStability
abbrev Space := PlanarLift.Space

/-- Transport an actual ordered pair across pointwise equality of curves. -/
def sameCurveDouble (D E : Diagram) (hcurve : ∀ x, E.curve x = D.curve x)
    (c : OrderedDouble E.curve) : OrderedDouble D.curve :=
  ⟨c.val, c.property.1,
    (hcurve c.val.1).symm.trans (c.property.2.trans (hcurve c.val.2))⟩

/-- Equal actual curves with equal ordered crossing labels have an explicit
identity-source free move. -/
theorem freeEquiv_of_same_curve_same_over (D E : Diagram)
    (hcurve : ∀ x, E.curve x = D.curve x)
    (hover : ∀ c, E.over c = D.over (sameCurveDouble D E hcurve c)) : FreeEquiv D E := by
  apply FreeStep.freeEquiv
  apply FreeStep.source
  refine { change := Diffeomorph.refl (𝓡 1) Circle ∞, curve_eq := hcurve, over_eq := ?_ }
  intro c
  rw [hover c]
  apply congrArg D.over
  apply Subtype.ext
  rfl

/-- The same actual compatible height forces equality of all crossing labels;
no constant-over hypothesis is needed. -/
theorem freeEquiv_of_same_curve_compatible_height (D E : Diagram)
    (hcurve : ∀ x, E.curve x = D.curve x) {height : Circle → ℝ}
    (hD : CompatibleHeight D height) (hE : CompatibleHeight E height) : FreeEquiv D E := by
  apply freeEquiv_of_same_curve_same_over D E hcurve
  intro c
  apply Bool.eq_iff_iff.mpr
  exact (hE.order c).symm.trans (hD.order (sameCurveDouble D E hcurve c))

/-- Actual planar projection of the spatial movie. -/
def planarFamily (H : ℝ × Circle → Space) (q : ℝ × Circle) : Plane := PlanarLift.projection (H q)

/-- Actual third coordinate of the spatial movie. -/
def heightFamily (H : ℝ × Circle → Space) (q : ℝ × Circle) : ℝ := H q 2

theorem planarFamily_contMDiff {H : ℝ × Circle → Space}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ (planarFamily H) :=
  PlanarLift.projection.contMDiff.comp hH

theorem heightFamily_contMDiff {H : ℝ × Circle → Space}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ (heightFamily H) :=
  (ContinuousLinearMap.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contMDiff.comp hH

/-- Projection and height together determine the actual spatial point. -/
theorem eq_of_projection_eq_height_eq {u v : Space}
    (hp : PlanarLift.projection u = PlanarLift.projection v) (hz : u 2 = v 2) : u = v := by
  ext i
  fin_cases i
  · exact congrFun hp 0
  · exact congrFun hp 1
  · exact hz

/-- Actual spatial injectivity separates the heights of every actual projected double pair. -/
theorem height_ne_of_embedding {f : Circle → Space}
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    {x y : Circle} (hxy : x ≠ y) (hp : PlanarLift.projection (f x) = PlanarLift.projection (f y)) :
    f x 2 ≠ f y 2 := by
  intro hz
  exact hxy (hf.isEmbedding.injective (eq_of_projection_eq_height_eq hp hz))

/-- The finitely many actual height gaps retain the base diagram's crossing
orders on a common neighborhood. Nonzero base gaps come from the spatial embedding. -/
theorem tracked_height_order_eventually (D : Diagram) {H : ℝ × Circle → Space} {t₀ : ℝ}
    (T : Tracking D (planarFamily H) t₀)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hbase : ∀ x, planarFamily H (t₀, x) = D.curve x)
    (hemb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H (t₀, x)))
    (hh : CompatibleHeight D (fun x => heightFamily H (t₀, x))) :
    ∀ᶠ t in 𝓝 t₀, ∀ c : OrderedDouble D.curve,
      (heightFamily H (t, T.node c t) > heightFamily H (t, T.node (swapDouble c) t) ↔ D.over c = true) := by
  classical
  let : Fintype (OrderedDouble D.curve) := D.finite_double.fintype
  apply Filter.eventually_all.mpr
  intro c
  let gap : ℝ → ℝ := fun t => heightFamily H (t, T.node c t) - heightFamily H (t, T.node (swapDouble c) t)
  have hnode (d : OrderedDouble D.curve) : ContinuousAt (T.node d) t₀ :=
    (T.node_smooth d).continuousOn.continuousAt (T.open_domain.mem_nhds T.base_mem)
  have hheight := (heightFamily_contMDiff hH).continuous
  have hg : ContinuousAt gap t₀ :=
    (hheight.continuousAt.comp (continuous_id.continuousAt.prodMk (hnode c))).sub
      (hheight.continuousAt.comp (continuous_id.continuousAt.prodMk (hnode (swapDouble c))))
  have hb : gap t₀ = heightFamily H (t₀, c.val.1) - heightFamily H (t₀, c.val.2) := by
    simp only [gap, T.node_base, swapDouble_fst]
  have hgapne : gap t₀ ≠ 0 := by
    rw [hb]
    apply sub_ne_zero.mpr
    apply height_ne_of_embedding hemb c.property.1
    change planarFamily H (t₀, c.val.1) = planarFamily H (t₀, c.val.2)
    rw [hbase, hbase]
    exact c.property.2
  cases ho : D.over c
  · have hnpos : ¬ 0 < gap t₀ := by
      intro hpos
      have htrue := (hh.order c).mp (sub_pos.mp (by simpa only [hb] using hpos))
      simp only [ho, Bool.false_eq_true] at htrue
    have hneg : gap t₀ < 0 := lt_of_le_of_ne (le_of_not_gt hnpos) hgapne
    filter_upwards [hg.preimage_mem_nhds (Iio_mem_nhds hneg)] with t ht
    have hn : ¬ heightFamily H (t, T.node c t) > heightFamily H (t, T.node (swapDouble c) t) :=
      not_lt_of_ge (sub_neg.mp ht).le
    simpa only [ho, Bool.false_eq_true, iff_false] using hn
  · have hpos : 0 < gap t₀ := by
      rw [hb]
      exact sub_pos.mpr ((hh.order c).mpr ho)
    filter_upwards [hg.preimage_mem_nhds (Ioi_mem_nhds hpos)] with t ht
    have hp : heightFamily H (t, T.node c t) > heightFamily H (t, T.node (swapDouble c) t) :=
      sub_pos.mp ht
    simpa only [ho, iff_true] using hp

/-- Preserved actual height orders make the constructed tracked diagram
compatible with the actual spatial height at the nearby time. -/
theorem compatibleHeight_tracked {D : Diagram} {H : ℝ × Circle → Space} {t₀ : ℝ}
    (T : Tracking D (planarFamily H) t₀)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (t : ℝ) (ht : t ∈ T.domain)
    (horder : ∀ c : OrderedDouble D.curve,
      heightFamily H (t, T.node c t) > heightFamily H (t, T.node (swapDouble c) t) ↔ D.over c = true) :
    CompatibleHeight (T.diagramAt (planarFamily_contMDiff hH) t ht) (fun x => heightFamily H (t, x)) := by
  refine ⟨(heightFamily_contMDiff hH).comp (contMDiff_const.prodMk contMDiff_id), ?_⟩
  intro d
  obtain ⟨c, rfl⟩ := (T.orderedDoubleEquiv t ht).surjective d
  rw [Tracking.diagramAt_over]
  exact horder c

/-- Actual regular projected diagrams of a spatial embedding family have
locally constant classes on the unit interval. -/
theorem diagramClass_isLocallyConstant
    (H : ℝ × Circle → Space) (D : unitInterval → Diagram)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hemb : ∀ t : unitInterval,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H ((t : ℝ), x)))
    (hcurve : ∀ (t : unitInterval) x, (D t).curve x = planarFamily H ((t : ℝ), x))
    (hheight : ∀ t : unitInterval, CompatibleHeight (D t) (fun x => heightFamily H ((t : ℝ), x))) :
    IsLocallyConstant (fun t : unitInterval => diagramMk (D t)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t₀
  have hbase : ∀ x, planarFamily H ((t₀ : ℝ), x) = (D t₀).curve x := fun x => (hcurve t₀ x).symm
  obtain ⟨T, hfree⟩ := DiagramLocalConstancy.exists_tracking_locally_freeEquiv (D t₀)
    (planarFamily_contMDiff hH) hbase
  have horders := tracked_height_order_eventually (D t₀) T hH hbase (hemb t₀) (hheight t₀)
  have hnear : ∀ᶠ s in 𝓝 (t₀ : ℝ), ∃ hs : s ∈ T.domain,
      FreeEquiv (D t₀) (T.diagramAt (planarFamily_contMDiff hH) s hs) ∧
      CompatibleHeight (T.diagramAt (planarFamily_contMDiff hH) s hs) (fun x => heightFamily H (s, x)) := by
    filter_upwards [hfree, horders] with s hs ho
    obtain ⟨hs, hEq⟩ := hs
    exact ⟨hs, hEq, compatibleHeight_tracked T hH s hs ho⟩
  filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually hnear] with t ht
  obtain ⟨htD, hEq, hCompat⟩ := ht
  have hlast : FreeEquiv (T.diagramAt (planarFamily_contMDiff hH) (t : ℝ) htD) (D t) :=
    freeEquiv_of_same_curve_compatible_height _ _ (hcurve t) hCompat (hheight t)
  exact ((diagramMk_eq_iff _ _).mpr (hEq.trans hlast)).symm

/-- Connectedness of the actual unit interval turns these proved local
classes into a free equivalence of the endpoint diagrams. -/
theorem freeEquiv_endpoints_unitInterval
    (H : ℝ × Circle → Space) (D : unitInterval → Diagram)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hemb : ∀ t : unitInterval,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H ((t : ℝ), x)))
    (hcurve : ∀ (t : unitInterval) x, (D t).curve x = planarFamily H ((t : ℝ), x))
    (hheight : ∀ t : unitInterval, CompatibleHeight (D t) (fun x => heightFamily H ((t : ℝ), x))) :
    FreeEquiv (D 0) (D 1) := by
  apply (diagramMk_eq_iff _ _).mp
  exact (diagramClass_isLocallyConstant H D hH hemb hcurve hheight).apply_eq_of_preconnectedSpace 0 1

/-- Real-indexed form: no smoothness or constancy is assumed of the chosen
Diagram witnesses; all local equivalence comes from the actual spatial movie. -/
theorem freeEquiv_endpoints
    (H : ℝ × Circle → Space) (D : ℝ → Diagram)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H (t, x)))
    (hcurve : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (D t).curve x = planarFamily H (t, x))
    (hheight : ∀ t ∈ Icc (0 : ℝ) 1, CompatibleHeight (D t) (fun x => heightFamily H (t, x))) :
    FreeEquiv (D 0) (D 1) := by
  simpa using freeEquiv_endpoints_unitInterval H (fun t : unitInterval => D (t : ℝ)) hH
    (fun t => hemb t t.property) (fun t => hcurve t t.property) (fun t => hheight t t.property)

/-- Arbitrary closed-interval form for regular portions of a spatial movie.
The family is affinely rescaled to the connected unit interval. -/
theorem freeEquiv_on_closed_interval
    (H : ℝ × Circle → Space) (D : ℝ → Diagram)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a b : ℝ} (hab : a ≤ b)
    (hemb : ∀ t ∈ Icc a b,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H (t, x)))
    (hcurve : ∀ t ∈ Icc a b, ∀ x, (D t).curve x = planarFamily H (t, x))
    (hheight : ∀ t ∈ Icc a b, CompatibleHeight (D t) (fun x => heightFamily H (t, x))) :
    FreeEquiv (D a) (D b) := by
  let G : ℝ × Circle → Space := fun q => H (a + (b - a) * q.1, q.2)
  let E : ℝ → Diagram := fun t => D (a + (b - a) * t)
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ G :=
    hH.comp ((contMDiff_const.add (contMDiff_const.mul contMDiff_fst)).prodMk contMDiff_snd)
  have ht (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : a + (b - a) * t ∈ Icc a b := by
    constructor <;> nlinarith [ht.1, ht.2]
  have he := freeEquiv_endpoints G E hg (fun t h => hemb _ (ht t h))
    (fun t h => hcurve _ (ht t h)) (fun t h => hheight _ (ht t h))
  simpa [E] using he

end KnotHolonomy.Unknotting.DiagramEquivalence.RegularDiagramMovie


