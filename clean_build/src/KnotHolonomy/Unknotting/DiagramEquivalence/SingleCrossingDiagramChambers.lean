import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramLocalConstancy
import KnotHolonomy.Unknotting.DiagramEquivalence.HeightIndependence
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramBridge

/-!
# Actual height-sign chambers around a single spatial crossing

The base spatial curve may have one genuine double point. Its projection is
an actual regular Diagram, and all other crossing heights have the prescribed
strict order. Actual planar Tracking and local free equivalence, followed by
height independence and proved forward soundness, classify nearby spatial
slices by the sign of the actual tracked critical height gap.

No base spatial embedding, normalized gap derivative, chamber path, endpoint
ambient equivalence, or desired knot classification is a hypothesis.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Unknotting.DiagramEquivalence.SingleCrossingDiagramChambers
open DiagramStability
abbrev Space := PlanarLift.Space
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Actual planar projection of the spatial family. -/
def planeFamily (F : P × Circle → Space) (q : P × Circle) : Plane := PlanarLift.projection (F q)

/-- Actual third coordinate, without a separately assigned height model. -/
def heightFamily (F : P × Circle → Space) (q : P × Circle) : ℝ := F q 2

theorem planeFamily_contMDiff {F : P × Circle → Space}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ (planeFamily F) :=
  PlanarLift.projection.contMDiff.comp hF

theorem heightFamily_contMDiff {F : P × Circle → Space}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ (heightFamily F) :=
  (ContinuousLinearMap.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contMDiff.comp hF

/-- The actual height difference at the two tracked preimages of a base crossing. -/
def gap {D : Diagram} {F : P × Circle → Space} {p₀ : P}
    (T : Tracking D (planeFamily F) p₀) (c : OrderedDouble D.curve) (p : P) : ℝ :=
  heightFamily F (p, T.node c p) - heightFamily F (p, T.node (swapDouble c) p)

@[simp] theorem gap_base {D : Diagram} {F : P × Circle → Space} {p₀ : P}
    (T : Tracking D (planeFamily F) p₀) (c : OrderedDouble D.curve) :
    gap T c p₀ = heightFamily F (p₀, c.val.1) - heightFamily F (p₀, c.val.2) := by
  simp only [gap, T.node_base, swapDouble_fst]

@[simp] theorem gap_swap {D : Diagram} {F : P × Circle → Space} {p₀ : P}
    (T : Tracking D (planeFamily F) p₀) (c : OrderedDouble D.curve) (p : P) :
    gap T (swapDouble c) p = -gap T c p := by
  simp only [gap, swapDouble_swapDouble, neg_sub]

theorem gap_contDiffOn {D : Diagram} {F : P × Circle → Space} {p₀ : P}
    (T : Tracking D (planeFamily F) p₀)
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F)
    (c : OrderedDouble D.curve) : ContDiffOn ℝ ∞ (gap T c) T.domain := by
  have h (d : OrderedDouble D.curve) : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, ℝ) ∞
      (fun p => heightFamily F (p, T.node d p)) T.domain :=
    (heightFamily_contMDiff hF).comp_contMDiffOn (contMDiff_id.contMDiffOn.prodMk (T.node_smooth d))
  exact ((h c).sub (h (swapDouble c))).contDiffOn

/-- Flipping only the crossing choices leaves all actual tracked geometry
unchanged. This constructs the second Tracking record field by field. -/
def flipTracking {D : Diagram} {F : P × Circle → Space} {p₀ : P}
    (T : Tracking D (planeFamily F) p₀) (c : OrderedDouble D.curve) :
    Tracking (D.flip c) (planeFamily F) p₀ where
  domain := T.domain
  open_domain := T.open_domain
  base_mem := T.base_mem
  node := T.node
  node_smooth := T.node_smooth
  node_base := T.node_base
  node_injective := T.node_injective
  exact_pairs := T.exact_pairs
  regular := T.regular
  finite_double := T.finite_double
  noTriple := T.noTriple
  transverse := T.transverse

@[simp] theorem gap_flipTracking {D : Diagram} {F : P × Circle → Space} {p₀ : P}
    (T : Tracking D (planeFamily F) p₀) (c d : OrderedDouble D.curve) (p : P) :
    gap (flipTracking T c) d p = gap T d p := rfl

/-- Coherent prescribed orders on all noncritical pairs force a strict sign,
including the false-over branch, without a spatial embedding assumption. -/
theorem noncritical_base_sign {D : Diagram} {F : P × Circle → Space} {p₀ : P}
    (T : Tracking D (planeFamily F) p₀) (c d : OrderedDouble D.curve)
    (hother : ∀ e : OrderedDouble D.curve, ¬ D.SameCrossing c e →
      (heightFamily F (p₀, e.val.1) > heightFamily F (p₀, e.val.2) ↔ D.over e = true))
    (hd : ¬ D.SameCrossing c d) :
    (D.over d = true → 0 < gap T d p₀) ∧ (D.over d = false → gap T d p₀ < 0) := by
  constructor
  · intro ho
    rw [gap_base]
    exact sub_pos.mpr ((hother d hd).mpr ho)
  · intro ho
    have hns : ¬ D.SameCrossing c (swapDouble d) := fun h => hd ((D.sameCrossing_swap c d).mp h)
    have hs := (hother (swapDouble d) hns).mpr (by simp [D.over_swap, ho])
    rw [gap_base]
    exact sub_neg.mpr hs

/-- Finitely many actual noncritical height gaps preserve all their prescribed
orders in one parameter neighborhood. -/
theorem noncritical_orders_eventually {D : Diagram} {F : P × Circle → Space} {p₀ : P}
    (T : Tracking D (planeFamily F) p₀)
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F)
    (c : OrderedDouble D.curve)
    (hother : ∀ d : OrderedDouble D.curve, ¬ D.SameCrossing c d →
      (heightFamily F (p₀, d.val.1) > heightFamily F (p₀, d.val.2) ↔ D.over d = true)) :
    ∀ᶠ p in 𝓝 p₀, ∀ d : OrderedDouble D.curve, ¬ D.SameCrossing c d →
      (0 < gap T d p ↔ D.over d = true) := by
  classical
  let : Fintype (OrderedDouble D.curve) := D.finite_double.fintype
  apply Filter.eventually_all.mpr
  intro d
  by_cases hd : D.SameCrossing c d
  · exact Filter.Eventually.of_forall fun _ hn => False.elim (hn hd)
  have hg := (gap_contDiffOn T hF d).continuousOn.continuousAt (T.open_domain.mem_nhds T.base_mem)
  have hs := noncritical_base_sign T c d hother hd
  cases ho : D.over d
  · have hn := hs.2 ho
    filter_upwards [hg.preimage_mem_nhds (Iio_mem_nhds hn)] with p hp
    intro _
    have hp' : gap T d p < 0 := hp
    simpa only [ho, Bool.false_eq_true, iff_false] using not_lt_of_ge hp'.le
  · have hn := hs.1 ho
    filter_upwards [hg.preimage_mem_nhds (Ioi_mem_nhds hn)] with p hp
    intro _
    have hp' : 0 < gap T d p := hp
    simpa only [ho, iff_true] using hp'

/-- The positive critical gap completes the old diagram's actual height order. -/
theorem positive_orders {D : Diagram} {F : P × Circle → Space} {p₀ : P}
    (T : Tracking D (planeFamily F) p₀) (c : OrderedDouble D.curve)
    (hc : D.over c = true) (p : P)
    (hother : ∀ d : OrderedDouble D.curve, ¬ D.SameCrossing c d → (0 < gap T d p ↔ D.over d = true))
    (hg : 0 < gap T c p) : ∀ d : OrderedDouble D.curve, 0 < gap T d p ↔ D.over d = true := by
  intro d
  by_cases hd : D.SameCrossing c d
  · rcases hd with rfl | rfl
    · simp [hc, hg]
    · rw [gap_swap, D.over_swap, hc]
      simp only [Bool.not_true, Bool.false_eq_true, iff_false]
      linarith
  · exact hother d hd

/-- The negative critical gap completes precisely the single-flipped height order. -/
theorem negative_orders {D : Diagram} {F : P × Circle → Space} {p₀ : P}
    (T : Tracking D (planeFamily F) p₀) (c : OrderedDouble D.curve)
    (hc : D.over c = true) (p : P)
    (hother : ∀ d : OrderedDouble D.curve, ¬ D.SameCrossing c d → (0 < gap T d p ↔ D.over d = true))
    (hg : gap T c p < 0) : ∀ d : OrderedDouble (D.flip c).curve,
      0 < gap (flipTracking T c) d p ↔ (D.flip c).over d = true := by
  intro d
  rw [gap_flipTracking]
  by_cases hd : D.SameCrossing c d
  · rcases hd with hd | hd
    · rw [hd, D.flip_over_self, hc]
      simp only [Bool.not_true, Bool.false_eq_true, iff_false]
      linarith
    · rw [hd, gap_swap, D.flip_over_swap, D.over_swap, hc]
      simp [neg_pos.mpr hg]
  · rw [D.flip_over_of_not_sameCrossing c d hd]
    exact hother d hd

/-- Actual tracked orders give an actual compatible height on the corresponding diagram. -/
theorem compatible_of_orders {D : Diagram} {F : P × Circle → Space} {p₀ : P}
    (T : Tracking D (planeFamily F) p₀)
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F)
    (p : P) (hp : p ∈ T.domain)
    (horder : ∀ d : OrderedDouble D.curve, 0 < gap T d p ↔ D.over d = true) :
    CompatibleHeight (T.diagramAt (planeFamily_contMDiff hF) p hp) (fun x => heightFamily F (p, x)) := by
  refine ⟨(heightFamily_contMDiff hF).comp (contMDiff_const.prodMk contMDiff_id), ?_⟩
  intro d
  obtain ⟨c, rfl⟩ := (T.orderedDoubleEquiv p hp).surjective d
  rw [Tracking.diagramAt_over]
  exact sub_pos.symm.trans (horder c)

/-- A compatible actual height and a proved free equivalence identify the
literal spatial slice's genuine S3 representative and knot class. -/
theorem actual_slice_class_of_compatible (D E : Diagram) (f : Circle → Space)
    (hcurve : ∀ x, E.curve x = PlanarLift.projection (f x))
    (hh : CompatibleHeight E (fun x => f x 2)) (hfree : FreeEquiv D E) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ f ∧
      ∃ K : KnotType.Representative, (∀ x, K x = SphereChart.embedding (f x)) ∧ KnotType.mk K = D.realize := by
  have heq : PlanarLift.lift E.curve (fun x => f x 2) = f := by
    funext x
    ext i
    fin_cases i
    · exact congrFun (hcurve x) 0
    · exact congrFun (hcurve x) 1
    · rfl
  have hemb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ f := by
    rw [← heq]
    exact hh.lift_isSmoothEmbedding
  refine ⟨hemb, E.realizationWithHeight (fun x => f x 2) hh, ?_, ?_⟩
  · intro x
    rw [Diagram.realizationWithHeight_apply]
    exact congrArg SphereChart.embedding (congrFun heq x)
  · exact (height_realization_eq_canonical hh).trans hfree.sound.symm

/-- The two actual height-sign chambers of any constructed planar Tracking.
The base spatial curve is allowed to have its designated physical double point. -/
theorem tracking_chambers_eventually {D : Diagram} {F : P × Circle → Space} {p₀ : P}
    (T : Tracking D (planeFamily F) p₀)
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F)
    (hbase : ∀ x, planeFamily F (p₀, x) = D.curve x)
    (c : OrderedDouble D.curve) (hc : D.over c = true)
    (hcritical : heightFamily F (p₀, c.val.1) = heightFamily F (p₀, c.val.2))
    (hother : ∀ d : OrderedDouble D.curve, ¬ D.SameCrossing c d →
      (heightFamily F (p₀, d.val.1) > heightFamily F (p₀, d.val.2) ↔ D.over d = true)) :
    gap T c p₀ = 0 ∧ ∀ᶠ p in 𝓝 p₀, ∃ hp : p ∈ T.domain,
      (0 < gap T c p →
        CompatibleHeight (T.diagramAt (planeFamily_contMDiff hF) p hp) (fun x => heightFamily F (p, x)) ∧
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => F (p, x)) ∧
        ∃ K : KnotType.Representative, (∀ x, K x = SphereChart.embedding (F (p, x))) ∧ KnotType.mk K = D.realize) ∧
      (gap T c p < 0 →
        CompatibleHeight ((flipTracking T c).diagramAt (planeFamily_contMDiff hF) p hp)
          (fun x => heightFamily F (p, x)) ∧
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => F (p, x)) ∧
        ∃ K : KnotType.Representative, (∀ x, K x = SphereChart.embedding (F (p, x))) ∧
          KnotType.mk K = (D.flip c).realize) := by
  have hplane := planeFamily_contMDiff hF
  have hpos := DiagramLocalConstancy.eventually_freeEquiv T hplane hbase
  have hneg := DiagramLocalConstancy.eventually_freeEquiv (flipTracking T c) hplane hbase
  have horders := noncritical_orders_eventually T hF c hother
  refine ⟨by rw [gap_base]; exact sub_eq_zero.mpr hcritical, ?_⟩
  filter_upwards [hpos, hneg, horders] with p hp hn ho
  obtain ⟨hp, hpFree⟩ := hp
  obtain ⟨hn, hnFree⟩ := hn
  refine ⟨hp, ?_, ?_⟩
  · intro hg
    have hh := compatible_of_orders T hF p hp (positive_orders T c hc p ho hg)
    exact ⟨hh, actual_slice_class_of_compatible D (T.diagramAt hplane p hp)
      (fun x => F (p, x)) (fun _ => rfl) hh hpFree⟩
  · intro hg
    have hh := compatible_of_orders (flipTracking T c) hF p hp (negative_orders T c hc p ho hg)
    exact ⟨hh, actual_slice_class_of_compatible (D.flip c) ((flipTracking T c).diagramAt hplane p hp)
      (fun x => F (p, x)) (fun _ => rfl) hh hnFree⟩

/-- Construct the actual moving projected pairs and classify the literal
spatial slices on either side of their actual critical height gap. No
endpoint ambient or knot-classification premise occurs among the hypotheses. -/
theorem exists_chambers [FiniteDimensional ℝ P]
    (D : Diagram) {F : P × Circle → Space} {p₀ : P}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ F)
    (hbase : ∀ x, planeFamily F (p₀, x) = D.curve x)
    (c : OrderedDouble D.curve) (hc : D.over c = true)
    (hcritical : heightFamily F (p₀, c.val.1) = heightFamily F (p₀, c.val.2))
    (hother : ∀ d : OrderedDouble D.curve, ¬ D.SameCrossing c d →
      (heightFamily F (p₀, d.val.1) > heightFamily F (p₀, d.val.2) ↔ D.over d = true)) :
    ∃ T : Tracking D (planeFamily F) p₀,
      gap T c p₀ = 0 ∧ ∀ᶠ p in 𝓝 p₀, ∃ hp : p ∈ T.domain,
        (0 < gap T c p →
          CompatibleHeight (T.diagramAt (planeFamily_contMDiff hF) p hp) (fun x => heightFamily F (p, x)) ∧
          Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => F (p, x)) ∧
          ∃ K : KnotType.Representative, (∀ x, K x = SphereChart.embedding (F (p, x))) ∧ KnotType.mk K = D.realize) ∧
        (gap T c p < 0 →
          CompatibleHeight ((flipTracking T c).diagramAt (planeFamily_contMDiff hF) p hp)
            (fun x => heightFamily F (p, x)) ∧
          Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => F (p, x)) ∧
          ∃ K : KnotType.Representative, (∀ x, K x = SphereChart.embedding (F (p, x))) ∧
            KnotType.mk K = (D.flip c).realize) := by
  obtain ⟨T⟩ := DiagramStability.exists_tracking D (planeFamily_contMDiff hF) hbase
  exact ⟨T, tracking_chambers_eventually T hF hbase c hc hcritical hother⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.SingleCrossingDiagramChambers

