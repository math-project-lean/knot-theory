import KnotHolonomy.ProofExecution20261018.Task0302ReferenceCarrierDeformation
import KnotHolonomy.ProofExecution20261018.Task0302ReferenceGraphRibbon

/-!
# A continuous embedding family for the actual whole reference graph carrier

The fixed domain is the literal original Bowl-and-slit union.  On the Bowl
we use the original supported inverse at time `τ`; on the slit we use the
actual graph ribbon at height `κ`.  Both formulas agree on the two actual
attaching edges.  The already proved whole-Bowl separation supplies every
mixed-piece noncollision, for every real `τ` and every `κ ≥ 0`.

This is a concrete continuous carrier construction.  It does not transport
normal framings, assert an annulus manifold, or assume a Gauss degree.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff

namespace KnotHolonomy.ProofExecution20261018.Task0302.ReferenceGraphCarrierDeformation

open KnotHolonomy.Geometry KnotHolonomy.Family
open SmoothTwistBox DoubleTwistLayout DoubleTwistCrossingIndex
open DoubleTwistSeifertOuterPlanarCarrier
open DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertPositiveBandPreparation
open DoubleTwistSeifertPositivePortMotion
open BowlSlitBinding ActualFoldStraightening SlitWholeBowlSeparation
open BowlVerticalFlattening ReferenceCarrierDeformation ReferenceGraphRibbon

local notation "E3" => Fin 3 → ℝ

variable (m : ℕ) (hm : 0 < m)

/-- The same actual graph-height formula, now evaluated on ambient points. -/
def ambientGraph (κ : ℝ) (p : E3) : E3 :=
  ![p 0, p 1, κ * positiveHeight m hm
    (p 0 - physicalTranslation m (Fin.rev (0 : Fin 2)) 0)]

theorem ambientGraph_slit (κ : ℝ) (q : ℝ × ℝ) :
    ambientGraph m hm κ (originalZeroSlitStrip m hm q) = graphRibbon m hm κ q := rfl

theorem ambientGraph_joint_smooth :
    ContDiff ℝ ∞ (fun q : ℝ × E3 => ambientGraph m hm q.1 q.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun q : ℝ × E3 => q.2 0)
    exact (contDiff_apply ℝ ℝ 0).comp contDiff_snd
  · change ContDiff ℝ ∞ (fun q : ℝ × E3 => q.2 1)
    exact (contDiff_apply ℝ ℝ 1).comp contDiff_snd
  · change ContDiff ℝ ∞ (fun q : ℝ × E3 => q.1 * positiveHeight m hm
      (q.2 0 - physicalTranslation m (Fin.rev (0 : Fin 2)) 0))
    exact contDiff_fst.mul ((positiveHeight_smooth m hm).comp
      (((contDiff_apply ℝ ℝ 0).comp contDiff_snd).sub contDiff_const))

/-- At the literal attaching edges, every graph height fixes the original
axis.  The proof uses the actual closed signed-collar comparison at `ρ = 0`. -/
theorem graphRibbon_edge_fixed (κ t y : ℝ) (ht : t = 0 ∨ t = 1)
    (hy : |y| ≤ collarHalfWidth m hm) :
    graphRibbon m hm κ (t, y) = originalZeroSlitStrip m hm (t, y) := by
  have hρ : |(0 : ℝ)| ≤ collarHalfWidth m hm := by
    simpa only [abs_zero] using (collarHalfWidth_pos m hm).le
  have hc := graphRibbon_originalZero_signedCollars m hm κ y 0 hy hρ
  rcases ht with rfl | rfl
  · have he := hc.1.trans (physical1_first_inverse_one m hm y 0 hy hρ)
    rw [originalZeroSlitStrip_formula m hm 0 y (hy.trans (collarHalfWidth_le_slit m hm))]
    simpa only [firstCollarParameter, neg_zero, zero_div, sub_zero, zero_mul,
      one_mul, add_zero] using he
  · have he := hc.2.trans (physical1_last_inverse_one m hm y 0 hy hρ)
    rw [originalZeroSlitStrip_formula m hm 1 y (hy.trans (collarHalfWidth_le_slit m hm))]
    simpa only [lastCollarParameter, zero_div, sub_self, zero_mul, one_mul,
      zero_add, add_zero] using he

/-- Pasting is performed on the original whole compact carrier. -/
def graphCarrierMove (τ κ : ℝ) (p : E3) : E3 := by
  classical
  exact if p ∈ negativeBowlSet m hm then positivePortInverse m hm (τ, p)
    else ambientGraph m hm κ p

theorem graphCarrierMove_on_bowl (τ κ : ℝ) (p : E3)
    (hp : p ∈ negativeBowlSet m hm) :
    graphCarrierMove m hm τ κ p = positivePortInverse m hm (τ, p) := by
  simp only [graphCarrierMove, ite_eq_left hp]

theorem graphCarrierMove_on_slit (τ κ : ℝ) (p : E3) (hp : p ∈ slitImage m hm) :
    graphCarrierMove m hm τ κ p = ambientGraph m hm κ p := by
  by_cases hb : p ∈ negativeBowlSet m hm
  · rw [graphCarrierMove_on_bowl m hm τ κ p hb]
    rcases hp with ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    have hEnd := (originalZeroSlitStrip_mem_negativeBowl_iff m hm t y ht
      (hy.trans (collarHalfWidth_le_slit m hm))).mp hb
    rw [inverse_slit_edge_fixed m hm τ t y hEnd hy, ambientGraph_slit,
      graphRibbon_edge_fixed m hm κ t y hEnd hy]
  · simp only [graphCarrierMove, ite_eq_right hb]

theorem graphCarrierMove_joint_continuous :
    Continuous (fun q : (ℝ × ℝ) × ReferenceCarrier m hm =>
      graphCarrierMove m hm q.1.1 q.1.2 (q.2 : E3)) := by
  let B : Set ((ℝ × ℝ) × E3) := {q | q.2 ∈ negativeBowlSet m hm}
  let S : Set ((ℝ × ℝ) × E3) := {q | q.2 ∈ slitImage m hm}
  have hBclosed : IsClosed B :=
    (negativeBowlSet_isClosed m hm).preimage continuous_snd
  have hSclosed : IsClosed S :=
    (slitImage_isCompact m hm).isClosed.preimage continuous_snd
  have hBbase : Continuous (fun q : (ℝ × ℝ) × E3 => positivePortInverse m hm (q.1.1, q.2)) :=
    (positivePortInverse_joint_smooth m hm).continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hSbase : Continuous (fun q : (ℝ × ℝ) × E3 => ambientGraph m hm q.1.2 q.2) :=
    (ambientGraph_joint_smooth m hm).continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hB : ContinuousOn (fun q : (ℝ × ℝ) × E3 => graphCarrierMove m hm q.1.1 q.1.2 q.2) B := by
    apply hBbase.continuousOn.congr
    intro q hq
    exact graphCarrierMove_on_bowl m hm q.1.1 q.1.2 q.2 hq
  have hS : ContinuousOn (fun q : (ℝ × ℝ) × E3 => graphCarrierMove m hm q.1.1 q.1.2 q.2) S := by
    apply hSbase.continuousOn.congr
    intro q hq
    exact graphCarrierMove_on_slit m hm q.1.1 q.1.2 q.2 hq
  exact (hB.union_of_isClosed hS hBclosed hSclosed).comp_continuous
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    (fun q => q.2.property)

theorem ambientGraph_injOn_slit (κ : ℝ) : InjOn (ambientGraph m hm κ) (slitImage m hm) := by
  intro p hp q hq he
  ext i
  fin_cases i
  · exact congrFun he 0
  · exact congrFun he 1
  · change p 2 = q 2
    rw [slitImage_height_zero m hm p hp, slitImage_height_zero m hm q hq]

private theorem inverse_bowl_ne_exclusive_graph (τ κ : ℝ) (hκ : 0 ≤ κ) (p : E3)
    (hp : p ∈ negativeBowlSet m hm) (q : E3) (hq : q ∈ slitImage m hm)
    (hqb : q ∉ negativeBowlSet m hm) :
    positivePortInverse m hm (τ, p) ≠ ambientGraph m hm κ q := by
  intro he
  rcases hq with ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
  have hEnd := (graphRibbon_mem_inverseBowl_iff m hm κ τ t y hκ ht hy).mp ⟨p, hp, he⟩
  exact hqb ((originalZeroSlitStrip_mem_negativeBowl_iff m hm t y ht
    (hy.trans (collarHalfWidth_le_slit m hm))).mpr hEnd)

/-- Actual global separation supplies every mixed Bowl/graph case. -/
theorem graphCarrierMove_injOn (τ κ : ℝ) (hκ : 0 ≤ κ) :
    InjOn (graphCarrierMove m hm τ κ) (referenceCarrierSet m hm) := by
  intro p hp q hq he
  by_cases hpB : p ∈ negativeBowlSet m hm
  · by_cases hqB : q ∈ negativeBowlSet m hm
    · rw [graphCarrierMove_on_bowl m hm τ κ p hpB,
        graphCarrierMove_on_bowl m hm τ κ q hqB] at he
      have he' := congrArg (fun w => positivePortMap m hm (τ, w)) he
      simpa only [positivePort_inverse_right] using he'
    · have hqS : q ∈ slitImage m hm := hq.resolve_left hqB
      rw [graphCarrierMove_on_bowl m hm τ κ p hpB,
        graphCarrierMove_on_slit m hm τ κ q hqS] at he
      exact (inverse_bowl_ne_exclusive_graph m hm τ κ hκ p hpB q hqS hqB he).elim
  · have hpS : p ∈ slitImage m hm := hp.resolve_left hpB
    by_cases hqB : q ∈ negativeBowlSet m hm
    · rw [graphCarrierMove_on_slit m hm τ κ p hpS,
        graphCarrierMove_on_bowl m hm τ κ q hqB] at he
      exact (inverse_bowl_ne_exclusive_graph m hm τ κ hκ q hqB p hpS hpB he.symm).elim
    · have hqS : q ∈ slitImage m hm := hq.resolve_left hqB
      rw [graphCarrierMove_on_slit m hm τ κ p hpS,
        graphCarrierMove_on_slit m hm τ κ q hqS] at he
      exact ambientGraph_injOn_slit m hm κ hpS hqS he

theorem graphCarrierMove_isClosedEmbedding (τ κ : ℝ) (hκ : 0 ≤ κ) :
    Topology.IsClosedEmbedding (fun p : ReferenceCarrier m hm =>
      graphCarrierMove m hm τ κ (p : E3)) := by
  have hc : Continuous (fun p : ReferenceCarrier m hm => graphCarrierMove m hm τ κ (p : E3)) :=
    (graphCarrierMove_joint_continuous m hm).comp
      ((continuous_const : Continuous (fun _ : ReferenceCarrier m hm => (τ, κ))).prodMk continuous_id)
  apply hc.isClosedEmbedding
  intro p q he
  exact Subtype.ext (graphCarrierMove_injOn m hm τ κ hκ p.property q.property he)

/-- The image contains exactly the entire actual inverse Bowl and graph ribbon. -/
theorem graphCarrierMove_image (τ κ : ℝ) :
    graphCarrierMove m hm τ κ '' referenceCarrierSet m hm =
      (fun p => positivePortInverse m hm (τ, p)) '' negativeBowlSet m hm ∪
        graphRibbon m hm κ '' slitParameters m hm := by
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases hp with hp | hp
    · exact Or.inl ⟨p, hp, (graphCarrierMove_on_bowl m hm τ κ p hp).symm⟩
    · rcases hp with ⟨q, hq, rfl⟩
      exact Or.inr ⟨q, hq, by
        rw [graphCarrierMove_on_slit m hm τ κ _ ⟨q, hq, rfl⟩, ambientGraph_slit]⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact ⟨p, Or.inl hp, graphCarrierMove_on_bowl m hm τ κ p hp⟩
    · exact ⟨originalZeroSlitStrip m hm q, Or.inr ⟨q, hq, rfl⟩,
        (graphCarrierMove_on_slit m hm τ κ _ ⟨q, hq, rfl⟩).trans (ambientGraph_slit m hm κ q)⟩

theorem graphCarrierMove_zero_height (τ : ℝ) (p : E3)
    (hp : p ∈ referenceCarrierSet m hm) :
    graphCarrierMove m hm τ 0 p = inverseBowlSlitMove m hm τ p := by
  by_cases hb : p ∈ negativeBowlSet m hm
  · rw [graphCarrierMove_on_bowl m hm τ 0 p hb,
      inverseBowlSlitMove_on_bowl m hm τ p hb]
  · have hs : p ∈ slitImage m hm := hp.resolve_left hb
    rw [graphCarrierMove_on_slit m hm τ 0 p hs,
      inverseBowlSlitMove_on_slit m hm τ p hs]
    rcases hs with ⟨q, hq, rfl⟩
    exact graphRibbon_zero m hm q

theorem graphCarrierMove_zero_zero (p : ReferenceCarrier m hm) :
    graphCarrierMove m hm 0 0 (p : E3) = (p : E3) := by
  rw [graphCarrierMove_zero_height m hm 0 p p.property, inverseBowlSlitMove_zero]

/-- The original graph height and the actual supported inverse both contract
continuously to the unchanged original Bowl-and-slit domain. -/
theorem graphCarrier_contract_joint_continuous :
    Continuous (fun q : unitInterval × ReferenceCarrier m hm =>
      graphCarrierMove m hm (1 - (q.1 : ℝ)) (1 - (q.1 : ℝ)) (q.2 : E3)) :=
  (graphCarrierMove_joint_continuous m hm).comp
    ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))).prodMk continuous_snd)

theorem graphCarrier_contract_injective (t : unitInterval) :
    Injective (fun p : ReferenceCarrier m hm =>
      graphCarrierMove m hm (1 - (t : ℝ)) (1 - (t : ℝ)) (p : E3)) := by
  intro p q he
  exact Subtype.ext (graphCarrierMove_injOn m hm _ _ (sub_nonneg.mpr t.property.2)
    p.property q.property he)

end KnotHolonomy.ProofExecution20261018.Task0302.ReferenceGraphCarrierDeformation
