import KnotHolonomy.ProofExecution20261018.Task0302SlitWholeBowlSeparation
import KnotHolonomy.ProofExecution20261018.Task0302BowlVerticalFlattening

/-!
# Continuous deformations of the whole actual Bowl-and-slit carrier

The domain is the literal union of the original whole Bowl and the closed
physical-one slit.  The supported inverse motion moves the Bowl and fixes
the slit.  Its agreement on both attaching edges is proved from the original
port-axis formula.  Closed pasting gives joint continuity, and the actual
whole-Bowl intersection theorem gives injectivity at every time.

Vertical scaling is also injective on this whole carrier, including scale
zero, where its image lies in the actual xy plane.  These are continuous
embedding families.  No smooth annulus, normal framing, or Gauss-class
comparison is asserted here.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff

namespace KnotHolonomy.ProofExecution20261018.Task0302.ReferenceCarrierDeformation

open KnotHolonomy.Geometry KnotHolonomy.Family
open DoubleTwistSeifertOuterPlanarCarrier
open DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertPositivePortMotion
open DoubleTwistSeifertGlobalPortSources (portGraph frame)
open BowlSlitBinding ActualFoldStraightening SlitWholeBowlSeparation
open BowlVerticalFlattening

local notation "E3" => Fin 3 → ℝ

variable (m : ℕ) (hm : 0 < m)

def slitParameters : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ |q.2| ≤ collarHalfWidth m hm}

def slitImage : Set E3 := originalZeroSlitStrip m hm '' slitParameters m hm

def referenceCarrierSet : Set E3 := negativeBowlSet m hm ∪ slitImage m hm

abbrev ReferenceCarrier := referenceCarrierSet m hm

theorem slitParameters_isCompact : IsCompact (slitParameters m hm) := by
  have he : slitParameters m hm =
      Icc (0 : ℝ) 1 ×ˢ Icc (-collarHalfWidth m hm) (collarHalfWidth m hm) := by
    ext q
    simp only [slitParameters, mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
  rw [he]
  exact isCompact_Icc.prod isCompact_Icc

theorem slitImage_isCompact : IsCompact (slitImage m hm) :=
  (slitParameters_isCompact m hm).image (originalZeroSlitStrip_smooth m hm).continuous

theorem referenceCarrierSet_isCompact : IsCompact (referenceCarrierSet m hm) :=
  (negativeBowlSet_isCompact m hm).union (slitImage_isCompact m hm)

instance referenceCarrier_compactSpace : CompactSpace (ReferenceCarrier m hm) :=
  isCompact_iff_compactSpace.mp (referenceCarrierSet_isCompact m hm)

theorem slitImage_height_zero (p : E3) (hp : p ∈ slitImage m hm) : p 2 = 0 := by
  rcases hp with ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
  rw [originalZeroSlitStrip_formula m hm t y (hy.trans (collarHalfWidth_le_slit m hm))]
  rfl

private theorem inverse_axis_fixed (a : Fin 4) (τ y : ℝ)
    (hy : |y| ≤ 3 * endRadius m hm a / 2) :
    positivePortInverse m hm (τ, portGraph m hm a y) = portGraph m hm a y := by
  have hframe : portGraph m hm a y = frame m hm a (attachingSides a) ![y, 0, 0] := by
    ext i
    fin_cases i <;> simp [portGraph, frame]
  have hp : portGraph m hm a y ∈
      DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm) := by
    rw [hframe]
    exact fullSignedCap_mem_reserved m hm a y 0 hy
      (by simpa using (commonFoldWidth_spec m hm).1.le)
  have hf : positivePortMap m hm (τ, portGraph m hm a y) = portGraph m hm a y := by
    rw [positivePortMap, independent_on_reserved m hm (fun _ => τ) a _ hp]
    exact port_axis_fixed m hm a τ y
  calc
    positivePortInverse m hm (τ, portGraph m hm a y) =
        positivePortInverse m hm (τ, positivePortMap m hm (τ, portGraph m hm a y)) :=
      congrArg (fun w => positivePortInverse m hm (τ, w)) hf.symm
    _ = portGraph m hm a y := positivePort_inverse_left m hm τ _

theorem inverse_slit_edge_fixed (τ t y : ℝ)
    (ht : t = 0 ∨ t = 1) (hy : |y| ≤ collarHalfWidth m hm) :
    positivePortInverse m hm (τ, originalZeroSlitStrip m hm (t, y)) =
      originalZeroSlitStrip m hm (t, y) := by
  rcases ht with rfl | rfl
  · rw [(originalZeroSlitStrip_endpoints m hm y).1]
    exact inverse_axis_fixed m hm _ τ y (by
      change |y| ≤ 3 * endRadius m hm (firstCapIndex (1 : Fin 2)) / 2
      have hY := hy.trans (collarHalfWidth_le_first m hm)
      linarith [endRadius_pos m hm (firstCapIndex (1 : Fin 2))])
  · rw [(originalZeroSlitStrip_endpoints m hm y).2]
    exact inverse_axis_fixed m hm _ τ y (by
      change |y| ≤ 3 * endRadius m hm (lastCapIndex (1 : Fin 2)) / 2
      have hY := hy.trans (collarHalfWidth_le_last m hm)
      linarith [endRadius_pos m hm (lastCapIndex (1 : Fin 2))])

/-- The whole original Bowl moves by the actual supported inverse; the slit
is kept fixed.  This ambient piecewise formula is used only on their union. -/
def inverseBowlSlitMove (τ : ℝ) (p : E3) : E3 := by
  classical
  exact if p ∈ negativeBowlSet m hm then positivePortInverse m hm (τ, p) else p

theorem inverseBowlSlitMove_on_bowl (τ : ℝ) (p : E3)
    (hp : p ∈ negativeBowlSet m hm) :
    inverseBowlSlitMove m hm τ p = positivePortInverse m hm (τ, p) := by
  simp only [inverseBowlSlitMove, ite_eq_left hp]

theorem inverseBowlSlitMove_on_slit (τ : ℝ) (p : E3) (hp : p ∈ slitImage m hm) :
    inverseBowlSlitMove m hm τ p = p := by
  by_cases hb : p ∈ negativeBowlSet m hm
  · rw [inverseBowlSlitMove_on_bowl m hm τ p hb]
    rcases hp with ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    exact inverse_slit_edge_fixed m hm τ t y
      ((originalZeroSlitStrip_mem_negativeBowl_iff m hm t y ht
        (hy.trans (collarHalfWidth_le_slit m hm))).mp hb) hy
  · simp only [inverseBowlSlitMove, ite_eq_right hb]

/-- Both closed pieces agree on their literal common attaching edges, so the
whole family is jointly continuous on the actual compact carrier. -/
theorem inverseBowlSlitMove_joint_continuous :
    Continuous (fun q : ℝ × ReferenceCarrier m hm =>
      inverseBowlSlitMove m hm q.1 (q.2 : E3)) := by
  let B : Set (ℝ × E3) := {q | q.2 ∈ negativeBowlSet m hm}
  let S : Set (ℝ × E3) := {q | q.2 ∈ slitImage m hm}
  have hBclosed : IsClosed B :=
    (negativeBowlSet_isClosed m hm).preimage continuous_snd
  have hSclosed : IsClosed S :=
    (slitImage_isCompact m hm).isClosed.preimage continuous_snd
  have hB : ContinuousOn (fun q : ℝ × E3 => inverseBowlSlitMove m hm q.1 q.2) B := by
    apply (positivePortInverse_joint_smooth m hm).continuous.continuousOn.congr
    intro q hq
    exact inverseBowlSlitMove_on_bowl m hm q.1 q.2 hq
  have hS : ContinuousOn (fun q : ℝ × E3 => inverseBowlSlitMove m hm q.1 q.2) S := by
    apply continuous_snd.continuousOn.congr
    intro q hq
    exact inverseBowlSlitMove_on_slit m hm q.1 q.2 hq
  exact (hB.union_of_isClosed hS hBclosed hSclosed).comp_continuous
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    (fun q => q.2.property)

private theorem inverse_bowl_ne_exclusive_slit (τ : ℝ) (p : E3)
    (hp : p ∈ negativeBowlSet m hm) (q : E3) (hq : q ∈ slitImage m hm)
    (hqb : q ∉ negativeBowlSet m hm) : positivePortInverse m hm (τ, p) ≠ q := by
  intro he
  rcases hq with ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
  have hEnd := (originalZeroSlitStrip_mem_inverseBowl_iff m hm τ t y ht hy).mp
    ⟨p, hp, he⟩
  exact hqb ((originalZeroSlitStrip_mem_negativeBowl_iff m hm t y ht
    (hy.trans (collarHalfWidth_le_slit m hm))).mpr hEnd)

/-- The actual whole-Bowl separation rules out every mixed-piece collision. -/
theorem inverseBowlSlitMove_injOn (τ : ℝ) :
    InjOn (inverseBowlSlitMove m hm τ) (referenceCarrierSet m hm) := by
  intro p hp q hq he
  by_cases hpB : p ∈ negativeBowlSet m hm
  · by_cases hqB : q ∈ negativeBowlSet m hm
    · rw [inverseBowlSlitMove_on_bowl m hm τ p hpB,
        inverseBowlSlitMove_on_bowl m hm τ q hqB] at he
      have he' := congrArg (fun w => positivePortMap m hm (τ, w)) he
      simpa only [positivePort_inverse_right] using he'
    · have hqS : q ∈ slitImage m hm := hq.resolve_left hqB
      rw [inverseBowlSlitMove_on_bowl m hm τ p hpB,
        inverseBowlSlitMove_on_slit m hm τ q hqS] at he
      exact (inverse_bowl_ne_exclusive_slit m hm τ p hpB q hqS hqB he).elim
  · have hpS : p ∈ slitImage m hm := hp.resolve_left hpB
    by_cases hqB : q ∈ negativeBowlSet m hm
    · rw [inverseBowlSlitMove_on_slit m hm τ p hpS,
        inverseBowlSlitMove_on_bowl m hm τ q hqB] at he
      exact (inverse_bowl_ne_exclusive_slit m hm τ q hqB p hpS hpB he.symm).elim
    · have hqS : q ∈ slitImage m hm := hq.resolve_left hqB
      simpa only [inverseBowlSlitMove_on_slit m hm τ p hpS,
        inverseBowlSlitMove_on_slit m hm τ q hqS] using he

theorem inverseBowlSlitMove_isClosedEmbedding (τ : ℝ) :
    Topology.IsClosedEmbedding (fun p : ReferenceCarrier m hm =>
      inverseBowlSlitMove m hm τ (p : E3)) := by
  apply ((inverseBowlSlitMove_joint_continuous m hm).comp
    (continuous_const.prodMk continuous_id)).isClosedEmbedding
  intro p q he
  exact Subtype.ext (inverseBowlSlitMove_injOn m hm τ p.property q.property he)

theorem inverseBowlSlitMove_zero (p : E3) : inverseBowlSlitMove m hm 0 p = p := by
  unfold inverseBowlSlitMove
  split_ifs with hp
  · have he := positivePort_inverse_left m hm 0 p
    simpa only [positivePort_zero] using he
  · rfl

/-- The range is the literal union of the moved whole Bowl and the fixed slit. -/
theorem inverseBowlSlitMove_image (τ : ℝ) :
    inverseBowlSlitMove m hm τ '' referenceCarrierSet m hm =
      (fun p => positivePortInverse m hm (τ, p)) '' negativeBowlSet m hm ∪ slitImage m hm := by
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases hp with hp | hp
    · exact Or.inl ⟨p, hp, (inverseBowlSlitMove_on_bowl m hm τ p hp).symm⟩
    · exact Or.inr (by rwa [inverseBowlSlitMove_on_slit m hm τ p hp])
  · rintro (⟨p, hp, rfl⟩ | hp)
    · exact ⟨p, Or.inl hp, inverseBowlSlitMove_on_bowl m hm τ p hp⟩
    · exact ⟨w, Or.inr hp, inverseBowlSlitMove_on_slit m hm τ w hp⟩

/-- The ambient vertical map is injective on the entire original union, even
at scale zero.  Projection separation supplies the mixed-piece cases. -/
theorem verticalScale_injOn_referenceCarrier (κ : ℝ) :
    InjOn (verticalScale κ) (referenceCarrierSet m hm) := by
  intro p hp q hq he
  by_cases hpB : p ∈ negativeBowlSet m hm
  · by_cases hqB : q ∈ negativeBowlSet m hm
    · exact verticalScale_injOn_negativeBowl m hm κ hpB hqB he
    · have hqS : q ∈ slitImage m hm := hq.resolve_left hqB
      rcases hqS with ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      have hyS := hy.trans (collarHalfWidth_le_slit m hm)
      rw [verticalScale_originalZeroSlitStrip m hm κ t y hyS] at he
      have hEnd := (originalZeroSlitStrip_mem_verticalBowl_iff m hm κ t y ht hyS).mp
        ⟨p, hpB, he⟩
      exact (hqB ((originalZeroSlitStrip_mem_negativeBowl_iff m hm t y ht hyS).mpr hEnd)).elim
  · have hpS : p ∈ slitImage m hm := hp.resolve_left hpB
    by_cases hqB : q ∈ negativeBowlSet m hm
    · rcases hpS with ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      have hyS := hy.trans (collarHalfWidth_le_slit m hm)
      rw [verticalScale_originalZeroSlitStrip m hm κ t y hyS] at he
      have hEnd := (originalZeroSlitStrip_mem_verticalBowl_iff m hm κ t y ht hyS).mp
        ⟨q, hqB, he.symm⟩
      exact (hpB ((originalZeroSlitStrip_mem_negativeBowl_iff m hm t y ht hyS).mpr hEnd)).elim
    · have hqS : q ∈ slitImage m hm := hq.resolve_left hqB
      simpa only [verticalScale_fixed_of_height_zero κ p (slitImage_height_zero m hm p hpS),
        verticalScale_fixed_of_height_zero κ q (slitImage_height_zero m hm q hqS)] using he

theorem verticalScale_referenceCarrier_joint_continuous :
    Continuous (fun q : ℝ × ReferenceCarrier m hm => verticalScale q.1 (q.2 : E3)) :=
  verticalScale_joint_smooth.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem verticalScale_referenceCarrier_isClosedEmbedding (κ : ℝ) :
    Topology.IsClosedEmbedding (fun p : ReferenceCarrier m hm => verticalScale κ (p : E3)) := by
  apply ((verticalScale_referenceCarrier_joint_continuous m hm).comp
    (continuous_const.prodMk continuous_id)).isClosedEmbedding
  intro p q he
  exact Subtype.ext (verticalScale_injOn_referenceCarrier m hm κ p.property q.property he)

theorem verticalScale_zero_referenceCarrier_image :
    verticalScale 0 '' referenceCarrierSet m hm =
      flatLift '' outerPlanarCarrier m hm ∪ slitImage m hm := by
  rw [referenceCarrierSet, image_union, verticalScale_zero_image_negativeBowl m hm]
  congr 1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [verticalScale_fixed_of_height_zero 0 q (slitImage_height_zero m hm q hq)]
  · intro hp
    exact ⟨p, hp, verticalScale_fixed_of_height_zero 0 p (slitImage_height_zero m hm p hp)⟩

theorem verticalScale_zero_referenceCarrier_height (p : ReferenceCarrier m hm) :
    verticalScale 0 (p : E3) 2 = 0 := by
  simp [verticalScale]

end KnotHolonomy.ProofExecution20261018.Task0302.ReferenceCarrierDeformation
