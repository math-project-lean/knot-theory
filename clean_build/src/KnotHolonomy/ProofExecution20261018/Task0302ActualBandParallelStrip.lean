import KnotHolonomy.ProofExecution20261018.Task0302ReferenceGraphRibbon

/-!
# Actual physical-y parallel strips in the original band

The original rectangular band width is adapted separately at its first and
last cap by the original capRatio.  Their affine interpolation supplies an
actual same-carrier strip with the SAME physical y coordinate at both ends.
It therefore matches the actual Bowl-side connector family at both ports.

This is a construction in the original positive carrier.  It does not replace
that carrier by the reference graph ribbon or identify their normal fields.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualBandParallelStrip

open KnotHolonomy.Geometry KnotHolonomy.Family
open DoubleTwistSeifertOuterPlanarCarrier DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertNegativeBowl DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertGlobalPortSources (portGraph)
open SeifertPositiveSurfaceSpine ActualFoldStraightening

abbrev E3 := Fin 3 → ℝ

variable (m : ℕ) (hm : 0 < m)

/-- The already produced physical port width; it is not a new smallness input. -/
abbrev PhysicalWidth := ↥(Icc (-collarHalfWidth m hm) (collarHalfWidth m hm))

def zeroPhysicalWidth : PhysicalWidth m hm :=
  ⟨0, ⟨by linarith [collarHalfWidth_pos m hm], (collarHalfWidth_pos m hm).le⟩⟩

private theorem physicalWidth_mem_end (e : Fin 2) (y : PhysicalWidth m hm) :
    (y : ℝ) ∈ Icc (-(endRadius m hm (physicalEnd (Fin.rev (0 : Fin 2)) e)))
      (endRadius m hm (physicalEnd (Fin.rev (0 : Fin 2)) e)) := by
  have hR : collarHalfWidth m hm ≤ endRadius m hm (physicalEnd (Fin.rev (0 : Fin 2)) e) := by
    fin_cases e
    · exact collarHalfWidth_le_first m hm
    · exact collarHalfWidth_le_last m hm
  exact ⟨(neg_le_neg hR).trans y.property.1, y.property.2.trans hR⟩

/-- The original rectangle width whose actual cap coordinate is exactly y. -/
def sideWidth (e : Fin 2) : C(PhysicalWidth m hm, Width) where
  toFun y := ⟨capRatio (endRadius m hm (physicalEnd (Fin.rev (0 : Fin 2)) e)) y,
    capRatio_mem_Icc _ (endRadius_pos m hm _) y⟩
  continuous_toFun := ((capRatio_continuous _ (endRadius_pos m hm _)).comp
    continuous_subtype_val).subtype_mk _

theorem sideWidth_endY (e : Fin 2) (y : PhysicalWidth m hm) :
    endY m hm (Fin.rev (0 : Fin 2)) e (sideWidth m hm e y) = y := by
  let R := endRadius m hm (physicalEnd (Fin.rev (0 : Fin 2)) e)
  let hR := endRadius_pos m hm (physicalEnd (Fin.rev (0 : Fin 2)) e)
  let v : ↥(Icc (-R) R) := ⟨y, physicalWidth_mem_end m hm e y⟩
  exact congrArg Subtype.val ((capRatioHomeomorph R hR).symm_apply_apply v)

private theorem sideWidth_zero (e : Fin 2) :
    sideWidth m hm e (zeroPhysicalWidth m hm) = zeroWidth := by
  apply Subtype.ext
  exact capRatio_zero _

private theorem sideWidth_strictMono (e : Fin 2) :
    StrictMono (fun y : PhysicalWidth m hm => (sideWidth m hm e y : ℝ)) := by
  intro y z hyz
  exact capRatio_strictMonoOn _ (endRadius_pos m hm _)
    (physicalWidth_mem_end m hm e y) (physicalWidth_mem_end m hm e z) hyz

/-- Original rectangle width adapted to the two literal physical-y endpoints. -/
def interpolatedWidth : C(unitInterval × PhysicalWidth m hm, Width) where
  toFun q := ⟨(1 - (q.1 : ℝ)) * (sideWidth m hm 0 q.2 : ℝ) +
    (q.1 : ℝ) * (sideWidth m hm 1 q.2 : ℝ), by
    have hF := (sideWidth m hm 0 q.2).property
    have hL := (sideWidth m hm 1 q.2).property
    have ht := q.1.property
    have h0 : 0 ≤ 1 - (q.1 : ℝ) := sub_nonneg.mpr ht.2
    constructor
    · have hF0 := mul_le_mul_of_nonneg_left hF.1 h0
      have hL0 := mul_le_mul_of_nonneg_left hL.1 ht.1
      nlinarith
    · have hF1 := mul_le_mul_of_nonneg_left hF.2 h0
      have hL1 := mul_le_mul_of_nonneg_left hL.2 ht.1
      nlinarith⟩
  continuous_toFun := by
    have ht : Continuous (fun q : unitInterval × PhysicalWidth m hm => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hF : Continuous (fun q : unitInterval × PhysicalWidth m hm =>
        (sideWidth m hm 0 q.2 : ℝ)) :=
      continuous_subtype_val.comp ((sideWidth m hm 0).continuous.comp continuous_snd)
    have hL : Continuous (fun q : unitInterval × PhysicalWidth m hm =>
        (sideWidth m hm 1 q.2 : ℝ)) :=
      continuous_subtype_val.comp ((sideWidth m hm 1).continuous.comp continuous_snd)
    exact (((continuous_const.sub ht).mul hF).add (ht.mul hL)).subtype_mk _

private theorem interpolatedWidth_endpoint (e : Fin 2) (y : PhysicalWidth m hm) :
    interpolatedWidth m hm (endpointClock e, y) = sideWidth m hm e y := by
  apply Subtype.ext
  fin_cases e <;> simp [interpolatedWidth, endpointClock]

private theorem interpolatedWidth_zero (t : unitInterval) :
    interpolatedWidth m hm (t, zeroPhysicalWidth m hm) = zeroWidth := by
  apply Subtype.ext
  change (1 - (t : ℝ)) * (sideWidth m hm 0 (zeroPhysicalWidth m hm) : ℝ) +
    (t : ℝ) * (sideWidth m hm 1 (zeroPhysicalWidth m hm) : ℝ) = 0
  rw [sideWidth_zero, sideWidth_zero]
  simp [zeroWidth]

/-- Distinct physical y values stay strictly ordered throughout the original band. -/
theorem interpolatedWidth_strictMono (t : unitInterval) :
    StrictMono (fun y : PhysicalWidth m hm => (interpolatedWidth m hm (t, y) : ℝ)) := by
  intro y z hyz
  have hF := sideWidth_strictMono m hm 0 hyz
  have hL := sideWidth_strictMono m hm 1 hyz
  change (1 - (t : ℝ)) * (sideWidth m hm 0 y : ℝ) +
    (t : ℝ) * (sideWidth m hm 1 y : ℝ) <
      (1 - (t : ℝ)) * (sideWidth m hm 0 z : ℝ) +
        (t : ℝ) * (sideWidth m hm 1 z : ℝ)
  by_cases ht : (t : ℝ) = 1
  · simpa only [ht, sub_self, zero_mul, one_mul, zero_add] using hL
  · have hcoef : 0 < 1 - (t : ℝ) := by
      by_contra hn
      apply ht
      apply le_antisymm t.property.2
      linarith
    have hfirst := mul_pos hcoef (sub_pos.mpr hF)
    have hlast := mul_nonneg t.property.1 (sub_nonneg.mpr hL.le)
    nlinarith

def rectangleParameters : C(unitInterval × PhysicalWidth m hm, Rect) :=
  ⟨fun q => (q.1, interpolatedWidth m hm q),
    continuous_fst.prodMk (interpolatedWidth m hm).continuous⟩

/-- The actual original band, with endpoint-matched physical y coordinates. -/
def actualBandStrip : C(unitInterval × PhysicalWidth m hm, PositiveCarrier m hm) :=
  (bandSquare m hm (Fin.rev (0 : Fin 2))).comp (rectangleParameters m hm)

theorem actualBandStrip_continuous : Continuous (actualBandStrip m hm) :=
  (actualBandStrip m hm).continuous

theorem actualBandStrip_mem_positiveCarrier (q : unitInterval × PhysicalWidth m hm) :
    (actualBandStrip m hm q : E3) ∈ positiveCarrierSet m hm :=
  (actualBandStrip m hm q).property

/-- Both physical endpoints use exactly the requested y, even when the two
original cap radii differ. -/
theorem actualBandStrip_end (e : Fin 2) (y : PhysicalWidth m hm) :
    (actualBandStrip m hm (endpointClock e, y) : E3) =
      portGraph m hm (physicalEnd (Fin.rev (0 : Fin 2)) e) y := by
  change (bandSquare m hm (Fin.rev (0 : Fin 2))
    (endpointClock e, interpolatedWidth m hm (endpointClock e, y)) : E3) = _
  rw [interpolatedWidth_endpoint, bandSquare_end]
  change portGraph m hm (physicalEnd (Fin.rev (0 : Fin 2)) e)
    (endY m hm (Fin.rev (0 : Fin 2)) e (sideWidth m hm e y)) = _
  rw [sideWidth_endY]

theorem actualBandStrip_first_last (y : PhysicalWidth m hm) :
    (actualBandStrip m hm (0, y) : E3) =
      portGraph m hm (firstCapIndex (Fin.rev (0 : Fin 2))) y ∧
    (actualBandStrip m hm (1, y) : E3) =
      portGraph m hm (lastCapIndex (Fin.rev (0 : Fin 2))) y :=
  ⟨actualBandStrip_end m hm 0 y, actualBandStrip_end m hm 1 y⟩

/-- The center is the original physical core with its original exact t clock. -/
theorem actualBandStrip_center (t : unitInterval) :
    actualBandStrip m hm (t, zeroPhysicalWidth m hm) =
      physicalCorePath m hm (Fin.rev (0 : Fin 2)) t := by
  change bandSquare m hm (Fin.rev (0 : Fin 2))
    (t, interpolatedWidth m hm (t, zeroPhysicalWidth m hm)) =
      bandSquare m hm (Fin.rev (0 : Fin 2)) (t, zeroWidth)
  rw [interpolatedWidth_zero]

/-- The entire two-parameter actual strip is injective, not just its individual curves. -/
theorem actualBandStrip_injective : Injective (actualBandStrip m hm) := by
  rintro ⟨t, y⟩ ⟨s, z⟩ he
  have hrect := bandSquare_injective m hm (Fin.rev (0 : Fin 2)) he
  change (t, interpolatedWidth m hm (t, y)) = (s, interpolatedWidth m hm (s, z)) at hrect
  have ht : t = s := congrArg Prod.fst hrect
  subst s
  have hw := congrArg Prod.snd hrect
  have hyz := (interpolatedWidth_strictMono m hm t).injective (congrArg Subtype.val hw)
  exact Prod.ext rfl hyz

theorem actualBandStrip_ambient_injective :
    Injective (fun q : unitInterval × PhysicalWidth m hm => (actualBandStrip m hm q : E3)) := by
  intro q r he
  exact actualBandStrip_injective m hm (Subtype.ext he)

/-- Compactness turns the actual injective continuous parameterization into a
closed ambient embedding; no strip-embedding premise is introduced. -/
theorem actualBandStrip_ambient_isClosedEmbedding :
    IsClosedEmbedding (fun q : unitInterval × PhysicalWidth m hm =>
      (actualBandStrip m hm q : E3)) :=
  (continuous_subtype_val.comp (actualBandStrip_continuous m hm)).isClosedEmbedding
    (actualBandStrip_ambient_injective m hm)

/-- Every two distinct physical-y curves have disjoint entire ambient ranges. -/
theorem actualBandStrip_ranges_disjoint (y z : PhysicalWidth m hm) (hyz : y ≠ z) :
    Disjoint (range (fun t : unitInterval => (actualBandStrip m hm (t, y) : E3)))
      (range (fun t : unitInterval => (actualBandStrip m hm (t, z) : E3))) := by
  apply Set.disjoint_left.mpr
  intro w hw hz
  obtain ⟨t, ht⟩ := hw
  obtain ⟨s, hs⟩ := hz
  have he := actualBandStrip_ambient_injective m hm (ht.trans hs.symm)
  exact hyz (congrArg Prod.snd he)

/-- The whole original Bowl meets each actual parallel band curve only at its
two attaching endpoints. The supplier is the original whole-band intersection. -/
theorem actualBandStrip_mem_bowl_iff (t : unitInterval) (y : PhysicalWidth m hm) :
    (actualBandStrip m hm (t, y) : E3) ∈ negativeBowlSet m hm ↔ t = 0 ∨ t = 1 :=
  bandSquare_mem_bowl_iff m hm (Fin.rev (0 : Fin 2))
    (t, interpolatedWidth m hm (t, y))

end KnotHolonomy.ProofExecution20261018.Task0302.ActualBandParallelStrip
