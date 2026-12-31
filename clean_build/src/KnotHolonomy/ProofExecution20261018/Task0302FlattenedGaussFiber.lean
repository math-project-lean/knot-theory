import KnotHolonomy.ProofExecution20261018.Task0302VerticalPhaseGauss
import KnotHolonomy.ProofExecution20261018.Task0302StandardClosedRootPoints
import KnotHolonomy.ProofExecution20261018.Task0302FlatNorthFiberExclusion

/-!
# The whole original ordered torus fibre of the actual flattened Gauss map

The physical width is the single genuine C2 width below the internally
proved finite root-clock bound. The original half-band/half-return clocks
and period-one quotient are tracked exactly. FIRST return points have zero
height, and every SECOND Bowl point is excluded by the actual cap and
projection bounds. The remaining actual band/core fibre is exactly the
constructed Fin m family. No complete fibre or degree is an input.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.FlattenedGaussFiber

open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczSphereEquator
open KnotHolonomy.Geometry KnotHolonomy.Family
open DoubleTwistSeifertNegativeBowl
open BowlSlitBinding ActualBandParallelStrip ReferenceParallelLoops ReferenceGraphRibbon
open UniformPhaseBowlAvoidance StandardPhaseCarrierPieces StandardPhaseCarrierGauss
open BowlVerticalFlattening VerticalPhaseCarrierPieces VerticalPhaseGauss
open ActualStandardBandRoots CollaredStandardRoots StandardClosedRootPoints
open FlatNorthFiberExclusion

local notation "R3" => Fin 3 → ℝ
variable (m : ℕ) (hm : 0 < m)
local notation "η" => rootWidthBound m hm
local notation "hη" => rootWidthBound_pos m hm
local notation "w" => rootPhysicalWidth m hm

/-- A fixed actual map after all genuine C2 homotopies, on the original torus. -/
def rootGauss : C(Torus, Sphere2) := flattenedGauss m hm η hη

/-- Literal raw SECOND-minus-FIRST; no normalization changes either order. -/
def rootDifference (q : Torus) : R3 :=
  scaledZeroCircle m hm 0 q.2 - flattenedFirstCircle m hm η hη q.1

theorem rootGauss_north_coordinates (q : Torus) :
    rootGauss m hm q = standardNorthPoleZ ↔
      rootDifference m hm q 0 = 0 ∧ rootDifference m hm q 1 = 0 ∧
        0 < rootDifference m hm q 2 := by
  rw [Subtype.ext_iff]
  change (flattenedGauss m hm η hη q : TargetLinkingGaussMap.E3) = _ ↔ _
  change ‖flattenedDifference m hm η hη q‖⁻¹ • flattenedDifference m hm η hη q =
    (standardNorthPoleZ : TargetLinkingGaussMap.E3) ↔ _
  rw [normalized_eq_standardNorthPole_iff _ (flattenedDifference_ne_zero m hm η hη q)]
  rfl

/-- The FIRST branch retains its exact original circle clock; the entire
other branch is still the original vertically scaled Bowl return. -/
theorem first_half_or_return (s : LoopCircle) :
    (∃ t : unitInterval, s = (((t : ℝ) / 2 : ℝ) : LoopCircle) ∧
      flattenedFirstCircle m hm η hη s = standardBand m hm 0 t (w : ℝ)) ∨
    (∃ v : unitInterval, flattenedFirstCircle m hm η hη s = scaledBowl m hm 0 v w) := by
  exact closedLoopMap_trans_half_or_return
    (standardBandPath m hm η hη 0) (scaledBowlPath m hm η hη 0) s

theorem first_half_apply (t : unitInterval) :
    flattenedFirstCircle m hm η hη (((t : ℝ) / 2 : ℝ) : LoopCircle) =
      standardBand m hm 0 t (w : ℝ) :=
  closedLoopMap_trans_half_apply (standardBandPath m hm η hη 0)
    (scaledBowlPath m hm η hη 0) t

/-- Exact SECOND source clock tracking survives the whole vertical scaling. -/
theorem second_half_or_return (s : LoopCircle) :
    (∃ t : unitInterval, s = (((t : ℝ) / 2 : ℝ) : LoopCircle) ∧
      scaledZeroCircle m hm 0 s = originalZeroSlitStrip m hm ((t : ℝ), 0)) ∨
    (∃ v : unitInterval, scaledZeroCircle m hm 0 s =
      scaledBowl m hm 0 v (zeroPhysicalWidth m hm)) := by
  rcases closedLoopMap_trans_half_or_return
      (referenceBandPath m hm (zeroPhysicalWidth m hm))
      (referenceBowlPath m hm (zeroPhysicalWidth m hm)) s with
      ⟨t, ht, hv⟩ | ⟨v, hv⟩
  · left
    refine ⟨t, ht, ?_⟩
    change referenceCircle m hm (zeroPhysicalWidth m hm) s =
      referenceSlitStrip m hm (t, zeroPhysicalWidth m hm) at hv
    change verticalScale 0 (referenceCircle m hm (zeroPhysicalWidth m hm) s : R3) = _
    rw [hv]
    exact verticalScale_originalZeroSlitStrip m hm 0 (t : ℝ) 0
      (by simpa using (slitHalfWidth_pos m hm).le)
  · right
    refine ⟨v, ?_⟩
    change referenceCircle m hm (zeroPhysicalWidth m hm) s =
      referenceBowlStrip m hm (v, zeroPhysicalWidth m hm) at hv
    change verticalScale 0 (referenceCircle m hm (zeroPhysicalWidth m hm) s : R3) = _
    rw [hv]
    rfl

theorem second_half_apply (t : unitInterval) :
    scaledZeroCircle m hm 0 (((t : ℝ) / 2 : ℝ) : LoopCircle) =
      originalZeroSlitStrip m hm ((t : ℝ), 0) := by
  have hv := closedLoopMap_trans_half_apply
    (referenceBandPath m hm (zeroPhysicalWidth m hm))
    (referenceBowlPath m hm (zeroPhysicalWidth m hm)) t
  change referenceCircle m hm (zeroPhysicalWidth m hm) (((t : ℝ) / 2 : ℝ) : LoopCircle) =
    referenceSlitStrip m hm (t, zeroPhysicalWidth m hm) at hv
  change verticalScale 0 (referenceCircle m hm (zeroPhysicalWidth m hm)
    (((t : ℝ) / 2 : ℝ) : LoopCircle) : R3) = _
  rw [hv]
  exact verticalScale_originalZeroSlitStrip m hm 0 (t : ℝ) 0
    (by simpa using (slitHalfWidth_pos m hm).le)

/-- The whole closed map really has the actual finite-width band/core formula
on the exact original half-clock product, including its actual SECOND clock. -/
theorem rootDifference_half (t v : unitInterval) :
    rootDifference m hm ((((t : ℝ) / 2 : ℝ) : LoopCircle),
      (((v : ℝ) / 2 : ℝ) : LoopCircle)) = bandCoreDifference m hm t v (w : ℝ) := by
  unfold rootDifference
  rw [first_half_apply, second_half_apply]
  unfold bandCoreDifference
  rw [phaseBand_zero, graphRibbon_zero]
  rfl

/-- There are no other north preimages anywhere on the original whole torus.
The root supplier and every Bowl exclusion are concrete proved geometry. -/
theorem rootGauss_north_iff (q : Torus) :
    rootGauss m hm q = standardNorthPoleZ ↔ q ∈ range (rootPoint m hm) := by
  rw [rootGauss_north_coordinates]
  constructor
  · intro hn
    rcases first_half_or_return m hm q.1 with ⟨t, ht, hf⟩ | ⟨u, hu⟩
    · rcases second_half_or_return m hm q.2 with ⟨v, hv, hs⟩ | ⟨u, hu⟩
      · have hq : q = ((((t : ℝ) / 2 : ℝ) : LoopCircle),
            (((v : ℝ) / 2 : ℝ) : LoopCircle)) := Prod.ext ht hv
        rw [hq, rootDifference_half] at hn
        obtain ⟨k, hk⟩ := (bandCoreDifference_north_iff m hm w
          (rootPhysicalWidth_pos m hm) (rootPhysicalWidth_bound m hm) t v).mp hn
        have htk : t = standardRoot m hm k := congrArg Prod.fst hk
        have hvk : v = secondRootTime m hm k := congrArg Prod.snd hk
        refine ⟨k, ?_⟩
        apply Prod.ext
        · rw [rootPoint_fst, ht, htk]
        · rw [rootPoint_snd, hv, hvk]
      · apply False.elim
        apply flatBowl_sub_standardBand_not_north m hm η hη t
          (referenceBowlStrip m hm (u, zeroPhysicalWidth m hm) : R3)
          (referenceBowlStrip_mem_bowl m hm u (zeroPhysicalWidth m hm))
        simpa only [rootDifference, hf, hu, scaledBowl, rootPhysicalWidth] using hn
    · have hz := hn.2.2
      change 0 < scaledZeroCircle m hm 0 q.2 2 -
        flattenedFirstCircle m hm η hη q.1 2 at hz
      rw [hu, scaledZeroCircle_zero_height, scaledBowl_zero_height, sub_self] at hz
      exact (lt_irrefl 0 hz).elim
  · rintro ⟨k, rfl⟩
    have hq : rootPoint m hm k =
        ((((standardRoot m hm k : ℝ) / 2 : ℝ) : LoopCircle),
        (((secondRootTime m hm k : ℝ) / 2 : ℝ) : LoopCircle)) := rfl
    rw [hq, rootDifference_half]
    apply (bandCoreDifference_north_iff m hm w
      (rootPhysicalWidth_pos m hm) (rootPhysicalWidth_bound m hm) _ _).mpr
    exact ⟨k, rfl⟩

theorem rootGauss_north_fiber :
    (rootGauss m hm) ⁻¹' {standardNorthPoleZ} = range (rootPoint m hm) := by
  ext q
  exact rootGauss_north_iff m hm q

/-- The map whose entire fibre was computed is tied to the original integral
B-minus-A class, through the actual verified nonzero C2 homotopies. -/
theorem actualGauss00_class_eq_rootGauss :
    actualGauss2ClassZ m hm 0 0 = mappedTorus2ClassZ (rootGauss m hm) :=
  actualGauss00_class_eq_flattened m hm η hη

theorem actualGauss00_coordinate_eq_rootGauss :
    KnotHolonomy.ProofContracts20261013.Classical.actualGaussMatrixZ m hm 0 0 =
      sphere2EquatorCoordinatesZ (mappedTorus2ClassZ (rootGauss m hm)) := by
  change sphere2EquatorCoordinatesZ (actualGauss2ClassZ m hm 0 0) = _
  rw [actualGauss00_class_eq_rootGauss]

end KnotHolonomy.ProofExecution20261018.Task0302.FlattenedGaussFiber
