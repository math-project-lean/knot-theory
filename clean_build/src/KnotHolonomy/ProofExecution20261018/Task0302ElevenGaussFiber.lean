import KnotHolonomy.ProofExecution20261018.Task0302ElevenStandardPhaseGauss
import KnotHolonomy.ProofExecution20261018.Task0302ElevenClosedRootPoints
import KnotHolonomy.ProofExecution20261018.Task0302FlatNorthFiberExclusion

/-!
# The whole original ordered torus north fibre for the actual 11 map

The single actual physical-zero comparison width lies below both the
original finite-root clock bound and the internally supplied middle
north-exclusion bound.  FIRST and SECOND retain the exact original
first-half band / reversed second-half Bowl-return clocks.

Every FIRST Bowl point has positive physical y, while the whole SECOND
curve has y=0.  Against a SECOND original Bowl point, a FIRST collar has
positive y, and a FIRST middle point uses the actual uniform closed-north-ray
exclusion. The remaining band/core differences are literally unchanged by
the common physical translation, and their north fibre is the actual Fin m
root family. The original negative Bowl is never flattened in this proof.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ElevenGaussFiber

open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczSphereEquator
open KnotHolonomy.Geometry KnotHolonomy.Family
open BowlSlitBinding ActualBandParallelStrip ReferenceGraphRibbon
open UniformPhaseBowlAvoidance PhaseBandSeparation CollaredPhaseHomotopy
open ActualStandardBandRoots CollaredStandardRoots
open ElevenBandTranslation ElevenBowlConnector ElevenPhaseWidth ElevenPhaseCarrierPieces
open ElevenStandardPhaseGauss ElevenClosedRootPoints
open FlatNorthFiberExclusion

local notation "R3" => Fin 3 → ℝ
variable (m : ℕ) (hm : 0 < m)
local notation "η" => rootExtraBound m hm
local notation "hη" => rootExtraBound_pos m hm
local notation "w" => rootPhysicalWidth m hm

/-- The actual final map after the verified physical-zero C2 homotopies. -/
def rootGauss : C(Torus, Sphere2) := contractedGauss m hm η hη

/-- Literal SECOND-minus-FIRST, retaining the actual original Bowl return. -/
def rootDifference (q : Torus) : R3 :=
  zeroCircle m hm 0 0 q.2 - contractedFirstCircle m hm η hη q.1

theorem rootDifference_continuous : Continuous (rootDifference m hm) := by
  change Continuous (fun q : Torus =>
    zeroCircle m hm 0 0 q.2 - contractedFirstCircle m hm η hη q.1)
  exact ((zeroCircle m hm 0 0).continuous.comp continuous_snd).sub
    ((contractedFirstCircle m hm η hη).continuous.comp continuous_fst)

theorem rootGauss_north_coordinates (q : Torus) :
    rootGauss m hm q = standardNorthPoleZ ↔
      rootDifference m hm q 0 = 0 ∧ rootDifference m hm q 1 = 0 ∧
        0 < rootDifference m hm q 2 := by
  rw [Subtype.ext_iff]
  change (contractedGauss m hm η hη q : TargetLinkingGaussMap.E3) = _ ↔ _
  change ‖contractedDifference m hm η hη q‖⁻¹ • contractedDifference m hm η hη q =
    (standardNorthPoleZ : TargetLinkingGaussMap.E3) ↔ _
  rw [normalized_eq_standardNorthPole_iff _ (contractedDifference_ne_zero m hm η hη q)]
  rfl

/-- The FIRST band branch keeps its exact original half-clock; the other
branch is a literal point of the actual constant-y negative Bowl return. -/
theorem first_half_or_return (s : LoopCircle) :
    (∃ t : unitInterval, s = (((t : ℝ) / 2 : ℝ) : LoopCircle) ∧
      contractedFirstCircle m hm η hη s = standardBand m hm 0 t (w : ℝ)) ∨
    (∃ u : unitInterval, contractedFirstCircle m hm η hη s =
      bowlConnector m hm ((u : ℝ), (w : ℝ))) := by
  rcases closedLoopMap_trans_half_or_return
      (standardBandPath m hm w (rootPhysicalWidth_phase_bound m hm) 0)
      (standardBowlPath m hm w 0) s with ⟨t, ht, hv⟩ | ⟨u, hu⟩
  · exact Or.inl ⟨t, ht, hv⟩
  · right
    refine ⟨u, ?_⟩
    change contractedFirstCircle m hm η hη s = movedBowl m hm 0 u w at hu
    exact hu.trans (movedBowl_zero m hm u w)

theorem first_half_apply (t : unitInterval) :
    contractedFirstCircle m hm η hη (((t : ℝ) / 2 : ℝ) : LoopCircle) =
      standardBand m hm 0 t (w : ℝ) :=
  closedLoopMap_trans_half_apply
    (standardBandPath m hm w (rootPhysicalWidth_phase_bound m hm) 0)
    (standardBowlPath m hm w 0) t

/-- Exact SECOND source clock tracking, with the actual unflattened
width-zero Bowl return in the other branch. -/
theorem second_half_or_return (s : LoopCircle) :
    (∃ t : unitInterval, s = (((t : ℝ) / 2 : ℝ) : LoopCircle) ∧
      zeroCircle m hm 0 0 s = graphZero m hm 0 t) ∨
    (∃ u : unitInterval, zeroCircle m hm 0 0 s = bowlConnector m hm ((u : ℝ), 0)) := by
  rcases closedLoopMap_trans_half_or_return
      (standardBandPath m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm) 0)
      (standardBowlPath m hm (zeroPhysicalWidth m hm) 0) s with ⟨t, ht, hv⟩ | ⟨u, hu⟩
  · left
    refine ⟨t, ht, ?_⟩
    change zeroCircle m hm 0 0 s = standardBand m hm 0 t 0 at hv
    exact hv.trans (standardBand_zero m hm 0 t)
  · right
    refine ⟨u, ?_⟩
    change zeroCircle m hm 0 0 s = movedBowl m hm 0 u (zeroPhysicalWidth m hm) at hu
    exact hu.trans (movedBowl_zero m hm u (zeroPhysicalWidth m hm))

theorem second_half_apply (t : unitInterval) :
    zeroCircle m hm 0 0 (((t : ℝ) / 2 : ℝ) : LoopCircle) = graphZero m hm 0 t := by
  have hv := closedLoopMap_trans_half_apply
    (standardBandPath m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm) 0)
    (standardBowlPath m hm (zeroPhysicalWidth m hm) 0) t
  change zeroCircle m hm 0 0 (((t : ℝ) / 2 : ℝ) : LoopCircle) = standardBand m hm 0 t 0 at hv
  exact hv.trans (standardBand_zero m hm 0 t)

/-- Both pieces of the actual complete SECOND curve have physical y=0. -/
theorem second_coordinate_one (s : LoopCircle) : zeroCircle m hm 0 0 s 1 = 0 := by
  rcases second_half_or_return m hm s with ⟨t, _, ht⟩ | ⟨u, hu⟩
  · rw [ht, graphZero_coordinate_one]
  · rw [hu, bowlConnector_coordinate_one]

/-- The original common translation cancels on the exact half-clock product,
so the whole map really has the same actual finite-width band/core formula. -/
theorem rootDifference_half (t v : unitInterval) :
    rootDifference m hm ((((t : ℝ) / 2 : ℝ) : LoopCircle),
      (((v : ℝ) / 2 : ℝ) : LoopCircle)) = bandCoreDifference m hm t v (w : ℝ) := by
  unfold rootDifference
  rw [first_half_apply, second_half_apply]
  unfold graphZero ElevenGraphBowlSeparation.elevenGraphRibbon
    ElevenPhaseCarrierPieces.standardBand StandardPhaseCarrierPieces.standardBand bandCoreDifference
  rw [phaseBand_zero]
  abel

/-- Every SECOND original Bowl point is excluded from the north fibre.
The genuine phase-one collars use positive y; the whole middle uses the
internally selected actual closed-north-ray bound at this SAME root width. -/
theorem bowl_sub_standardBand_not_north (t u : unitInterval) :
    ¬ ((bowlConnector m hm ((u : ℝ), 0) - standardBand m hm 0 t (w : ℝ)) 0 = 0 ∧
      (bowlConnector m hm ((u : ℝ), 0) - standardBand m hm 0 t (w : ℝ)) 1 = 0 ∧
      0 < (bowlConnector m hm ((u : ℝ), 0) - standardBand m hm 0 t (w : ℝ)) 2) := by
  intro hn
  by_cases ht : (t : ℝ) ≤ comparisonCollar m hm ∨ 1 - comparisonCollar m hm ≤ (t : ℝ)
  · have hy := hn.2.1
    change bowlConnector m hm ((u : ℝ), 0) 1 - standardBand m hm 0 t (w : ℝ) 1 = 0 at hy
    rw [bowlConnector_coordinate_one, standardBand_collar_coordinate_one m hm 0 t _ ht] at hy
    have hA := phaseAmplitude_pos m hm t w (rootPhysicalWidth_pos m hm)
    linarith
  · have hta : comparisonCollar m hm ≤ (t : ℝ) :=
      le_of_lt (lt_of_not_ge (fun h => ht (Or.inl h)))
    have htb : (t : ℝ) ≤ 1 - comparisonCollar m hm :=
      le_of_lt (lt_of_not_ge (fun h => ht (Or.inr h)))
    apply rootPhysicalWidth_north_exclusion m hm (collaredStandardLoop m hm t) t u hta htb
    exact ⟨hn.1, hn.2.1, hn.2.2.le⟩

/-- Exhaustion of the actual whole period-one torus fibre.  Every branch
exclusion and the finite-width root supplier is actual proved geometry. -/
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
      · exact (bowl_sub_standardBand_not_north m hm t u (by
          simpa only [rootDifference, hf, hu] using hn)).elim
    · have hy := hn.2.1
      change zeroCircle m hm 0 0 q.2 1 - contractedFirstCircle m hm η hη q.1 1 = 0 at hy
      rw [hu, second_coordinate_one, bowlConnector_coordinate_one] at hy
      have hw := rootPhysicalWidth_pos m hm
      exact (by linarith : False).elim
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

/-- The map whose entire fibre is computed is tied to the original 11
integral B-minus-A class by the genuine nonzero C2 homotopies. -/
theorem actualGauss11_class_eq_rootGauss :
    actualGauss2ClassZ m hm 1 1 = mappedTorus2ClassZ (rootGauss m hm) :=
  actualGauss11_class_eq_contracted m hm η hη

theorem actualGauss11_coordinate_eq_rootGauss :
    KnotHolonomy.ProofContracts20261013.Classical.actualGaussMatrixZ m hm 1 1 =
      sphere2EquatorCoordinatesZ (mappedTorus2ClassZ (rootGauss m hm)) := by
  change sphere2EquatorCoordinatesZ (actualGauss2ClassZ m hm 1 1) = _
  rw [actualGauss11_class_eq_rootGauss]

end KnotHolonomy.ProofExecution20261018.Task0302.ElevenGaussFiber
