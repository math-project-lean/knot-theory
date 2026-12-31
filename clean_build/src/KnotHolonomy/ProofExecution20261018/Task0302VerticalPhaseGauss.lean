import KnotHolonomy.ProofExecution20261018.Task0302VerticalPhaseCarrierPieces
import KnotHolonomy.ProofExecution20261018.Task0302StandardPhaseCarrierGauss
import KnotHolonomy.ProofExecution20261018.Task0302StandardClosedRootPoints

/-!
# The actual closed Gauss pair after whole-Bowl vertical flattening

The same positive chosen PhysicalWidth and standard phase band at graph
height zero are kept. The SAME original Bowl return and the complete zero
reference circle move by literal vertical scaling, including scale zero.
The proved actual whole-piece separation supplies nonzero SECOND-minus-FIRST
throughout. Original path subdivision, period-one torus and fixed B-A class
are unchanged. Exact half-clock and whole-return descriptions expose the
terminal actual pair for later finite-fibre analysis; no degree is asserted.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.VerticalPhaseGauss

open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczSphereEquator
open KnotHolonomy.Geometry KnotHolonomy.Family
open DoubleTwistSeifertPositivePortMotion
open BowlSlitBinding ActualFoldStraightening ActualBandParallelStrip ActualParallelLoops
open ReferenceParallelLoops ReferenceCarrierDeformation BowlVerticalFlattening
open PhaseComparisonData StandardPhaseCarrierPieces StandardPhaseCarrierGauss
open VerticalPhaseCarrierPieces StandardClosedRootPoints StemRemoval

local notation "R3" => Fin 3 → ℝ
variable (m : ℕ) (hm : 0 < m) (η : ℝ) (hη : 0 < η)
local notation "w" => chosenWidth m hm η hη

def scaledBowlPath (ρ : ℝ) :
    Path (originalZeroSlitStrip m hm (0, (w : ℝ)))
      (originalZeroSlitStrip m hm (1, (w : ℝ))) where
  toFun t := scaledBowl m hm ρ t w
  continuous_toFun := by
    have hq : Continuous (fun t : unitInterval => (ρ, t, w)) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have h := (scaledBowl_joint_continuous m hm).comp hq
    exact h
  source' := scaledBowl_end m hm ρ (0 : Fin 2) w
  target' := scaledBowl_end m hm ρ (1 : Fin 2) w

def verticalClosedPath (ρ : ℝ) :
    Path (originalZeroSlitStrip m hm (0, (w : ℝ)))
      (originalZeroSlitStrip m hm (0, (w : ℝ))) :=
  (standardBandPath m hm η hη 0).trans (scaledBowlPath m hm η hη ρ).symm

theorem verticalClosedPath_joint_continuous :
    Continuous (fun q : ℝ × unitInterval => verticalClosedPath m hm η hη q.1 q.2) := by
  have hband : Continuous (fun q : ℝ × unitInterval => standardBandPath m hm η hη 0 q.2) :=
    (standardBandPath m hm η hη 0).continuous.comp continuous_snd
  have hq : Continuous (fun q : ℝ × unitInterval => (q.1, q.2, w)) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have hbowl' := (scaledBowl_joint_continuous m hm).comp hq
  have hbowl : Continuous (fun q : ℝ × unitInterval => scaledBowlPath m hm η hη q.1 q.2) := hbowl'
  exact Path.trans_continuous_family
    (fun _ : ℝ => standardBandPath m hm η hη 0) hband
    (fun ρ : ℝ => (scaledBowlPath m hm η hη ρ).symm)
    (Path.symm_continuous_family (scaledBowlPath m hm η hη) hbowl)

theorem verticalClosedPath_ne_scaledZeroCircle (ρ : ℝ) (t : unitInterval) (s : LoopCircle) :
    verticalClosedPath m hm η hη ρ t ≠ scaledZeroCircle m hm ρ s := by
  have hp : verticalClosedPath m hm η hη ρ t ∈ range (verticalClosedPath m hm η hη ρ) := ⟨t, rfl⟩
  rw [verticalClosedPath, Path.trans_range, Path.symm_range] at hp
  change ((standardBandPath m hm η hη 0).trans (scaledBowlPath m hm η hη ρ).symm) t ≠ _
  rcases hp with ⟨v, hv⟩ | ⟨v, hv⟩
  · rw [← hv]
    exact standardBand_ne_scaledZeroCircle m hm η hη ρ v s
  · rw [← hv]
    exact scaledBowl_ne_scaledZeroCircle m hm ρ w (chosenWidth_ne_zero m hm η hη) v s

def verticalCircle (ρ : ℝ) : C(LoopCircle, R3) :=
  closedLoopMap (verticalClosedPath m hm η hη ρ)

theorem verticalCircle_ne_scaledZeroCircle (ρ : ℝ) (s t : LoopCircle) :
    verticalCircle m hm η hη ρ s ≠ scaledZeroCircle m hm ρ t := by
  obtain ⟨u, rfl⟩ := unitInterval_coe_surjective s
  change closedLoopMap (verticalClosedPath m hm η hη ρ) ((u : ℝ) : LoopCircle) ≠ _
  rw [closedLoopMap_apply]
  exact verticalClosedPath_ne_scaledZeroCircle m hm η hη ρ u t

private theorem actualInverse_zero (p : R3) : positivePortInverse m hm (0, p) = p := by
  simpa only [positivePort_zero] using positivePort_inverse_right m hm 0 p

/-- Scale one is exactly the previous actual port/graph contraction endpoint. -/
theorem verticalClosedPath_one (t : unitInterval) :
    verticalClosedPath m hm η hη 1 t = standardClosedPath m hm η hη 0 0 t := by
  change ((standardBandPath m hm η hη 0).trans (scaledBowlPath m hm η hη 1).symm) t =
    ((standardBandPath m hm η hη 0).trans (standardBowlPath m hm η hη 0).symm) t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · rfl
  · change scaledBowl m hm 1 _ w = movedBowl m hm 0 _ w
    rw [scaledBowl_one]
    change _ = positivePortInverse m hm (0, _)
    rw [actualInverse_zero]
    rfl

theorem verticalCircle_one (s : LoopCircle) :
    verticalCircle m hm η hη 1 s = contractedFirstCircle m hm η hη s := by
  obtain ⟨u, rfl⟩ := unitInterval_coe_surjective s
  change closedLoopMap (verticalClosedPath m hm η hη 1) ((u : ℝ) : LoopCircle) =
    closedLoopMap (standardClosedPath m hm η hη 0 0) ((u : ℝ) : LoopCircle)
  rw [closedLoopMap_apply, closedLoopMap_apply]
  exact verticalClosedPath_one m hm η hη u

private def verticalTime (q : unitInterval) : ℝ := 1 - (q : ℝ)
private theorem verticalTime_continuous : Continuous verticalTime :=
  continuous_const.sub continuous_subtype_val
private theorem verticalTime_zero : verticalTime 0 = 1 := by simp [verticalTime]
private theorem verticalTime_one : verticalTime 1 = 0 := by simp [verticalTime]

def verticalPathFamily : C(unitInterval × unitInterval, R3) where
  toFun q := verticalClosedPath m hm η hη (verticalTime q.1) q.2
  continuous_toFun := by
    have hq : Continuous (fun q : unitInterval × unitInterval => (verticalTime q.1, q.2)) :=
      (verticalTime_continuous.comp continuous_fst).prodMk continuous_snd
    have h := (verticalClosedPath_joint_continuous m hm η hη).comp hq
    exact h

def verticalCircleHomotopy :
    (verticalCircle m hm η hη 1).Homotopy (verticalCircle m hm η hη 0) :=
  closedLoopFamilyHomotopy (verticalClosedPath m hm η hη 1) (verticalClosedPath m hm η hη 0)
    (verticalPathFamily m hm η hη)
    (by intro t; change verticalClosedPath m hm η hη _ t = _; rw [verticalTime_zero])
    (by intro t; change verticalClosedPath m hm η hη _ t = _; rw [verticalTime_one])
    (by intro q; change verticalClosedPath m hm η hη _ 0 = verticalClosedPath m hm η hη _ 1
        simp only [Path.source, Path.target])

theorem verticalCircleHomotopy_coe (q t : unitInterval) :
    verticalCircleHomotopy m hm η hη (q, ((t : ℝ) : LoopCircle)) =
      verticalClosedPath m hm η hη (verticalTime q) t := by
  change (verticalCircleHomotopy m hm η hη).toContinuousMap (q, ((t : ℝ) : LoopCircle)) = _
  dsimp only [verticalCircleHomotopy, verticalCircle, closedLoopFamilyHomotopy]
  simp only [ContinuousMap.comp_apply, ContinuousMap.prodSwap_apply,
    ContinuousMap.uncurry_apply, Function.uncurry, closedLoopMap_apply]
  rfl

theorem verticalCircleHomotopy_ne_scaledZeroCircle (q : unitInterval) (s t : LoopCircle) :
    verticalCircleHomotopy m hm η hη (q, s) ≠ scaledZeroCircle m hm (verticalTime q) t := by
  obtain ⟨u, rfl⟩ := unitInterval_coe_surjective s
  rw [verticalCircleHomotopy_coe]
  exact verticalClosedPath_ne_scaledZeroCircle m hm η hη (verticalTime q) u t

/-- Actual terminal first curve on the unchanged period-one circle. -/
def flattenedFirstCircle : C(LoopCircle, R3) := verticalCircle m hm η hη 0

theorem flattenedFirstCircle_eq_closedLoopMap :
    flattenedFirstCircle m hm η hη =
      closedLoopMap ((standardBandPath m hm η hη 0).trans (scaledBowlPath m hm η hη 0).symm) := rfl

/-- Actual terminal entire zero reference circle; its image lies in z=0. -/
def flattenedSecondCircle : C(LoopCircle, R3) := scaledZeroCircle m hm 0

theorem flattenedFirstCircle_coe (t : unitInterval) :
    flattenedFirstCircle m hm η hη ((t : ℝ) : LoopCircle) = verticalClosedPath m hm η hη 0 t :=
  closedLoopMap_apply (verticalClosedPath m hm η hη 0) t

theorem flattenedFirstCircle_band_apply (t : unitInterval) :
    flattenedFirstCircle m hm η hη (((t : ℝ) / 2 : ℝ) : LoopCircle) = standardBand m hm 0 t (w : ℝ) :=
  closedLoopMap_trans_half_apply (standardBandPath m hm η hη 0) (scaledBowlPath m hm η hη 0) t

theorem flattenedSecondCircle_band_apply (t : unitInterval) :
    flattenedSecondCircle m hm (((t : ℝ) / 2 : ℝ) : LoopCircle) = originalZeroSlitStrip m hm ((t : ℝ), 0) := by
  change verticalScale 0 (closedLoopMap
    ((referenceBandPath m hm (zeroPhysicalWidth m hm)).trans
      (referenceBowlPath m hm (zeroPhysicalWidth m hm)).symm)
    (((t : ℝ) / 2 : ℝ) : LoopCircle) : R3) = _
  rw [closedLoopMap_trans_half_apply]
  exact verticalScale_originalZeroSlitStrip m hm 0 (t : ℝ) 0
    (by simpa using (slitHalfWidth_pos m hm).le)

/-- A band point retains its exact original first-half clock; all other
points are on the SAME entire scaled Bowl return. -/
theorem flattenedFirstCircle_half_or_return (s : LoopCircle) :
    (∃ t : unitInterval, s = (((t : ℝ) / 2 : ℝ) : LoopCircle) ∧
      flattenedFirstCircle m hm η hη s = standardBand m hm 0 t (w : ℝ)) ∨
    ∃ t : unitInterval, flattenedFirstCircle m hm η hη s = scaledBowl m hm 0 t w :=
  closedLoopMap_trans_half_or_return (standardBandPath m hm η hη 0) (scaledBowlPath m hm η hη 0) s

theorem flattenedSecondCircle_half_or_return (s : LoopCircle) :
    (∃ t : unitInterval, s = (((t : ℝ) / 2 : ℝ) : LoopCircle) ∧
      flattenedSecondCircle m hm s = originalZeroSlitStrip m hm ((t : ℝ), 0)) ∨
    ∃ t : unitInterval, flattenedSecondCircle m hm s = scaledBowl m hm 0 t (zeroPhysicalWidth m hm) := by
  rcases closedLoopMap_trans_half_or_return (referenceBandPath m hm (zeroPhysicalWidth m hm))
    (referenceBowlPath m hm (zeroPhysicalWidth m hm)) s with ⟨t, ht, _⟩ | ⟨t, ht⟩
  · left
    refine ⟨t, ht, ?_⟩
    rw [ht]
    exact flattenedSecondCircle_band_apply m hm t
  · right
    refine ⟨t, ?_⟩
    change verticalScale 0 (closedLoopMap
      ((referenceBandPath m hm (zeroPhysicalWidth m hm)).trans
        (referenceBowlPath m hm (zeroPhysicalWidth m hm)).symm) s : R3) = _
    rw [ht]
    rfl

theorem flattenedSecondCircle_height (s : LoopCircle) : flattenedSecondCircle m hm s 2 = 0 :=
  scaledZeroCircle_zero_height m hm s

def verticalDifference : C(unitInterval × Torus, TargetLinkingGaussMap.E3) where
  toFun q := r3ToE3 (scaledZeroCircle m hm (verticalTime q.1) q.2.2) -
    r3ToE3 (verticalCircleHomotopy m hm η hη (q.1, q.2.1))
  continuous_toFun := by
    have hq : Continuous (fun q : unitInterval × Torus => (verticalTime q.1, q.2.2)) :=
      (verticalTime_continuous.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)
    have hs := (scaledZeroCircle_joint_continuous m hm).comp hq
    have hf : Continuous (fun q : unitInterval × Torus => verticalCircleHomotopy m hm η hη (q.1, q.2.1)) :=
      (verticalCircleHomotopy m hm η hη).continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact (continuous_r3ToE3.comp hs).sub (continuous_r3ToE3.comp hf)

theorem verticalDifference_ne_zero (q : unitInterval × Torus) : verticalDifference m hm η hη q ≠ 0 := by
  intro hz
  have he := r3ToE3_injective (sub_eq_zero.mp hz)
  exact verticalCircleHomotopy_ne_scaledZeroCircle m hm η hη q.1 q.2.1 q.2.2 he.symm

theorem verticalDifference_zero (q : Torus) :
    verticalDifference m hm η hη (0, q) = contractionDifference m hm η hη (1, q) := by
  change r3ToE3 (scaledZeroCircle m hm _ q.2) -
    r3ToE3 (verticalCircleHomotopy m hm η hη (0, q.1)) = _
  have hz : verticalCircleHomotopy m hm η hη (0, q.1) = verticalCircle m hm η hη 1 q.1 :=
    (verticalCircleHomotopy m hm η hη).map_zero_left q.1
  rw [verticalTime_zero, hz, verticalCircle_one, scaledZeroCircle_one, contractionDifference_one]

/-- Literal terminal ordered difference, exposing the actual whole curves. -/
def flattenedDifference : C(Torus, TargetLinkingGaussMap.E3) where
  toFun q := r3ToE3 (flattenedSecondCircle m hm q.2) - r3ToE3 (flattenedFirstCircle m hm η hη q.1)
  continuous_toFun :=
    (continuous_r3ToE3.comp ((flattenedSecondCircle m hm).continuous.comp continuous_snd)).sub
      (continuous_r3ToE3.comp ((flattenedFirstCircle m hm η hη).continuous.comp continuous_fst))

theorem flattenedDifference_apply (q : Torus) :
    flattenedDifference m hm η hη q =
      r3ToE3 (scaledZeroCircle m hm 0 q.2) - r3ToE3 (flattenedFirstCircle m hm η hη q.1) := rfl

theorem verticalDifference_one (q : Torus) :
    verticalDifference m hm η hη (1, q) = flattenedDifference m hm η hη q := by
  change r3ToE3 (scaledZeroCircle m hm _ q.2) -
    r3ToE3 (verticalCircleHomotopy m hm η hη (1, q.1)) = _
  have hz : verticalCircleHomotopy m hm η hη (1, q.1) = verticalCircle m hm η hη 0 q.1 :=
    (verticalCircleHomotopy m hm η hη).map_one_left q.1
  rw [verticalTime_one, hz]
  rfl

theorem flattenedDifference_ne_zero (q : Torus) : flattenedDifference m hm η hη q ≠ 0 := by
  rw [← verticalDifference_one]
  exact verticalDifference_ne_zero m hm η hη (1, q)

def flattenedGauss : C(Torus, Sphere2) :=
  normalizeMap (flattenedDifference m hm η hη) (flattenedDifference_ne_zero m hm η hη)

theorem flattenedGauss_apply (q : Torus) :
    (flattenedGauss m hm η hη q : TargetLinkingGaussMap.E3) =
      ‖r3ToE3 (scaledZeroCircle m hm 0 q.2) - r3ToE3 (flattenedFirstCircle m hm η hη q.1)‖⁻¹ •
        (r3ToE3 (scaledZeroCircle m hm 0 q.2) - r3ToE3 (flattenedFirstCircle m hm η hη q.1)) := rfl

def verticalGaussHomotopy : (contractedGauss m hm η hη).Homotopy (flattenedGauss m hm η hη) where
  toContinuousMap := normalizeMap (verticalDifference m hm η hη) (verticalDifference_ne_zero m hm η hη)
  map_zero_left q := by
    apply Subtype.ext
    change ‖verticalDifference m hm η hη (0, q)‖⁻¹ • verticalDifference m hm η hη (0, q) = _
    rw [verticalDifference_zero]
    rfl
  map_one_left q := by
    apply Subtype.ext
    change ‖verticalDifference m hm η hη (1, q)‖⁻¹ • verticalDifference m hm η hη (1, q) = _
    rw [verticalDifference_one]
    rfl

theorem actualGauss00_class_eq_flattened :
    actualGauss2ClassZ m hm 0 0 = mappedTorus2ClassZ (flattenedGauss m hm η hη) := by
  rw [actualGauss00_class_eq_contracted m hm η hη]
  rw [← torus2ClassZ_naturality, ← torus2ClassZ_naturality,
    Hn_map_eq_of_homotopy 2 (verticalGaussHomotopy m hm η hη)]

theorem actualGauss00_coordinate_eq_flattened :
    KnotHolonomy.ProofContracts20261013.Classical.actualGaussMatrixZ m hm 0 0 =
      sphere2EquatorCoordinatesZ (mappedTorus2ClassZ (flattenedGauss m hm η hη)) := by
  change sphere2EquatorCoordinatesZ (actualGauss2ClassZ m hm 0 0) = _
  rw [actualGauss00_class_eq_flattened m hm η hη]

end KnotHolonomy.ProofExecution20261018.Task0302.VerticalPhaseGauss
