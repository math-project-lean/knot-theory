import KnotHolonomy.ProofExecution20261018.Task0302StandardPhaseCarrierPieces
import KnotHolonomy.ProofExecution20261018.Task0302CollaredPhaseGauss

/-!
# Contract the actual port and graph parameters in the closed Gauss pair

One internally chosen genuine physical width is kept throughout. The first
closed curve is the actual collared standard-phase band followed by the SAME
actual Bowl return in reverse. The second is the actual zero reference circle
under the whole-carrier map. The proved pointwise pieces give noncollision
at every simultaneous port/graph contraction time. The original period-one
circle, path subdivision, SECOND-minus-FIRST difference, and B-A class persist.
The terminal Bowl has not yet been vertically flattened. No number is evaluated.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.StandardPhaseCarrierGauss

open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczSphereEquator
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertPositivePortMotion
open BowlSlitBinding ActualBandParallelStrip ActualParallelLoops ReferenceParallelLoops
open StandardPhaseCarrierPieces PhaseComparisonData StemRemoval

local notation "R3" => Fin 3 → ℝ
variable (m : ℕ) (hm : 0 < m) (η : ℝ) (hη : 0 < η)
local notation "w" => chosenWidth m hm η hη
local notation "c" => commonCollar m hm
local notation "hc" => commonCollar_pos m hm
local notation "hcF" => le_of_lt (commonCollar_lt_finite m hm)
local notation "b" => commonWidthBound m hm η
local notation "hb" => commonWidthBound_pos m hm η hη

/-- The same literal two original port points are endpoints for every height. -/
def standardBandPath (κ : ℝ) :
    Path (originalZeroSlitStrip m hm (0, (w : ℝ)))
      (originalZeroSlitStrip m hm (1, (w : ℝ))) where
  toFun t := standardBand m hm κ t (w : ℝ)
  continuous_toFun := by
    have hq : Continuous (fun t : unitInterval => (κ, t, (w : ℝ))) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have h := (standardBand_joint_continuous m hm).comp hq
    exact h
  source' := standardBand_end m hm κ (0 : Fin 2) w (chosenWidth_phase_bound m hm η hη)
  target' := standardBand_end m hm κ (1 : Fin 2) w (chosenWidth_phase_bound m hm η hη)

/-- The same original Bowl strip, moved by the actual supported inverse. -/
def standardBowlPath (τ : ℝ) :
    Path (originalZeroSlitStrip m hm (0, (w : ℝ)))
      (originalZeroSlitStrip m hm (1, (w : ℝ))) where
  toFun t := movedBowl m hm τ t w
  continuous_toFun := by
    have hq : Continuous (fun t : unitInterval => (τ, t, w)) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have h := (movedBowl_joint_continuous m hm).comp hq
    exact h
  source' := movedBowl_end m hm τ (0 : Fin 2) w
  target' := movedBowl_end m hm τ (1 : Fin 2) w

def standardClosedPath (τ κ : ℝ) :
    Path (originalZeroSlitStrip m hm (0, (w : ℝ)))
      (originalZeroSlitStrip m hm (0, (w : ℝ))) :=
  (standardBandPath m hm η hη κ).trans (standardBowlPath m hm η hη τ).symm

theorem standardClosedPath_joint_continuous :
    Continuous (fun q : (ℝ × ℝ) × unitInterval =>
      standardClosedPath m hm η hη q.1.1 q.1.2 q.2) := by
  have qb : Continuous (fun q : (ℝ × ℝ) × unitInterval => (q.1.2, q.2, (w : ℝ))) :=
    (continuous_snd.comp continuous_fst).prodMk (continuous_snd.prodMk continuous_const)
  have qr : Continuous (fun q : (ℝ × ℝ) × unitInterval => (q.1.1, q.2, w)) :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk continuous_const)
  have hband' := (standardBand_joint_continuous m hm).comp qb
  have hbowl' := (movedBowl_joint_continuous m hm).comp qr
  have hband : Continuous (fun q : (ℝ × ℝ) × unitInterval =>
      standardBandPath m hm η hη q.1.2 q.2) := hband'
  have hbowl : Continuous (fun q : (ℝ × ℝ) × unitInterval =>
      standardBowlPath m hm η hη q.1.1 q.2) := hbowl'
  exact Path.trans_continuous_family
    (fun q : ℝ × ℝ => standardBandPath m hm η hη q.2) hband
    (fun q : ℝ × ℝ => (standardBowlPath m hm η hη q.1).symm)
    (Path.symm_continuous_family (fun q : ℝ × ℝ => standardBowlPath m hm η hη q.1) hbowl)

theorem standardClosedPath_ne_movedZeroCircle (τ κ : unitInterval)
    (t : unitInterval) (s : LoopCircle) :
    standardClosedPath m hm η hη (τ : ℝ) (κ : ℝ) t ≠ movedZeroCircle m hm τ κ s := by
  have hp : standardClosedPath m hm η hη (τ : ℝ) (κ : ℝ) t ∈
      range (standardClosedPath m hm η hη (τ : ℝ) (κ : ℝ)) := ⟨t, rfl⟩
  rw [standardClosedPath, Path.trans_range, Path.symm_range] at hp
  change ((standardBandPath m hm η hη (κ : ℝ)).trans
    (standardBowlPath m hm η hη (τ : ℝ)).symm) t ≠ _
  rcases hp with ⟨v, hv⟩ | ⟨v, hv⟩
  · rw [← hv]
    exact standardBand_ne_movedZeroCircle m hm η hη κ τ v s
  · rw [← hv]
    exact movedBowl_ne_movedZeroCircle m hm (τ : ℝ) (κ : ℝ) κ.property.1
      w (chosenWidth_ne_zero m hm η hη) v s

def standardCircle (τ κ : ℝ) : C(LoopCircle, R3) :=
  closedLoopMap (standardClosedPath m hm η hη τ κ)

theorem standardCircle_ne_movedZeroCircle (τ κ : unitInterval) (s t : LoopCircle) :
    standardCircle m hm η hη τ κ s ≠ movedZeroCircle m hm τ κ t := by
  obtain ⟨u, rfl⟩ := unitInterval_coe_surjective s
  change closedLoopMap (standardClosedPath m hm η hη τ κ) ((u : ℝ) : LoopCircle) ≠ _
  rw [closedLoopMap_apply]
  exact standardClosedPath_ne_movedZeroCircle m hm η hη τ κ u t

/-- At parameters (1,1), the closed path is exactly the previously compared
actual collared-phase path, including its original Bowl-return clock. -/
theorem standardClosedPath_one_one (t : unitInterval) :
    standardClosedPath m hm η hη 1 1 t =
      CollaredPhaseGauss.phaseClosedPath m hm c hc hcF b hb 1 t := by
  change ((standardBandPath m hm η hη 1).trans (standardBowlPath m hm η hη 1).symm) t =
    ((CollaredPhaseGauss.bandPath m hm c hc hcF b hb 1).trans
      (CollaredPhaseGauss.inverseBowlPath m hm c hc hcF b hb).symm) t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · change standardBand m hm 1 _ (w : ℝ) = CollaredPhaseBand.bandHomotopy m hm c hc hcF b hb (1, _)
    rw [CollaredPhaseBand.bandHomotopy_one]
    rfl
  · rfl

theorem standardCircle_one_one (s : LoopCircle) :
    standardCircle m hm η hη 1 1 s =
      CollaredPhaseGauss.collaredPhaseCircle m hm c hc hcF b hb s := by
  obtain ⟨u, rfl⟩ := unitInterval_coe_surjective s
  change closedLoopMap (standardClosedPath m hm η hη 1 1) ((u : ℝ) : LoopCircle) =
    closedLoopMap (CollaredPhaseGauss.phaseClosedPath m hm c hc hcF b hb 1) ((u : ℝ) : LoopCircle)
  rw [closedLoopMap_apply, closedLoopMap_apply]
  exact standardClosedPath_one_one m hm η hη u

private def contractionTime (q : unitInterval) : unitInterval :=
  ⟨1 - (q : ℝ), ⟨sub_nonneg.mpr q.property.2, by linarith [q.property.1]⟩⟩

private theorem contractionTime_continuous : Continuous contractionTime :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

private theorem contractionTime_zero : contractionTime 0 = 1 := by
  apply Subtype.ext
  simp [contractionTime]

private theorem contractionTime_one : contractionTime 1 = 0 := by
  apply Subtype.ext
  simp [contractionTime]

def closedPathContraction : C(unitInterval × unitInterval, R3) where
  toFun q := standardClosedPath m hm η hη (contractionTime q.1 : ℝ) (contractionTime q.1 : ℝ) q.2
  continuous_toFun := by
    have ht : Continuous (fun q : unitInterval × unitInterval => (contractionTime q.1 : ℝ)) :=
      continuous_subtype_val.comp (contractionTime_continuous.comp continuous_fst)
    have hq : Continuous (fun q : unitInterval × unitInterval =>
        (((contractionTime q.1 : ℝ), (contractionTime q.1 : ℝ)), q.2)) :=
      (ht.prodMk ht).prodMk continuous_snd
    have h := (standardClosedPath_joint_continuous m hm η hη).comp hq
    exact h

def circleContractionHomotopy :
    (standardCircle m hm η hη 1 1).Homotopy (standardCircle m hm η hη 0 0) :=
  closedLoopFamilyHomotopy
    (standardClosedPath m hm η hη 1 1) (standardClosedPath m hm η hη 0 0)
    (closedPathContraction m hm η hη)
    (by intro t; change standardClosedPath m hm η hη _ _ t = _; rw [contractionTime_zero]; rfl)
    (by intro t; change standardClosedPath m hm η hη _ _ t = _; rw [contractionTime_one]; rfl)
    (by intro q; change standardClosedPath m hm η hη _ _ 0 = standardClosedPath m hm η hη _ _ 1
        simp only [Path.source, Path.target])

theorem circleContractionHomotopy_coe (q t : unitInterval) :
    circleContractionHomotopy m hm η hη (q, ((t : ℝ) : LoopCircle)) =
      standardClosedPath m hm η hη (contractionTime q : ℝ) (contractionTime q : ℝ) t := by
  change (circleContractionHomotopy m hm η hη).toContinuousMap (q, ((t : ℝ) : LoopCircle)) = _
  dsimp only [circleContractionHomotopy, standardCircle, closedLoopFamilyHomotopy]
  simp only [ContinuousMap.comp_apply, ContinuousMap.prodSwap_apply,
    ContinuousMap.uncurry_apply, Function.uncurry, closedLoopMap_apply]
  rfl

theorem circleContractionHomotopy_ne_movedZeroCircle (q : unitInterval) (s t : LoopCircle) :
    circleContractionHomotopy m hm η hη (q, s) ≠
      movedZeroCircle m hm (contractionTime q : ℝ) (contractionTime q : ℝ) t := by
  obtain ⟨u, rfl⟩ := unitInterval_coe_surjective s
  rw [circleContractionHomotopy_coe]
  exact standardClosedPath_ne_movedZeroCircle m hm η hη (contractionTime q) (contractionTime q) u t

/-- The terminal first curve is the actual phaseBand0 followed by the
original unscaled Bowl return; it has the same literal period-one clock. -/
def contractedFirstCircle : C(LoopCircle, R3) := standardCircle m hm η hη 0 0

def contractionDifference : C(unitInterval × Torus, TargetLinkingGaussMap.E3) where
  toFun q :=
    r3ToE3 (movedZeroCircle m hm (contractionTime q.1 : ℝ) (contractionTime q.1 : ℝ) q.2.2) -
      r3ToE3 (circleContractionHomotopy m hm η hη (q.1, q.2.1))
  continuous_toFun := by
    have ht : Continuous (fun q : unitInterval × Torus => (contractionTime q.1 : ℝ)) :=
      continuous_subtype_val.comp (contractionTime_continuous.comp continuous_fst)
    have hq : Continuous (fun q : unitInterval × Torus =>
        (((contractionTime q.1 : ℝ), (contractionTime q.1 : ℝ)), q.2.2)) :=
      (ht.prodMk ht).prodMk (continuous_snd.comp continuous_snd)
    have hs := (movedZeroCircle_joint_continuous m hm).comp hq
    have hf : Continuous (fun q : unitInterval × Torus =>
        circleContractionHomotopy m hm η hη (q.1, q.2.1)) :=
      (circleContractionHomotopy m hm η hη).continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact (continuous_r3ToE3.comp hs).sub (continuous_r3ToE3.comp hf)

theorem contractionDifference_ne_zero (q : unitInterval × Torus) :
    contractionDifference m hm η hη q ≠ 0 := by
  intro hz
  have he := r3ToE3_injective (sub_eq_zero.mp hz)
  exact circleContractionHomotopy_ne_movedZeroCircle m hm η hη q.1 q.2.1 q.2.2 he.symm

theorem contractionDifference_zero (q : Torus) :
    contractionDifference m hm η hη (0, q) =
      CollaredPhaseGauss.phaseDifference m hm c hc hcF b hb (1, q) := by
  change r3ToE3 (movedZeroCircle m hm _ _ q.2) -
    r3ToE3 (circleContractionHomotopy m hm η hη (0, q.1)) = _
  have hz : circleContractionHomotopy m hm η hη (0, q.1) = standardCircle m hm η hη 1 1 q.1 :=
    (circleContractionHomotopy m hm η hη).map_zero_left q.1
  rw [contractionTime_zero, hz]
  change r3ToE3 (movedZeroCircle m hm 1 1 q.2) - r3ToE3 (standardCircle m hm η hη 1 1 q.1) = _
  rw [standardCircle_one_one, movedZeroCircle_one_one]
  change r3ToE3 _ - r3ToE3 (CollaredPhaseGauss.collaredPhaseCircle m hm c hc hcF b hb q.1) =
    r3ToE3 _ - r3ToE3 (CollaredPhaseGauss.phaseCircleFamily m hm c hc hcF b hb (1, q.1))
  rw [CollaredPhaseGauss.phaseCircleFamily_one]

theorem contractionDifference_one (q : Torus) :
    contractionDifference m hm η hη (1, q) =
      r3ToE3 (refZeroCircle m hm q.2 : R3) - r3ToE3 (contractedFirstCircle m hm η hη q.1) := by
  change r3ToE3 (movedZeroCircle m hm _ _ q.2) -
    r3ToE3 (circleContractionHomotopy m hm η hη (1, q.1)) = _
  have hz : circleContractionHomotopy m hm η hη (1, q.1) = standardCircle m hm η hη 0 0 q.1 :=
    (circleContractionHomotopy m hm η hη).map_one_left q.1
  rw [contractionTime_one, hz]
  change r3ToE3 (movedZeroCircle m hm 0 0 q.2) - r3ToE3 (standardCircle m hm η hη 0 0 q.1) = _
  rw [movedZeroCircle_zero_zero]
  rfl

def contractedGauss : C(Torus, Sphere2) :=
  normalizeMap ((contractionDifference m hm η hη).comp
    ⟨fun q => (1, q), continuous_const.prodMk continuous_id⟩)
    (fun q => contractionDifference_ne_zero m hm η hη (1, q))

def contractionGaussHomotopy :
    (CollaredPhaseGauss.collaredPhaseGauss m hm c hc hcF b hb).Homotopy
      (contractedGauss m hm η hη) where
  toContinuousMap := normalizeMap (contractionDifference m hm η hη)
    (contractionDifference_ne_zero m hm η hη)
  map_zero_left q := by
    apply Subtype.ext
    change ‖contractionDifference m hm η hη (0, q)‖⁻¹ • contractionDifference m hm η hη (0, q) = _
    rw [contractionDifference_zero]
    rfl
  map_one_left _ := by
    apply Subtype.ext
    rfl

theorem actualGauss00_class_eq_contracted :
    actualGauss2ClassZ m hm 0 0 = mappedTorus2ClassZ (contractedGauss m hm η hη) := by
  rw [CollaredPhaseGauss.actualGauss00_class_eq_collaredPhase m hm c hc hcF b hb]
  rw [← torus2ClassZ_naturality, ← torus2ClassZ_naturality,
    Hn_map_eq_of_homotopy 2 (contractionGaussHomotopy m hm η hη)]

theorem actualGauss00_coordinate_eq_contracted :
    KnotHolonomy.ProofContracts20261013.Classical.actualGaussMatrixZ m hm 0 0 =
      sphere2EquatorCoordinatesZ (mappedTorus2ClassZ (contractedGauss m hm η hη)) := by
  change sphere2EquatorCoordinatesZ (actualGauss2ClassZ m hm 0 0) = _
  rw [actualGauss00_class_eq_contracted m hm η hη]

end KnotHolonomy.ProofExecution20261018.Task0302.StandardPhaseCarrierGauss
