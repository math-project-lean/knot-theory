import KnotHolonomy.ProofExecution20261018.Task0302CollaredPhaseBand

/-!
# The original Gauss class and an actual collared phase closed curve

The physical band homotopy is closed by the SAME original inverse Bowl
return, in reverse, with the unchanged half-band/half-return path clock.
The original period-one closedLoopMap construction descends this family to
actual circle maps. Whole band and whole return separation give nonzero
SECOND-minus-FIRST differences against the fixed inverse zero circle.
Normalizing yields a genuine Gauss homotopy and preserves the original
fixed B-A integral class. No numerical diagonal value is concluded.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.CollaredPhaseGauss

open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczSphereEquator
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertPositivePortMotion
open ActualBandParallelStrip ActualParallelLoops ActualBandTransverseFrame
open SmallWidthParallelGauss PhaseBandSeparation CollaredPhaseBand
open StemRemoval FiniteWidthPhaseHomotopy

local notation "R3" => Fin 3 → ℝ

variable (m : ℕ) (hm : 0 < m)

/-- The same actual time-one supported inverse, restricted to the original carrier. -/
def inverseCarrier : C(PositiveCarrier m hm, R3) where
  toFun p := positivePortInverse m hm (1, (p : R3))
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact (contDiff_pi.mp (positivePortInverse_joint_smooth m hm) i).continuous.comp
      (continuous_const.prodMk continuous_subtype_val)

variable (a : ℝ) (ha : 0 < a) (haC : a ≤ finiteCollarWidth m hm) (η : ℝ) (hη : 0 < η)

local notation "w" => comparisonWidth m hm a ha haC η hη

/-- Every phase-time band uses the actual same two endpoint points. -/
def bandPath (τ : unitInterval) :
    Path (inverseCarrier m hm (actualBandStrip m hm (0, w)))
      (inverseCarrier m hm (actualBandStrip m hm (1, w))) where
  toFun t := bandHomotopy m hm a ha haC η hη (τ, t)
  continuous_toFun := (bandHomotopy m hm a ha haC η hη).continuous.comp
    (continuous_const.prodMk continuous_id)
  source' := by
    have h := bandHomotopy_endpoints m hm a ha haC η hη τ (0 : Fin 2)
    exact h
  target' := by
    have h := bandHomotopy_endpoints m hm a ha haC η hη τ (1 : Fin 2)
    exact h

/-- The actual Bowl return is unchanged during the phase homotopy. -/
def inverseBowlPath :
    Path (inverseCarrier m hm (actualBandStrip m hm (0, w)))
      (inverseCarrier m hm (actualBandStrip m hm (1, w))) :=
  (actualBowlPath m hm w).map (inverseCarrier m hm).continuous

def phaseClosedPath (τ : unitInterval) :
    Path (inverseCarrier m hm (actualBandStrip m hm (0, w)))
      (inverseCarrier m hm (actualBandStrip m hm (0, w))) :=
  (bandPath m hm a ha haC η hη τ).trans (inverseBowlPath m hm a ha haC η hη).symm

theorem phaseClosedPath_joint_continuous :
    Continuous (fun q : unitInterval × unitInterval =>
      phaseClosedPath m hm a ha haC η hη q.1 q.2) := by
  have hb : Continuous (fun q : unitInterval × unitInterval =>
      bandPath m hm a ha haC η hη q.1 q.2) :=
    (bandHomotopy m hm a ha haC η hη).continuous
  have hr : Continuous (fun q : unitInterval × unitInterval =>
      (inverseBowlPath m hm a ha haC η hη).symm q.2) :=
    (inverseBowlPath m hm a ha haC η hη).symm.continuous.comp continuous_snd
  exact Path.trans_continuous_family (bandPath m hm a ha haC η hη) hb
    (fun _ : unitInterval => (inverseBowlPath m hm a ha haC η hη).symm) hr

/-- The path at time zero is literally the inverse original closed path,
including its original band/return subdivision and its original finite y. -/
theorem phaseClosedPath_zero (t : unitInterval) :
    phaseClosedPath m hm a ha haC η hη 0 t =
      inverseCarrier m hm (actualClosedLoop m hm w t) := by
  change ((bandPath m hm a ha haC η hη 0).trans
    (inverseBowlPath m hm a ha haC η hη).symm) t =
      inverseCarrier m hm (((actualBandPath m hm w).trans (actualBowlPath m hm w).symm) t)
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · change bandHomotopy m hm a ha haC η hη (0, _) = _
    rw [CollaredPhaseBand.bandHomotopy_zero]
    rfl
  · rfl

theorem phaseClosedPath_ne_inverseZeroCircle (τ t : unitInterval) (s : LoopCircle) :
    phaseClosedPath m hm a ha haC η hη τ t ≠
      positivePortInverse m hm (1, (actualZeroCircle m hm s : R3)) := by
  have hp : phaseClosedPath m hm a ha haC η hη τ t ∈
      range (phaseClosedPath m hm a ha haC η hη τ) := ⟨t, rfl⟩
  rw [phaseClosedPath, Path.trans_range, Path.symm_range] at hp
  change ((bandPath m hm a ha haC η hη τ).trans
    (inverseBowlPath m hm a ha haC η hη).symm) t ≠ _
  rcases hp with ⟨v, hv⟩ | ⟨v, hv⟩
  · rw [← hv]
    exact bandHomotopy_ne_inverseZeroCircle m hm a ha haC η hη τ v s
  · rw [← hv]
    exact inverseBowlStrip_ne_inverseZeroCircle m hm w
      (comparisonWidth_ne_zero m hm a ha haC η hη) v s

def phaseClosedPathFamily : C(unitInterval × unitInterval, R3) where
  toFun q := phaseClosedPath m hm a ha haC η hη q.1 q.2
  continuous_toFun := phaseClosedPath_joint_continuous m hm a ha haC η hη

/-- Descend to the unchanged original period-one circle, not a new clock. -/
def phaseCircleFamily : C(unitInterval × LoopCircle, R3) :=
  (closedLoopFamilyHomotopy
    (phaseClosedPath m hm a ha haC η hη 0)
    (phaseClosedPath m hm a ha haC η hη 1)
    (phaseClosedPathFamily m hm a ha haC η hη)
    (fun _ => rfl) (fun _ => rfl) (by
      intro τ
      change phaseClosedPath m hm a ha haC η hη τ 0 = phaseClosedPath m hm a ha haC η hη τ 1
      simp only [Path.source, Path.target])).toContinuousMap

theorem phaseCircleFamily_coe (τ t : unitInterval) :
    phaseCircleFamily m hm a ha haC η hη (τ, ((t : ℝ) : LoopCircle)) =
      phaseClosedPath m hm a ha haC η hη τ t := by
  dsimp only [phaseCircleFamily, closedLoopFamilyHomotopy]
  simp only [ContinuousMap.comp_apply, ContinuousMap.prodSwap_apply,
    ContinuousMap.uncurry_apply, Function.uncurry, closedLoopMap_apply]
  rfl

theorem phaseCircleFamily_zero (s : LoopCircle) :
    phaseCircleFamily m hm a ha haC η hη (0, s) =
      positivePortInverse m hm (1, (actualCircle m hm w s : R3)) := by
  obtain ⟨t, rfl⟩ := unitInterval_coe_surjective s
  rw [phaseCircleFamily_coe, phaseClosedPath_zero]
  change inverseCarrier m hm (actualClosedLoop m hm w t) =
    inverseCarrier m hm (closedLoopMap (actualClosedLoop m hm w) ((t : ℝ) : LoopCircle))
  rw [closedLoopMap_apply]

def collaredPhaseCircle : C(LoopCircle, R3) :=
  closedLoopMap (phaseClosedPath m hm a ha haC η hη 1)

theorem phaseCircleFamily_one (s : LoopCircle) :
    phaseCircleFamily m hm a ha haC η hη (1, s) = collaredPhaseCircle m hm a ha haC η hη s := by
  obtain ⟨t, rfl⟩ := unitInterval_coe_surjective s
  rw [phaseCircleFamily_coe]
  exact (closedLoopMap_apply (phaseClosedPath m hm a ha haC η hη 1) t).symm

theorem phaseCircleFamily_ne_inverseZeroCircle (τ : unitInterval) (s t : LoopCircle) :
    phaseCircleFamily m hm a ha haC η hη (τ, s) ≠
      positivePortInverse m hm (1, (actualZeroCircle m hm t : R3)) := by
  obtain ⟨v, rfl⟩ := unitInterval_coe_surjective s
  rw [phaseCircleFamily_coe]
  exact phaseClosedPath_ne_inverseZeroCircle m hm a ha haC η hη τ v t

/-- FIRST is the moving phase closed curve and SECOND the fixed inverse
zero circle. The ambient difference remains exactly SECOND minus FIRST. -/
def phaseDifference : C(unitInterval × Torus, TargetLinkingGaussMap.E3) where
  toFun q :=
    r3ToE3 (positivePortInverse m hm (1, (actualZeroCircle m hm q.2.2 : R3))) -
      r3ToE3 (phaseCircleFamily m hm a ha haC η hη (q.1, q.2.1))
  continuous_toFun := by
    have hs : Continuous (fun q : unitInterval × Torus =>
        inverseCarrier m hm (actualZeroCircle m hm q.2.2)) :=
      (inverseCarrier m hm).continuous.comp ((actualZeroCircle m hm).continuous.comp
        (continuous_snd.comp continuous_snd))
    have hf : Continuous (fun q : unitInterval × Torus =>
        phaseCircleFamily m hm a ha haC η hη (q.1, q.2.1)) :=
      (phaseCircleFamily m hm a ha haC η hη).continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact (continuous_r3ToE3.comp hs).sub (continuous_r3ToE3.comp hf)

theorem phaseDifference_ne_zero (q : unitInterval × Torus) :
    phaseDifference m hm a ha haC η hη q ≠ 0 := by
  intro hz
  have he := r3ToE3_injective (sub_eq_zero.mp hz)
  exact phaseCircleFamily_ne_inverseZeroCircle m hm a ha haC η hη q.1 q.2.1 q.2.2 he.symm

theorem phaseDifference_zero (q : Torus) :
    phaseDifference m hm a ha haC η hη (0, q) = widthInverseDifference m hm w (1, q) := by
  change r3ToE3 _ - r3ToE3 (phaseCircleFamily m hm a ha haC η hη (0, q.1)) = _
  rw [phaseCircleFamily_zero]
  rfl

/-- The actual terminal collared-phase model on the original ordered torus. -/
def collaredPhaseGauss : C(Torus, Sphere2) :=
  normalizeMap ((phaseDifference m hm a ha haC η hη).comp
    ⟨fun q => (1, q), continuous_const.prodMk continuous_id⟩)
    (fun q => phaseDifference_ne_zero m hm a ha haC η hη (1, q))

def collaredPhaseGaussHomotopy :
    (inverseActualWidthGauss m hm w (comparisonWidth_ne_zero m hm a ha haC η hη)).Homotopy
      (collaredPhaseGauss m hm a ha haC η hη) where
  toContinuousMap := normalizeMap (phaseDifference m hm a ha haC η hη)
    (phaseDifference_ne_zero m hm a ha haC η hη)
  map_zero_left q := by
    apply Subtype.ext
    change ‖phaseDifference m hm a ha haC η hη (0, q)‖⁻¹ •
      phaseDifference m hm a ha haC η hη (0, q) = _
    rw [phaseDifference_zero]
    rfl
  map_one_left _ := by
    apply Subtype.ext
    rfl

/-- The original fixed integral B-A class is exactly the class of the
actual collared phase closed-pair model. This is not a numerical evaluation. -/
theorem actualGauss00_class_eq_collaredPhase :
    actualGauss2ClassZ m hm 0 0 = mappedTorus2ClassZ (collaredPhaseGauss m hm a ha haC η hη) := by
  rw [actualGauss00_class_eq_inverseActualWidth m hm w
    (comparisonWidth_ne_zero m hm a ha haC η hη)]
  rw [← torus2ClassZ_naturality, ← torus2ClassZ_naturality,
    Hn_map_eq_of_homotopy 2 (collaredPhaseGaussHomotopy m hm a ha haC η hη)]

theorem actualGauss00_coordinate_eq_collaredPhase :
    KnotHolonomy.ProofContracts20261013.Classical.actualGaussMatrixZ m hm 0 0 =
      sphere2EquatorCoordinatesZ (mappedTorus2ClassZ (collaredPhaseGauss m hm a ha haC η hη)) := by
  change sphere2EquatorCoordinatesZ (actualGauss2ClassZ m hm 0 0) = _
  rw [actualGauss00_class_eq_collaredPhase m hm a ha haC η hη]

end KnotHolonomy.ProofExecution20261018.Task0302.CollaredPhaseGauss
