import KnotHolonomy.ProofExecution20261018.Task0302ElevenPhaseCarrierPieces
import KnotHolonomy.ProofExecution20261018.Task0302ElevenCollaredPhaseGauss

/-!
# Actual original 11 graph and port contraction on both closed curves

The actual constant-y Bowl return retains its original depth. The graph
height and supported inverse-port time move together from one to zero.
Every original band/return clock and the ordered integral B-minus-A source
class are retained. The four actual piece comparisons give nonzero differences.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ElevenStandardPhaseGauss

open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczSphereEquator
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertPositivePortMotion
open BowlSlitBinding ActualBandParallelStrip ActualBandTransverseFrame
open ElevenBandTranslation ElevenParallelLoops ElevenParallelGauss
open ElevenPhaseWidth ElevenPhaseCarrierPieces StemRemoval

local notation "R3" => Fin 3 → ℝ
variable (m : ℕ) (hm : 0 < m)

def standardBandPath (y : PhysicalWidth m hm)
    (hy : |(y : ℝ)| < FiniteWidthPhaseHomotopy.finiteWidthBound m hm) (κ : ℝ) :
    Path (bandTranslation m + originalZeroSlitStrip m hm (0, (y : ℝ)))
      (bandTranslation m + originalZeroSlitStrip m hm (1, (y : ℝ))) where
  toFun t := standardBand m hm κ t (y : ℝ)
  continuous_toFun := by
    have hq : Continuous (fun t : unitInterval => (κ, t, (y : ℝ))) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    exact Continuous.comp
      (g := fun q : ℝ × unitInterval × ℝ => standardBand m hm q.1 q.2.1 q.2.2)
      (f := fun t : unitInterval => (κ, t, (y : ℝ)))
      (standardBand_joint_continuous m hm) hq
  source' := standardBand_end m hm κ (0 : Fin 2) y hy
  target' := standardBand_end m hm κ (1 : Fin 2) y hy

def standardBowlPath (y : PhysicalWidth m hm) (τ : ℝ) :
    Path (bandTranslation m + originalZeroSlitStrip m hm (0, (y : ℝ)))
      (bandTranslation m + originalZeroSlitStrip m hm (1, (y : ℝ))) where
  toFun t := movedBowl m hm τ t y
  continuous_toFun := by
    have hq : Continuous (fun t : unitInterval => (τ, t, y)) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    exact Continuous.comp
      (g := fun q : ℝ × unitInterval × PhysicalWidth m hm => movedBowl m hm q.1 q.2.1 q.2.2)
      (f := fun t : unitInterval => (τ, t, y))
      (movedBowl_joint_continuous m hm) hq
  source' := movedBowl_end m hm τ (0 : Fin 2) y
  target' := movedBowl_end m hm τ (1 : Fin 2) y

def standardClosedPath (y : PhysicalWidth m hm)
    (hy : |(y : ℝ)| < FiniteWidthPhaseHomotopy.finiteWidthBound m hm) (τ κ : ℝ) :
    Path (bandTranslation m + originalZeroSlitStrip m hm (0, (y : ℝ)))
      (bandTranslation m + originalZeroSlitStrip m hm (0, (y : ℝ))) :=
  (standardBandPath m hm y hy κ).trans (standardBowlPath m hm y τ).symm

theorem standardClosedPath_joint_continuous (y : PhysicalWidth m hm)
    (hy : |(y : ℝ)| < FiniteWidthPhaseHomotopy.finiteWidthBound m hm) :
    Continuous (fun q : (ℝ × ℝ) × unitInterval =>
      standardClosedPath m hm y hy q.1.1 q.1.2 q.2) := by
  have qb : Continuous (fun q : (ℝ × ℝ) × unitInterval => (q.1.2, q.2, (y : ℝ))) :=
    (continuous_snd.comp continuous_fst).prodMk (continuous_snd.prodMk continuous_const)
  have qr : Continuous (fun q : (ℝ × ℝ) × unitInterval => (q.1.1, q.2, y)) :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk continuous_const)
  have hband : Continuous (fun q : (ℝ × ℝ) × unitInterval =>
      standardBandPath m hm y hy q.1.2 q.2) :=
    Continuous.comp
      (g := fun q : ℝ × unitInterval × ℝ => standardBand m hm q.1 q.2.1 q.2.2)
      (f := fun q : (ℝ × ℝ) × unitInterval => (q.1.2, q.2, (y : ℝ)))
      (standardBand_joint_continuous m hm) qb
  have hbowl : Continuous (fun q : (ℝ × ℝ) × unitInterval =>
      standardBowlPath m hm y q.1.1 q.2) :=
    Continuous.comp
      (g := fun q : ℝ × unitInterval × PhysicalWidth m hm => movedBowl m hm q.1 q.2.1 q.2.2)
      (f := fun q : (ℝ × ℝ) × unitInterval => (q.1.1, q.2, y))
      (movedBowl_joint_continuous m hm) qr
  exact Path.trans_continuous_family
    (fun q : ℝ × ℝ => standardBandPath m hm y hy q.2) hband
    (fun q : ℝ × ℝ => (standardBowlPath m hm y q.1).symm)
    (Path.symm_continuous_family (fun q : ℝ × ℝ => standardBowlPath m hm y q.1) hbowl)

def standardCircle (y : PhysicalWidth m hm)
    (hy : |(y : ℝ)| < FiniteWidthPhaseHomotopy.finiteWidthBound m hm) (τ κ : ℝ) : C(LoopCircle, R3) :=
  closedLoopMap (standardClosedPath m hm y hy τ κ)

theorem standardCircle_band_or_bowl (y : PhysicalWidth m hm)
    (hy : |(y : ℝ)| < FiniteWidthPhaseHomotopy.finiteWidthBound m hm)
    (τ κ : ℝ) (s : LoopCircle) :
    (∃ t : unitInterval, standardCircle m hm y hy τ κ s = standardBand m hm κ t (y : ℝ)) ∨
      ∃ t : unitInterval, standardCircle m hm y hy τ κ s = movedBowl m hm τ t y := by
  obtain ⟨u, rfl⟩ := unitInterval_coe_surjective s
  change (∃ t : unitInterval, closedLoopMap (standardClosedPath m hm y hy τ κ)
      ((u : ℝ) : LoopCircle) = _) ∨ ∃ t : unitInterval, closedLoopMap
      (standardClosedPath m hm y hy τ κ) ((u : ℝ) : LoopCircle) = _
  rw [closedLoopMap_apply]
  have hp : standardClosedPath m hm y hy τ κ u ∈ range (standardClosedPath m hm y hy τ κ) := ⟨u, rfl⟩
  rw [standardClosedPath, Path.trans_range, Path.symm_range] at hp
  rcases hp with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact Or.inl ⟨t, ht.symm⟩
  · exact Or.inr ⟨t, ht.symm⟩

theorem zero_phase_bound : |(zeroPhysicalWidth m hm : ℝ)| < FiniteWidthPhaseHomotopy.finiteWidthBound m hm := by
  simpa [zeroPhysicalWidth] using FiniteWidthPhaseHomotopy.finiteWidthBound_pos m hm

def zeroCircle (τ κ : ℝ) : C(LoopCircle, R3) :=
  standardCircle m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm) τ κ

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

def closedPathContraction (y : PhysicalWidth m hm)
    (hy : |(y : ℝ)| < FiniteWidthPhaseHomotopy.finiteWidthBound m hm) : C(unitInterval × unitInterval, R3) where
  toFun q := standardClosedPath m hm y hy (contractionTime q.1 : ℝ) (contractionTime q.1 : ℝ) q.2
  continuous_toFun := by
    have ht : Continuous (fun q : unitInterval × unitInterval => (contractionTime q.1 : ℝ)) :=
      continuous_subtype_val.comp (contractionTime_continuous.comp continuous_fst)
    have hq : Continuous (fun q : unitInterval × unitInterval =>
        (((contractionTime q.1 : ℝ), (contractionTime q.1 : ℝ)), q.2)) :=
      (ht.prodMk ht).prodMk continuous_snd
    exact Continuous.comp
      (g := fun q : (ℝ × ℝ) × unitInterval => standardClosedPath m hm y hy q.1.1 q.1.2 q.2)
      (f := fun q : unitInterval × unitInterval =>
        (((contractionTime q.1 : ℝ), (contractionTime q.1 : ℝ)), q.2))
      (standardClosedPath_joint_continuous m hm y hy) hq

def circleContractionHomotopy (y : PhysicalWidth m hm)
    (hy : |(y : ℝ)| < FiniteWidthPhaseHomotopy.finiteWidthBound m hm) :
    (standardCircle m hm y hy 1 1).Homotopy (standardCircle m hm y hy 0 0) :=
  closedLoopFamilyHomotopy
    (standardClosedPath m hm y hy 1 1) (standardClosedPath m hm y hy 0 0)
    (closedPathContraction m hm y hy)
    (by intro t; change standardClosedPath m hm y hy _ _ t = _; rw [contractionTime_zero]; rfl)
    (by intro t; change standardClosedPath m hm y hy _ _ t = _; rw [contractionTime_one]; rfl)
    (by intro q; change standardClosedPath m hm y hy _ _ 0 = standardClosedPath m hm y hy _ _ 1
        simp only [Path.source, Path.target])

theorem circleContractionHomotopy_coe (y : PhysicalWidth m hm)
    (hy : |(y : ℝ)| < FiniteWidthPhaseHomotopy.finiteWidthBound m hm) (q t : unitInterval) :
    circleContractionHomotopy m hm y hy (q, ((t : ℝ) : LoopCircle)) =
      standardClosedPath m hm y hy (contractionTime q : ℝ) (contractionTime q : ℝ) t := by
  change (circleContractionHomotopy m hm y hy).toContinuousMap (q, ((t : ℝ) : LoopCircle)) = _
  dsimp only [circleContractionHomotopy, standardCircle, closedLoopFamilyHomotopy]
  simp only [ContinuousMap.comp_apply, ContinuousMap.prodSwap_apply,
    ContinuousMap.uncurry_apply, Function.uncurry, closedLoopMap_apply]
  rfl

theorem circleContractionHomotopy_eq_standardCircle (y : PhysicalWidth m hm)
    (hy : |(y : ℝ)| < FiniteWidthPhaseHomotopy.finiteWidthBound m hm) (q : unitInterval) (s : LoopCircle) :
    circleContractionHomotopy m hm y hy (q, s) =
      standardCircle m hm y hy (contractionTime q : ℝ) (contractionTime q : ℝ) s := by
  obtain ⟨u, rfl⟩ := unitInterval_coe_surjective s
  rw [circleContractionHomotopy_coe]
  exact (closedLoopMap_apply (standardClosedPath m hm y hy _ _) u).symm

variable (η : ℝ) (hη : 0 < η)
local notation "w" => comparisonWidth m hm η hη
local notation "hw" => comparisonWidth_phase_bound m hm η hη

/-- All four whole closed-path piece pairs are separated at every time. -/
theorem standardCircle_ne_zeroCircle (τ κ : unitInterval) (s t : LoopCircle) :
    standardCircle m hm w hw τ κ s ≠ zeroCircle m hm τ κ t := by
  rcases standardCircle_band_or_bowl m hm w hw τ κ s with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
    rcases standardCircle_band_or_bowl m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm) τ κ t
      with ⟨v, hv⟩ | ⟨v, hv⟩
  · change _ ≠ standardCircle m hm _ _ _ _ t
    rw [hu, hv]
    change standardBand m hm (κ : ℝ) u (w : ℝ) ≠ standardBand m hm (κ : ℝ) v 0
    rw [standardBand_zero]
    exact standardBand_ne_graphZero m hm (κ : ℝ) u v w (comparisonWidth_pos m hm η hη)
  · change _ ≠ standardCircle m hm _ _ _ _ t
    rw [hu, hv]
    exact standardBand_ne_movedZeroBowl m hm η hη κ τ u v
  · change _ ≠ standardCircle m hm _ _ _ _ t
    rw [hu, hv]
    change movedBowl m hm (τ : ℝ) u w ≠ standardBand m hm (κ : ℝ) v 0
    rw [standardBand_zero]
    exact movedBowl_ne_graphZero m hm (τ : ℝ) (κ : ℝ) u v w (comparisonWidth_pos m hm η hη)
  · change _ ≠ standardCircle m hm _ _ _ _ t
    rw [hu, hv]
    exact movedBowl_ne_movedZeroBowl m hm (τ : ℝ) u v w (comparisonWidth_pos m hm η hη)

/-- Literal full closed-path equality at the phase-homotopy endpoint. -/
theorem standardClosedPath_one_one (t : unitInterval) :
    standardClosedPath m hm w hw 1 1 t = ElevenCollaredPhaseGauss.phaseClosedPath m hm η hη 1 t := by
  change ((standardBandPath m hm w hw 1).trans (standardBowlPath m hm w 1).symm) t =
    ((ElevenCollaredPhaseGauss.bandPath m hm η hη 1).trans
      (ElevenCollaredPhaseGauss.inverseBowlPath m hm η hη).symm) t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · change standardBand m hm 1 _ (w : ℝ) = ElevenCollaredPhaseBand.bandHomotopy m hm η hη (1, _)
    rw [ElevenCollaredPhaseBand.bandHomotopy_one]
    rfl
  · rfl

theorem standardCircle_one_one (s : LoopCircle) :
    standardCircle m hm w hw 1 1 s = ElevenCollaredPhaseGauss.collaredPhaseCircle m hm η hη s := by
  obtain ⟨u, rfl⟩ := unitInterval_coe_surjective s
  change closedLoopMap (standardClosedPath m hm w hw 1 1) ((u : ℝ) : LoopCircle) =
    closedLoopMap (ElevenCollaredPhaseGauss.phaseClosedPath m hm η hη 1) ((u : ℝ) : LoopCircle)
  rw [closedLoopMap_apply, closedLoopMap_apply]
  exact standardClosedPath_one_one m hm η hη u

omit η hη in
theorem zeroClosedPath_one_one (t : unitInterval) :
    standardClosedPath m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm) 1 1 t =
      positivePortInverse m hm (1, (actualClosedLoop m hm (zeroPhysicalWidth m hm) t : R3)) := by
  change ((standardBandPath m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm) 1).trans
    (standardBowlPath m hm (zeroPhysicalWidth m hm) 1).symm) t =
    positivePortInverse m hm (1, (((actualBandPath m hm (zeroPhysicalWidth m hm)).trans
      (actualBowlPath m hm (zeroPhysicalWidth m hm)).symm) t : R3))
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · change standardBand m hm 1 _ 0 = positivePortInverse m hm (1, (elevenBandStrip m hm (_, zeroPhysicalWidth m hm) : R3))
    rw [standardBand_zero, graphZero_one_eq_inverseBand_zero]
    exact inverseElevenBandCurve_eq_actual m hm _ (zeroPhysicalWidth m hm)
  · rfl

omit η hη in
theorem zeroCircle_one_one (s : LoopCircle) :
    zeroCircle m hm 1 1 s = positivePortInverse m hm (1, (actualZeroCircle m hm s : R3)) := by
  obtain ⟨u, rfl⟩ := unitInterval_coe_surjective s
  change closedLoopMap (standardClosedPath m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm) 1 1)
    ((u : ℝ) : LoopCircle) = positivePortInverse m hm
      (1, (closedLoopMap (actualClosedLoop m hm (zeroPhysicalWidth m hm)) ((u : ℝ) : LoopCircle) : R3))
  rw [closedLoopMap_apply, closedLoopMap_apply]
  exact zeroClosedPath_one_one m hm u

def contractedFirstCircle : C(LoopCircle, R3) := standardCircle m hm w hw 0 0

def contractionDifference : C(unitInterval × Torus, TargetLinkingGaussMap.E3) where
  toFun q :=
    r3ToE3 (circleContractionHomotopy m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm) (q.1, q.2.2)) -
      r3ToE3 (circleContractionHomotopy m hm w hw (q.1, q.2.1))
  continuous_toFun := by
    have hs : Continuous (fun q : unitInterval × Torus =>
        circleContractionHomotopy m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm) (q.1, q.2.2)) :=
      (circleContractionHomotopy m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm)).continuous.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have hf : Continuous (fun q : unitInterval × Torus =>
        circleContractionHomotopy m hm w hw (q.1, q.2.1)) :=
      (circleContractionHomotopy m hm w hw).continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact (continuous_r3ToE3.comp hs).sub (continuous_r3ToE3.comp hf)

theorem contractionDifference_ne_zero (q : unitInterval × Torus) :
    contractionDifference m hm η hη q ≠ 0 := by
  intro hz
  have he := r3ToE3_injective (sub_eq_zero.mp hz)
  change circleContractionHomotopy m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm) (q.1, q.2.2) =
    circleContractionHomotopy m hm w hw (q.1, q.2.1) at he
  rw [circleContractionHomotopy_eq_standardCircle, circleContractionHomotopy_eq_standardCircle] at he
  exact standardCircle_ne_zeroCircle m hm η hη (contractionTime q.1) (contractionTime q.1) q.2.1 q.2.2 he.symm

theorem contractionDifference_zero (q : Torus) :
    contractionDifference m hm η hη (0, q) = ElevenCollaredPhaseGauss.phaseDifference m hm η hη (1, q) := by
  change r3ToE3 (circleContractionHomotopy m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm) (0, q.2)) -
    r3ToE3 (circleContractionHomotopy m hm w hw (0, q.1)) = _
  have hs : circleContractionHomotopy m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm) (0, q.2) =
      standardCircle m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm) 1 1 q.2 :=
    (circleContractionHomotopy m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm)).map_zero_left q.2
  have hf : circleContractionHomotopy m hm w hw (0, q.1) = standardCircle m hm w hw 1 1 q.1 :=
    (circleContractionHomotopy m hm w hw).map_zero_left q.1
  rw [hs, hf, standardCircle_one_one]
  change r3ToE3 (zeroCircle m hm 1 1 q.2) -
    r3ToE3 (ElevenCollaredPhaseGauss.collaredPhaseCircle m hm η hη q.1) = _
  rw [zeroCircle_one_one]
  change r3ToE3 _ - r3ToE3 (ElevenCollaredPhaseGauss.collaredPhaseCircle m hm η hη q.1) =
    r3ToE3 _ - r3ToE3 (ElevenCollaredPhaseGauss.phaseCircleFamily m hm η hη (1, q.1))
  rw [ElevenCollaredPhaseGauss.phaseCircleFamily_one]

def contractedDifference : C(Torus, TargetLinkingGaussMap.E3) where
  toFun q := r3ToE3 (zeroCircle m hm 0 0 q.2) - r3ToE3 (contractedFirstCircle m hm η hη q.1)
  continuous_toFun :=
    (continuous_r3ToE3.comp ((zeroCircle m hm 0 0).continuous.comp continuous_snd)).sub
      (continuous_r3ToE3.comp ((contractedFirstCircle m hm η hη).continuous.comp continuous_fst))

theorem contractionDifference_one (q : Torus) :
    contractionDifference m hm η hη (1, q) = contractedDifference m hm η hη q := by
  change r3ToE3 (circleContractionHomotopy m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm) (1, q.2)) -
    r3ToE3 (circleContractionHomotopy m hm w hw (1, q.1)) = _
  have hs : circleContractionHomotopy m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm) (1, q.2) =
      standardCircle m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm) 0 0 q.2 :=
    (circleContractionHomotopy m hm (zeroPhysicalWidth m hm) (zero_phase_bound m hm)).map_one_left q.2
  have hf : circleContractionHomotopy m hm w hw (1, q.1) = standardCircle m hm w hw 0 0 q.1 :=
    (circleContractionHomotopy m hm w hw).map_one_left q.1
  rw [hs, hf]
  rfl

theorem contractedDifference_ne_zero (q : Torus) : contractedDifference m hm η hη q ≠ 0 := by
  rw [← contractionDifference_one]
  exact contractionDifference_ne_zero m hm η hη (1, q)

def contractedGauss : C(Torus, Sphere2) :=
  normalizeMap (contractedDifference m hm η hη) (contractedDifference_ne_zero m hm η hη)

def contractionGaussHomotopy :
    (ElevenCollaredPhaseGauss.collaredPhaseGauss m hm η hη).Homotopy (contractedGauss m hm η hη) where
  toContinuousMap := normalizeMap (contractionDifference m hm η hη) (contractionDifference_ne_zero m hm η hη)
  map_zero_left q := by
    apply Subtype.ext
    change ‖contractionDifference m hm η hη (0, q)‖⁻¹ • contractionDifference m hm η hη (0, q) = _
    rw [contractionDifference_zero]
    rfl
  map_one_left q := by
    apply Subtype.ext
    change ‖contractionDifference m hm η hη (1, q)‖⁻¹ • contractionDifference m hm η hη (1, q) = _
    rw [contractionDifference_one]
    rfl

theorem actualGauss11_class_eq_contracted :
    actualGauss2ClassZ m hm 1 1 = mappedTorus2ClassZ (contractedGauss m hm η hη) := by
  rw [ElevenCollaredPhaseGauss.actualGauss11_class_eq_collaredPhase m hm η hη]
  rw [← torus2ClassZ_naturality, ← torus2ClassZ_naturality,
    Hn_map_eq_of_homotopy 2 (contractionGaussHomotopy m hm η hη)]

theorem actualGauss11_coordinate_eq_contracted :
    KnotHolonomy.ProofContracts20261013.Classical.actualGaussMatrixZ m hm 1 1 =
      sphere2EquatorCoordinatesZ (mappedTorus2ClassZ (contractedGauss m hm η hη)) := by
  change sphere2EquatorCoordinatesZ (actualGauss2ClassZ m hm 1 1) = _
  rw [actualGauss11_class_eq_contracted m hm η hη]

end KnotHolonomy.ProofExecution20261018.Task0302.ElevenStandardPhaseGauss
