import KnotHolonomy.ProofExecution20261018.Task0302ElevenParallelLoops
import KnotHolonomy.ProofExecution20261018.Task0302NormalToSurfaceParallel
import KnotHolonomy.ProofExecution20261018.Task0302PortCoordinate

/-!
# Original 11 and every actual nonzero physical-zero parallel width

The actual physical-zero closed band/Bowl family supplies the entire
noncollision. The original negative normal offset is removed by a genuine
same-carrier homotopy, and the same ambient port inverse moves BOTH curves.
The original integral B-minus-A class is therefore unchanged at any allowed
nonzero physical width. No numerical diagonal or Bowl value is assumed.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ElevenParallelGauss

open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralTorusGaussCycle IntegralSingularLoopClass
open IntegralHurewiczSphereEquator
open KnotHolonomy.Family.DoubleTwistSeifertPositivePortMotion
open ActualBandParallelStrip ElevenParallelLoops NormalToSurfaceParallel
open ElevenBandTranslation ElevenBowlConnector

local notation "R3" => Fin 3 → ℝ
variable (m : ℕ) (hm : 0 < m)

theorem actualWidthCircle_ne_zeroCircle (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) (s t : LoopCircle) :
    actualCircle m hm y s ≠ actualZeroCircle m hm t := by
  intro he
  exact hy (actualCircle_parameter_eq_of_eq m hm s t _ _ he)

/-- The unchanged ordered period-one torus uses width y for FIRST and zero
for SECOND; the ambient difference remains SECOND minus FIRST. -/
def actualWidthGauss (y : PhysicalWidth m hm) (hy : y ≠ zeroPhysicalWidth m hm) :
    C(Torus, Sphere2) :=
  parallelGaussMap m hm (actualZeroCircle m hm) (actualCircle m hm y)
    (actualWidthCircle_ne_zeroCircle m hm y hy)

theorem actualGauss11_class_eq_actualWidth (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) :
    actualGauss2ClassZ m hm 1 1 = mappedTorus2ClassZ (actualWidthGauss m hm y hy) := by
  let ε := TargetPushOffSeparation.separationWidth m hm / 2
  have hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) := by
    have hδ := TargetPushOffSeparation.separationWidth_pos m hm
    dsimp only [ε]
    constructor <;> linarith
  exact (actualGauss11_class_eq_actualZeroCircle m hm ε hε).trans
    (normalGaussClass_eq_parallel m hm ε hε
      (actualZeroCircle_actualCircleHomotopy m hm y)
      (actualWidthCircle_ne_zeroCircle m hm y hy))

def widthInverseDifference (y : PhysicalWidth m hm) :
    C(unitInterval × Torus, TargetLinkingGaussMap.E3) where
  toFun q :=
    r3ToE3 (positivePortInverse m hm ((q.1 : ℝ), (actualZeroCircle m hm q.2.2 : R3))) -
      r3ToE3 (positivePortInverse m hm ((q.1 : ℝ), (actualCircle m hm y q.2.1 : R3)))
  continuous_toFun := by
    have ht : Continuous (fun q : unitInterval × Torus => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have ha : Continuous (fun q : unitInterval × Torus =>
        (actualZeroCircle m hm q.2.2 : R3)) :=
      continuous_subtype_val.comp ((actualZeroCircle m hm).continuous.comp
        (continuous_snd.comp continuous_snd))
    have hb : Continuous (fun q : unitInterval × Torus =>
        (actualCircle m hm y q.2.1 : R3)) :=
      continuous_subtype_val.comp ((actualCircle m hm y).continuous.comp
        (continuous_fst.comp continuous_snd))
    exact (continuous_r3ToE3.comp ((positivePortInverse_joint_smooth m hm).continuous.comp
      (ht.prodMk ha))).sub
        (continuous_r3ToE3.comp ((positivePortInverse_joint_smooth m hm).continuous.comp
          (ht.prodMk hb)))

theorem widthInverseDifference_ne_zero (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) (q : unitInterval × Torus) :
    widthInverseDifference m hm y q ≠ 0 := by
  intro hz
  have he := r3ToE3_injective (sub_eq_zero.mp hz)
  have hp := congrArg (fun p : R3 => positivePortMap m hm ((q.1 : ℝ), p)) he
  have he' : (actualZeroCircle m hm q.2.2 : R3) = (actualCircle m hm y q.2.1 : R3) := by
    simpa only [positivePort_inverse_right] using hp
  exact actualWidthCircle_ne_zeroCircle m hm y hy q.2.1 q.2.2 (Subtype.ext he'.symm)

theorem widthInverseDifference_zero (y : PhysicalWidth m hm) (q : Torus) :
    widthInverseDifference m hm y (0, q) =
      parallelDifference m hm (actualZeroCircle m hm) (actualCircle m hm y) q := by
  have hzero (p : R3) : positivePortInverse m hm (0, p) = p := by
    simpa only [positivePort_zero] using positivePort_inverse_left m hm 0 p
  change r3ToE3 (positivePortInverse m hm (0, (actualZeroCircle m hm q.2 : R3))) -
    r3ToE3 (positivePortInverse m hm (0, (actualCircle m hm y q.1 : R3))) = _
  rw [hzero, hzero]
  rfl

def inverseActualWidthGauss (y : PhysicalWidth m hm) (hy : y ≠ zeroPhysicalWidth m hm) :
    C(Torus, Sphere2) :=
  normalizeMap ((widthInverseDifference m hm y).comp
    ⟨fun q => (1, q), continuous_const.prodMk continuous_id⟩)
    (fun q => widthInverseDifference_ne_zero m hm y hy (1, q))

def actualWidthPortInverseHomotopy (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) :
    (actualWidthGauss m hm y hy).Homotopy (inverseActualWidthGauss m hm y hy) where
  toContinuousMap := normalizeMap (widthInverseDifference m hm y)
    (widthInverseDifference_ne_zero m hm y hy)
  map_zero_left q := by
    apply Subtype.ext
    change ‖widthInverseDifference m hm y (0, q)‖⁻¹ • widthInverseDifference m hm y (0, q) = _
    rw [widthInverseDifference_zero]
    rfl
  map_one_left q := by
    apply Subtype.ext
    rfl

/-- The original canonical integral class equals the actual inverse pair at
EVERY nonzero allowed width, so an internally chosen smaller width is valid. -/
theorem actualGauss11_class_eq_inverseActualWidth (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) :
    actualGauss2ClassZ m hm 1 1 = mappedTorus2ClassZ (inverseActualWidthGauss m hm y hy) := by
  rw [actualGauss11_class_eq_actualWidth m hm y hy]
  rw [← torus2ClassZ_naturality, ← torus2ClassZ_naturality,
    Hn_map_eq_of_homotopy 2 (actualWidthPortInverseHomotopy m hm y hy)]

theorem actualGauss11_coordinate_eq_inverseActualWidth (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) :
    KnotHolonomy.ProofContracts20261013.Classical.actualGaussMatrixZ m hm 1 1 =
      sphere2EquatorCoordinatesZ (mappedTorus2ClassZ (inverseActualWidthGauss m hm y hy)) := by
  change sphere2EquatorCoordinatesZ (actualGauss2ClassZ m hm 1 1) = _
  rw [actualGauss11_class_eq_inverseActualWidth m hm y hy]

/-- Every actual original port inverse retains the global physical y. -/
theorem positivePortInverse_coordinate_one (τ : ℝ) (p : R3) :
    positivePortInverse m hm (τ, p) 1 = p 1 := by
  have h := PortCoordinate.positivePortMap_coordinate_one m hm τ
    (positivePortInverse m hm (τ, p))
  simpa only [positivePort_inverse_right] using h.symm

/-- The whole actual physical-zero circle uses its exact band and Bowl pieces. -/
theorem actualCircle_band_or_bowl (y : PhysicalWidth m hm) (s : LoopCircle) :
    (∃ t : unitInterval, actualCircle m hm y s = elevenBandStrip m hm (t, y)) ∨
      ∃ t : unitInterval, actualCircle m hm y s = actualBowlStrip m hm (t, y) := by
  obtain ⟨u, rfl⟩ := unitInterval_coe_surjective s
  change (∃ t : unitInterval, closedLoopMap (actualClosedLoop m hm y) ((u : ℝ) : LoopCircle) =
      elevenBandStrip m hm (t, y)) ∨
    ∃ t : unitInterval, closedLoopMap (actualClosedLoop m hm y) ((u : ℝ) : LoopCircle) =
      actualBowlStrip m hm (t, y)
  rw [closedLoopMap_apply]
  have h : actualClosedLoop m hm y u ∈ range (actualClosedLoop m hm y) := ⟨u, rfl⟩
  rw [actualClosedLoop_range] at h
  rcases h with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact Or.inl ⟨t, ht.symm⟩
  · exact Or.inr ⟨t, ht.symm⟩

/-- The entire actual SECOND zero circle has literal physical y equal to zero. -/
theorem actualZeroCircle_coordinate_one (s : LoopCircle) :
    (actualZeroCircle m hm s : R3) 1 = 0 := by
  rcases actualCircle_band_or_bowl m hm (zeroPhysicalWidth m hm) s with ⟨t, ht⟩ | ⟨t, ht⟩
  · change (actualCircle m hm (zeroPhysicalWidth m hm) s : R3) 1 = 0
    rw [ht, elevenBandStrip_center]
    exact PortCoordinate.physicalCorePath_coordinate_one m hm 0 t
  · change (actualCircle m hm (zeroPhysicalWidth m hm) s : R3) 1 = 0
    rw [ht]
    exact ElevenBowlConnector.bowlConnector_coordinate_one m hm t 0

/-- All actual inverse-port times preserve that entire SECOND zero plane. -/
theorem inverseZeroCircle_coordinate_one (τ : ℝ) (s : LoopCircle) :
    positivePortInverse m hm (τ, (actualZeroCircle m hm s : R3)) 1 = 0 := by
  rw [positivePortInverse_coordinate_one, actualZeroCircle_coordinate_one]

end KnotHolonomy.ProofExecution20261018.Task0302.ElevenParallelGauss
