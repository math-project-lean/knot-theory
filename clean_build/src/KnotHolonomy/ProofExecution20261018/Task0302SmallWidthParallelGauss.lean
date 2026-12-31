import KnotHolonomy.ProofExecution20261018.Task0302ActualParallelPortInverse
import KnotHolonomy.ProofExecution20261018.Task0302ReferenceParallelLoops

/-!
# Arbitrarily small actual parallel widths retain the original Gauss class

The actual band-and-Bowl family supplies disjointness at every nonzero
physical width.  The original negative normal offset is removed by the
already constructed whole-carrier homotopy, and the original common ambient
port inverse gives an actual Gauss homotopy at that same width.  Reference
pairs at the identical width factor through the actual reference-carrier
Gauss map, whose entire integral H2 map is zero.  No numerical diagonal
value or desired exclusion is assumed.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.SmallWidthParallelGauss

open DifferentialGeometry.Topology
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralTorusGaussCycle IntegralSingularLoopClass
open IntegralHurewiczSphereEquator
open KnotHolonomy.Family.DoubleTwistSeifertPositivePortMotion
open ActualBandParallelStrip ActualParallelLoops NormalToSurfaceParallel
open ReferenceParallelLoops ReferenceCarrierGaussZero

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

theorem actualGauss00_class_eq_actualWidth (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) :
    actualGauss2ClassZ m hm 0 0 = mappedTorus2ClassZ (actualWidthGauss m hm y hy) := by
  let ε := TargetPushOffSeparation.separationWidth m hm / 2
  have hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) := by
    have hδ := TargetPushOffSeparation.separationWidth_pos m hm
    dsimp only [ε]
    constructor <;> linarith
  exact (actualGauss00_class_eq_actualZeroCircle m hm ε hε).trans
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
theorem actualGauss00_class_eq_inverseActualWidth (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) :
    actualGauss2ClassZ m hm 0 0 = mappedTorus2ClassZ (inverseActualWidthGauss m hm y hy) := by
  rw [actualGauss00_class_eq_actualWidth m hm y hy]
  rw [← torus2ClassZ_naturality, ← torus2ClassZ_naturality,
    Hn_map_eq_of_homotopy 2 (actualWidthPortInverseHomotopy m hm y hy)]

theorem actualGauss00_coordinate_eq_inverseActualWidth (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) :
    KnotHolonomy.ProofContracts20261013.Classical.actualGaussMatrixZ m hm 0 0 =
      sphere2EquatorCoordinatesZ (mappedTorus2ClassZ (inverseActualWidthGauss m hm y hy)) := by
  change sphere2EquatorCoordinatesZ (actualGauss2ClassZ m hm 0 0) = _
  rw [actualGauss00_class_eq_inverseActualWidth m hm y hy]

theorem referenceWidthCircle_ne_zeroCircle (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) (s t : LoopCircle) :
    referenceCircle m hm y s ≠ refZeroCircle m hm t := by
  intro he
  exact hy (referenceCircle_parameter_eq_of_eq m hm s t _ _ he)

def referenceWidthPair (y : PhysicalWidth m hm) (hy : y ≠ zeroPhysicalWidth m hm) :
    C(Torus, DistinctPair m hm) where
  toFun q := ⟨(referenceCircle m hm y q.1, refZeroCircle m hm q.2),
    referenceWidthCircle_ne_zeroCircle m hm y hy q.1 q.2⟩
  continuous_toFun := (((referenceCircle m hm y).continuous.comp continuous_fst).prodMk
    ((refZeroCircle m hm).continuous.comp continuous_snd)).subtype_mk _

def referenceWidthGauss (y : PhysicalWidth m hm) (hy : y ≠ zeroPhysicalWidth m hm) :
    C(Torus, Sphere2) :=
  (referenceGauss m hm).comp (referenceWidthPair m hm y hy)

theorem referenceWidthGauss_class_eq_zero (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) :
    mappedTorus2ClassZ (referenceWidthGauss m hm y hy) = 0 := by
  rw [← torus2ClassZ_naturality]
  change integralSingularHomologyMap 2 (referenceWidthGauss m hm y hy) torus2ClassZ = 0
  rw [referenceWidthGauss, integralSingularHomologyMap_comp, referenceGauss_h2_eq_zero]
  rfl

/-- A concrete positive physical width below any given positive bound. -/
def smallPositiveWidth (η : ℝ) (hη : 0 < η) : PhysicalWidth m hm :=
  ⟨min (ActualFoldStraightening.collarHalfWidth m hm) η / 2, by
    have hδ := ActualFoldStraightening.collarHalfWidth_pos m hm
    have hmin : 0 < min (ActualFoldStraightening.collarHalfWidth m hm) η := lt_min hδ hη
    constructor <;> linarith [min_le_left (ActualFoldStraightening.collarHalfWidth m hm) η]⟩

theorem smallPositiveWidth_pos_lt (η : ℝ) (hη : 0 < η) :
    0 < (smallPositiveWidth m hm η hη : ℝ) ∧ (smallPositiveWidth m hm η hη : ℝ) < η := by
  change 0 < min (ActualFoldStraightening.collarHalfWidth m hm) η / 2 ∧ _
  have hmin : 0 < min (ActualFoldStraightening.collarHalfWidth m hm) η :=
    lt_min (ActualFoldStraightening.collarHalfWidth_pos m hm) hη
  constructor
  · exact half_pos hmin
  · change min (ActualFoldStraightening.collarHalfWidth m hm) η / 2 < η
    linarith [min_le_right (ActualFoldStraightening.collarHalfWidth m hm) η]

theorem smallPositiveWidth_ne_zero (η : ℝ) (hη : 0 < η) :
    smallPositiveWidth m hm η hη ≠ zeroPhysicalWidth m hm := by
  intro he
  exact (ne_of_gt (smallPositiveWidth_pos_lt m hm η hη).1) (congrArg Subtype.val he)

end KnotHolonomy.ProofExecution20261018.Task0302.SmallWidthParallelGauss
