import KnotHolonomy.ProofExecution20261018.Task0302ActualParallelGauss

/-!
# The actual parallel pair under the original supported port inverse

The two closed curves are already disjoint in the original positive carrier.
Apply the same original ambient port inverse to both points at every time.
Its actual inverse identities preserve disjointness and hence give a genuine
normalized Gauss homotopy.  This transports the original integral B-A class
to the straightened actual pair without asserting a normal-vector transport
formula or identifying the off-center curve with the reference ribbon.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualParallelPortInverse

open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralTorusGaussCycle IntegralSingularLoopClass
open IntegralHurewiczSphereEquator
open KnotHolonomy.Family.DoubleTwistSeifertPositivePortMotion
open ActualParallelLoops ActualParallelGauss NormalToSurfaceParallel

local notation "R3" => Fin 3 → ℝ
variable (m : ℕ) (hm : 0 < m)

/-- The actual common ambient inverse acts on SECOND and FIRST in their original order. -/
def inverseDifference : C(unitInterval × Torus, E3) where
  toFun q :=
    r3ToE3 (positivePortInverse m hm ((q.1 : ℝ), (actualZeroCircle m hm q.2.2 : R3))) -
      r3ToE3 (positivePortInverse m hm
        ((q.1 : ℝ), (positiveParallelCircle m hm q.2.1 : R3)))
  continuous_toFun := by
    have ht : Continuous (fun q : unitInterval × Torus => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have ha : Continuous (fun q : unitInterval × Torus =>
        (actualZeroCircle m hm q.2.2 : R3)) :=
      continuous_subtype_val.comp ((actualZeroCircle m hm).continuous.comp
        (continuous_snd.comp continuous_snd))
    have hb : Continuous (fun q : unitInterval × Torus =>
        (positiveParallelCircle m hm q.2.1 : R3)) :=
      continuous_subtype_val.comp ((positiveParallelCircle m hm).continuous.comp
        (continuous_fst.comp continuous_snd))
    exact (continuous_r3ToE3.comp ((positivePortInverse_joint_smooth m hm).continuous.comp
      (ht.prodMk ha))).sub
        (continuous_r3ToE3.comp ((positivePortInverse_joint_smooth m hm).continuous.comp
          (ht.prodMk hb)))

/-- The actual ambient inverse preserves the established whole-curve separation. -/
theorem inverseDifference_ne_zero (q : unitInterval × Torus) :
    inverseDifference m hm q ≠ 0 := by
  intro hz
  have he := r3ToE3_injective (sub_eq_zero.mp hz)
  have hp := congrArg (fun p : R3 => positivePortMap m hm ((q.1 : ℝ), p)) he
  have he' : (actualZeroCircle m hm q.2.2 : R3) =
      (positiveParallelCircle m hm q.2.1 : R3) := by
    simpa only [positivePort_inverse_right] using hp
  exact positiveParallelCircle_ne_actualZeroCircle m hm q.2.1 q.2.2
    (Subtype.ext he'.symm)

theorem inverseDifference_zero (q : Torus) :
    inverseDifference m hm (0, q) =
      parallelDifference m hm (actualZeroCircle m hm) (positiveParallelCircle m hm) q := by
  have hzero (p : R3) : positivePortInverse m hm (0, p) = p := by
    simpa only [positivePort_zero] using positivePort_inverse_left m hm 0 p
  change r3ToE3 (positivePortInverse m hm (0, (actualZeroCircle m hm q.2 : R3))) -
    r3ToE3 (positivePortInverse m hm (0, (positiveParallelCircle m hm q.1 : R3))) = _
  rw [hzero, hzero]
  rfl

/-- The literal difference of the two actual curves after the full port inverse. -/
def inverseEndpointDifference : C(Torus, E3) :=
  (inverseDifference m hm).comp ⟨fun q => (1, q), continuous_const.prodMk continuous_id⟩

def inverseActualParallelGaussMap : C(Torus, Sphere2) :=
  normalizeMap (inverseEndpointDifference m hm)
    (fun q => inverseDifference_ne_zero m hm (1, q))

def actualParallelPortInverseGaussHomotopy :
    (actualParallelGaussMap m hm).Homotopy (inverseActualParallelGaussMap m hm) where
  toContinuousMap := normalizeMap (inverseDifference m hm) (inverseDifference_ne_zero m hm)
  map_zero_left q := by
    apply Subtype.ext
    change ‖inverseDifference m hm (0, q)‖⁻¹ • inverseDifference m hm (0, q) = _
    rw [inverseDifference_zero]
    rfl
  map_one_left q := by
    apply Subtype.ext
    rfl

/-- The original canonical diagonal-zero class is now bound to this actual pair. -/
theorem actualGauss00_class_eq_portInverseParallel :
    actualGauss2ClassZ m hm 0 0 =
      mappedTorus2ClassZ (inverseActualParallelGaussMap m hm) := by
  rw [actualGauss00_class_eq_actualParallel m hm]
  rw [← torus2ClassZ_naturality, ← torus2ClassZ_naturality,
    Hn_map_eq_of_homotopy 2 (actualParallelPortInverseGaussHomotopy m hm)]

theorem actualGauss00_coordinate_eq_portInverseParallel :
    KnotHolonomy.ProofContracts20261013.Classical.actualGaussMatrixZ m hm 0 0 =
      sphere2EquatorCoordinatesZ
        (mappedTorus2ClassZ (inverseActualParallelGaussMap m hm)) := by
  change sphere2EquatorCoordinatesZ (actualGauss2ClassZ m hm 0 0) = _
  rw [actualGauss00_class_eq_portInverseParallel m hm]

end KnotHolonomy.ProofExecution20261018.Task0302.ActualParallelPortInverse
