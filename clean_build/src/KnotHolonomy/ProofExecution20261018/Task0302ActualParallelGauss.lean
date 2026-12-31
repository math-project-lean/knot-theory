import KnotHolonomy.ProofExecution20261018.Task0302ActualParallelLoops
import KnotHolonomy.ProofExecution20261018.Task0302NormalToSurfaceParallel

/-!
# The original diagonal-zero Gauss class equals the actual surface-parallel class

Both closed curves, their free homotopy, their full disjointness and their
original core binding are supplied by the explicit original band-and-Bowl
construction.  An admissible normal size is chosen internally.  The original
negative normal offset is then removed by an actual nonzero Gauss homotopy.
No exclusion, framing or numerical value is an input to the final theorem.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualParallelGauss

open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralTorusGaussCycle
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open ActualParallelLoops NormalToSurfaceParallel

variable (m : ℕ) (hm : 0 < m)

/-- The actual positive-width FIRST circle and actual zero-width SECOND circle,
with the original ordered period-one torus and literal SECOND minus FIRST. -/
def actualParallelGaussMap : C(Torus, Sphere2) :=
  parallelGaussMap m hm (actualZeroCircle m hm) (positiveParallelCircle m hm)
    (positiveParallelCircle_ne_actualZeroCircle m hm)

/-- Only the original m/hm parameters remain.  The original whole-carrier
separation size, the actual circle homotopy and every noncollision are supplied
inside the proof.  This is an equality of the original integral B-A classes. -/
theorem actualGauss00_class_eq_actualParallel :
    actualGauss2ClassZ m hm 0 0 = mappedTorus2ClassZ (actualParallelGaussMap m hm) := by
  let ε := TargetPushOffSeparation.separationWidth m hm / 2
  have hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) := by
    have hδ := TargetPushOffSeparation.separationWidth_pos m hm
    dsimp only [ε]
    constructor <;> linarith
  exact (actualGauss00_class_eq_actualZeroCircle m hm ε hε).trans
    (normalGaussClass_eq_parallel m hm ε hε
      (actualZeroCircle_positiveParallelHomotopy m hm)
      (positiveParallelCircle_ne_actualZeroCircle m hm))

/-- The fixed original sphere/equator coordinate reads the same class. -/
theorem actualGauss00_coordinate_eq_actualParallel :
    KnotHolonomy.ProofContracts20261013.Classical.actualGaussMatrixZ m hm 0 0 =
      sphere2EquatorCoordinatesZ (mappedTorus2ClassZ (actualParallelGaussMap m hm)) := by
  change sphere2EquatorCoordinatesZ (actualGauss2ClassZ m hm 0 0) = _
  rw [actualGauss00_class_eq_actualParallel m hm]

end KnotHolonomy.ProofExecution20261018.Task0302.ActualParallelGauss
