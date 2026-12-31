import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereSigns
import KnotHolonomy.Handoff20261011.IntegralHurewiczTorusSigns
import KnotHolonomy.Handoff20261011.IntegralHurewiczSphere2

/-!
# Actual curve-order reversal for the original positive Gauss maps

The new difference is literally pushed-i at the second clock minus base-j at
the first clock. Noncoincidence is derived from the original surface separation.
The normalized map is the original Gauss map with both its clocks exchanged
and its sphere vector negated. Both operations negate the actual integral
two-class, so their composition preserves it. The original Fin.rev loop order,
raw negative push-off time and Euclidean norm remain unchanged.

This proves the exact curve-order symmetry before any absolute orientation
calibration or numerical linking computation. It supplies no Seifert entry,
surface inequality or degree premise.
-/
noncomputable section
open CategoryTheory ContinuousMap Set
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace KnotHolonomy.Handoff20261011.IntegralHurewiczGaussSigns
open IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczSphereSigns IntegralHurewiczSphere2 IntegralHurewiczTorusSigns
open TargetLinkingGaussMap

/-- The actual antipodal map negates the original image of the fixed torus class. -/
theorem mappedTorus2ClassZ_antipodal (f : C(Torus, Sphere2)) :
    mappedTorus2ClassZ ((sphereAntipodal (E := E3)).comp f) = -mappedTorus2ClassZ f := by
  rw [← mappedTorus2ClassZ_comp]
  exact sphereAntipodal_H2 (E := E3) (by simp) _

/-- The constructed integer coordinate records the same actual antipodal sign. -/
theorem torusGaussCoordinateZ_antipodal (f : C(Torus, Sphere2)) :
    torusGaussCoordinateZ ((sphereAntipodal (E := E3)).comp f) = -torusGaussCoordinateZ f := by
  unfold torusGaussCoordinateZ
  rw [mappedTorus2ClassZ_antipodal, map_neg]

/-- Exchanging the original clocks negates the same actual integer coordinate. -/
theorem torusGaussCoordinateZ_swap (f : C(Torus, Sphere2)) :
    torusGaussCoordinateZ (f.comp torusSwapZ) = -torusGaussCoordinateZ f := by
  unfold torusGaussCoordinateZ
  rw [mappedTorus2ClassZ_precomp_swap, map_neg]

variable (m : ℕ) (hm : 0 < m)

/-- The actual reversed curve order, before any normalization or homology map. -/
def reverseGaussDifference (ε : ℝ) (i j : Fin 2) : C(Torus, E3) :=
  ⟨fun q => pushedEuclideanCircle m hm ε i q.2 - baseEuclideanCircle m hm j q.1,
    ((pushedEuclideanCircle m hm ε i).continuous.comp continuous_snd).sub
      ((baseEuclideanCircle m hm j).continuous.comp continuous_fst)⟩

/-- Literal vector equality accounts for both changes of sign and clock. -/
theorem reverseGaussDifference_eq (ε : ℝ) (i j : Fin 2) (q : Torus) :
    reverseGaussDifference m hm ε i j q = -gaussDifference m hm ε i j (torusSwapZ q) := by
  change pushedEuclideanCircle m hm ε i q.2 - baseEuclideanCircle m hm j q.1 =
    -(baseEuclideanCircle m hm j q.1 - pushedEuclideanCircle m hm ε i q.2)
  abel

/-- Separation comes from the original positive surface factory. -/
theorem reverseGaussDifference_ne_zero (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (i j : Fin 2) (q : Torus) : reverseGaussDifference m hm ε i j q ≠ 0 := by
  rw [reverseGaussDifference_eq]
  exact neg_ne_zero.mpr (gaussDifference_ne_zero m hm ε hε i j (torusSwapZ q))

/-- Normalize the actual reversed difference with its produced nonzero proof. -/
def reverseActualTargetGaussMap (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (i j : Fin 2) : C(Torus, Sphere2) :=
  normalizeMap (reverseGaussDifference m hm ε i j)
    (reverseGaussDifference_ne_zero m hm ε hε i j)

/-- Equality of the original continuous maps, before passing to homology. -/
theorem reverseActualTargetGaussMap_eq (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (i j : Fin 2) :
    reverseActualTargetGaussMap m hm ε hε i j =
      (sphereAntipodal (E := E3)).comp ((actualTargetGaussMap m hm ε hε i j).comp torusSwapZ) := by
  apply ContinuousMap.ext
  intro q
  apply Subtype.ext
  change ‖reverseGaussDifference m hm ε i j q‖⁻¹ • reverseGaussDifference m hm ε i j q =
    -(‖gaussDifference m hm ε i j (torusSwapZ q)‖⁻¹ •
      gaussDifference m hm ε i j (torusSwapZ q))
  rw [reverseGaussDifference_eq, norm_neg, smul_neg]

/-- Reversing the two actual curves preserves the actual integral Gauss image class. -/
theorem reverseActualTargetGaussMap_class (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (i j : Fin 2) :
    mappedTorus2ClassZ (reverseActualTargetGaussMap m hm ε hε i j) =
      mappedTorus2ClassZ (actualTargetGaussMap m hm ε hε i j) := by
  rw [reverseActualTargetGaussMap_eq, mappedTorus2ClassZ_antipodal,
    mappedTorus2ClassZ_precomp_swap, neg_neg]

/-- The actual integer coordinates have the same order-reversal symmetry. -/
theorem reverseActualTargetGaussMap_coordinate (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (i j : Fin 2) :
    torusGaussCoordinateZ (reverseActualTargetGaussMap m hm ε hε i j) =
      torusGaussCoordinateZ (actualTargetGaussMap m hm ε hε i j) :=
  congrArg sphere2H2CoordinatesZ (reverseActualTargetGaussMap_class m hm ε hε i j)

/-- The same canonical positive size, still generated by the original separation width. -/
def canonicalReverseActualTargetGaussMaps : Fin 2 → Fin 2 → C(Torus, Sphere2) :=
  reverseActualTargetGaussMap m hm (positiveGaussSize m hm) (positiveGaussSize_mem m hm)

/-- Exact specialization to the four original physical Gauss classes. -/
theorem canonicalReverseActualTargetGaussMaps_class (i j : Fin 2) :
    mappedTorus2ClassZ (canonicalReverseActualTargetGaussMaps m hm i j) =
      actualGauss2ClassZ m hm i j :=
  reverseActualTargetGaussMap_class m hm (positiveGaussSize m hm) (positiveGaussSize_mem m hm) i j

/-- Exact specialization to the four constructed integer coordinates. -/
theorem canonicalReverseActualTargetGaussMaps_coordinate (i j : Fin 2) :
    torusGaussCoordinateZ (canonicalReverseActualTargetGaussMaps m hm i j) =
      actualGauss2CoordinateZ m hm i j :=
  reverseActualTargetGaussMap_coordinate m hm
    (positiveGaussSize m hm) (positiveGaussSize_mem m hm) i j

end KnotHolonomy.Handoff20261011.IntegralHurewiczGaussSigns
