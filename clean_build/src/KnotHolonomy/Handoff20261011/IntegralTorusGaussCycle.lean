import KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
import KnotHolonomy.Handoff20261011.TargetLinkingGaussMap

/-!
# Literal integral two-triangle torus cycle and actual Gauss pushforwards

The square has the original two quotient clocks. Its fixed chain is B minus A,
where A=(0,0),(0,1),(1,1) and B=(0,0),(1,0),(1,1). All face cancellations
are actual period-one identities. The class and its four actual Gauss images
are genuine integral homology classes; nonzero, primitivity, fundamental
orientation, degree and linking values remain separate.
-/
noncomputable section
open CategoryTheory AlgebraicTopology Convexity
open scoped Simplicial Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle
open KnotHolonomy.Topology.SingularLoopClass
open IntegralSingularLoopClass
open TargetLinkingGaussMap (LoopCircle Torus Sphere2)

/-- The literal interval clock in the period-one additive circle. -/
def circleClock : C(unitInterval, LoopCircle) :=
  ⟨fun t => ((t : ℝ) : LoopCircle),
    continuous_quotient_mk'.comp continuous_subtype_val⟩

@[simp] theorem circleClock_zero : circleClock 0 = 0 := rfl

@[simp] theorem circleClock_one : circleClock 1 = 0 := by
  change ((1 : ℝ) : AddCircle (1 : ℝ)) = 0
  exact AddCircle.coe_period (1 : ℝ)

/-- The actual product of the two original quotient clocks, in that order. -/
def torusSquare : C(unitInterval × unitInterval, Torus) :=
  ⟨fun q => (circleClock q.1, circleClock q.2),
    (circleClock.continuous.comp continuous_fst).prodMk
      (circleClock.continuous.comp continuous_snd)⟩

@[simp] theorem torusSquare_apply (s t : unitInterval) :
    torusSquare (s, t) = (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)) := rfl

/-- Triangle A retains the vertices (0,0),(0,1),(1,1) and their clocks. -/
def torusSimplexA : (singularSet Torus) _⦋2⦌ :=
  singularSimplex (torusSquare.comp triangleSquareA)

/-- Triangle B retains the vertices (0,0),(1,0),(1,1) and their clocks. -/
def torusSimplexB : (singularSet Torus) _⦋2⦌ :=
  singularSimplex (torusSquare.comp triangleSquareB)

/-- The two actual vertical square edges agree in the period-one torus. -/
theorem torusSquare_vertical_endpoints (t : unitInterval) :
    torusSquare (1, t) = torusSquare (0, t) := by
  apply Prod.ext
  · change ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  · rfl

/-- The two actual horizontal square edges agree in the period-one torus. -/
theorem torusSquare_horizontal_endpoints (t : unitInterval) :
    torusSquare (t, 1) = torusSquare (t, 0) := by
  apply Prod.ext
  · rfl
  · change ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_period, AddCircle.coe_zero]

/-- The right vertical face of B is the left vertical face of A, by period 1. -/
theorem torusSimplexB_face_zero :
    (singularSet TargetLinkingGaussMap.Torus).δ (0 : Fin 3) torusSimplexB =
      (singularSet TargetLinkingGaussMap.Torus).δ (2 : Fin 3) torusSimplexA := by
  rw [torusSimplexB, torusSimplexA, singularSimplex_face, singularSimplex_face]
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro p
  change torusSquare (triangleSquareB (faceMap 0 p)) =
    torusSquare (triangleSquareA (faceMap 2 p))
  rw [triangleSquareB_face_zero, triangleSquareA_face_two]
  exact torusSquare_vertical_endpoints (oneSimplexHomeomorph p)

/-- The two actual diagonal faces coincide with their original clocks. -/
theorem torusSimplexB_face_one :
    (singularSet TargetLinkingGaussMap.Torus).δ (1 : Fin 3) torusSimplexB =
      (singularSet TargetLinkingGaussMap.Torus).δ (1 : Fin 3) torusSimplexA := by
  rw [torusSimplexB, torusSimplexA, singularSimplex_face, singularSimplex_face]
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro p
  change torusSquare (triangleSquareB (faceMap 1 p)) =
    torusSquare (triangleSquareA (faceMap 1 p))
  rw [triangleSquareB_face_one, triangleSquareA_face_one]

/-- The lower horizontal face of B is the upper horizontal face of A, by period 1. -/
theorem torusSimplexB_face_two :
    (singularSet TargetLinkingGaussMap.Torus).δ (2 : Fin 3) torusSimplexB =
      (singularSet TargetLinkingGaussMap.Torus).δ (0 : Fin 3) torusSimplexA := by
  rw [torusSimplexB, torusSimplexA, singularSimplex_face, singularSimplex_face]
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro p
  change torusSquare (triangleSquareB (faceMap 2 p)) =
    torusSquare (triangleSquareA (faceMap 0 p))
  rw [triangleSquareB_face_two, triangleSquareA_face_zero]
  exact (torusSquare_horizontal_endpoints (oneSimplexHomeomorph p)).symm



/-- The fixed literal integer two-chain B minus A. -/
def torus2ChainZ : integerCoefficient.{0} ⟶ (chainComplexZ Torus).X 2 :=
  (singularSet Torus).ιChainComplex torusSimplexB -
    (singularSet Torus).ιChainComplex torusSimplexA

/-- Both opposite boundary edges and the common diagonal cancel as actual chains. -/
theorem torus2ChainZ_boundary : torus2ChainZ ≫ (chainComplexZ Torus).d 2 1 = 0 := by
  rw [torus2ChainZ, Preadditive.sub_comp, SSet.ιChainComplex_d, SSet.ιChainComplex_d]
  simp [Fin.sum_univ_succ, torusSimplexB_face_zero, torusSimplexB_face_one,
    torusSimplexB_face_two, sub_eq_add_neg]
  abel

/-- Lift the genuine two-cycle to the categorical kernel of the actual complex. -/
def torus2CycleZ : integerCoefficient.{0} ⟶ (chainComplexZ Torus).cycles 2 :=
  (chainComplexZ Torus).liftCycles torus2ChainZ 1 (by simp) torus2ChainZ_boundary

@[simp] theorem torus2CycleZ_iCycles :
    torus2CycleZ ≫ (chainComplexZ Torus).iCycles 2 = torus2ChainZ := by
  simp [torus2CycleZ]

/-- The actual integral H2 morphism of the fixed square cycle. -/
def torus2ClassMapZ : integerCoefficient.{0} ⟶ HnObjectZ 2 Torus :=
  torus2CycleZ ≫ (chainComplexZ Torus).homologyπ 2

/-- The fixed cycle class evaluated on the literal integer coefficient 1. -/
def torus2ClassZ : HnZ 2 Torus := torus2ClassMapZ.hom (ULift.up (1 : ℤ))

variable {X : Type} [TopologicalSpace X]

/-- Actual postcomposition of triangle A by a continuous spatial map. -/
def mappedTorusSimplexA (f : C(Torus, X)) : (singularSet X) _⦋2⦌ :=
  singularSimplex (f.comp (torusSquare.comp triangleSquareA))

/-- Actual postcomposition of triangle B by the same map. -/
def mappedTorusSimplexB (f : C(Torus, X)) : (singularSet X) _⦋2⦌ :=
  singularSimplex (f.comp (torusSquare.comp triangleSquareB))

/-- The actual integral chain map sends the fixed B minus A chain. -/
def mappedTorus2ChainZ (f : C(Torus, X)) : integerCoefficient.{0} ⟶ (chainComplexZ X).X 2 :=
  torus2ChainZ ≫ (chainMapZ f).f 2

theorem mappedTorus2ChainZ_eq_literal (f : C(Torus, X)) :
    mappedTorus2ChainZ f =
      (singularSet X).ιChainComplex (mappedTorusSimplexB f) -
        (singularSet X).ιChainComplex (mappedTorusSimplexA f) := by
  rw [mappedTorus2ChainZ, torus2ChainZ, Preadditive.sub_comp, chainMapZ,
    SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]
  rfl

theorem mappedTorus2ChainZ_boundary (f : C(Torus, X)) :
    mappedTorus2ChainZ f ≫ (chainComplexZ X).d 2 1 = 0 := by
  rw [mappedTorus2ChainZ, Category.assoc, HomologicalComplex.Hom.comm,
    ← Category.assoc, torus2ChainZ_boundary, Limits.zero_comp]

/-- The actual cycles map applied to the fixed categorical two-cycle. -/
def mappedTorus2CycleZ (f : C(Torus, X)) : integerCoefficient.{0} ⟶ (chainComplexZ X).cycles 2 :=
  torus2CycleZ ≫ HomologicalComplex.cyclesMap (chainMapZ f) 2

@[simp] theorem mappedTorus2CycleZ_iCycles (f : C(Torus, X)) :
    mappedTorus2CycleZ f ≫ (chainComplexZ X).iCycles 2 = mappedTorus2ChainZ f := by
  rw [mappedTorus2CycleZ, Category.assoc, HomologicalComplex.cyclesMap_i,
    ← Category.assoc, torus2CycleZ_iCycles]
  rfl

/-- The actual H2 morphism of the postcomposed cycle. -/
def mappedTorus2ClassMapZ (f : C(Torus, X)) : integerCoefficient.{0} ⟶ HnObjectZ 2 X :=
  mappedTorus2CycleZ f ≫ (chainComplexZ X).homologyπ 2

/-- The actual class of the postcomposed B minus A cycle. -/
def mappedTorus2ClassZ (f : C(Torus, X)) : HnZ 2 X :=
  (mappedTorus2ClassMapZ f).hom (ULift.up (1 : ℤ))

theorem torus2ClassMapZ_naturality (f : C(Torus, X)) :
    torus2ClassMapZ ≫ (HnFunctorZ 2).map (TopCat.ofHom f) = mappedTorus2ClassMapZ f := by
  change (torus2CycleZ ≫ (chainComplexZ Torus).homologyπ 2) ≫
    HomologicalComplex.homologyMap (chainMapZ f) 2 =
      (torus2CycleZ ≫ HomologicalComplex.cyclesMap (chainMapZ f) 2) ≫
        (chainComplexZ X).homologyπ 2
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc]

theorem torus2ClassZ_naturality (f : C(Torus, X)) :
    ((HnFunctorZ 2).map (TopCat.ofHom f)).hom torus2ClassZ = mappedTorus2ClassZ f := by
  exact congrArg (fun k : integerCoefficient.{0} ⟶ HnObjectZ 2 X =>
    k.hom (ULift.up (1 : ℤ))) (torus2ClassMapZ_naturality f)

variable (m : ℕ) (hm : 0 < m) (i j : Fin 2)

/-- Literal B minus A under one of the four frozen actual positive Gauss maps. -/
def actualGauss2ChainZ : integerCoefficient.{0} ⟶ (chainComplexZ Sphere2).X 2 :=
  mappedTorus2ChainZ (TargetLinkingGaussMap.canonicalActualTargetGaussMaps m hm i j)

theorem actualGauss2ChainZ_eq_literal : actualGauss2ChainZ m hm i j =
    (singularSet Sphere2).ιChainComplex (mappedTorusSimplexB
      (TargetLinkingGaussMap.canonicalActualTargetGaussMaps m hm i j)) -
    (singularSet Sphere2).ιChainComplex (mappedTorusSimplexA
      (TargetLinkingGaussMap.canonicalActualTargetGaussMaps m hm i j)) :=
  mappedTorus2ChainZ_eq_literal _

theorem actualGauss2ChainZ_boundary :
    actualGauss2ChainZ m hm i j ≫ (chainComplexZ Sphere2).d 2 1 = 0 :=
  mappedTorus2ChainZ_boundary _

/-- The actual cycle in the integral singular complex of the Euclidean unit sphere. -/
def actualGauss2CycleZ : integerCoefficient.{0} ⟶ (chainComplexZ Sphere2).cycles 2 :=
  mappedTorus2CycleZ (TargetLinkingGaussMap.canonicalActualTargetGaussMaps m hm i j)

@[simp] theorem actualGauss2CycleZ_iCycles :
    actualGauss2CycleZ m hm i j ≫ (chainComplexZ Sphere2).iCycles 2 =
      actualGauss2ChainZ m hm i j := mappedTorus2CycleZ_iCycles _

/-- The actual integer H2 class morphism, before any degree calibration. -/
def actualGauss2ClassMapZ : integerCoefficient.{0} ⟶ HnObjectZ 2 Sphere2 :=
  mappedTorus2ClassMapZ (TargetLinkingGaussMap.canonicalActualTargetGaussMaps m hm i j)

/-- Four actual H2 classes from the fixed Torus cycle, without an assigned linking value. -/
def actualGauss2ClassZ : HnZ 2 Sphere2 :=
  mappedTorus2ClassZ (TargetLinkingGaussMap.canonicalActualTargetGaussMaps m hm i j)

theorem actualGauss2ClassMapZ_eq_pushforward :
    actualGauss2ClassMapZ m hm i j = torus2ClassMapZ ≫
      (HnFunctorZ 2).map (TopCat.ofHom
        (TargetLinkingGaussMap.canonicalActualTargetGaussMaps m hm i j)) :=
  (torus2ClassMapZ_naturality _).symm

theorem actualGauss2ClassZ_eq_pushforward : actualGauss2ClassZ m hm i j =
    ((HnFunctorZ 2).map (TopCat.ofHom
      (TargetLinkingGaussMap.canonicalActualTargetGaussMaps m hm i j))).hom torus2ClassZ :=
  (torus2ClassZ_naturality _).symm

end KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle
