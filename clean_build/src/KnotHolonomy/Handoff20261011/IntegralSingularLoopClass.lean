import KnotHolonomy.Topology.SingularLoopClass
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Topology.Homotopy.Equiv

/-!
# Literal integral singular loop classes

The coefficients are the actual universe lift of Z in ModuleCat Z. The existing
coefficient-independent path and triangle geometry is used in this actual
integer chain complex. No rational scalar restriction or homology/basis/degree
certificate defines these objects. Integral Hurewicz inverse laws and primitive
H1/H2 calculations are separate.
-/
noncomputable section
open CategoryTheory AlgebraicTopology Convexity
open scoped Simplicial Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
namespace KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Topology.SingularLoopClass

abbrev integerCoefficient : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)

def integerCoefficientLinearEquiv : integerCoefficient.{u} ≃ₗ[ℤ] ℤ := ULift.moduleEquiv

@[simp] theorem integerCoefficientLinearEquiv_one :
    integerCoefficientLinearEquiv (ULift.up (1 : ℤ)) = 1 := rfl

abbrev HnFunctorZ (n : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} ℤ :=
  (singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj integerCoefficient.{u}

abbrev HnObjectZ (n : ℕ) (X : Type u) [TopologicalSpace X] : ModuleCat.{u} ℤ :=
  (HnFunctorZ n).obj (TopCat.of X)

abbrev HnZ (n : ℕ) (X : Type u) [TopologicalSpace X] : Type u := HnObjectZ n X
abbrev H1ZFunctor : TopCat.{u} ⥤ ModuleCat.{u} ℤ := HnFunctorZ 1
abbrev H1ZObject (X : Type u) [TopologicalSpace X] : ModuleCat.{u} ℤ := HnObjectZ 1 X
abbrev H1Z (X : Type u) [TopologicalSpace X] : Type u := HnZ 1 X

abbrev chainComplexZ (X : Type u) [TopologicalSpace X] :=
  (singularSet X).chainComplex integerCoefficient.{u}

variable {X : Type u} [TopologicalSpace X]

/-- The actual coefficient summand of the singular edge of a path. -/
def pathChainZ {x y : X} (γ : Path x y) : integerCoefficient.{u} ⟶ (chainComplexZ X).X 1 :=
  (singularSet X).ιChainComplex (pathSimplex γ)

theorem pathChainZ_boundary {x y : X} (γ : Path x y) :
    pathChainZ γ ≫ (chainComplexZ X).d 1 0 =
      (singularSet X).ιChainComplex (constantSimplex 0 y) -
        (singularSet X).ιChainComplex (constantSimplex 0 x) := by
  rw [pathChainZ, SSet.ιChainComplex_d]
  simp [Fin.sum_univ_two, sub_eq_add_neg]

theorem loopChainZ_cycle {x : X} (γ : Path x x) :
    pathChainZ γ ≫ (chainComplexZ X).d 1 0 = 0 := by
  rw [pathChainZ_boundary, sub_self]

/-- The actual cycle induced by a literal based loop, using the categorical kernel. -/
def loopCycleZ {x : X} (γ : Path x x) : integerCoefficient.{u} ⟶ (chainComplexZ X).cycles 1 :=
  (chainComplexZ X).liftCycles (pathChainZ γ) 0 (by simp) (loopChainZ_cycle γ)

@[simp] theorem loopCycleZ_iCycles {x : X} (γ : Path x x) :
    loopCycleZ γ ≫ (chainComplexZ X).iCycles 1 = pathChainZ γ := by
  simp [loopCycleZ]

/-- The actual homology morphism determined by the loop cycle. -/
def loopClassMapZ {x : X} (γ : Path x x) : integerCoefficient.{u} ⟶ H1ZObject X :=
  loopCycleZ γ ≫ (chainComplexZ X).homologyπ 1

/-- The actual integral H1 class, evaluated on the rank-one coefficient generator. -/
def loopClassZ {x : X} (γ : Path x x) : H1Z X :=
  (loopClassMapZ γ).hom (ULift.up (1 : ℤ))

@[simp] theorem pathSimplex_refl (x : X) : pathSimplex (Path.refl x) = constantSimplex 1 x := by
  rfl

/-- A constant singular edge is literally the boundary of a constant singular triangle. -/
theorem constantSimplex_boundaryZ (x : X) :
    (singularSet X).ιChainComplex (constantSimplex 2 x) ≫ (chainComplexZ X).d 2 1 =
      (singularSet X).ιChainComplex (constantSimplex 1 x) := by
  rw [SSet.ιChainComplex_d]
  simp [Fin.sum_univ_succ]

@[simp] theorem loopClassMapZ_refl (x : X) : loopClassMapZ (Path.refl x) = 0 := by
  unfold loopClassMapZ loopCycleZ
  apply HomologicalComplex.liftCycles_homologyπ_eq_zero_of_boundary
    (chainComplexZ X) (pathChainZ (Path.refl x)) 0 (by simp)
    ((singularSet X).ιChainComplex (constantSimplex 2 x))
  exact (constantSimplex_boundaryZ x).symm

@[simp] theorem loopClassZ_refl (x : X) : loopClassZ (Path.refl x) = 0 := by
  simp [loopClassZ]



theorem concatenationSimplex_boundaryZ {x y z : X} (γ : Path x y) (δ : Path y z) :
    (singularSet X).ιChainComplex (concatenationSimplex γ δ) ≫ (chainComplexZ X).d 2 1 =
      pathChainZ δ - pathChainZ (γ.trans δ) + pathChainZ γ := by
  rw [SSet.ιChainComplex_d]
  simp [Fin.sum_univ_succ, pathChainZ, sub_eq_add_neg, add_assoc]

/-- Concatenation additivity in actual singular homology, from a literal two-boundary. -/
theorem loopClassMapZ_trans {x : X} (γ δ : Path x x) :
    loopClassMapZ (γ.trans δ) = loopClassMapZ γ + loopClassMapZ δ := by
  have hb :
      (singularSet X).ιChainComplex (concatenationSimplex γ δ) ≫ (chainComplexZ X).toCycles 2 1 =
        loopCycleZ δ - loopCycleZ (γ.trans δ) + loopCycleZ γ := by
    apply (cancel_mono ((chainComplexZ X).iCycles 1)).1
    simp only [Category.assoc, HomologicalComplex.toCycles_i, Preadditive.add_comp,
      Preadditive.sub_comp, loopCycleZ_iCycles, concatenationSimplex_boundaryZ]
  have hz : (loopCycleZ δ - loopCycleZ (γ.trans δ) + loopCycleZ γ) ≫
      (chainComplexZ X).homologyπ 1 = 0 := by
    rw [← hb, Category.assoc, HomologicalComplex.toCycles_comp_homologyπ, Limits.comp_zero]
  simp only [Preadditive.add_comp, Preadditive.sub_comp] at hz
  change loopClassMapZ δ - loopClassMapZ (γ.trans δ) + loopClassMapZ γ = 0 at hz
  apply Eq.symm
  apply sub_eq_zero.mp
  calc
    loopClassMapZ γ + loopClassMapZ δ - loopClassMapZ (γ.trans δ) =
      loopClassMapZ δ - loopClassMapZ (γ.trans δ) + loopClassMapZ γ := by abel
    _ = 0 := hz

theorem loopClassZ_trans {x : X} (γ δ : Path x x) :
    loopClassZ (γ.trans δ) = loopClassZ γ + loopClassZ δ := by
  simp [loopClassZ, loopClassMapZ_trans]



/-- The literal signed sum of the two triangles in the homotopy square. -/
def homotopyPrismZ {x : X} {γ δ : Path x x} (H : Path.Homotopy γ δ) :
    integerCoefficient.{u} ⟶ (chainComplexZ X).X 2 :=
  (singularSet X).ιChainComplex (homotopySimplexB H) -
    (singularSet X).ιChainComplex (homotopySimplexA H)

/-- The shared diagonal and both fixed endpoint edges cancel as literal singular chains. -/
theorem homotopyPrismZ_boundary {x : X} {γ δ : Path x x} (H : Path.Homotopy γ δ) :
    homotopyPrismZ H ≫ (chainComplexZ X).d 2 1 = pathChainZ δ - pathChainZ γ := by
  rw [homotopyPrismZ, Preadditive.sub_comp, SSet.ιChainComplex_d, SSet.ιChainComplex_d]
  simp [Fin.sum_univ_succ, pathChainZ, sub_eq_add_neg, add_assoc]
  abel

/-- Based path homotopy preserves the actual singular H1 morphism. -/
theorem loopClassMapZ_homotopy {x : X} {γ δ : Path x x} (H : Path.Homotopy γ δ) :
    loopClassMapZ γ = loopClassMapZ δ := by
  have hb : homotopyPrismZ H ≫ (chainComplexZ X).toCycles 2 1 = loopCycleZ δ - loopCycleZ γ := by
    apply (cancel_mono ((chainComplexZ X).iCycles 1)).1
    simp only [Category.assoc, HomologicalComplex.toCycles_i, Preadditive.sub_comp,
      loopCycleZ_iCycles, homotopyPrismZ_boundary]
  have hz : (loopCycleZ δ - loopCycleZ γ) ≫ (chainComplexZ X).homologyπ 1 = 0 := by
    rw [← hb, Category.assoc, HomologicalComplex.toCycles_comp_homologyπ, Limits.comp_zero]
  simp only [Preadditive.sub_comp] at hz
  change loopClassMapZ δ - loopClassMapZ γ = 0 at hz
  exact (sub_eq_zero.mp hz).symm

theorem loopClassZ_homotopy {x : X} {γ δ : Path x x} (H : Path.Homotopy γ δ) :
    loopClassZ γ = loopClassZ δ := by
  simp only [loopClassZ, loopClassMapZ_homotopy H]

theorem loopClassZ_homotopic {x : X} {γ δ : Path x x} (H : Path.Homotopic γ δ) :
    loopClassZ γ = loopClassZ δ :=
  loopClassZ_homotopy H.some

/-- Actual descent to the quotient by based path homotopy. -/
def homotopyLoopClassZ {x : X} : Path.Homotopic.Quotient x x → H1Z X :=
  Quotient.lift loopClassZ (fun _ _ h ↦ loopClassZ_homotopic h)

@[simp] theorem homotopyLoopClassZ_mk {x : X} (γ : Path x x) :
    homotopyLoopClassZ (⟦γ⟧ : Path.Homotopic.Quotient x x) = loopClassZ γ := rfl


/-- Actual based fundamental-group elements map to their actual integral singular H1 classes.
Mathlib's categorical multiplication reverses `Path.trans`; the target is commutative. -/
def fundamentalGroupLoopClassZ (x : X) : FundamentalGroup X x →* Multiplicative (H1Z X) where
  toFun p := Multiplicative.ofAdd (homotopyLoopClassZ p.toPath)
  map_one' := by
    change loopClassZ (Path.refl x) = 0
    exact loopClassZ_refl x
  map_mul' p q := by
    refine Quotient.inductionOn₂ p q ?_
    intro γ δ
    change loopClassZ (δ.trans γ) = loopClassZ γ + loopClassZ δ
    rw [loopClassZ_trans, add_comm]

@[simp] theorem fundamentalGroupLoopClassZ_mk {x : X} (γ : Path x x) :
    fundamentalGroupLoopClassZ x (FundamentalGroup.fromPath ⟦γ⟧) =
      Multiplicative.ofAdd (loopClassZ γ) := rfl

/-- The genuine loop-class map factors through the actual commutator quotient. -/
def abelianizedLoopClassZ (x : X) :
    Abelianization (FundamentalGroup X x) →* Multiplicative (H1Z X) :=
  Abelianization.lift (fundamentalGroupLoopClassZ x)

@[simp] theorem abelianizedLoopClassZ_of {x : X} (p : FundamentalGroup X x) :
    abelianizedLoopClassZ x (Abelianization.of p) = fundamentalGroupLoopClassZ x p := rfl


variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The actual integral singular chain map induced by the continuous map. -/
def chainMapZ (f : C(X, Y)) : chainComplexZ X ⟶ chainComplexZ Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) integerCoefficient

/-- The encoded path simplex retains the actual postcomposed path and clock. -/
theorem pathSimplex_mapZ (f : C(X, Y)) {x y : X} (γ : Path x y) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app _ (pathSimplex γ) =
      pathSimplex (γ.map f.continuous) := rfl

/-- Naturality of the actual degree-one integral chain summand. -/
theorem pathChainZ_map (f : C(X, Y)) {x y : X} (γ : Path x y) :
    pathChainZ γ ≫ (chainMapZ f).f 1 = pathChainZ (γ.map f.continuous) := by
  rw [pathChainZ, chainMapZ, SSet.ι_chainComplexMap_f, pathSimplex_mapZ]
  rfl

/-- Naturality of the actual integral kernel cycle associated with the loop. -/
theorem loopCycleZ_map (f : C(X, Y)) {x : X} (γ : Path x x) :
    loopCycleZ γ ≫ HomologicalComplex.cyclesMap (chainMapZ f) 1 =
      loopCycleZ (γ.map f.continuous) := by
  apply (cancel_mono ((chainComplexZ Y).iCycles 1)).1
  rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc,
    loopCycleZ_iCycles, loopCycleZ_iCycles, pathChainZ_map]

/-- The actual integral H₁ morphism maps the actual loop-class morphism. -/
theorem loopClassMapZ_map (f : C(X, Y)) {x : X} (γ : Path x x) :
    loopClassMapZ γ ≫ (HnFunctorZ 1).map (TopCat.ofHom f) =
      loopClassMapZ (γ.map f.continuous) := by
  change (loopCycleZ γ ≫ (chainComplexZ X).homologyπ 1) ≫
    HomologicalComplex.homologyMap (chainMapZ f) 1 =
      loopCycleZ (γ.map f.continuous) ≫ (chainComplexZ Y).homologyπ 1
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    loopCycleZ_map]

/-- Evaluation at the literal integer coefficient 1 preserves the loop class. -/
@[simp] theorem loopClassZ_map (f : C(X, Y)) {x : X} (γ : Path x x) :
    ((HnFunctorZ 1).map (TopCat.ofHom f)).hom (loopClassZ γ) =
      loopClassZ (γ.map f.continuous) := by
  exact congrArg (fun k : integerCoefficient.{u} ⟶ HnObjectZ 1 Y =>
    k.hom (ULift.up (1 : ℤ))) (loopClassMapZ_map f γ)

/-- An actual homotopy induces equality on actual integral homology in every degree. -/
theorem Hn_map_eq_of_homotopy (n : ℕ) {f g : C(X, Y)}
    (H : ContinuousMap.Homotopy f g) :
    (HnFunctorZ n).map (TopCat.ofHom f) = (HnFunctorZ n).map (TopCat.ofHom g) := by
  change HomologicalComplex.homologyMap
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj integerCoefficient).map
        (TopCat.ofHom f)) n =
    HomologicalComplex.homologyMap
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj integerCoefficient).map
        (TopCat.ofHom g)) n
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (C := ModuleCat.{u} ℤ) (X := TopCat.of X) (Y := TopCat.of Y)
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H integerCoefficient n

/-- Homotopic actual maps induce equal integral homology morphisms. -/
theorem Hn_map_eq_of_homotopic (n : ℕ) {f g : C(X, Y)} (h : f.Homotopic g) :
    (HnFunctorZ n).map (TopCat.ofHom f) = (HnFunctorZ n).map (TopCat.ofHom g) :=
  Hn_map_eq_of_homotopy n h.some

/-- Actual inverse maps and their homotopies induce a categorical integral Hₙ isomorphism. -/
def homotopyEquivHnZIso (n : ℕ) (e : ContinuousMap.HomotopyEquiv X Y) :
    HnObjectZ n X ≅ HnObjectZ n Y where
  hom := (HnFunctorZ n).map (TopCat.ofHom e.toFun)
  inv := (HnFunctorZ n).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← (HnFunctorZ n).map_comp]
    exact (Hn_map_eq_of_homotopic n e.left_inv).trans
      ((HnFunctorZ n).map_id (TopCat.of X))
  inv_hom_id := by
    rw [← (HnFunctorZ n).map_comp]
    exact (Hn_map_eq_of_homotopic n e.right_inv).trans
      ((HnFunctorZ n).map_id (TopCat.of Y))

/-- The integral Hₙ linear equivalence is induced by the actual homotopy equivalence. -/
def homotopyEquivHnZLinearEquiv (n : ℕ) (e : ContinuousMap.HomotopyEquiv X Y) :
    HnZ n X ≃ₗ[ℤ] HnZ n Y :=
  (homotopyEquivHnZIso n e).toLinearEquiv


end KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
