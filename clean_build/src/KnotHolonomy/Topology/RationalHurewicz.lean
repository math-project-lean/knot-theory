import KnotHolonomy.Topology.SingularLoopClass
import KnotHolonomy.Topology.SingularTrianglePi1
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Actual rational tensor extension of the singular loop class

The codomain is the unchanged actual singular H1Q functor. This file starts
with the genuine forward linear map; an equivalence needs proved inverse laws.
-/
noncomputable section
open CategoryTheory Convexity
open scoped Simplicial Topology TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u
namespace KnotHolonomy.Topology.RationalHurewicz
open Geometry.SurfaceHomology SingularLoopClass
variable {X : Type u} [TopologicalSpace X]

/-- The actual integral abelianized based-loop module, without an H1 identification. -/
abbrev AbelianLoopModule (x : X) := Additive (Abelianization (FundamentalGroup X x))

/-- The actual abelianized loop-class map in additive notation. -/
def additiveLoopClass (x : X) : AbelianLoopModule x →+ H1Q X :=
  (abelianizedLoopClass x).toAdditive

/-- The canonical actual Z-linear version of the loop-class homomorphism. -/
def integralLoopClass (x : X) : AbelianLoopModule x →ₗ[ℤ] H1Q X :=
  (additiveLoopClass x).toIntLinearMap

/-- The actual rational tensor extension into actual first singular homology. -/
def forwardTensor (x : X) : (ℚ ⊗[ℤ] AbelianLoopModule x) →ₗ[ℚ] H1Q X :=
  (integralLoopClass x).liftBaseChange ℚ

@[simp] theorem forwardTensor_tmul (x : X) (q : ℚ) (a : AbelianLoopModule x) :
    forwardTensor x (q ⊗ₜ[ℤ] a) = q • additiveLoopClass x a := by
  apply LinearMap.liftBaseChange_tmul

/-- The actual coefficient/generator normalization on a literal based loop. -/
@[simp] theorem forwardTensor_loop (x : X) (q : ℚ) (γ : Path x x) :
    forwardTensor x (q ⊗ₜ[ℤ]
      Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧))) = q • loopClass γ := by
  rw [forwardTensor_tmul]
  rfl


open SingularTrianglePi1

/-- The actual rational tensor module as a ModuleCat object in the space universe. -/
abbrev TensorObject (x : X) : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ℚ ⊗[ℤ] AbelianLoopModule x)

/-- Decode the actual singular simplicial-set simplex into its actual continuous map. -/
def decodedSimplex {n : ℕ} (s : (singularSet X) _⦋n⦌) : C(StdSimplex ℝ (Fin (n + 1)), X) :=
  TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) s

@[simp] theorem decodedSimplex_singularSimplex {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    decodedSimplex (singularSimplex σ) = σ :=
  (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).apply_symm_apply σ

@[simp] theorem singularSimplex_decodedSimplex {n : ℕ} (s : (singularSet X) _⦋n⦌) :
    singularSimplex (decodedSimplex s) = s :=
  (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm_apply_apply s

/-- The actual rational coefficient summand map of a singular edge closed by chosen endpoint paths. -/
def edgeTensorMap {x : X} (η : ∀ y : X, Path x y) (s : (singularSet X) _⦋1⦌) :
    rationalCoefficient.{u} ⟶ TensorObject x :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton ℚ (ℚ ⊗[ℤ] AbelianLoopModule x)
    ((1 : ℚ) ⊗ₜ[ℤ] closedEdgeAbelian η (decodedSimplex s))).comp rationalCoefficientLinearEquiv.toLinearMap)

@[simp] theorem edgeTensorMap_apply {x : X} (η : ∀ y : X, Path x y)
    (s : (singularSet X) _⦋1⦌) (v : rationalCoefficient.{u}) :
    (edgeTensorMap η s).hom v = v.down • ((1 : ℚ) ⊗ₜ[ℤ] closedEdgeAbelian η (decodedSimplex s)) := rfl

/-- A concrete actual linear map from all degree-one singular chains to the rational loop tensor. -/
def inverseChain {x : X} (η : ∀ y : X, Path x y) : (chainComplexQ X).X 1 ⟶ TensorObject x :=
  Limits.Sigma.desc (edgeTensorMap η)

@[simp, reassoc] theorem inverseChain_ι {x : X} (η : ∀ y : X, Path x y) (s : (singularSet X) _⦋1⦌) :
    (singularSet X).ιChainComplex s ≫ inverseChain η = edgeTensorMap η s := by
  apply Limits.Sigma.ι_comp_desc

/-- The genuine affine-face relation annihilates every singular triangle's boundary summands. -/
theorem edgeTensorMap_triangle_boundary {x : X} (η : ∀ y : X, Path x y) (σ : C(Triangle, X)) :
    edgeTensorMap η (singularSimplex (σ.comp (faceMap 0))) -
      edgeTensorMap η (singularSimplex (σ.comp (faceMap 1))) +
        edgeTensorMap η (singularSimplex (σ.comp (faceMap 2))) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change v.down • ((1 : ℚ) ⊗ₜ[ℤ] closedEdgeAbelian η (σ.comp (faceMap 0))) -
      v.down • ((1 : ℚ) ⊗ₜ[ℤ] closedEdgeAbelian η (σ.comp (faceMap 1))) +
        v.down • ((1 : ℚ) ⊗ₜ[ℤ] closedEdgeAbelian η (σ.comp (faceMap 2))) = 0
  rw [← smul_sub, ← smul_add, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_add,
    closedTriangle_abelian_boundary]
  simp

/-- The actual singular differential C2→C1 is annihilated, by actual coproduct extensionality. -/
theorem inverseChain_boundary {x : X} (η : ∀ y : X, Path x y) :
    (chainComplexQ X).d 2 1 ≫ inverseChain η = 0 := by
  apply (singularSet X).chainComplex_hom_ext
  intro s
  rw [← singularSimplex_decodedSimplex s]
  rw [← Category.assoc, SSet.ιChainComplex_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, inverseChain_ι, singularSimplex_face]
  simpa [Fin.sum_univ_succ, sub_eq_add_neg, add_assoc] using
    edgeTensorMap_triangle_boundary η (decodedSimplex s)

/-- Descend the actual chain map via actual opcycles, and restrict to the actual H1 object. -/
def inverseH1Map {x : X} (η : ∀ y : X, Path x y) : H1Object X ⟶ TensorObject x :=
  (chainComplexQ X).homologyι 1 ≫
    (chainComplexQ X).descOpcycles (inverseChain η) 2 (by simp) (inverseChain_boundary η)

/-- The actual H1→tensor linear map, before any inverse laws have been proved. -/
def inverseH1 {x : X} (η : ∀ y : X, Path x y) : H1Q X →ₗ[ℚ] (ℚ ⊗[ℤ] AbelianLoopModule x) :=
  (inverseH1Map η).hom

/-- Actual normalization on cycles for the descended homology map. -/
theorem homologyπ_inverseH1Map {x : X} (η : ∀ y : X, Path x y) :
    (chainComplexQ X).homologyπ 1 ≫ inverseH1Map η =
      (chainComplexQ X).iCycles 1 ≫ inverseChain η := by
  rw [inverseH1Map, ← Category.assoc, HomologicalComplex.homology_π_ι, Category.assoc,
    HomologicalComplex.p_descOpcycles]


/-- Actual chosen endpoint paths for a path-connected space, normalized literally at the basepoint. -/
def selectedEndpointPaths [PathConnectedSpace X] (x y : X) : Path x y := by
  classical
  exact if h : y = x then (Path.refl x).cast rfl h else PathConnectedSpace.somePath x y

@[simp] theorem selectedEndpointPaths_self [PathConnectedSpace X] (x : X) :
    selectedEndpointPaths x x = Path.refl x := by
  classical
  simp [selectedEndpointPaths]

/-- The concrete backward rational linear map using actual chosen endpoint paths.
Both inverse identities remain separate proof obligations. -/
def backwardTensor [PathConnectedSpace X] (x : X) : H1Q X →ₗ[ℚ] (ℚ ⊗[ℤ] AbelianLoopModule x) :=
  inverseH1 (selectedEndpointPaths x)

end KnotHolonomy.Topology.RationalHurewicz



