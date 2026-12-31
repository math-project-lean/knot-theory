import KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
import KnotHolonomy.Topology.RationalHurewicz

/-!
# Actual integral closed-edge chain map and H1 backward descent

The codomain is the actual integral abelianized fundamental group. Each genuine
singular edge is closed with actual endpoint paths, and each integer coefficient
is sent to its integer multiple of that closed edge. Genuine triangle boundaries
are annihilated before descending through actual opcycles and homology.

No inverse law, primitive basis, degree or linking value is assumed or proved in
this leaf. The rational namespace supplies only coefficient-independent simplex
decoding and triangle geometry; H1Z is the unchanged actual ULift Z complex.
-/
noncomputable section
open CategoryTheory Convexity
open scoped Simplicial Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
namespace KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularTrianglePi1
open KnotHolonomy.Topology.RationalHurewicz
open IntegralSingularLoopClass
variable {X : Type u} [TopologicalSpace X]

/-- The actual integral abelianized based-loop module, without an H1 identification. -/
abbrev AbelianLoopModuleZ (x : X) := Additive (Abelianization (FundamentalGroup X x))

/-- The actual integral based-loop module as an object in the space universe. -/
abbrev AbelianLoopObjectZ (x : X) : ModuleCat.{u} ℤ := ModuleCat.of ℤ (AbelianLoopModuleZ x)

/-- The actual coefficient summand map of a singular edge closed by actual endpoint paths. -/
def edgeAbelianMapZ {x : X} (η : ∀ y : X, Path x y) (s : (singularSet X) _⦋1⦌) :
    integerCoefficient.{u} ⟶ AbelianLoopObjectZ x :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton ℤ (AbelianLoopModuleZ x)
    (closedEdgeAbelian η (decodedSimplex s))).comp integerCoefficientLinearEquiv.toLinearMap)

@[simp] theorem edgeAbelianMapZ_apply {x : X} (η : ∀ y : X, Path x y)
    (s : (singularSet X) _⦋1⦌) (v : integerCoefficient.{u}) :
    (edgeAbelianMapZ η s).hom v = v.down • closedEdgeAbelian η (decodedSimplex s) := rfl

/-- A concrete linear map on all genuine singular 1-chains, with actual integer values. -/
def inverseChainZ {x : X} (η : ∀ y : X, Path x y) :
    (chainComplexZ X).X 1 ⟶ AbelianLoopObjectZ x :=
  Limits.Sigma.desc (edgeAbelianMapZ η)

@[simp] theorem inverseChainZ_ι {x : X} (η : ∀ y : X, Path x y)
    (s : (singularSet X) _⦋1⦌) :
    (singularSet X).ιChainComplex s ≫ inverseChainZ η = edgeAbelianMapZ η s := by
  apply Limits.Sigma.ι_comp_desc

/-- Actual affine-face geometry annihilates every singular triangle's integer boundary. -/
theorem edgeAbelianMapZ_triangle_boundary {x : X} (η : ∀ y : X, Path x y)
    (σ : C(Triangle, X)) :
    edgeAbelianMapZ η (singularSimplex (σ.comp (faceMap 0))) -
      edgeAbelianMapZ η (singularSimplex (σ.comp (faceMap 1))) +
        edgeAbelianMapZ η (singularSimplex (σ.comp (faceMap 2))) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change v.down • closedEdgeAbelian η (σ.comp (faceMap 0)) -
      v.down • closedEdgeAbelian η (σ.comp (faceMap 1)) +
        v.down • closedEdgeAbelian η (σ.comp (faceMap 2)) = 0
  rw [← smul_sub, ← smul_add, closedTriangle_abelian_boundary]
  simp

/-- The genuine C2-to-C1 differential is annihilated by actual coproduct extensionality. -/
theorem inverseChainZ_boundary {x : X} (η : ∀ y : X, Path x y) :
    (chainComplexZ X).d 2 1 ≫ inverseChainZ η = 0 := by
  apply (singularSet X).chainComplex_hom_ext
  intro s
  rw [← singularSimplex_decodedSimplex s]
  rw [← Category.assoc, SSet.ιChainComplex_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, inverseChainZ_ι,
    singularSimplex_face]
  simpa [Fin.sum_univ_succ, sub_eq_add_neg, add_assoc] using
    edgeAbelianMapZ_triangle_boundary η (decodedSimplex s)

/-- Descend the actual integer chain map through opcycles and restrict to actual H1Z. -/
def inverseH1MapZ {x : X} (η : ∀ y : X, Path x y) : H1ZObject X ⟶ AbelianLoopObjectZ x :=
  (chainComplexZ X).homologyι 1 ≫
    (chainComplexZ X).descOpcycles (inverseChainZ η) 2 (by simp) (inverseChainZ_boundary η)

/-- The actual H1Z-to-integral-loop-module linear map, with inverse laws still separate. -/
def inverseH1Z {x : X} (η : ∀ y : X, Path x y) : H1Z X →ₗ[ℤ] AbelianLoopModuleZ x :=
  (inverseH1MapZ η).hom

/-- Actual normalization on cycles for the descended integer homology map. -/
theorem homologyπ_inverseH1MapZ {x : X} (η : ∀ y : X, Path x y) :
    (chainComplexZ X).homologyπ 1 ≫ inverseH1MapZ η =
      (chainComplexZ X).iCycles 1 ≫ inverseChainZ η := by
  rw [inverseH1MapZ, ← Category.assoc, HomologicalComplex.homology_π_ι, Category.assoc,
    HomologicalComplex.p_descOpcycles]

end KnotHolonomy.Handoff20261011.IntegralHurewiczBackward

