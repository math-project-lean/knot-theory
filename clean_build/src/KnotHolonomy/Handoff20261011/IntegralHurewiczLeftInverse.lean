import KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
import KnotHolonomy.Topology.SingularPathOpcycles

/-!
# Actual normalized integral Hurewicz left inverse

Actual endpoint paths are chosen from path connectedness, with the basepoint
chosen literally as the constant path. Genuine loop evaluation and closed-edge
cancellation give a left inverse on the actual integral abelianized loop module.
The forward map is the unchanged actual ULift Z singular homology map.

The arbitrary-chain right inverse, bijectivity and primitive bases are separate.
Only coefficient-independent path/groupoid/decoder geometry is reused from the
rational providers; H1Q and scalar restriction do not define any integer object.
-/
noncomputable section
open CategoryTheory Convexity
open scoped Simplicial Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
namespace KnotHolonomy.Handoff20261011.IntegralHurewiczLeftInverse
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularTrianglePi1
open KnotHolonomy.Topology.RationalHurewicz
open KnotHolonomy.Topology.SingularPathOpcycles
open IntegralSingularLoopClass IntegralHurewiczBackward
variable {X : Type u} [TopologicalSpace X]

/-- Actual endpoint paths, choosing the constant path literally at the basepoint. -/
def endpointPathsZ [PathConnectedSpace X] (x y : X) : Path x y := by
  classical
  exact if h : y = x then (Path.refl x).cast rfl h else PathConnectedSpace.somePath x y

/-- The actual chosen anchor path is the constant path, without a normalization input. -/
@[simp] theorem endpointPathsZ_self [PathConnectedSpace X] (x : X) :
    endpointPathsZ x x = Path.refl x := by
  classical
  simp [endpointPathsZ]

/-- The actual integer-linear forward map of the frozen abelianized loop-class homomorphism.
The codomain retains the actual `ModuleCat` scalar structure of `H1Z X`.
`toAdditiveLeft` removes only the multiplicative type tag; `map_intCast_smul`
proves linearity for that actual module structure. -/
def forwardAbelianZ (x : X) : AbelianLoopModuleZ x →ₗ[ℤ] H1Z X where
  toFun := (abelianizedLoopClassZ x).toAdditiveLeft
  map_add' := (abelianizedLoopClassZ x).toAdditiveLeft.map_add
  map_smul' n a := by
    simpa using map_intCast_smul (abelianizedLoopClassZ x).toAdditiveLeft ℤ ℤ n a

/-- Actual positive integer coefficient normalization on a literal loop generator. -/
@[simp] theorem forwardAbelianZ_loop (x : X) (γ : Path x x) :
    forwardAbelianZ x
      (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧))) = loopClassZ γ := rfl

/-- Actual integer backward evaluation on a genuine loop, before choosing normalized paths. -/
theorem inverseH1Z_loopClass {x : X} (η : ∀ y : X, Path x y) (γ : Path x x) :
    inverseH1Z η (loopClassZ γ) =
      Additive.ofMul (Abelianization.of (closePathClass η γ)) := by
  have h : loopClassMapZ γ ≫ inverseH1MapZ η = edgeAbelianMapZ η (pathSimplex γ) := by
    rw [loopClassMapZ, Category.assoc, homologyπ_inverseH1MapZ, ← Category.assoc,
      loopCycleZ_iCycles, pathChainZ, inverseChainZ_ι]
  have hv := congrArg (fun f : integerCoefficient.{u} ⟶ AbelianLoopObjectZ x ↦
    f.hom (ULift.up (1 : ℤ))) h
  change inverseH1Z η (loopClassZ γ) =
    (edgeAbelianMapZ η (pathSimplex γ)).hom (ULift.up (1 : ℤ)) at hv
  rw [edgeAbelianMapZ_apply, decodedSimplex_pathSimplex] at hv
  simpa [closedEdgeAbelian, closedEdgeClass_path] using hv

/-- The actual normalized backward map into integral abelianized pi1. -/
def backwardAbelianZ [PathConnectedSpace X] (x : X) : H1Z X →ₗ[ℤ] AbelianLoopModuleZ x :=
  inverseH1Z (endpointPathsZ x)

/-- Genuine closed-edge cancellation with the constructed constant anchor path. -/
@[simp] theorem backwardAbelianZ_loop [PathConnectedSpace X] (x : X) (γ : Path x x) :
    backwardAbelianZ x (loopClassZ γ) =
      Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧)) := by
  change inverseH1Z (endpointPathsZ x) (loopClassZ γ) = _
  rw [inverseH1Z_loopClass, closePathClass_loop (endpointPathsZ x) (endpointPathsZ_self x)]

/-- The actual module-side inverse law, by abelianization and based-path quotient induction. -/
theorem backward_forwardAbelianZ [PathConnectedSpace X] (x : X) (a : AbelianLoopModuleZ x) :
    backwardAbelianZ x (forwardAbelianZ x a) = a := by
  change backwardAbelianZ x (forwardAbelianZ x (Additive.ofMul (Additive.toMul a))) =
    Additive.ofMul (Additive.toMul a)
  refine QuotientGroup.induction_on (Additive.toMul a) ?_
  intro p
  refine Quotient.inductionOn p ?_
  intro γ
  change backwardAbelianZ x (forwardAbelianZ x
    (Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧)))) =
    Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧))
  rw [forwardAbelianZ_loop, backwardAbelianZ_loop]

/-- The proved left inverse property, without assuming any inverse law. -/
theorem leftInverse [PathConnectedSpace X] (x : X) :
    Function.LeftInverse (backwardAbelianZ x) (forwardAbelianZ x) :=
  backward_forwardAbelianZ x

/-- Exact left inverse of the original frozen abelianizedLoopClassZ, with only type tags changed. -/
theorem backward_abelianizedLoopClassZ [PathConnectedSpace X] (x : X)
    (a : Abelianization (FundamentalGroup X x)) :
    backwardAbelianZ x (Multiplicative.toAdd (abelianizedLoopClassZ x a)) = Additive.ofMul a :=
  backward_forwardAbelianZ x (Additive.ofMul a)

end KnotHolonomy.Handoff20261011.IntegralHurewiczLeftInverse
