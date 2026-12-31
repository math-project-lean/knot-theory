import KnotHolonomy.FullContracts20261013.IntegralTopology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexMaps
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Cycles
import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereOutwardAtlas
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalOrientationCoefficients
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalProperSmoothEmbedding

/-!
Actual integral topology and intersection output for the fixed compact blow-up.
Every chain below belongs to the pinned original singular chain complex.
Fundamental cycles are constrained by explicit positively triangulated local
cubes. The pairing is constrained by an explicit Alexander--Whitney cap and
cochain evaluation. No arbitrary form with a prescribed negative matrix is
accepted as an input. All existence, duality, basis and numerical claims occur
in the unproved Output proposition.
-/
noncomputable section
open Set Function Manifold Module
open scoped Topology ContDiff Manifold BigOperators Classical
set_option autoImplicit false

namespace KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology

universe u

abbrev Chain (n : ℕ) (X : Type u) [TopologicalSpace X] :=
  (integralSingularChains X).X n

/-- Integer-valued linear functionals on the same actual chains. -/
abbrev Cochain (n : ℕ) (X : Type u) [TopologicalSpace X] := Chain n X →ₗ[ℤ] ℤ

/-- Membership in the actual subspace-chain image. -/
def SupportedIn {X : Type u} [TopologicalSpace X] (n : ℕ) (A : Set X)
    (c : Chain n X) : Prop :=
  c ∈ LinearMap.range ((integralSingularChainMap (singularSubspaceInclusion A)).f n).hom

/-- Equality of relative chain classes up to an actual next boundary. -/
def HomologousModulo {X : Type u} [TopologicalSpace X] (n : ℕ) (A : Set X)
    (c e : Chain n X) : Prop :=
  ∃ b : Chain (n + 1) X,
    SupportedIn n A (c - e - (integralSingularChains X).d (n + 1) n b)

/-- Actual cycle representation of the pinned degree-two singular homology. -/
def RepresentsH2 {X : Type u} [TopologicalSpace X] (c : Chain 2 X)
    (h : integralSingularHomology 2 X) : Prop :=
  ∃ hc : (integralSingularChains X).d 2 1 c = 0,
    integralSingularHomologyCycleEquiv 1 X h =
      Submodule.Quotient.mk (⟨c, hc⟩ : integralSingularCycles 1 X)

/-- The standard oriented cube triangulation uses successive coordinate steps. -/
def cubeVertex (n : ℕ) (π : Equiv.Perm (Fin n)) (j : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => if (π.symm i).val < j.val then 1 else -1)

def cubeSimplexValue (n : ℕ) (π : Equiv.Perm (Fin n))
    (t : Convexity.StdSimplex ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  ∑ j, t.weights j • cubeVertex n π j

/-- The coefficient of each simplex is its coordinate permutation sign. -/
def cubeChain {X : Type u} [TopologicalSpace X] (n : ℕ)
    (g : Equiv.Perm (Fin n) → C(Convexity.StdSimplex ℝ (Fin (n + 1)), X)) : Chain n X := by
  classical
  exact ∑ π, ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
    integralSimplexChain n ((integralSingularSimplexEquiv n X).symm (g π))

/-- The actual north/south complex parametrizations of the literal round sphere. -/
def sphereComplexChartValue (south : Bool) (a : ℂ) : BlowupSphere :=
  if south then southSphere a else northSphere a

/-- Explicit singular-homology comparison with the same positively oriented
complex charts used by the existing local exceptional intersection calculation.
The analytic frame determinants are already +4 at both poles, but this chain
comparison remains an output obligation rather than a silently assumed bridge. -/
def SphereComplexOrientationGoal : Prop :=
  ∃ z : Chain 2 BlowupSphere,
    RepresentsH2 z
      KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator.sphere2EquatorGeneratorZ ∧
    ∀ (south : Bool) (a : ℂ),
      ∃ (r : ℝ)
        (g : Equiv.Perm (Fin 2) → C(Convexity.StdSimplex ℝ (Fin 3), BlowupSphere)),
        0 < r ∧
        (∀ π t, g π t = sphereComplexChartValue south
          (a + (r : ℂ) * ((cubeSimplexValue 2 π t 0 : ℂ) +
            (cubeSimplexValue 2 π t 1 : ℂ) * Complex.I))) ∧
        HomologousModulo 2 ({sphereComplexChartValue south a}ᶜ : Set BlowupSphere)
          z (cubeChain 2 g)

/-- A real relative fundamental cycle is not used: this is an integral chain
with its literal boundary in the actual manifold boundary. Its local image is
normalized by the original smooth atlas orientation coefficient. -/
def AmbientFundamentalCycle {K : Representative} (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) : Prop :=
  SupportedIn 3 ((𝓡∂ 4).boundary (GlobalBlowup d))
      ((integralSingularChains (GlobalBlowup d)).d 4 3 z) ∧
  ∀ q : GlobalBlowup d, (𝓡∂ 4).IsInteriorPoint q →
    ∃ (a : GlobalBlowupPieces d) (r : ℝ)
      (g : Equiv.Perm (Fin 4) → C(Convexity.StdSimplex ℝ (Fin 5), GlobalBlowup d)),
      q ∈ (globalPieceChart d a).source ∧ 0 < r ∧
      (∀ π t,
        ((globalPieceChart d a).extend (𝓡∂ 4)) q + r • cubeSimplexValue 4 π t ∈
          ((globalPieceChart d a).extend (𝓡∂ 4)).target) ∧
      (∀ π t, g π t = ((globalPieceChart d a).extend (𝓡∂ 4)).symm
        (((globalPieceChart d a).extend (𝓡∂ 4)) q + r • cubeSimplexValue 4 π t)) ∧
      HomologousModulo 4 ({q}ᶜ : Set (GlobalBlowup d)) z
        ((if 0 < globalOrientationCoefficient d a
            (((globalPieceChart d a).extend (𝓡∂ 4)) q) then (1 : ℤ) else -1) • cubeChain 4 g)

/-- The actual annulus inherits the fixed positive orientation of the original E2.
All local square simplices have literal source coordinates p + r*v. -/
def SourceFundamentalCycle {K : Representative} (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d)) : Prop :=
  SupportedIn 1 ((𝓡∂ 2).boundary (PuncturedSource d))
      ((integralSingularChains (PuncturedSource d)).d 2 1 z) ∧
  ∀ p : PuncturedSource d, (𝓡∂ 2).IsInteriorPoint p →
    ∃ (r : ℝ)
      (g : Equiv.Perm (Fin 2) → C(Convexity.StdSimplex ℝ (Fin 3), PuncturedSource d)),
      0 < r ∧
      (∀ π t, (g π t : E2) = (p : E2) + r • cubeSimplexValue 2 π t) ∧
      HomologousModulo 2 ({p}ᶜ : Set (PuncturedSource d)) z (cubeChain 2 g)

/-- Restriction to the front or back two-face of a four-simplex, with vertices
(0,1,2) or (2,3,4), respectively. -/
def faceTwoOfFour {X : Type u} [TopologicalSpace X] (back : Bool)
    (σ : integralSingularSimplex 4 X) : integralSingularSimplex 2 X :=
  (integralSingularSimplexEquiv 2 X).symm
    ((integralSingularSimplexEquiv 4 X σ).comp
      ⟨Convexity.StdSimplex.map (fun i : Fin 3 =>
          if back then (⟨i.val + 2, by omega⟩ : Fin 5) else ⟨i.val, by omega⟩),
        Convexity.StdSimplex.continuous_map ℝ _⟩)

/-- The literal Alexander--Whitney front-cochain/back-chain formula in degrees2,4.
Descent to homology and duality are obligations of the output, not axioms here. -/
def capTwoFour (X : Type u) [TopologicalSpace X] (φ : Cochain 2 X) :
    Chain 4 X →ₗ[ℤ] Chain 2 X :=
  (integralSingularChainBasis 4 X).constr ℕ (fun σ =>
    φ (integralSimplexChain 2 (faceTwoOfFour false σ)) •
      integralSimplexChain 2 (faceTwoOfFour true σ))

def RelativeCochain {X : Type u} [TopologicalSpace X] (n : ℕ)
    (A : Set X) (φ : Cochain n X) : Prop :=
  ∀ c, SupportedIn n A c → φ c = 0

def RelativeCocycleTwo {X : Type u} [TopologicalSpace X]
    (A : Set X) (φ : Cochain 2 X) : Prop :=
  RelativeCochain 2 A φ ∧
    ∀ b : Chain 3 X, φ ((integralSingularChains X).d 3 2 b) = 0

/-- Full degree-two Poincare--Lefschetz obligation for the actual fundamental
chain and actual relative cochains, including the kernel/boundary condition. -/
def PoincareDualityCondition {K : Representative} (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) : Prop :=
  (∀ φ : Cochain 2 (GlobalBlowup d),
    RelativeCocycleTwo ((𝓡∂ 4).boundary (GlobalBlowup d)) φ →
    (integralSingularChains (GlobalBlowup d)).d 2 1 (capTwoFour (GlobalBlowup d) φ z) = 0) ∧
  (∀ h : integralSingularHomology 2 (GlobalBlowup d),
    ∃ φ : Cochain 2 (GlobalBlowup d),
      RelativeCocycleTwo ((𝓡∂ 4).boundary (GlobalBlowup d)) φ ∧
      RepresentsH2 (capTwoFour (GlobalBlowup d) φ z) h) ∧
  (∀ φ : Cochain 2 (GlobalBlowup d),
    RelativeCocycleTwo ((𝓡∂ 4).boundary (GlobalBlowup d)) φ →
    (RepresentsH2 (capTwoFour (GlobalBlowup d) φ z) 0 ↔
      ∃ ψ : Cochain 1 (GlobalBlowup d),
        RelativeCochain 1 ((𝓡∂ 4).boundary (GlobalBlowup d)) ψ ∧
        ∀ c : Chain 2 (GlobalBlowup d),
          φ c = ψ ((integralSingularChains (GlobalBlowup d)).d 2 1 c)))

abbrev IntersectionForm {K : Representative} (d : ImmersedDisk K) :=
  integralSingularHomology 2 (GlobalBlowup d) →ₗ[ℤ]
    integralSingularHomology 2 (GlobalBlowup d) →ₗ[ℤ] ℤ

/-- Characterization by the actual cap dual and actual cocycle/cycle evaluation. -/
def RealizesIntersection {K : Representative} (d : ImmersedDisk K)
    (z : Chain 4 (GlobalBlowup d)) (Q : IntersectionForm d) : Prop :=
  PoincareDualityCondition d z ∧
  ∀ (φ : Cochain 2 (GlobalBlowup d)) (h k : integralSingularHomology 2 (GlobalBlowup d))
    (c : Chain 2 (GlobalBlowup d)),
    RelativeCocycleTwo ((𝓡∂ 4).boundary (GlobalBlowup d)) φ →
    RepresentsH2 (capTwoFour (GlobalBlowup d) φ z) h →
    RepresentsH2 c k → Q h k = φ c

/-- The sphere generator is already proved positive in the entire outward atlas.
BlowupSphere and the source Sphere2 of that generator are definitionally equal. -/
def exceptionalClass {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    integralSingularHomology 2 (GlobalBlowup d) :=
  integralSingularHomologyMap 2
    ⟨globalExceptionalMap d y, globalExceptionalMap_continuous d y⟩
    KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator.sphere2EquatorGeneratorZ

def exceptionalCombination {K : Representative} (d : ImmersedDisk K)
    (a : ActualDoublePoint d → ℤ) : integralSingularHomology 2 (GlobalBlowup d) :=
  ∑ y, a y • exceptionalClass d y

/-- A source fundamental chain represents the indicated absolute surface class
through the actual proper-transform chain map and actual boundary quotient. -/
def RepresentsSurfaceClass {K : Representative} (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d))
    (s : integralSingularHomology 2 (GlobalBlowup d)) : Prop :=
  ∃ c : Chain 2 (GlobalBlowup d), RepresentsH2 c s ∧
    HomologousModulo 2 ((𝓡∂ 4).boundary (GlobalBlowup d))
      ((integralSingularChainMap (globalProperTransform d)).f 2 z) c

/-- The real extension in the actual exceptional-class coordinates, once the
separately required basis theorem is proved. It uses Q, not a preset -identity. -/
def realPairing {K : Representative} (d : ImmersedDisk K) (Q : IntersectionForm d)
    (a b : ActualDoublePoint d → ℝ) : ℝ :=
  ∑ y, ∑ z, a y * b z * (Q (exceptionalClass d y) (exceptionalClass d z) : ℝ)

def positiveIndex {K : Representative} (d : ImmersedDisk K) (Q : IntersectionForm d) : ℕ :=
  sSup {n : ℕ | ∃ V : Submodule ℝ (ActualDoublePoint d → ℝ),
    Module.finrank ℝ V = n ∧ ∀ x : V, x ≠ 0 → 0 < realPairing d Q x.val x.val}

def negativeIndex {K : Representative} (d : ImmersedDisk K) (Q : IntersectionForm d) : ℕ :=
  sSup {n : ℕ | ∃ V : Submodule ℝ (ActualDoublePoint d → ℝ),
    Module.finrank ℝ V = n ∧ ∀ x : V, x ≠ 0 → realPairing d Q x.val x.val < 0}

def signature {K : Representative} (d : ImmersedDisk K) (Q : IntersectionForm d) : ℤ :=
  (positiveIndex d Q : ℤ) - (negativeIndex d Q : ℤ)

/-- Alternating ranks of actual integral singular homology through ambient dimension4. -/
def eulerCharacteristic {K : Representative} (d : ImmersedDisk K) : ℤ :=
  ∑ n ∈ Finset.range 5, (-1 : ℤ) ^ n *
    (Module.finrank ℤ (integralSingularHomology n (GlobalBlowup d)) : ℤ)

def RemainingHomologySizes {K : Representative} (d : ImmersedDisk K) : Prop :=
  Nonempty ((integralSingularHomology 0 (GlobalBlowup d)) ≃ₗ[ℤ] ℤ) ∧
  Nonempty ((integralSingularHomology 3 (GlobalBlowup d)) ≃ₗ[ℤ] ℤ) ∧
  ∀ n : ℕ, 4 ≤ n → Subsingleton (integralSingularHomology n (GlobalBlowup d))

/-- All obligations are outputs: actual fundamental cycles, PL duality,
actual exceptional basis, intrinsic pairing, surface class, inertia and Euler data.
Connected-sum comparison and cylindrical completion remain separate named suppliers. -/
def Output : Prop :=
  IntegralTopology.BasicIntegralHomologyGoal ∧ SphereComplexOrientationGoal ∧
  ∀ (K : Representative) (d : ImmersedDisk K),
    ∃ (zW : Chain 4 (GlobalBlowup d)) (zS : Chain 2 (PuncturedSource d))
      (Q : IntersectionForm d) (s : integralSingularHomology 2 (GlobalBlowup d)),
      AmbientFundamentalCycle d zW ∧ SourceFundamentalCycle d zS ∧
      RealizesIntersection d zW Q ∧
      Function.Bijective (exceptionalCombination d) ∧
      RepresentsSurfaceClass d zS s ∧
      (∀ y z : ActualDoublePoint d,
        Q (exceptionalClass d y) (exceptionalClass d z) = if y = z then -1 else 0) ∧
      s = exceptionalCombination d
        (fun y => if y.val ∈ positiveDoubleImages d.map then (-2 : ℤ) else 0) ∧
      Q s s = -4 * (positiveDoublePointCount d : ℤ) ∧
      RemainingHomologySizes d ∧
      positiveIndex d Q = 0 ∧ negativeIndex d Q = totalDoublePointCount d ∧
      signature d Q = -(totalDoublePointCount d : ℤ) ∧
      eulerCharacteristic d = (totalDoublePointCount d : ℤ) ∧
      eulerCharacteristic d + signature d Q = 0

end KnotHolonomy.FullContracts20261013.ExceptionalPairing
