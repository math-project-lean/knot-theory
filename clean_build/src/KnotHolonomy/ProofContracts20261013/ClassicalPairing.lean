import KnotHolonomy.ProofContracts20261013.ClassicalGauss
import KnotHolonomy.Handoff20261011.IntegralHurewiczPhysicalBasis
import KnotHolonomy.Handoff20261011.IntegralHurewiczTorusBoundaryLoop
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Task 03.03. The bilinear extension of the actual four Gauss values is a
concrete candidate. `ActualPairingRealizationGoal`, not the definition of that
extension, asserts its geometric meaning on ALL loops and allowed offsets.
No realization, desired degree, or arbitrary proposition is an input field. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory Set
namespace KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open IntegralSingularLoopClass IntegralHurewiczPhysicalBasis
open IntegralHurewiczSphereEquator IntegralTorusGaussCycle
open TargetLinkingGaussMap

/-- Actual integral singular H1 of the same physical surface. -/
abbrev TargetSurfaceH1Z (m : ℕ) (hm : 0 < m) := H1Z (PositiveCarrier m hm)

/-- A concrete bilinear extension; geometric realization is NOT automatic. -/
def gaussBilinearForm (m : ℕ) (hm : 0 < m) :
    TargetSurfaceH1Z m hm →ₗ[ℤ] TargetSurfaceH1Z m hm →ₗ[ℤ] ℤ :=
  Matrix.toBilin (targetCarrierIntegralBasis m hm) (actualGaussMatrixZ m hm)

/-- Raw negative time is exactly the existing positive target push-off convention.
The first clock belongs to the pushed loop; the second to the base loop. -/
def loopGaussDifference (m : ℕ) (hm : 0 < m)
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε : ℝ)
    (q : Torus) : TargetLinkingGaussMap.E3 :=
  r3ToE3 ((closedLoopMap β q.2 : PositiveCarrier m hm) : Space) -
    r3ToE3 (TargetSeifertPairing.rawNormalOffset m hm (-ε) (closedLoopMap α q.1))

/-- Fixed-coordinate degree of a genuine map on the original B-minus-A class. -/
def gaussCoordinate (G : C(Torus, Sphere2)) : ℤ :=
  sphere2EquatorCoordinatesZ
    (((HnFunctorZ 2).map (TopCat.ofHom G)).hom torus2ClassZ)

/-- This equality fixes the entire map; G is not an arbitrary degree certificate. -/
def IsActualLoopGaussMap (m : ℕ) (hm : 0 < m)
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b)
    (ε : ℝ) (G : C(Torus, Sphere2)) : Prop :=
  ∀ q : Torus, (G q : TargetLinkingGaussMap.E3) =
    ‖loopGaussDifference m hm α β ε q‖⁻¹ • loopGaussDifference m hm α β ε q

/-- Existence is part of the OUTPUT, so the map equality cannot make this
statement vacuous. The equality for every loop and every allowed offset gives
representative and offset independence and the actual bilinear realization. -/
def ActualPairingRealizationGoal : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), 2 ≤ m →
    ∀ (a b : PositiveCarrier m hm) (α : Path a a) (β : Path b b)
      (ε : ℝ), ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) →
      ∃ G : C(Torus, Sphere2), IsActualLoopGaussMap m hm α β ε G ∧
        gaussBilinearForm m hm (loopClassZ α) (loopClassZ β) = gaussCoordinate G

/-- Explicit basis interface; it does not replace the all-loop realization. -/
def PairingBasisValuesGoal : Prop :=
  ∀ (m : ℕ) (hm : 0 < m) (i j : Fin 2),
    gaussBilinearForm m hm (targetCarrierIntegralBasis m hm i)
      (targetCarrierIntegralBasis m hm j) = actualGaussMatrixZ m hm i j

open IntegralHurewiczTorusLocalCycle IntegralHurewiczTorusBoundaryLoop
open IntegralHurewiczCircle

/-- The literal ordered x+iy vector from the interior point of the square. -/
def squareRadialVector (p : SquareZ) (q : ({p}ᶜ : Set SquareZ)) : ℂ :=
  (((q.1.1 : ℝ) - (p.1 : ℝ) : ℝ) : ℂ) +
    Complex.I * (((q.1.2 : ℝ) - (p.2 : ℝ) : ℝ) : ℂ)

/-- Independent positive winding test of the lower/right/upper/left boundary.
The prescribed normalized radial map and circle's existing positive generator
fix the sign independently of the torus cycle being tested. Existing connecting
and excision maps transport this test to the localized B-minus-A class. -/
def SquareBoundaryPositiveWindingGoal : Prop :=
  ∀ (p : SquareZ) (hp : squareInteriorZ p),
    ∃ ρ : C(({p}ᶜ : Set SquareZ), Circle),
      (∀ q, (ρ q : ℂ) = ‖squareRadialVector p q‖⁻¹ • squareRadialVector p q) ∧
      circleH1CoordinatesZ
        (loopClassZ ((squareBoundaryLoopZ p hp).map ρ.continuous)) = 1

/-- Whole 03.03 geometric contract. Local/chart transport still belongs to the
proof of the linking interpretation, not to an assumed generic degree field. -/
def ActualSeifertPairingGoal : Prop :=
  SquareBoundaryPositiveWindingGoal ∧ ActualPairingRealizationGoal ∧ PairingBasisValuesGoal

end KnotHolonomy.ProofContracts20261013.Classical
