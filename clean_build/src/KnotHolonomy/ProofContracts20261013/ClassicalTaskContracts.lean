import KnotHolonomy.ProofContracts20261013.ClassicalPairing
import KnotHolonomy.ProofContracts20261013.ClassicalGenus
import KnotHolonomy.ProofContracts20261013.ClassicalSpectral
import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereOutwardAtlas
import KnotHolonomy.Handoff20261011.IntegralHurewiczGaussParameter
import KnotHolonomy.Handoff20261011.IntegralHurewiczGaussSigns

/-! Numbered, transparent conditional theorem contracts for 03.01--03.06.
`Input` consists only of explicitly identified earlier outputs. A proof of
`Contract` is not a proof of `Output` until actual proofs of `Input` are supplied.
There are no axioms, required theorem fields, arbitrary Prop arguments, or
unbound invariant functions. 03.05/03.06 cover their exact numerical surface
models; the separate actual ASD/reducible-endpoint consumer is NOT frozen here. -/
noncomputable section
set_option autoImplicit false
universe u
namespace KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open IntegralSingularLoopClass IntegralHurewiczPhysicalBasis
open IntegralTorusGaussCycle IntegralHurewiczSphereEquator
open TargetLinkingGaussMap
open Set

namespace Task0301
/-- Existing actual suppliers are reused, not replaced by new certificate inputs. -/
def Input : Prop := True

/-- Main factual supplier statements for the already released actual carriers.
This bundle does not claim the open torus local-positive winding comparison. -/
def Output : Prop :=
  (∀ (m : ℕ) (hm : 0 < m) (i : Fin 2),
    targetCarrierIntegralBasis m hm i = loopClassZ (TargetSeifertPairing.carrierLoop m hm i)) ∧
  Function.Bijective (fun n : ℤ => n • torus2ClassZ) ∧
  IntegralHurewiczSphereOutwardAtlas.IsSphereOutwardAtlasClassZ sphere2EquatorGeneratorZ ∧
  (∀ (m : ℕ) (hm : 0 < m) (i j : Fin 2),
    actualGauss2ClassZ m hm i j = actualGaussMatrixZ m hm i j • sphere2EquatorGeneratorZ) ∧
  (∀ (p : IntegralHurewiczTorusLocalCycle.SquareZ)
      (hp : IntegralHurewiczTorusLocalCycle.squareInteriorZ p),
    DifferentialGeometry.Topology.integralRelativeConnecting 1
      ({p}ᶜ : Set IntegralHurewiczTorusLocalCycle.SquareZ)
      (IntegralHurewiczTorusLocalCycle.squareRelative2ClassZ p hp) =
      loopClassZ (IntegralHurewiczTorusBoundaryLoop.squareBoundaryLoopZ p hp)) ∧
  (∀ (m : ℕ) (hm : 0 < m) (ε : ℝ)
      (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (i j : Fin 2),
    mappedTorus2ClassZ (actualTargetGaussMap m hm ε hε i j) = actualGauss2ClassZ m hm i j) ∧
  (∀ (m : ℕ) (hm : 0 < m) (i j : Fin 2),
    mappedTorus2ClassZ
      (IntegralHurewiczGaussSigns.canonicalReverseActualTargetGaussMaps m hm i j) =
      actualGauss2ClassZ m hm i j)

def Contract : Prop := Input → Output
end Task0301

namespace Task0302
/-- All mathematical inputs are already defined/proved in the imported base. -/
def Input : Prop := True
def Output : Prop := ActualGaussFourGoal
def Contract : Prop := Input → Output
end Task0302

namespace Task0303
/-- The all-loop realization does not depend on the numerical four-entry result. -/
def Input : Prop := True
def Output : Prop := ActualSeifertPairingGoal
def Contract : Prop := Input → Output
end Task0303

namespace Task0304
/-- Exact expanded upstream 01.06 output; no import of another worker's implementation. -/
def ClassicalUpperInput : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ClassicalGenusComparison.classicalSeifertGenus.{u} (TargetConvention.targetKnot m) ≤ (1 : ℕ∞) ∧
    ClassicalGenusComparison.classicalSliceGenus.{u} (TargetConvention.targetKnot m) ≤ (1 : ℕ∞)

def Input : Prop :=
  ActualGaussFourGoal ∧ ActualSeifertPairingGoal ∧ ClassicalUpperInput.{u}

/-- Both real all-surface inequalities and the original genus conclusion remain outputs. -/
def Output : Prop :=
  ActualSurfaceOrdinarySignatureGoal ∧
    AllSliceSignatureBoundGoal.{u} ∧ AllSeifertSignatureBoundGoal.{u} ∧
    AllSliceGenusLowerGoal.{u} ∧ AllSeifertGenusLowerGoal.{u} ∧ TargetGenusEqualitiesGoal.{u}

def Contract : Prop := Input.{u} → Output.{u}

/-- Optional independent algebra subtask. -/
def OrdinaryComputationContract : Prop := ActualGaussFourGoal → ActualSurfaceOrdinarySignatureGoal

/-- The substantive geometry can be proved before the four numerical entries. -/
def SurfaceBoundsContract : Prop :=
  ActualSeifertPairingGoal → AllSliceSignatureBoundGoal.{u} ∧ AllSeifertSignatureBoundGoal.{u}
end Task0304

namespace Task0305
/-- Exact input of the numerical determinant portion, without unnecessary geometry synchronization. -/
def Input : Prop := ActualGaussFourGoal
def Output : Prop :=
  AlexanderModelIdentificationGoal ∧ AlexanderInteriorCalculationGoal ∧
    ActualSurfaceAlexanderNonvanishingGoal
/-- Numerical surface-model contract ONLY. Actual endpoint identification remains external and open. -/
def Contract : Prop := Input → Output
/-- This domain calculation has no unproved matrix-value input. -/
def InteriorContract : Prop := AlexanderInteriorCalculationGoal
end Task0305

namespace Task0306
/-- No dependence on completion of the whole Alexander task. -/
def Input : Prop := ActualGaussFourGoal
def Output : Prop := ActualSurfaceLTSignatureGoal
/-- Numerical surface-model contract ONLY. This does not assert the actual ASD index bridge. -/
def Contract : Prop := Input → Output
end Task0306

end KnotHolonomy.ProofContracts20261013.Classical
