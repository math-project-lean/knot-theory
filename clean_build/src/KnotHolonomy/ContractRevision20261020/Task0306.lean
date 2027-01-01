import KnotHolonomy.ContractRevision20261020.PositiveWeights
import KnotHolonomy.ProofPlan.W03_06.FullOriginalContract

/-! Revised 03.06 contract only. Original objects and physical comparisons are
reused literally; only universal analytic-weight admission is strengthened.
No existence, Fredholm, index, or physical-number theorem is proved here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261020.EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
universe u

/-- Preserves the original quantifier order: epsilon is supplied BEFORE
delta/phi, and the full-cone eventual supplier chooses nu BEFORE the disk.
No spectral-gap or eigenvalue-crossing theorem is asserted here. -/
def SmallWeightOutputAt (x : TargetSpectralPoint) (nu : ℕ) : Prop :=
  ∀ (d : x.WorkingDisk) (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d.disk nu (x.omega : ℝ)),
    S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S → AbelianBoundary S →
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ (delta : Bool → ℝ)
      (phi : ASDGeometry.Complement S.completion → ℝ),
      (∀ side, 0 < delta side ∧ delta side < epsilon) →
      (KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
        (withWeight S delta phi) (fun _ => True)) →
      ComparisonOutput x d nu (withWeight S delta phi)

/-- Same original cone and small-weight order, with the generated incoming
geometric normalization retained throughout the analytic comparison. -/
def SmallWeightWithUnknotOutputAt
    (U : ClassicalUnknotNormalization.UnknotDiskData)
    (x : TargetSpectralPoint) (nu : ℕ) : Prop :=
  ∀ (d : x.WorkingDisk) (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d.disk nu (x.omega : ℝ)),
    S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S → AbelianBoundary S →
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ (delta : Bool → ℝ)
      (phi : ASDGeometry.Complement S.completion → ℝ),
      (∀ side, 0 < delta side ∧ delta side < epsilon) →
      (KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
        (withWeight S delta phi) (fun _ => True)) →
      ComparisonWithUnknotOutput U x d nu (withWeight S delta phi)

theorem smallWeightWithUnknot_iff
    (U : ClassicalUnknotNormalization.UnknotDiskData)
    (x : TargetSpectralPoint) (nu : ℕ) :
    SmallWeightWithUnknotOutputAt.{u} U x nu ↔ SmallWeightOutputAt.{u} x nu := by
  simp only [SmallWeightWithUnknotOutputAt, SmallWeightOutputAt, comparisonWithUnknot_iff]

/-- An original universal comparison restricts to the positive-weight subset.
This is deliberately NOT an implication in the reverse direction. -/
theorem originalSmallWeightOutputAt_to_revised
    (x : TargetSpectralPoint) (nu : ℕ)
    (h : KnotHolonomy.FullContracts20261013.EndpointIndexContracts.SmallWeightOutputAt.{u} x nu) :
    SmallWeightOutputAt.{u} x nu := by
  intro d S hgeom hnormal hab
  obtain ⟨epsilon, hepsilon, hweight⟩ := h d S hgeom hnormal hab
  refine ⟨epsilon, hepsilon, ?_⟩
  intro delta phi hdelta hregular
  exact hweight delta phi hdelta
    (KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.regularEndWeightConditions_to_original
      (withWeight S delta phi) hregular)

theorem originalSmallWeightWithUnknotOutputAt_to_revised
    (U : ClassicalUnknotNormalization.UnknotDiskData)
    (x : TargetSpectralPoint) (nu : ℕ)
    (h : KnotHolonomy.FullContracts20261013.EndpointIndexContracts.SmallWeightWithUnknotOutputAt.{u} U x nu) :
    SmallWeightWithUnknotOutputAt.{u} U x nu := by
  intro d S hgeom hnormal hab
  obtain ⟨epsilon, hepsilon, hweight⟩ := h d S hgeom hnormal hab
  refine ⟨epsilon, hepsilon, ?_⟩
  intro delta phi hdelta hregular
  exact hweight delta phi hdelta
    (KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.regularEndWeightConditions_to_original
      (withWeight S delta phi) hregular)

/-- Joint generated geometric normalization and actual endpoint comparison.
The same U is used at every frequency and for every original working disk.
No proof of this construction or analytic comparison is claimed here. -/
def GeometricIncomingNormalizationOutput : Prop :=
  ∃ U : ClassicalUnknotNormalization.UnknotDiskData,
    U.AllLoopPairingRealization ∧
      ∀ x : TargetSpectralPoint, ∃ N : ℕ, ∀ nu : ℕ, N ≤ nu → 0 < nu →
        (∃ ell : ℕ, (nu : ℝ) * (x.omega : ℝ) = ell) →
          SmallWeightWithUnknotOutputAt.{u} U x nu

namespace Task0306
/-- Classical and 4D geometric suppliers are explicit separate upstream edges. -/
abbrev Input : Prop :=
  KnotHolonomy.FullContracts20261013.EndpointIndexContracts.Task0306.Input

def Output : Prop :=
  ClassicalRealization.Task0306.ClassicalOutput ∧ GeometricIncomingNormalizationOutput.{u}

/-- Conditional output assembly only. No premise is added to the revised
contract; neither supplied mathematical output is proved here. -/
theorem output_of_classical_and_geometric
    (classicalOutput : ClassicalRealization.Task0306.ClassicalOutput)
    (geometricOutput : GeometricIncomingNormalizationOutput.{u}) : Output.{u} :=
  ⟨classicalOutput, geometricOutput⟩

def Contract : Prop := Input → Output.{u}
end Task0306

namespace Task0306
/-- Full-real LT is precisely the original assertion, not a rational restriction. -/
def FullOutput : Prop :=
  Output.{u} ∧ ClassicalRealization.FullIntervalLTOutput

/-- Actual revised full contract. No desired analytic conclusion is an input. -/
def FullContract : Prop := Input → FullOutput.{u}

theorem fullOutput_to_output (h : FullOutput.{u}) : Output.{u} := h.1

theorem fullOutput_of_fullInterval_and_geometric
    (hLT : ClassicalRealization.FullIntervalLTOutput)
    (hGeometry : GeometricIncomingNormalizationOutput.{u}) : FullOutput.{u} :=
  ⟨⟨ClassicalRealization.fullIntervalLT_to_classical hLT, hGeometry⟩, hLT⟩
end Task0306
end KnotHolonomy.ContractRevision20261020.EndpointIndexContracts
