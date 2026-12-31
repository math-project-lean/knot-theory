import KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers
import KnotHolonomy.ContractRevision20261020.PositiveWeights
import KnotHolonomy.ProofPlan.W03_06.Contract

/-!
UNREGISTERED / UNCHECKED SOURCE Regular-caller contract draft.
Only the actual SOURCE geometric Regular comparison factor is specified here.
This is NOT a proof or replacement of the original 03.06 FullContract.
The actual endpoint RHS +1 is the original required SOURCE value, never a
new definition of an index, curvature integral, monopole, or physical defect.
Exact coherent Pro parent admission plus Root gate/registration is required
BEFORE any new Native run. Current draft creation itself is authorized.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped Topology Manifold ContDiff BigOperators
open Set
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
namespace KnotHolonomy.ProofExecution20261021.SourceRegularCallerContracts
universe u

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceRegularCallerContracts.LAST.txt" "SOURCE_REGULAR_CALLER_START_NOT_A_PASS")
  Lean.logInfo "SOURCE_REGULAR_CALLER_START_NOT_A_PASS"

/-- The original actual SOURCE point; no mirror point coercion. -/
abbrev SourcePoint :=
  KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers.SourceSpectralPoint

/-- The same arbitrary representative/disk in the SOURCE knot class. -/
abbrev SourceRaw (x : SourcePoint) (d : x.WorkingDisk) (nu : ℕ) :=
  ASDSetup.Raw.{u} d.disk nu (x.omega : ℝ)

/-- Literal original upstream Input, with no analytic output added. -/
abbrev OriginalInput : Prop := EndpointIndexContracts.Task0306.Input

/-- Original SOURCE spectral-endpoint correction sigma(U)-sigma(SOURCE)-1.
The fixed -2 is the specified SOURCE endpoint LT value; this definition does
not prove a SOURCE LT theorem or a physical index/bulk comparison. -/
def sourceEndpointClassicalCorrection
    (U : ClassicalUnknotNormalization.UnknotDiskData) (x : SourcePoint) : ℤ :=
  U.signature (x.omega : ℝ) - (-2) - 1

/-- Concrete original physical goal +1 on the same actual SOURCE Raw.
hR is the characteristic/end ReductionEndCondition, not the Regular weight.
The existential i/kappa/monopole and same weak F/Omega remain inside the
unchanged original DefectRelation. This proposition has no inhabitant here. -/
def SourceReferenceFreeComparisonOutput
    (x : SourcePoint) (d : x.WorkingDisk) (nu : ℕ) (S : SourceRaw.{u} x d nu) : Prop :=
  ∀ T : TopologyData d.disk, T.Conditions →
    ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction →
      ∀ a : S.Solution, T.DefectRelation S a.val (1 : ℝ)

/-- Same physical receiver with the one fixed incoming unknot retained. -/
def SourceReferenceFreeComparisonWithUnknotOutput
    (U : ClassicalUnknotNormalization.UnknotDiskData)
    (x : SourcePoint) (d : x.WorkingDisk) (nu : ℕ) (S : SourceRaw.{u} x d nu) : Prop :=
  ∀ T : TopologyData d.disk, T.Conditions →
    ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction →
      ∀ a : S.Solution,
        T.DefectRelation S a.val (sourceEndpointClassicalCorrection U x : ℝ)

/-- Approved Regular admission, epsilon before all delta/phi, all original
working disks and actual Raw. No endpoint comparison is assumed proved. -/
def SourceSmallWeightOutputAt (x : SourcePoint) (nu : ℕ) : Prop :=
  ∀ (d : x.WorkingDisk) (S : SourceRaw.{u} x d nu),
    S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S → AbelianBoundary S →
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ),
        (∀ side, 0 < delta side ∧ delta side < epsilon) →
        KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
          (withWeight S delta phi) (fun _ => True) →
        SourceReferenceFreeComparisonOutput x d nu (withWeight S delta phi)

/-- Exact same universal profile receiver, keeping the original common U. -/
def SourceSmallWeightWithUnknotOutputAt
    (U : ClassicalUnknotNormalization.UnknotDiskData) (x : SourcePoint) (nu : ℕ) : Prop :=
  ∀ (d : x.WorkingDisk) (S : SourceRaw.{u} x d nu),
    S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S → AbelianBoundary S →
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ),
        (∀ side, 0 < delta side ∧ delta side < epsilon) →
        KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
          (withWeight S delta phi) (fun _ => True) →
        SourceReferenceFreeComparisonWithUnknotOutput U x d nu (withWeight S delta phi)

/-- One original incoming U precedes every actual SOURCE spectral point.
N is before nu and ALL disks; epsilon remains before delta and phi below. -/
def SourceGeometricIncomingNormalizationOutput : Prop :=
  ∃ U : ClassicalUnknotNormalization.UnknotDiskData,
    U.AllLoopPairingRealization ∧
      ∀ x : SourcePoint, ∃ N : ℕ, ∀ nu : ℕ, N ≤ nu → 0 < nu →
        (∃ ell : ℕ, (nu : ℝ) * (x.omega : ℝ) = ell) →
          SourceSmallWeightWithUnknotOutputAt.{u} U x nu

/-- The R4 geometric factor of the original SOURCE task, not its FullContract.
This definition neither proves the implication nor drops the separately
preserved classical/full-real-LT outputs of the original full task. -/
def SourceRegularCallerContract : Prop :=
  OriginalInput → SourceGeometricIncomingNormalizationOutput.{u}

/-- Literal original Input; no new analytic output premise. -/
theorem original_input_exact :
OriginalInput = (ClassicalRealization.Task0306.Input ∧ ExceptionalPairing.Output) := by
  rfl

/-- Only original unknot-zero normalization and integer arithmetic; no physical defect theorem. -/
theorem source_endpoint_correction_eq_one :
∀ (U : ClassicalUnknotNormalization.UnknotDiskData) (x : SourcePoint),
  sourceEndpointClassicalCorrection U x = 1 := by
  intro U x
  simp only [sourceEndpointClassicalCorrection,
    ClassicalUnknotNormalization.UnknotDiskData.signature_eq_zero]
  norm_num

/-- Same physical fields/atlas/reference; weight/delta are intentionally the specified update. -/
theorem source_weighted_raw_physical_fields :
∀ (x : SourcePoint) (d : x.WorkingDisk) (nu : ℕ) (S : SourceRaw.{u} x d nu)
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ),
  (withWeight S delta phi).completion = S.completion ∧
  (withWeight S delta phi).bundle = S.bundle ∧
  (withWeight S delta phi).atlas = S.atlas ∧
  (withWeight S delta phi).metricData = S.metricData ∧
  (withWeight S delta phi).measure = S.measure ∧
  (withWeight S delta phi).reference = S.reference ∧
  (withWeight S delta phi).nativeAdjoint = S.nativeAdjoint ∧
  (withWeight S delta phi).normalReduction = S.normalReduction ∧
  (withWeight S delta phi).order = S.order := by
  intro x d nu S delta phi
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The original nonlinear carriers are independent of the analytic weight. -/
theorem source_weighted_original_configuration_solution :
∀ (x : SourcePoint) (d : x.WorkingDisk) (nu : ℕ) (S : SourceRaw.{u} x d nu)
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ),
  (withWeight S delta phi).Configuration = S.Configuration ∧
  (withWeight S delta phi).Solution = S.Solution := by
  intro x d nu S delta phi
  exact ⟨rfl, rfl⟩

/-- Genuine completed index relation keeps the given phi. It is NOT asserted equal to S.IndexRelation for arbitrary phi. -/
theorem source_weighted_index_exact :
∀ (x : SourcePoint) (d : x.WorkingDisk) (nu : ℕ) (S : SourceRaw.{u} x d nu)
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ),
  ∀ (a : S.Configuration) (i : ℤ),
    (withWeight S delta phi).IndexRelation a i ↔
      ASDLinearization.CompletedIndexRelation S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order phi a i := by
  intro x d nu S delta phi a i
  rfl

/-- Same weak OriginalCurvatureRepresents F, axis Omega and actual integrals; no index/bulk comparison supplied. -/
theorem source_weighted_physical_numbers_iff :
∀ (x : SourcePoint) (d : x.WorkingDisk) (nu : ℕ) (S : SourceRaw.{u} x d nu)
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ),
  ∀ (T : TopologyData d.disk) (a : S.Configuration) (kappa monopole : ℝ),
    T.PhysicalNumbersRelation (withWeight S delta phi) a kappa monopole ↔
      T.PhysicalNumbersRelation S a kappa monopole := by
  intro x d nu S delta phi T a kappa monopole
  rfl

/-- hR is preserved separately from hregular. -/
theorem source_weighted_reduction_ends_iff :
∀ (x : SourcePoint) (d : x.WorkingDisk) (nu : ℕ) (S : SourceRaw.{u} x d nu)
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ),
  ASDCharacteristicNumbers.ReductionEndCondition
      (withWeight S delta phi).bundle (withWeight S delta phi).normalReduction ↔
    ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction := by
  intro x d nu S delta phi
  rfl

/-- Actual SOURCE d/S typed application of the original same-witness forget, not arbitrary P/output. -/
theorem source_regular_admission_to_original :
∀ (x : SourcePoint) (d : x.WorkingDisk) (nu : ℕ) (S : SourceRaw.{u} x d nu)
    (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ),
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
      (withWeight S delta phi) (fun _ => True) →
    (withWeight S delta phi).EndWeightConditions (fun _ => True) := by
  intro x d nu S delta phi hregular
  exact KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.regularEndWeightConditions_to_original
    (withWeight S delta phi) hregular

/-- Two concrete SOURCE goal formulations, using actual shared U signature=0; neither physical goal proved. -/
theorem source_with_unknot_comparison_iff :
∀ (U : ClassicalUnknotNormalization.UnknotDiskData)
    (x : SourcePoint) (d : x.WorkingDisk) (nu : ℕ) (S : SourceRaw.{u} x d nu),
  SourceReferenceFreeComparisonWithUnknotOutput U x d nu S ↔
    SourceReferenceFreeComparisonOutput x d nu S := by
  intro U x d nu S
  simp only [SourceReferenceFreeComparisonWithUnknotOutput,
    SourceReferenceFreeComparisonOutput, source_endpoint_correction_eq_one, Int.cast_one]

/-- All original SOURCE disks/Raw; epsilon chosen before arbitrary delta/phi; exact hregular position. -/
theorem source_small_weight_with_unknot_exact :
∀ (U : ClassicalUnknotNormalization.UnknotDiskData) (x : SourcePoint) (nu : ℕ),
  SourceSmallWeightWithUnknotOutputAt.{u} U x nu ↔
    ∀ (d : x.WorkingDisk) (S : SourceRaw.{u} x d nu),
      S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S → AbelianBoundary S →
      ∃ epsilon : ℝ, 0 < epsilon ∧
        ∀ (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ),
          (∀ side, 0 < delta side ∧ delta side < epsilon) →
          KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
            (withWeight S delta phi) (fun _ => True) →
          SourceReferenceFreeComparisonWithUnknotOutput U x d nu (withWeight S delta phi) := by
  intro U x nu
  rfl

/-- One U before x; N/nu before disk. No new global phi existence. -/
theorem source_common_U_quantifiers_exact :
SourceGeometricIncomingNormalizationOutput.{u} ↔
  ∃ U : ClassicalUnknotNormalization.UnknotDiskData,
    U.AllLoopPairingRealization ∧
      ∀ x : SourcePoint, ∃ N : ℕ, ∀ nu : ℕ, N ≤ nu → 0 < nu →
        (∃ ell : ℕ, (nu : ℝ) * (x.omega : ℝ) = ell) →
          SourceSmallWeightWithUnknotOutputAt.{u} U x nu := by
  rfl

/-- A concrete goal definition only; this theorem is not an inhabitant of SourceRegularCallerContract. -/
theorem source_regular_caller_contract_exact :
SourceRegularCallerContract.{u} =
  (EndpointIndexContracts.Task0306.Input → SourceGeometricIncomingNormalizationOutput.{u}) := by
  rfl

/-- Actual independent physical relation readback, not assigning i/kappa/monopole or a desired bulk from +1. -/
theorem source_defect_relation_exact :
∀ (x : SourcePoint) (d : x.WorkingDisk) (nu : ℕ) (S : SourceRaw.{u} x d nu)
    (T : TopologyData d.disk) (a : S.Configuration) (r : ℝ),
  T.DefectRelation S a r ↔
    ∃ (i : ℤ) (kappa monopole : ℝ), S.IndexRelation a i ∧
      T.PhysicalNumbersRelation S a kappa monopole ∧
      r = (i : ℝ) - T.bulk S kappa monopole := by
  intro x d nu S T a r
  rfl

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceRegularCallerContracts.LAST.txt" "SOURCE_REGULAR_CALLER_EOF_NOT_A_PASS")
  Lean.logInfo "SOURCE_REGULAR_CALLER_EOF_NOT_A_PASS"
end KnotHolonomy.ProofExecution20261021.SourceRegularCallerContracts
