import KnotHolonomy.ProofExecution20261021.SourceExistingClassicalApplications
import KnotHolonomy.ProofExecution20261021.SourceRegularCallerContracts

/-!
Narrow classical projection of the authorized original SOURCE 3.6 assumption.
The implication below is a proposition, not a proof or the full 3.6 contract.
It uses the actual positive SOURCE Gauss matrix, its Hermitian LT matrix, and
its full-real interval already defined by the pinned parents. The geometric
ASD endpoint identification and physical V2 transport are separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.Original0306Assumption

open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.ContractRevision20261024.SourcePairingTranspose
open KnotHolonomy.ProofExecution20261021.SourceExistingClassicalApplications
open KnotHolonomy.ProofExecution20261021.SourceRegularCallerContracts
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u

run_cmd Lean.logInfo "ORIGINAL0306_CLASSICAL_START_NOT_PASS"

abbrev OriginalInput : Prop :=
  KnotHolonomy.FullContracts20261013.EndpointIndexContracts.Task0306.Input

/-- The Regular parent W03_06.Contract supplies this exact original input;
no standalone EndpointIndexContracts module is imported. -/
theorem original_input_value :
    OriginalInput = (ClassicalRealization.Task0306.Input ∧ ExceptionalPairing.Output) := rfl
/-- Classical projection only; no inhabitant or full 3.6 theorem asserted. -/
def ClassicalProjection : Prop := OriginalInput → ActualSourceFullRealLTGoal

/-- The user-authorized projection, if supplied with the original input, can be
consumed at every real point above birth including the original upper endpoint. -/
theorem classical_full_real_apply
    (h : ClassicalProjection) (hin : OriginalInput)
    (m : ℕ) (hm : 0 < m) (hm2 : 2 ≤ m)
    (x : ParameterInterval m) (hx : KnotHolonomy.birthFrequency (m : ℝ) < (x : ℝ)) :
    actualSourceLTSignature m hm (spectralUnit (x : ℝ)) = -2 :=
  h hin m hm hm2 x hx

/-- Actual SOURCE ordered positive-push-off entries, from the existing parent. -/
theorem actual_source_matrix_entries (m : ℕ) (hm : 0 < m) (hm2 : 2 ≤ m) :
    actualSourceGaussMatrixZ m hm 0 0 = -(m : ℤ) ∧
    actualSourceGaussMatrixZ m hm 0 1 = -1 ∧
    actualSourceGaussMatrixZ m hm 1 0 = 0 ∧
    actualSourceGaussMatrixZ m hm 1 1 = -(m : ℤ) :=
  source_matrix_entries m hm hm2

/-- The full actual Hermitian value, including the ordered SOURCE matrix. -/
theorem actual_source_hermitian_value (m : ℕ) (hm : 0 < m) (z : ℂ) :
    actualSourceLTMatrix m hm z =
      (fun i j => (1 - z) * (actualSourceGaussMatrixZ m hm i j : ℂ) +
        (1 - star z) * (actualSourceGaussMatrixZ m hm j i : ℂ)) := rfl

/-- Keep the complete projection definition available for the typed audit. -/
theorem classical_projection_value :
    ClassicalProjection = (OriginalInput → ActualSourceFullRealLTGoal) := rfl

/-- The actual SOURCE Hermitian signature is the endpoint term, at the same
frequency and for the actual positive SOURCE matrix. -/
def SourceEndpointCorrection (U : ClassicalUnknotNormalization.UnknotDiskData)
    (x : SourcePoint) : ℤ :=
  U.signature (x.omega : ℝ) -
    actualSourceLTSignature x.m (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) x.hm)
      (spectralUnit (x.omega : ℝ)) - 1

/-- Original physical index-formula projection on every admitted actual Raw.
No existence of admissible weights or solutions is asserted here. -/
def IndexFormulaProjection : Prop :=
  OriginalInput →
    ∃ U : ClassicalUnknotNormalization.UnknotDiskData,
      U.AllLoopPairingRealization ∧
      ∀ x : SourcePoint, ∃ N : ℕ, ∀ nu : ℕ, N ≤ nu → 0 < nu →
        (∃ ell : ℕ, (nu : ℝ) * (x.omega : ℝ) = ell) →
        ∀ (d : x.WorkingDisk) (S : SourceRaw.{u} x d nu),
          S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S → AbelianBoundary S →
          ∃ epsilon : ℝ, 0 < epsilon ∧
            ∀ (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ),
              (∀ side, 0 < delta side ∧ delta side < epsilon) →
              KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
                (withWeight S delta phi) (fun _ => True) →
              ∀ T : TopologyData d.disk, T.Conditions →
                ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction →
                ∀ a : (withWeight S delta phi).Solution,
                  T.DefectRelation (withWeight S delta phi) a.val (SourceEndpointCorrection U x : ℝ)

/-- These are required projections only; no equivalence with full original
3.6 or inhabitant is asserted by their definition. -/
def RequiredOriginal0306Projections : Prop :=
  ClassicalProjection ∧ IndexFormulaProjection.{u}

/-- Full function value, not a chosen endpoint constant. -/
theorem source_endpoint_correction_value :
    SourceEndpointCorrection =
      (fun (U : ClassicalUnknotNormalization.UnknotDiskData) (x : SourcePoint) =>
        U.signature (x.omega : ℝ) -
          actualSourceLTSignature x.m (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) x.hm)
            (spectralUnit (x.omega : ℝ)) - 1) := rfl
theorem index_formula_projection_value :
    IndexFormulaProjection.{u} = (
      OriginalInput →
    ∃ U : ClassicalUnknotNormalization.UnknotDiskData,
      U.AllLoopPairingRealization ∧
      ∀ x : SourcePoint, ∃ N : ℕ, ∀ nu : ℕ, N ≤ nu → 0 < nu →
        (∃ ell : ℕ, (nu : ℝ) * (x.omega : ℝ) = ell) →
        ∀ (d : x.WorkingDisk) (S : SourceRaw.{u} x d nu),
          S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S → AbelianBoundary S →
          ∃ epsilon : ℝ, 0 < epsilon ∧
            ∀ (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ),
              (∀ side, 0 < delta side ∧ delta side < epsilon) →
              KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
                (withWeight S delta phi) (fun _ => True) →
              ∀ T : TopologyData d.disk, T.Conditions →
                ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction →
                ∀ a : (withWeight S delta phi).Solution,
                  T.DefectRelation (withWeight S delta phi) a.val (SourceEndpointCorrection U x : ℝ)) := rfl

theorem required_projections_value :
    RequiredOriginal0306Projections.{u} = (ClassicalProjection ∧ IndexFormulaProjection.{u}) := rfl

/-- Unknot zero and actual SOURCE full-real LT value yield the endpoint +1. -/
theorem source_endpoint_eq_one (h : ClassicalProjection) (hin : OriginalInput)
    (U : ClassicalUnknotNormalization.UnknotDiskData) (x : SourcePoint) :
    SourceEndpointCorrection U x = 1 := by
  have hx : KnotHolonomy.birthFrequency (x.m : ℝ) < (x.parameter : ℝ) := x.spectral.1
  have hs := h hin x.m (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) x.hm)
    x.hm x.parameter hx
  change actualSourceLTSignature x.m (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) x.hm)
    (spectralUnit (x.omega : ℝ)) = -2 at hs
  simp only [SourceEndpointCorrection,
    ClassicalUnknotNormalization.UnknotDiskData.signature_eq_zero, hs]
  norm_num

/-- Both projections, applied to the same original input, imply the existing
rational Regular caller, without claiming physical V2 transport. -/
theorem required_projections_to_regular_caller
    (h : RequiredOriginal0306Projections.{u}) : SourceRegularCallerContract.{u} := by
  intro hin
  obtain ⟨U, hU, hphysical⟩ := h.2 hin
  refine ⟨U, hU, ?_⟩
  intro x
  obtain ⟨N, hN⟩ := hphysical x
  refine ⟨N, ?_⟩
  intro nu hNnu hnu hell d S hgeom hnormal habelian
  obtain ⟨epsilon, heps, hweights⟩ := hN nu hNnu hnu hell d S hgeom hnormal habelian
  refine ⟨epsilon, heps, ?_⟩
  intro delta phi hdelta hregular T hT hR a
  have hdefect := hweights delta phi hdelta hregular T hT hR a
  rw [source_endpoint_eq_one h.1 hin U x] at hdefect
  simpa only [source_endpoint_correction_eq_one, Int.cast_one] using hdefect

run_cmd Lean.logInfo "ORIGINAL0306_CLASSICAL_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.Original0306Assumption



