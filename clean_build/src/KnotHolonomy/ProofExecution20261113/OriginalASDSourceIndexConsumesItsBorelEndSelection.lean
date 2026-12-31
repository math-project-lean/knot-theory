import KnotHolonomy.ProofExecution20261113.OriginalASDEndSelectionPreservesItsEndpointValues
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndGeometryPreservesItsPhysicalNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredAdmissionFromCompactWeakJets

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSourceIndexConsumesItsBorelEndSelection

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ProofExecution20261021.SourceRegularCallerContracts (SourcePoint SourceRaw)
open Original0306Assumption (OriginalInput SourceEndpointCorrection)

universe u

/-- A source index formula on Borel end frames gives the original projection
by applying it to the selected end of the same bundle and transferring the
weighted defect on the same solution. -/
theorem end_measured_source_index_projection_gives_the_original_projection :
    (OriginalInput →
      ∃ U : ClassicalUnknotNormalization.UnknotDiskData,
        U.AllLoopPairingRealization ∧
        ∀ x : SourcePoint, ∃ N : ℕ, ∀ nu : ℕ, N ≤ nu → 0 < nu →
          (∃ ell : ℕ, (nu : ℝ) * (x.omega : ℝ) = ell) →
          ∀ (d : x.WorkingDisk) (S : SourceRaw.{u} x d nu),
            S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S → AbelianBoundary S →
            OriginalASDMeasuredAdmissionFromCompactWeakJets.EndFrameMeasurable S →
            ∃ epsilon : ℝ, 0 < epsilon ∧
              ∀ (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ),
                (∀ side, 0 < delta side ∧ delta side < epsilon) →
                KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
                  (withWeight S delta phi) (fun _ => True) →
                ∀ T : TopologyData d.disk, T.Conditions →
                  ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction →
                  ∀ a : (withWeight S delta phi).Solution,
                    T.DefectRelation (withWeight S delta phi) a.val (SourceEndpointCorrection U x : ℝ)) →
      Original0306Assumption.IndexFormulaProjection.{u} := by
  intro hProjection hInput
  obtain ⟨U, hPairings, hThreshold⟩ := hProjection hInput
  refine ⟨U, hPairings, ?_⟩
  intro x
  obtain ⟨N, hAtFrequency⟩ := hThreshold x
  refine ⟨N, ?_⟩
  intro nu hN hPositive hIntegral d S hGeom hNormal hAbelian
  obtain ⟨H, D, _choose, _hAtlas, _hTrivialization, _hFrame, hEndGeom,
      _hSection, _hTensor, _hNative, hEndFrames⟩ :=
    OriginalASDSelectedEndGeometryPreservesItsPhysicalNativeConnection.the_same_original_end_bundle_admits_borel_preferred_coordinates_and_preserves_its_smooth_native_connection
      S
  let R : SourceRaw.{u} x d nu := { S with endGeometry := H, nativeEnd := D }
  have hRFrames : OriginalASDMeasuredAdmissionFromCompactWeakJets.EndFrameMeasurable R := by
    exact fun a => (hEndFrames a).1
  have hUnweighted :=
    OriginalASDEndSelectionPreservesItsEndpointValues.the_same_original_endpoint_values_survive_an_end_only_selection
      S H D (fun _ => 0) (fun _ => 1)
  have hRNormal : ASDNormalConventions.PositiveNormalConvention R :=
    hUnweighted.2.1.mpr hNormal
  have hRAbelian : AbelianBoundary R := hUnweighted.2.2.1.mpr hAbelian
  obtain ⟨epsilon, hEpsilon, hAtWeight⟩ :=
    hAtFrequency nu hN hPositive hIntegral d R (hEndGeom.mpr hGeom) hRNormal hRAbelian hRFrames
  refine ⟨epsilon, hEpsilon, ?_⟩
  intro delta phi hDelta hRegular T hTopology hReduction a
  have hWeighted :=
    OriginalASDEndSelectionPreservesItsEndpointValues.the_same_original_endpoint_values_survive_an_end_only_selection
      S H D delta phi
  have hRDefect :
      T.DefectRelation (withWeight R delta phi) a.val (SourceEndpointCorrection U x : ℝ) :=
    hAtWeight delta phi hDelta (hWeighted.2.2.2.1.mpr hRegular) T hTopology hReduction a
  exact (hWeighted.2.2.2.2 T a 0 0 0 (SourceEndpointCorrection U x : ℝ)).2.2.mp hRDefect

/-- The classical projection and the end-measured index formula supply the
original regular caller through its existing projection theorem. -/
theorem end_measured_source_projection_and_classical_projection_give_the_original_regular_caller :
    Original0306Assumption.ClassicalProjection →
    (OriginalInput →
      ∃ U : ClassicalUnknotNormalization.UnknotDiskData,
        U.AllLoopPairingRealization ∧
        ∀ x : SourcePoint, ∃ N : ℕ, ∀ nu : ℕ, N ≤ nu → 0 < nu →
          (∃ ell : ℕ, (nu : ℝ) * (x.omega : ℝ) = ell) →
          ∀ (d : x.WorkingDisk) (S : SourceRaw.{u} x d nu),
            S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S → AbelianBoundary S →
            OriginalASDMeasuredAdmissionFromCompactWeakJets.EndFrameMeasurable S →
            ∃ epsilon : ℝ, 0 < epsilon ∧
              ∀ (delta : Bool → ℝ) (phi : ASDGeometry.Complement S.completion → ℝ),
                (∀ side, 0 < delta side ∧ delta side < epsilon) →
                KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
                  (withWeight S delta phi) (fun _ => True) →
                ∀ T : TopologyData d.disk, T.Conditions →
                  ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction →
                  ∀ a : (withWeight S delta phi).Solution,
                    T.DefectRelation (withWeight S delta phi) a.val (SourceEndpointCorrection U x : ℝ)) →
      KnotHolonomy.ProofExecution20261021.SourceRegularCallerContracts.SourceRegularCallerContract.{u} := by
  intro hClassical hMeasured
  exact Original0306Assumption.required_projections_to_regular_caller
    ⟨hClassical, end_measured_source_index_projection_gives_the_original_projection hMeasured⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDSourceIndexConsumesItsBorelEndSelection
