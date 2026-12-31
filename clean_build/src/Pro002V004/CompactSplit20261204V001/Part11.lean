import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDAxisBodyPatchesHaveTheirSameActualNormalizedAtoms
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisPacket
import Pro002V004.OriginalActualBodyHigherAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeClosureAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeFirstReturnAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AffineSmoothOrderedReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomTensorFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherLiteralLpReadRestriction
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryPhysicalSourceRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinarySourceWeakReads
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryActualRowsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTargetWeakForcing
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectionRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryGivenCellRefinement
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinarySquareRefinement
import Pro002V004.OriginalHigherNativeClosedGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSameSolutionLift
import Pro002V004.OriginalEndNativeTimeReferenceAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyAtomsGiveTheSameFinitePhysicalSquareAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002WeightContract
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Realizations
import Pro002V004.CompactSplit20261204V001.Part10

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section CompactLocalReferenceProofUnit7

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDMeasuredPRO002AxisRetainedNeighborhoodRefinement
open OriginalASDMeasuredPRO002AxisGivenNeighborhoodLocalReferenceGain
open OriginalASDMeasuredPRO002OrdinaryLocalCompactReferenceGain
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

open Pro002V004.OriginalEndNeighborhoodNativePartition
open Pro002V004.OriginalNeighborhoodNativeCells

open Pro002V004.OriginalCompactPlateauLocalNativeGain
open KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNativeLocalReferenceRelation
namespace Pro002V004.OriginalCompactPlateauBoundedNativeReturn
universe u

/-- The actual compact-plateau gain gives one bounded native return on the
closed subspace of data satisfying the original local reference equation.
The return and its bound are chosen before any input fields. -/
theorem same_original_compact_plateau_has_one_bounded_native_local_reference_return
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hNu : 0 < nu) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ p : P,0 < S.weight p) →
    ∀ (A W : Set (Completion.Ambient disk)),IsCompact A → IsOpen W → A ⊆ W →
    ∀ (beta : P → ℝ),ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ beta →
      (∀ p : P,0 ≤ beta p ∧ beta p ≤ 1) →
      (∀ p : P,p.val ∉ A → beta p=0) →
      (∀ s : Completion.Surface disk,
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G nu C.chart
        let F := ASDGeometry.uniformizingMap G nu C.chart
        ∃ b : Model 4 → ℝ,
          ContDiffOn ℝ ∞ b U ∧
          (∀ (d : ℤ) (z : Model 4),z ∈ U → b (ASDAdjoint.deckCoordinates nu d z)=b z) ∧
          (∀ z : ASDAdjoint.OffAxisSource nu C.chart,
            b z.val=beta (ASDAdjoint.coverPoint nu C.chart z)) ∧
          (∀ z ∈ U,F z ∉ A → b z=0)) →
    ∀ (k : ℕ) (hk : 1 ≤ k)
      (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
    ∀ (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (M : SX →L[ℝ] SX),
      (∀ x : SX,(fun p => (M x).val 0 p) =ᵐ[S.measure] fun p => beta p • x.val 0 p) →
    let N1 := originalNativeSobolevSubmodule S 1 k
    let N0 := originalNativeSobolevSubmodule S 0 k
    let N2 := originalNativeSobolevSubmodule S 2 k
    let High := originalNativeSobolevSubmodule S 1 (k+1)
    let Data := N1 × (N0 × N2)
    ∃ (D : Submodule ℝ Data) (R : D →L[ℝ] High) (C : ℝ),
      IsClosed (D : Set Data) ∧ 0 < C ∧
      (∀ z : Data,z ∈ D ↔
        ∃ x : SX,x.val=actualOriginalJetRestriction S 1 1 k hk z.1.val ∧
          ((fun p => WithLp.toLp 2 ((WithLp.ofLp (Pref x).val).1 0 p,
              (WithLp.ofLp (Pref x).val).2 0 p)) =ᵐ[S.measure.restrict ((fun p : P => p.val) ⁻¹' W)]
            fun p => WithLp.toLp 2 (z.2.1.val 0 p,z.2.2.val 0 p))) ∧
      (∀ z : D,(fun p => (R z).val 0 p) =ᵐ[S.measure]
        fun p => ((beta p : ℝ) ^ (2 : ℕ)) • z.val.1.val 0 p) ∧
      (∀ z : D,‖R z‖ ≤ C * ‖z.val‖) ∧
      (∀ z : D,‖R z‖ ≤ C *
        (‖z.val.1‖+‖z.val.2.1‖+‖z.val.2.2‖)) ∧
      ∀ (z : D) (high : High),
        ((fun p => high.val 0 p) =ᵐ[S.measure]
          fun p => ((beta p : ℝ) ^ (2 : ℕ)) • z.val.1.val 0 p) → high=R z := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro isR hRegular hWeight hPositive A W hA hW hAW beta hBeta hRange hZero hLift
    k hk SX TY hSX Pref hPref M hM N1 N0 N2 High Data
  apply same_original_local_reference_equation_has_one_bounded_native_cutoff_return
    S hGeom k hk SX TY hSX Pref ((fun p : P => p.val) ⁻¹' W) beta M hM
  intro old f0 f2 x hLow hForcing
  let oldN : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 k := ⟨old.val,by
    exact Eq.mp (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 1 k) => old.val ∈ A)
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k)) old.property⟩
  let f0N : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 0 k := ⟨f0.val,by
    exact Eq.mp (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 0 k) => f0.val ∈ A)
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 0 k)) f0.property⟩
  let f2N : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k := ⟨f2.val,by
    exact Eq.mp (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 2 k) => f2.val ∈ A)
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 2 k)) f2.property⟩
  exact same_original_compact_plateau_lifts_its_local_reference_equation
    S hFrame hNu hGeom hP isR hRegular hWeight hPositive A W hA hW hAW
    beta hBeta hRange hZero hLift k hk SX TY Pref hPref oldN x hLow f0N f2N hForcing

end Pro002V004.OriginalCompactPlateauBoundedNativeReturn
end
end CompactLocalReferenceProofUnit7
