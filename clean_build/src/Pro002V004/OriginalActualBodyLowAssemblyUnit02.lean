import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRefinedNativeCutoffAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenReferenceCoreCoverRows
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceReverseNaturalityAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceReverseCoreAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualTargetReturnAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisBodyNativeAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualCompactLocalCorrectionAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisPacket
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisSourceMaps
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineTargetRead
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceForwardAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativePacketRowsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryActualRowsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeSolutionAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameReferenceBodyCommutators
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedBodyAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualCutoffPhysicalSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualReadIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
import Pro002V004.OriginalActualCutoffLocalSlot
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisWindowMonotonicity
import Pro002V004.OriginalGivenNativeBodyAndHigherTools
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenEndNonempty
import Pro002V004.OriginalRetainedBodyCompactReferenceEstimate
import Pro002V004.OriginalActualBodyLowAssemblyUnit01

-- Resolve original declarations across the separately scoped source units.
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualPartition

/- Preserved exact proof unit: KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceReverseTargetAssembly -/
section ActualBodyLowUnit2
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeSubmodules

open scoped Matrix Matrix.Norms.Elementwise

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualGivenReferenceReturnCore.lean -/
section
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationReferenceCore
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private modelRows from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

open OriginalASDMeasuredPRO002SameReferenceCoreValues
open OriginalASDMeasuredPRO002ActualReferenceSmoothRows
open OriginalASDMeasuredPRO002GivenNormalizedCoverNaturality

open OriginalASDMeasuredPRO002GivenReferenceCoreCoverRows
open OriginalASDMeasuredPRO002ActualNormalizedCoverDeckNaturality
open OriginalASDMeasuredPRO002ActualNormalizedReferencePlateau
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualGivenReferenceReturnCore
universe u v

/-- The supplied original native return core and its literal descended
cover tensor have the same complete normalized reference row. The original
selected lift is identified on its full source, including first derivatives;
the same given B/f and original reference realizer are retained. -/
theorem same_given_reference_return_core_has_the_literal_original_normalized_cover_operator
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let φ := S.weight;
    let μ := S.measure;
    let TY := ASDLinearization.TargetSpace μ 1;
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1;
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric μ
      S.reference.val.val S.nativeAdjoint 1 1;
    let d : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
      fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q;
    let R := fun (y : TY) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q);
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (φ q)⁻¹) → (∀ q, 0 < φ q) →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e p, p ∈ endRegion e ↔
          ∃ (z : UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉
              Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (TY₁ : Submodule ℝ TY)
      (hTY₁ : (TY₁ : Set TY) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ ≃L[ℝ] TY₁)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ,
        R (IY f) =ᵐ[μ] fun q => targetFrame q (f q)) →
      ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace μ 1))
        (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (IX : X ≃L[ℝ] SX)
        (PRef : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 φ 0 SX TY₁
          (IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)) →
      ∀ (s : Completion.Surface disk)
        (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
        (f : Model 4 → ℝ), GivenNormalizedNativeTensorRows S hGeom s B f →
      ∀ (b : Core) (x : X), (IX x : ASDLinearization.SourceSpace μ 1) = jet b →
        ∀ theta : Model 4 → ContinuousMultilinearMap ℝ
          (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel,
          ContDiffOn ℝ ∞ theta
            (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) →
          (∀ (j : ℤ) (z : Model 4) (v : Fin 1 → Model 4),
            theta (ASDAdjoint.deckCoordinates ν j z)
              (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
                (S.atlas.charts s).isotropy j (theta z v)) →
          b.val.val = actualOriginalCoverTensorDescend S hGeom s 1 theta →
          ∃ Tn : ASDAdjoint.CovariantTensor S.bundle 2,
            ((fun q => R (IY (PRef x)) q) =ᵐ[μ] fun q =>
              nativeFirstRows (preferredOrientationSign G q)
                (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
                  q ASDDomains.coefficientBasis (Tn q))) ∧
            ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
              actualOriginalCoverTensorReturnAt S hGeom s z 2
                (actualNormalizedCoverTensorOperator S hGeom s 1 B f theta z.val) =
                Tn (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro φ μ TY Core jet d R hWeight hInverse hPositive isR hRegular
    endRegion hOpen hRegion TY1 hTY1 IY targetFrame hRead
    SX X _ _ IX PRef hPRef s B f hGiven b x hX theta hTheta hDeck hTensor
  obtain ⟨Tn,hTn,hOrb,_hTnValue,hCoverRows,hNative⟩ :=
    same_given_reference_realizer_has_the_same_supplied_B_and_f_on_each_original_core
      S hGeom hWeight hInverse hPositive isR hRegular endRegion hOpen hRegion
      TY1 hTY1 IY targetFrame hRead SX X IX PRef hPRef s B f hGiven b x hX
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource S.completion ν C.chart
  let thetaB := originalOrbifoldTensorLift S.bundle C 1 b.val.val (b.property s)
  have hOrbDesc : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle C 1
      (actualOriginalCoverTensorDescend S hGeom s 1 theta) := by
    rw [←hTensor]
    exact b.property s
  have hThetaEq : EqOn thetaB theta U := by
    have h := actual_original_descended_tensor_selected_lift_eq_on_source
      S hGeom s 1 theta hTheta hDeck hOrbDesc
    have hLift : ∀ (T1 T2 : ASDAdjoint.CovariantTensor S.bundle 1)
        (h1 : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle C 1 T1)
        (h2 : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle C 1 T2),
        T1 = T2 → originalOrbifoldTensorLift S.bundle C 1 T1 h1 =
          originalOrbifoldTensorLift S.bundle C 1 T2 h2 := by
      intro T1 T2 h1 h2 heq
      subst T2
      rfl
    have hSame := hLift b.val.val (actualOriginalCoverTensorDescend S hGeom s 1 theta)
      (b.property s) hOrbDesc hTensor
    intro z hz
    exact (congrFun hSame z).trans (h hz)
  have hUOpen : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion ν C.chart
  refine ⟨Tn,hNative,?_⟩
  intro z
  apply same_literal_full_cover_read_returns_the_original_tensor_at_its_point
    S hGeom s 2 Tn (actualNormalizedCoverTensorOperator S hGeom s 1 B f theta) _ z
  intro w v
  have hNear : thetaB =ᶠ[𝓝 w.val] theta := by
    filter_upwards [hUOpen.mem_nhds w.property.1] with a ha
    exact hThetaEq ha
  have hOperator := same_normalized_reference_tensor_row_depends_on_the_same_actual_germ
    S hGeom s 1 B f thetaB theta w.val hNear
  have h := hCoverRows w v
  change originalOrbifoldTensorLift S.bundle C 2 Tn (hOrb s) w.val v =
    actualNormalizedCoverTensorOperator S hGeom s 1 B f thetaB w.val v at h
  rw [hOperator] at h
  exact h.symm.trans (original_orbifold_tensor_lift_value S.bundle C 2 Tn (hOrb s) w v)

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualGivenReferenceReturnCore

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualGivenReferenceReturnCore.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualGivenReferenceNativeReturn.lean -/
section
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationReferenceCore
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private modelRows from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

open OriginalASDMeasuredPRO002SameReferenceCoreValues
open OriginalASDMeasuredPRO002ActualReferenceSmoothRows
open OriginalASDMeasuredPRO002GivenNormalizedCoverNaturality

open OriginalASDMeasuredPRO002GivenReferenceCoreCoverRows
open OriginalASDMeasuredPRO002ActualNormalizedCoverDeckNaturality
open OriginalASDMeasuredPRO002ActualNormalizedReferencePlateau
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn

open OriginalASDMeasuredPRO002ActualGivenReferenceReturnCore
open OriginalASDMeasuredPRO002ActualAxisDenseCoreReturn
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDSelectedSourceUsesItsActualFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualGivenReferenceNativeReturn
universe u v

/-- The same completed native return with its literal smooth cover read
has the original reference operator output. The original core is supplied
by the actual measured frame and identified by native zero-jet faithfulness. -/
theorem same_given_native_return_has_the_literal_original_reference_output
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let φ := S.weight;
    let μ := S.measure;
    let TY := ASDLinearization.TargetSpace μ 1;
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1;
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric μ
      S.reference.val.val S.nativeAdjoint 1 1;
    let d : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
      fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q;
    let R := fun (y : TY) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q);
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (φ q)⁻¹) → (∀ q, 0 < φ q) →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e p, p ∈ endRegion e ↔
          ∃ (z : UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉
              Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (TY₁ : Submodule ℝ TY)
      (hTY₁ : (TY₁ : Set TY) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric μ S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ ≃L[ℝ] TY₁)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ,
        R (IY f) =ᵐ[μ] fun q => targetFrame q (f q)) →
      ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace μ 1))
        (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (IX : X ≃L[ℝ] SX)
        (PRef : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 φ 0 SX TY₁
          (IY.toContinuousLinearMap.comp (PRef.comp IX.symm.toContinuousLinearMap)) →
      ∀ (s : Completion.Surface disk)
        (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
        (f : Model 4 → ℝ), GivenNormalizedNativeTensorRows S hGeom s B f →
      ∀ (Q : Set (Model 4)), IsCompact Q →
        Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        (∀ (j : ℤ) z, z ∈ Q → ASDAdjoint.deckCoordinates ν j z ∈ Q) →
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
      let phiCover := ASDGeometry.uniformizingMap S.completion ν C.chart
      let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → Model 4)
        ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
      let Native := originalNativeSobolevSubmodule S 1 1
      ∀ (x : X) (r : Native),
        (IX x : ASDLinearization.SourceSpace μ 1) =
          (r : ASDDomains.JetSpace S.measure 1 1) →
      ∀ theta : Model 4 → ContinuousMultilinearMap ℝ
          (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel,
        ContDiff ℝ ∞ theta → tsupport theta ⊆ Q →
        (∀ (j : ℤ) (z : Model 4) (v : Fin 1 → Model 4),
          theta (ASDAdjoint.deckCoordinates ν j z)
            (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
              C.isotropy j (theta z v)) →
        (∀ᵐ q ∂S.measure, q.val ∉ phiCover '' Q →
          (r : ASDDomains.JetSpace S.measure 1 1) 0 q = 0) →
        ((fun z : Z => (r : ASDDomains.JetSpace S.measure 1 1) 0 (pc z)) =ᵐ[cover]
          fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (pc z) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 1 (theta z.val))) →
          ∃ Tn : ASDAdjoint.CovariantTensor S.bundle 2,
            ((fun q => R (IY (PRef x)) q) =ᵐ[μ] fun q =>
              nativeFirstRows (preferredOrientationSign G q)
                (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
                  q ASDDomains.coefficientBasis (Tn q))) ∧
            ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
              actualOriginalCoverTensorReturnAt S hGeom s z 2
                (actualNormalizedCoverTensorOperator S hGeom s 1 B f theta z.val) =
                Tn (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro φ μ TY Core jet d R hWeight hInverse hPositive isR hRegular
    endRegion hOpen hRegion TY1 hTY1 IY targetFrame hRead
    SX X _ _ IX PRef hPRef s B f hGiven Q hQ hQU hInv
    C Z pc phiCover rho cover Native x r hIX theta hTheta hSupport hDeck hOutside hReturn
  obtain ⟨b,hTensor,hCore⟩ :=
    actual_source_frames_identify_the_same_smooth_axis_return_with_its_original_core
      S hFrame hGeom hP s 1 1 Q hQ hQU hInv theta hTheta hSupport hDeck r hOutside hReturn
  have hJet : (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 1 b : ASDDomains.JetSpace S.measure 1 1) =
        (r : ASDDomains.JetSpace S.measure 1 1) :=
    congrArg (fun y : Native => (y : ASDDomains.JetSpace S.measure 1 1)) hCore
  have hX : (IX x : ASDLinearization.SourceSpace μ 1) = jet b := hIX.trans hJet.symm
  exact same_given_reference_return_core_has_the_literal_original_normalized_cover_operator
    S hGeom hWeight hInverse hPositive isR hRegular endRegion hOpen hRegion
    TY1 hTY1 IY targetFrame hRead SX X IX PRef hPRef s B f hGiven
    b x hX theta hTheta.contDiffOn hDeck hTensor

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualGivenReferenceNativeReturn

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualGivenReferenceNativeReturn.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualNormalizedReferenceNativeAverage.lean -/
section
noncomputable section
open Set Function Filter Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDMeasuredPRO002ActualNormalizedCoverDeckNaturality
open OriginalASDMeasuredPRO002ActualNormalizedReferencePlateau
open OriginalASDMeasuredPRO002ActualNativeDeckProjection
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNormalizedReferenceNativeAverage
universe u
abbrev V := Model 4
abbrev Tensor (p : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
abbrev Coordinates (p : ℕ) := EuclideanSpace ℝ
  (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
local instance (p : ℕ) : NormedAddCommGroup (Tensor p) := ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (Tensor p) := ContinuousMultilinearMap.normedSpace

/-- The original supported cutoff's deck identity on the original source
extends to its literal zero outside that source. The source is unchanged. -/
theorem same_supported_original_cutoff_has_its_global_literal_deck_identity
    {G : Type*} [Group G] (D : G →* (V ≃ₗᵢ[ℝ] V))
    (U : Set V) (chi : V → ℝ)
    (hMaps : ∀ g : G,MapsTo (D g : V → V) U U)
    (hSupport : tsupport chi ⊆ U)
    (hInside : ∀ (g : G) (z : V),z ∈ U → chi (D g z) = chi z) :
    ∀ (g : G) (z : V),chi (D g z) = chi z := by
  intro g z
  by_cases hz : z ∈ U
  · exact hInside g z hz
  · have hDz : D g z ∉ U := by
      intro h
      have hi := hMaps g⁻¹ h
      have he : D g⁻¹ (D g z) = z := by
        rw [map_inv]
        exact (D g).symm_apply_apply z
      rw [he] at hi
      exact hz hi
    rw [image_eq_zero_of_notMem_tsupport (fun h => hDz (hSupport h)),
      image_eq_zero_of_notMem_tsupport (fun h => hz (hSupport h))]

/-- The same retained plateau and full native derivative tensor average
project to the finite average of the same original scalar/self-dual rows.
The derivative coordinate action is converted to original point values by
the actual source/fiber deck group; no target realization is reselected. -/
theorem same_actual_plateau_reference_average_has_the_original_native_first_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk)
      (B : V → V →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
      (f : V → ℝ),
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
    ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype Gamma],
      (∀ h : Gamma,∃ j : ℤ,
        (∀ z : V,h.val.1 z = ASDAdjoint.deckCoordinates nu j z) ∧
        (∀ a : ASDAdjoint.AdjointModel,h.val.2 a = C.isotropy j a)) →
    ∀ (hMaps : ∀ h : Gamma,MapsTo (h.val.1.symm : V → V) Z Z)
      (coord1 : Tensor 1 ≃L[ℝ] Coordinates 1) (coord2 : Tensor 2 ≃L[ℝ] Coordinates 2)
      (R1 : Gamma →* (Coordinates 1 ≃ₗᵢ[ℝ] Coordinates 1))
      (R2 : Gamma →* (Coordinates 2 ≃ₗᵢ[ℝ] Coordinates 2)),
      (∀ (h : Gamma) (T : Tensor 2),R2 h (coord2 T) = coord2
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
        (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
      let Op := actualNormalizedCoverTensorOperator S hGeom s 1 B f
      let Pcoord := fun (c : V → Coordinates 1) (z : V) => coord2
        (Op (fun y => coord1.symm (c y)) z)
      let point := fun (z : Z) (theta : Tensor 2) =>
        nativeFirstRows (preferredOrientationSign S.completion (pc z))
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            (pc z) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 2 theta))
    ∀ (chi eta : V → ℝ),ContDiff ℝ ∞ eta →
      tsupport chi ⊆ interior {z | eta z = 1} →
      (∀ (h : Gamma) (z : V),chi (D h z) = chi z) →
      (∀ (c : V → Coordinates 1),ContDiff ℝ ∞ c →
        ∀ (h : Gamma) (z : V),z ∈ Z →
          Pcoord (fun y => R1 h (c ((D h).symm y))) z =
            R2 h (Pcoord c ((D h).symm z))) →
    ∀ (c : V → Coordinates 1),ContDiff ℝ ∞ c →∀ z : Z,
      let before := fun h : Gamma => (⟨h.val.1.symm z.val,hMaps h z.property⟩ : Z)
      chi z.val • point z (Op (fun y => coord1.symm
        ((Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma,
          R1 h (eta ((D h).symm y) • c ((D h).symm y)))) z.val) =
        chi z.val • ((Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma,
          point (before h) (Op (fun y => coord1.symm (c y)) (before h).val)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s B f C Z pc Gamma _ hActual hMaps coord1 coord2 R1 R2 hAction2
    D Op Pcoord point chi eta hEta hPlateau hChiDeck hNatural c hc z before
  obtain ⟨ret,hRet⟩ :=
    OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn.same_cover_coordinates_have_the_actual_pointwise_native_zero_return
      S hGeom s 2 coord2
  have hPlateauRow := same_retained_plateau_commutes_with_the_actual_averaged_reference_row
    S hGeom s 1 B f coord1 coord2 D R1 R2 Z chi eta hEta hPlateau hChiDeck
    hNatural c hc z.val z.property
  let project := (nativeFirstRows (preferredOrientationSign S.completion (pc z))).comp (ret z)
  have hNativePlateau :
      chi z.val • project (Pcoord
        (fun y => (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma,
          R1 h (eta ((D h).symm y) • c ((D h).symm y))) z.val) =
      chi z.val • project ((Fintype.card Gamma : ℝ)⁻¹ •
        ∑ h : Gamma,R2 h (Pcoord c ((D h).symm z.val))) := by
    simpa only [project.map_smul] using congrArg project hPlateauRow
  have hSum := same_actual_tensor_deck_average_has_its_literal_native_point_sum
    S hGeom s 2 Gamma hActual hMaps coord2 R2 hAction2 (Pcoord c) z
  have hProjected := congrArg
    (nativeFirstRows (preferredOrientationSign S.completion (pc z))) hSum
  simp only [(nativeFirstRows (preferredOrientationSign S.completion (pc z))).map_smul,
    map_sum (nativeFirstRows (preferredOrientationSign S.completion (pc z)))] at hProjected
  have hBase (h : Gamma) : pc (before h) = pc z := by
    obtain ⟨j,hD,_⟩ := hActual h⁻¹
    apply Subtype.ext
    change ASDGeometry.uniformizingMap S.completion nu C.chart (h.val.1.symm z.val) =
      ASDGeometry.uniformizingMap S.completion nu C.chart z.val
    rw [show h.val.1.symm z.val = ASDAdjoint.deckCoordinates nu j z.val from hD z.val,
      C.deck_base j z.val z.property.1]
  have hLiteral (w : Z) (a : Tensor 2) : project (coord2 a) =
      nativeFirstRows (preferredOrientationSign S.completion (pc z))
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 a)) := by
    change nativeFirstRows _ (ret z (coord2 a)) = _
    rw [hRet,coord2.symm_apply_apply]
    rfl
  rw [hLiteral z] at hNativePlateau
  apply hNativePlateau.trans
  apply congrArg (chi z.val • ·)
  change nativeFirstRows _ (ret z _) = _
  rw [hRet]
  apply hProjected.trans
  apply congrArg ((Fintype.card Gamma : ℝ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro h _
  dsimp only [point,Pcoord]
  rw [coord2.symm_apply_apply]
  have hSign := congrArg (preferredOrientationSign S.completion) (hBase h)
  rw [hSign]
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNormalizedReferenceNativeAverage

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualNormalizedReferenceNativeAverage.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualTargetNativePointAverage.lean -/
section
noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDMeasuredPRO002ActualNativeDeckProjection
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 160000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualTargetNativePointAverage
universe u

private theorem withLp_pair_finite_average
    {F H I : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup H] [Module ℝ H] [Fintype I]
    (a : ℝ) (f : I → F) (g : I → H) :
    WithLp.toLp 2 (a • ∑ i,f i,a • ∑ i,g i) =
      a • ∑ i,WithLp.toLp 2 (f i,g i) := by
  classical
  have hSum (t : Finset I) :
      (∑ i ∈ t,(f i,g i)) = (∑ i ∈ t,f i,∑ i ∈ t,g i) := by
    induction t using Finset.induction_on with
    | empty => rfl
    | @insert i t hi ih =>
        simp only [Finset.sum_insert hi,ih]
        rfl
  rw [←WithLp.toLp_smul,←WithLp.toLp_sum,hSum]
  rfl

/-- The same full scalar and two-tensor deck averages give the literal
finite average in the original native target pair. The two coordinate
systems and their two actual tensor actions remain fixed. -/
theorem same_actual_target_deck_average_has_its_literal_native_pair_sum
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk),
      let C := S.atlas.charts s
      let V := Model 4
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let A0 := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 0)
      let A2 := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 2)
    ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype Gamma],
      (∀ h : Gamma,∃ j : ℤ,
        (∀ z : V,h.val.1 z = ASDAdjoint.deckCoordinates nu j z) ∧
        (∀ a : ASDAdjoint.AdjointModel,h.val.2 a = C.isotropy j a)) →
    ∀ (hMaps : ∀ h : Gamma,MapsTo (h.val.1.symm : V → V) Z Z)
      (coord0 : ScalarTensor ≃L[ℝ] A0) (coord2 : TwoTensor ≃L[ℝ] A2)
      (R0 : Gamma →* (A0 ≃ₗᵢ[ℝ] A0)) (R2 : Gamma →* (A2 ≃ₗᵢ[ℝ] A2)),
      (∀ (h : Gamma) (T : ScalarTensor),R0 h (coord0 T) = coord0
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      (∀ (h : Gamma) (T : TwoTensor),R2 h (coord2 T) = coord2
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
    ∀ (values0 : V → A0) (values2 : V → A2) (z : Z),
      let before := fun h : Gamma => (⟨h.val.1.symm z.val,hMaps h z.property⟩ : Z)
      WithLp.toLp 2
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0
            (coord0.symm ((Fintype.card Gamma : ℝ)⁻¹ •
              ∑ h : Gamma,R0 h (values0 (h.val.1.symm z.val))))),
         CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2
            (coord2.symm ((Fintype.card Gamma : ℝ)⁻¹ •
              ∑ h : Gamma,R2 h (values2 (h.val.1.symm z.val)))))) =
        (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma,WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            (pc (before h)) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s (before h) 0
              (coord0.symm (values0 (before h).val))),
           CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            (pc (before h)) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s (before h) 2
              (coord2.symm (values2 (before h).val)))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s C V Z pc A0 A2 Gamma _ hActual hMaps coord0 coord2 R0 R2 hAction0 hAction2
    values0 values2 z before
  have h0 := same_actual_tensor_deck_average_has_its_literal_native_point_sum
    S hGeom s 0 Gamma hActual hMaps coord0 R0 hAction0 values0 z
  have h2 := same_actual_tensor_deck_average_has_its_literal_native_point_sum
    S hGeom s 2 Gamma hActual hMaps coord2 R2 hAction2 values2 z
  have hPair := congrArg₂ (fun a b => WithLp.toLp 2 (a,b)) h0 h2
  exact hPair.trans (withLp_pair_finite_average _ _ _)

/-- On the original inner cutoff, the same outer plateau disappears from
the target's actual finite deck return. This is the order-zero target side
of the reverse reference row and keeps every scalar and two-tensor entry. -/
theorem same_actual_plateau_keeps_the_returned_native_target_average
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk),
      let C := S.atlas.charts s
      let V := Model 4
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let A0 := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 0)
      let A2 := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 2)
    ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype Gamma],
      (∀ h : Gamma,∃ j : ℤ,
        (∀ z : V,h.val.1 z = ASDAdjoint.deckCoordinates nu j z) ∧
        (∀ a : ASDAdjoint.AdjointModel,h.val.2 a = C.isotropy j a)) →
    ∀ (hMaps : ∀ h : Gamma,MapsTo (h.val.1.symm : V → V) Z Z)
      (coord0 : ScalarTensor ≃L[ℝ] A0) (coord2 : TwoTensor ≃L[ℝ] A2)
      (R0 : Gamma →* (A0 ≃ₗᵢ[ℝ] A0)) (R2 : Gamma →* (A2 ≃ₗᵢ[ℝ] A2)),
      (∀ (h : Gamma) (T : ScalarTensor),R0 h (coord0 T) = coord0
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      (∀ (h : Gamma) (T : TwoTensor),R2 h (coord2 T) = coord2
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      let point0 := fun (z : Z) (a : A0) =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0 (coord0.symm a))
      let point2 := fun (z : Z) (a : A2) =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm a))
    ∀ (chi eta : V → ℝ),tsupport chi ⊆ interior {z | eta z = 1} →
      (∀ (h : Gamma) (z : V),chi (h.val.1 z) = chi z) →
    ∀ (values0 : V → A0) (values2 : V → A2) (z : Z),
      let before := fun h : Gamma => (⟨h.val.1.symm z.val,hMaps h z.property⟩ : Z)
      chi z.val • WithLp.toLp 2
        (point0 z ((Fintype.card Gamma : ℝ)⁻¹ •
          ∑ h : Gamma,R0 h (eta (before h).val • values0 (before h).val)),
         point2 z ((Fintype.card Gamma : ℝ)⁻¹ •
          ∑ h : Gamma,R2 h (eta (before h).val • values2 (before h).val))) =
        chi z.val • ((Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma,WithLp.toLp 2
          (point0 (before h) (values0 (before h).val),
           point2 (before h) (values2 (before h).val))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s C V Z pc A0 A2 Gamma _ hActual hMaps coord0 coord2 R0 R2 hAction0 hAction2
    point0 point2 chi eta hPlateau hChi values0 values2 z before
  by_cases hZero : chi z.val = 0
  · simp only [hZero,zero_smul]
  have hSum := same_actual_target_deck_average_has_its_literal_native_pair_sum
    S hGeom s Gamma hActual hMaps coord0 coord2 R0 R2 hAction0 hAction2
    (fun x => eta x • values0 x) (fun x => eta x • values2 x) z
  apply (congrArg (chi z.val • ·) hSum).trans
  apply congrArg (chi z.val • ·)
  apply congrArg ((Fintype.card Gamma : ℝ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro h _
  have hBefore : chi (before h).val ≠ 0 := by
    have hValue := hChi h (h.val.1.symm z.val)
    rw [LinearIsometryEquiv.apply_symm_apply] at hValue
    exact hValue ▸ hZero
  have hEta : eta (before h).val = 1 :=
    show (before h).val ∈ {z | eta z = 1} from
      interior_subset (hPlateau (subset_tsupport chi hBefore))
  change WithLp.toLp 2
      (point0 (before h) (eta (before h).val • values0 (before h).val),
       point2 (before h) (eta (before h).val • values2 (before h).val)) =
    WithLp.toLp 2
      (point0 (before h) (values0 (before h).val),
       point2 (before h) (values2 (before h).val))
  rw [hEta,one_smul,one_smul]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualTargetNativePointAverage

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualTargetNativePointAverage.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualNormalizedAffinePointRows.lean -/
section
noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002HigherFullAxisFirstJetCoordinates
open OriginalASDRegularSourcePRO002HigherFullAxisAffineFirstJet
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherFullAxisReferenceCoefficient
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDMeasuredPRO002ActualAffineTwelveRows
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualSignedTargetNativeFiber
open OriginalASDMeasuredPRO002ActualSignedCovariantTarget
open OriginalASDMeasuredPRO002ActualCovariantNativeTargetRows
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000

open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

open OriginalASDMeasuredPRO002GivenAffineReferenceTargetRows
open OriginalASDMeasuredPRO002ActualNormalizedCoverDeckNaturality

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNormalizedAffinePointRows
universe u
abbrev V := Model 4
local instance : NormedAddCommGroup CoverOneTensor := ContinuousMultilinearMap.normedAddCommGroup
local instance : NormedSpace ℝ CoverOneTensor := ContinuousMultilinearMap.normedSpace

/-- The actual normalized cover tensor at one fixed point gives precisely
the same signed affine target row. No global equivariance is assumed for
the test tensor; the tensor returned at this very point is used. -/
theorem same_actual_normalized_cover_point_has_the_literal_signed_affine_reference_target
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk),
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource S.completion nu C.chart
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    ∀ (B : V → V →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
        S.reference.val.val S.nativeAdjoint B →
    ∀ (f : V → ℝ) (theta : V → CoverOneTensor)
      (center : V) (L : V ≃L[ℝ] V) (z : Z),
      DifferentiableAt ℝ theta z.val → DifferentiableAt ℝ f z.val →
      let x := L.symm (z.val-center)
      let coord := fun y : V => center+L y
      let read := fun y : V => tensorBodyRead ((theta (coord y)).compContinuousLinearMap
        (fun _ : Fin 1 => L.toContinuousLinearMap))
      let phi := fun y : V => f (coord y)
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      let idx := fun c : Fin 3 => Fin.cast color_dimension.symm c
      let kappa := fun c d l : Fin 3 => b.repr
        (originalModelCommutatorBilinear (b (idx d)) (b (idx l))) (idx c)
      let g := fun y : V => affineCoverGram (CovariantSobolev.metricGram gc (coord y)) L
      let Gamma := fun (y : V) (j i o : Fin 4) =>
        (L.symm (originalCoverChristoffelLinear gc (coord y) (L (e j)) (L (e i)))).ofLp o
      let Aref := fun (y : V) (c : Fin 3) (j : Fin 4) =>
        b.repr (originalModelAdjointCoefficientRecovery (B (coord y) (L (e j)))) (idx c)
      let q := ASDAdjoint.coverPoint nu C.chart z
      let dir := fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z (L (e i))
    ∀ (epsilon : ℝ),
      (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) = epsilon →
      (g x).PosDef → (actualSignedTargetCrossBlock (g x) epsilon).det ≠ 0 →
      let row := (∑ j : Fin 4, signedPrincipal (g x) epsilon j (fderiv ℝ read x (e j))) +
        signedLowerCoefficient kappa g epsilon Gamma Aref phi x (read x)
      let full := actualSignedTargetRestore (g x) epsilon row
      nativeFirstRows (preferredOrientationSign S.completion q)
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          q ASDDomains.coefficientBasis (actualOriginalCoverTensorReturnAt S hGeom s z 2
            (actualNormalizedCoverTensorOperator S hGeom s 1 B f theta z.val))) =
        WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            q ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 0 (actualTargetAffineScalar L full)),
           CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            q ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 2 (actualTargetAffineTwo L full))) := by
  classical
  let actualPointAmbientCharts := S.completion.ambientCharts
  let actualPointAmbientManifold := S.completion.ambientManifold
  let actualPointFiberBundle := S.adjoint.fiberBundle
  let actualPointVectorBundle := S.adjoint.vectorBundle
  let actualPointSmoothBundle := S.adjoint.smoothBundle
  intro s C U Z gc B hB f theta center L z hTheta hF
    x coord read phi e b idx kappa g Gamma Aref q dir epsilon hOrientation hPos hDet row full
  let tensor := actualOriginalCoverTensorReturnAt S hGeom s z 2
    (actualNormalizedCoverTensorOperator S hGeom s 1 B f theta z.val)
  let Tn : ASDAdjoint.CovariantTensor S.bundle 2 := Function.update (fun _ => 0) q tensor
  have hPoint : Tn q = tensor := by simp only [Tn,Function.update_self]
  have hNative (v : Fin 2 → V) :
      C.fiberIsometry z (Tn q (fun i => ASDAdjoint.coverTangent nu C.chart z (v i))) =
        actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z.val v +
          (f z.val)⁻¹ • actualCoverFirstJetScalarSymbol 1
            (fderiv ℝ f z.val) (theta z.val) v := by
    have h := congrArg (fun A => C.fiberIsometry z
      (A (fun i => ASDAdjoint.coverTangent nu C.chart z (v i)))) hPoint
    apply h.trans
    let frame := actualOriginalCoverNativeFrameEquiv S hGeom s z
    let op : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V)
        ASDAdjoint.AdjointModel :=
      actualNormalizedCoverTensorOperator S hGeom s 1 B f theta z.val
    have hArgs : (fun i : Fin 2 => frame.symm (frame (v i))) = v := by
      funext i
      exact frame.symm_apply_apply (v i)
    have hOperator : op v =
        actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z.val v +
          (f z.val)⁻¹ • actualCoverFirstJetScalarSymbol 1
            (fderiv ℝ f z.val) (theta z.val) v := rfl
    change C.fiberIsometry z ((C.fiberIsometry z).symm
      (op (fun i : Fin 2 => frame.symm (frame (v i))))) = _
    exact ((C.fiberIsometry z).apply_symm_apply _).trans
      ((congrArg op hArgs).trans hOperator)
  run_tac do Lean.logInfo "BODY_LOW_V007_AFTER_H_NATIVE"
  have hRead := congrArg (fun a =>
    nativeFirstRows (preferredOrientationSign S.completion q)
      (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis a)) hPoint
  run_tac do Lean.logInfo "BODY_LOW_V007_AFTER_H_READ"
  have hParent :
      nativeFirstRows (preferredOrientationSign S.completion q)
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          q ASDDomains.coefficientBasis (Tn q)) =
      WithLp.toLp 2
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          q ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0 (actualTargetAffineScalar L full)),
         CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          q ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 (actualTargetAffineTwo L full))) := by
    run_tac do Lean.logInfo "BODY_LOW_V007_BEFORE_PARENT_EXACT"
    -- Build the same fixed parent application without elaborating its large
    -- dependent argument types again. The exact equality above and every
    -- argument are still checked by the ordinary declaration kernel.
    run_tac do
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.withContext do
        let localExpr (name : Lean.Name) : Lean.MetaM Lean.Expr := do
          return (← Lean.Meta.getLocalDeclFromUserName name).toExpr
        -- Instantiate only literal lets at the stored telescope head.
        -- In particular, do not delta-reduce the original tensor/readout.
        let headOnly (fuel : Nat) (type : Lean.Expr) : Lean.MetaM Lean.Expr := do
          let mut current := type
          for _ in [:fuel] do
            match current with
            | .letE _ _ value body _ => current := body.instantiate1 value
            | .mdata _ body => current := body
            | _ => return current
          Lean.throwError "Affine reference target has an unexpected let spine"
        let parentName :=
          ``KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenAffineReferenceTargetRows.same_given_normalized_tensor_has_the_literal_signed_affine_reference_target
        let info ← Lean.getConstInfo parentName
        let sourceType ← headOnly 32 (← Lean.Meta.getLocalDeclFromUserName `S).type
        unless sourceType.getAppFn.isConstOf
            ``KnotHolonomy.FullContracts20261013.ASDSetup.Raw do
          Lean.throwError "The original Raw setup did not retain its literal type"
        let levels := sourceType.getAppFn.constLevels!
        unless info.levelParams == [`u] && levels.length == 1 do
          Lean.throwError "Unexpected universe telescope in the fixed affine reference target"
        let mut args : Array Lean.Expr := #[]
        for name in #[`K, `disk, `nu, `omega, `S, `hGeom, `s, `B, `hB,
            `f, `theta, `Tn, `center, `L, `z, `hTheta, `hF, `hNative,
            `epsilon, `hOrientation, `hPos, `hDet] do
          args := args.push (← localExpr name)
        unless args.size == 22 do
          Lean.throwError "Affine reference target application requires its exact 22 arguments"
        Lean.logInfo "BODY_LOW_V007_PARENT_ARGUMENTS_READY"
        let mut resultType := info.type.instantiateLevelParams info.levelParams levels
        for i in [:args.size] do
          let .forallE _ _ body _ ← headOnly 32 resultType
            | Lean.throwError "Affine reference target telescope ended before argument {i}"
          resultType := body.instantiate1 args[i]!
        let finalResultType ← headOnly 32 (← Lean.instantiateMVars resultType)
        unless finalResultType.isAppOfArity ``Eq 3 do
          Lean.throwError "The fixed affine reference target no longer returns its original equality"
        let result ← Lean.instantiateMVars
          (Lean.mkAppN (Lean.mkConst parentName levels) args)
        if result.hasMVar || result.hasLooseBVars ||
            finalResultType.hasMVar || finalResultType.hasLooseBVars then
          Lean.throwError "An unresolved expression remained in the affine reference target application"
        Lean.logInfo "BODY_LOW_V007_PARENT_TYPE_INSTANTIATED"
        goal.assign result
      Lean.Elab.Tactic.replaceMainGoal []
  run_tac do Lean.logInfo "BODY_LOW_V007_AFTER_PARENT_EXACT"
  exact hRead.symm.trans hParent

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNormalizedAffinePointRows

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualNormalizedAffinePointRows.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualInverseAffineReferencePointRows.lean -/
section
noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002HigherFullAxisFirstJetCoordinates
open OriginalASDRegularSourcePRO002HigherFullAxisAffineFirstJet
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherFullAxisReferenceCoefficient
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualNormalizedCoverDeckNaturality
open OriginalASDMeasuredPRO002ActualNormalizedAffinePointRows
open OriginalASDMeasuredPRO002ActualFourierReferenceRows
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 160000

open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualInverseAffineReferencePointRows
universe u
abbrev V := Model 4
local instance : NormedAddCommGroup CoverOneTensor := ContinuousMultilinearMap.normedAddCommGroup
local instance : NormedSpace ℝ CoverOneTensor := ContinuousMultilinearMap.normedSpace

/-- The original inverse affine body test, with the actual retained
principal and lower rows, has the literal normalized native point output.
This applies to the original Fourier tests without requiring them to be
compactly supported before the retained return cutoff is applied. -/
theorem same_actual_inverse_affine_test_has_its_literal_normalized_reference_point
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk),
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    ∀ (B : V → V →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
        S.reference.val.val S.nativeAdjoint B →
    ∀ (f : V → ℝ) (center : V) (L : V ≃L[ℝ] V)
      (test : V → BodyValue),ContDiff ℝ ∞ test →
      let back := fun z : V => L.symm (z-center)
      let coord := fun x : V => center+L x
      let backward : BodyValue →L[ℝ] CoverOneTensor :=
        (ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin 1 => L.symm.toContinuousLinearMap)).comp tensorBodyReturn
      let theta := fun z : V => backward (test (back z))
      let phi := fun x : V => f (coord x)
      let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let basis := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
      let idx := fun c : Fin 3 => Fin.cast color_dimension.symm c
      let kappa := fun c d l : Fin 3 => basis.repr
        (originalModelCommutatorBilinear (basis (idx d)) (basis (idx l))) (idx c)
      let g := fun x : V => affineCoverGram (CovariantSobolev.metricGram gc (coord x)) L
      let Gamma := fun (x : V) (j i o : Fin 4) =>
        (L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i)))).ofLp o
      let Aref := fun (x : V) (c : Fin 3) (j : Fin 4) =>
        basis.repr (originalModelAdjointCoefficientRecovery (B (coord x) (L (e j)))) (idx c)
    ∀ (epsilon : ℝ) (Aper : Fin 4 → V → BodyValue →L[ℝ] BodyValue)
      (Bper : V → BodyValue →L[ℝ] BodyValue) (z : Z),
      DifferentiableAt ℝ f z.val →
      (∀ j,Aper j (back z.val) = signedPrincipal (g (back z.val)) epsilon j) →
      Bper (back z.val) = signedLowerCoefficient kappa g epsilon Gamma Aref phi (back z.val) →
      let q := ASDAdjoint.coverPoint nu C.chart z
      let dir := fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z (L (e i))
      (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) = epsilon →
      (g (back z.val)).PosDef →
      (actualSignedTargetCrossBlock (g (back z.val)) epsilon).det ≠ 0 →
      let row := (∑ j : Fin 4,Aper j (back z.val)
        (fderiv ℝ test (back z.val) (e j))) + Bper (back z.val) (test (back z.val))
      let full := actualSignedTargetRestore (g (back z.val)) epsilon row
      nativeFirstRows (preferredOrientationSign S.completion q)
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          q ASDDomains.coefficientBasis (actualOriginalCoverTensorReturnAt S hGeom s z 2
            (actualNormalizedCoverTensorOperator S hGeom s 1 B f theta z.val))) =
        WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            q ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 0 (actualTargetAffineScalar L full)),
           CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            q ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 2 (actualTargetAffineTwo L full))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s C Z gc B hB f center L test hTest back coord backward theta phi e basis idx
    kappa g Gamma Aref epsilon Aper Bper z hf hA hLower q dir hOrientation hPos hDet row full
  have hBack : ContDiff ℝ ∞ back := L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hTheta : ContDiff ℝ ∞ theta := backward.contDiff.comp (hTest.comp hBack)
  have hRead := (same_original_affine_body_test_recovers_its_zero_and_derivative
    center L test).1
  have hPoint := same_actual_normalized_cover_point_has_the_literal_signed_affine_reference_target
    S hGeom s B hB f theta center L z (hTheta.differentiable (by simp) z.val) hf
      epsilon hOrientation hPos hDet
  change (fun x : V => tensorBodyRead ((theta (coord x)).compContinuousLinearMap
    (fun _ : Fin 1 => L.toContinuousLinearMap))) = test at hRead
  dsimp only at hPoint
  rw [hRead] at hPoint
  have hReadPoint := congrFun hRead (back z.val)
  rw [hReadPoint] at hPoint
  have hRow : (∑ j : Fin 4,signedPrincipal (g (back z.val)) epsilon j
      (fderiv ℝ test (back z.val) (e j))) +
        signedLowerCoefficient kappa g epsilon Gamma Aref phi (back z.val) (test (back z.val)) = row := by
    change _ = (∑ j : Fin 4,Aper j (back z.val)
      (fderiv ℝ test (back z.val) (e j))) + Bper (back z.val) (test (back z.val))
    simp only [hA,hLower]
  rw [hRow] at hPoint
  exact hPoint

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualInverseAffineReferencePointRows

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualInverseAffineReferencePointRows.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualFourierTargetNativeRows.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDMeasuredPRO002AffineBodyFirstReads
open OriginalASDMeasuredPRO002FiniteDeckFirstReads
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualFourierReferenceRows
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 160000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualFourierTargetNativeRows
universe u
abbrev V := Model 4
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The already selected original target return has its literal native
scalar and two-form finite averages on the actual periodic output of each
original Fourier test. Its original IY and actual target maps stay fixed. -/
theorem same_original_target_return_reads_the_actual_fourier_operator_as_its_native_average
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel _
    let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)) (IY : Y ≃L[ℝ] TY)
      (s : Completion.Surface disk) (center : V) (L : V ≃L[ℝ] V) (Q : Set V),
      IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      (∀ (j : ℤ) (x : V),x ∈ Q → ASDAdjoint.deckCoordinates nu j x ∈ Q) →
      0 < |LinearMap.det L.toLinearEquiv.toLinearMap| →
      Measure.map (fun x : V => center+L x) (volume : Measure V) =
        ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume →
      Q ⊆ (fun x : V => center+L x) ''
        {x : V | ∀ i : Fin 4,x.ofLp i ∈ Ioc (-Real.pi) Real.pi} →
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let flat := (volume : Measure V).restrict Q
      let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → V)
        ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let g := fun x : V => affineCoverGram (CovariantSobolev.metricGram gc x) L
      let A0 := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 0)
      let A2 := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 2)
      let back := fun x : V => L.symm (x-center)
      let read := fun (y : TY) (q : P) => WithLp.toLp 2
        ((WithLp.ofLp y.val).1 0 q,(WithLp.ofLp y.val).2 0 q)
    ∀ (Gamma : Type*) [Group Gamma] [Fintype Gamma]
      (D : Gamma →* (V ≃ₗᵢ[ℝ] V)),
      (∀ h : Gamma,MeasurePreserving ((D h).symm : V → V) flat flat) →
    ∀ (coord0 : ScalarTensor ≃L[ℝ] A0) (coord2 : TwoTensor ≃L[ℝ] A2)
      (Rho0 : Gamma →* (A0 ≃ₗᵢ[ℝ] A0)) (Rho2 : Gamma →* (A2 ≃ₗᵢ[ℝ] A2))
      (epsilon : ℝ) (eta : V → ℝ),
      let matrix0 := fun x : V => eta x •
        ((coord0.toContinuousLinearMap.comp (actualTargetAffineScalar L)).comp
          (actualSignedTargetRestore (g x) epsilon))
      let matrix2 := fun x : V => eta x •
        ((coord2.toContinuousLinearMap.comp (actualTargetAffineTwo L)).comp
          (actualSignedTargetRestore (g x) epsilon))
    ∀ (J0 : PeriodicBodyL2 →L[ℝ] Lp A0 2 flat)
      (J2 : PeriodicBodyL2 →L[ℝ] Lp A2 2 flat)
      (R0 : PeriodicBodyL2 →L[ℝ] originalNativeSobolevSubmodule S 0 0)
      (R2 : PeriodicBodyL2 →L[ℝ] originalNativeSobolevSubmodule S 2 0)
      (N : PeriodicBodyL2 →L[ℝ] Y),
      (∀ u,(fun x => J0 u x) =ᵐ[flat]
        deckSmoothAverage D Rho0 (fun x => matrix0 x (u (physicalToTorus (back x))))) →
      (∀ u,(fun x => J2 u x) =ᵐ[flat]
        deckSmoothAverage D Rho2 (fun x => matrix2 x (u (physicalToTorus (back x))))) →
      (∀ u,(fun z : Z => (R0 u : ASDDomains.JetSpace S.measure 0 0) 0 (pc z)) =ᵐ[cover]
        fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0 (coord0.symm (J0 u z.val)))) →
      (∀ u,(fun z : Z => (R2 u : ASDDomains.JetSpace S.measure 2 0) 0 (pc z)) =ᵐ[cover]
        fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm (J2 u z.val)))) →
      (∀ u,(fun q => read (IY (N u)) q) =ᵐ[S.measure] fun q => WithLp.toLp 2
        ((R0 u : ASDDomains.JetSpace S.measure 0 0) 0 q,
          (R2 u : ASDDomains.JetSpace S.measure 2 0) 0 q)) →
    ∀ (Aper : Fin 4 → V → BodyValue →L[ℝ] BodyValue) (hAper : ∀ j,Continuous (Aper j))
      (Bper : V → BodyValue →L[ℝ] BodyValue) (hBper : Continuous Bper)
      (c : BodyDenseCoefficients),
      let u := actualPeriodicFirstBodyOperator Aper hAper Bper hBper (actualBodyFourierCoefficients c)
      let row := fun x : V => (∑ j : Fin 4,Aper j (back x)
        (fderiv ℝ (bodyDenseSmooth c) (back x) (EuclideanSpace.single j (1 : ℝ)))) +
          Bper (back x) (bodyDenseSmooth c (back x))
      let theta0 := fun x : V => actualTargetAffineScalar L
        (actualSignedTargetRestore (g x) epsilon (row x))
      let theta2 := fun x : V => actualTargetAffineTwo L
        (actualSignedTargetRestore (g x) epsilon (row x))
      (fun z : Z => read (IY (N u)) (pc z)) =ᵐ[cover] fun z => WithLp.toLp 2
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0
            (coord0.symm (deckSmoothAverage D Rho0 (fun x => eta x • coord0 (theta0 x)) z.val))),
         CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2
            (coord2.symm (deckSmoothAverage D Rho2 (fun x => eta x • coord2 (theta2 x)) z.val)))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro Y TY IY s center L Q hQ hQU hInv hJac hMap hBox C Z pc flat rho cover gc g A0 A2
    back read Gamma _ _ D hMP coord0 coord2 Rho0 Rho2 epsilon eta matrix0 matrix2
    J0 J2 R0 R2 N hJ0 hJ2 hR0 hR2 hN Aper hAper Bper hBper c u row theta0 theta2
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨_hMapCover,hCover,hSub⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  have hj0 := same_given_axis_target_read_keeps_its_literal_original_fourier_output
    center L hJac hMap Q hQ hBox Aper hAper Bper hBper D Rho0 hMP matrix0 J0 hJ0 c
  have hj2 := same_given_axis_target_read_keeps_its_literal_original_fourier_output
    center L hJac hMap Q hQ hBox Aper hAper Bper hBper D Rho2 hMP matrix2 J2 hJ2 c
  filter_upwards [hCover.ae (hN u),hR0 u,hR2 u,hSub.ae hj0,hSub.ae hj2]
    with z hn hr0 hr2 hz0 hz2
  refine hn.trans ?_
  apply congrArg (WithLp.toLp 2)
  apply Prod.ext
  · change (R0 u : ASDDomains.JetSpace S.measure 0 0) 0 (pc z) = _
    rw [hr0,hz0]
    rfl
  · change (R2 u : ASDDomains.JetSpace S.measure 2 0) 0 (pc z) = _
    rw [hr2,hz2]
    rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualFourierTargetNativeRows

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualFourierTargetNativeRows.lean -/
end ActualBodyLowUnit2

