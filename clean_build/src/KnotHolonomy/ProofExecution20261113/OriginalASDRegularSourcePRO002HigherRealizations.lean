import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRealizationAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeWeightedJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002HigherNativeSlotReindex
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRealizations
universe u v

/-- The original regular SOURCE hypotheses construct the actual higher operator
and the dense projection of its unchanged core graph. The original all-order
Hodge identity is applied here, so no frame measurability or geometric identity
is added to the input assumptions. -/
theorem regular_source_constructs_the_same_original_higher_realization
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
    let XT := fun m => ASDLinearization.SourceSpace S.measure m;
    let YT := fun m => ASDLinearization.TargetSpace S.measure m;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY₁ : Submodule ℝ (YT 1))
      (hTY₁ : (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY₁)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : YT 1)).1 0 q,(WithLp.ofLp (IY f : YT 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ (m : ℕ), 1 ≤ m →
      ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1)
        (aHigher : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 m),
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 m S.weight aHigher a →
    ∀ (SX₁ : Submodule ℝ (XT 1)) (Pa : SX₁ →L[ℝ] TY₁),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight a SX₁ TY₁ Pa →
    ∀ (SXm : Submodule ℝ (XT m)) (TYm : Submodule ℝ (YT m)),
      (SXm : Set (XT m)) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint m →
      (TYm : Set (YT m)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint m →
    ∀ (Xm Ym : Type v) [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]
      [NormedAddCommGroup Ym] [NormedSpace ℝ Ym]
      (IXm : Xm ≃L[ℝ] SXm) (IYm : Ym ≃L[ℝ] TYm),
      ∃ Pam : Xm →L[ℝ] Ym,
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m S.weight a SXm TYm
            (IYm.toContinuousLinearMap.comp (Pam.comp IXm.symm.toContinuousLinearMap)) ∧
        Dense {x : Xm | ∃ y : Ym, ((IXm x : XT m),(IYm y : YT m)) ∈
          ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference S.nativeAdjoint m S.weight a} := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro XT YT
  exact OriginalASDRegularSourcePRO002HigherRegularRealizationSource.regular_source_and_actual_hodge_rows_construct_the_same_original_higher_realization
    S hGeom
    (OriginalASDRegularSourcePRO002HigherHodgeWeightedJets.same_physical_selfdual_antisym_has_all_original_weighted_jet_rows
      S hGeom)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRealizations
