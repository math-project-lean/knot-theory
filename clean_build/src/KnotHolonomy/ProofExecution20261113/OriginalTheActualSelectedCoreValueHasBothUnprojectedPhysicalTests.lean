import KnotHolonomy.ProofExecution20261113.OriginalEverySingleCoreAlreadyLiesOnTheActualSelectedGraph

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal

open OriginalEverySingleCoreAlreadyLiesOnTheActualSelectedGraph
open private recover_the_input_of_the_core_graph from
  KnotHolonomy.ProofExecution20261113.OriginalEverySingleCoreAlreadyLiesOnTheActualSelectedGraph

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSelectedCoreValueHasBothUnprojectedPhysicalTests

universe u

/-- The two original tests use the specified input, and the same target
representative supplies both physical coefficients after one rescaling. -/
theorem the_actual_selected_core_value_has_both_unprojected_physical_tests :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions),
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
      (_hTY₁ : (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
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
    ∀ (X : Submodule ℝ (XT m)) (Y : Submodule ℝ (YT m)) (T : X →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m S.weight a X Y T →
    ∀ (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure),
      (∀ y : Y, ∀ᵐ q ∂S.measure, targetFrame q (Aall y q) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 q, (WithLp.ofLp y.val).2 0 q)) →
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 m;
    let E := S.bundle;
    let g := S.metricData.metric;
    let ad := ASDAdjoint.AdjointModel;
    let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
        (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
      (WithLp.toLp 2
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          (p := 0) ad g q ASDDomains.coefficientBasis (a q),
         CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          (p := 2) ad g q ASDDomains.coefficientBasis
          ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
            NativePointRows);
    ∀ (v : ASDLinearization.InputCore E S.adjoint S.atlas g
      S.measure S.reference S.nativeAdjoint m) (x : X), x.val = jet v →
      ∃ (r₀ : ASDAdjoint.CovariantTensor E 0) (F : ASDClosedGraph.TwoForm E),
        ASDLinearization.ExteriorDerivativeRepresents E S.adjoint g S.measure
          S.reference S.nativeAdjoint a
          (ASDLinearization.physicalVariation E S.adjoint S.atlas g S.measure
            S.reference S.nativeAdjoint m S.weight v) F ∧
        (∀ᵐ q ∂S.measure, ∀ s : E.Fiber q,
          ASDAdjoint.AdjointFiber.toEnd _ (r₀ q (fun i => Fin.elim0 i)) s =
            ASDLinearization.negativeCodifferentialAction E S.adjoint g
              S.reference S.nativeAdjoint a
              (ASDLinearization.physicalVariation E S.adjoint S.atlas g S.measure
                S.reference S.nativeAdjoint m S.weight v) q s) ∧
        (∀ᵐ q ∂S.measure, S.weight q • targetFrame q (Aall (T x) q) = pair q r₀ (F q)) := by
  intro K disk ν omega S hGeom G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro XT YT isR hRegular endRegion hOpen hRegion TY₁ hTY₁ IY targetFrame hRead m hm
    a aHigher haHigher X Y T hT Aall hread jet E g ad pair v x hx
  have hgraph := (every_single_core_already_lies_on_the_actual_selected_graph
    S hGeom isR hRegular endRegion hOpen hRegion TY₁ hTY₁ IY targetFrame hRead
    m hm a aHigher haHigher X Y T hT).1 v x hx
  obtain ⟨b,u₀,u₂,r₀,r₂,F,hb,hy,_htarget,h₀,h₂,hext,hdiv,hsd⟩ := hgraph
  change x.val = jet b at hb
  change (T x).val = WithLp.toLp 2 (u₀.val,u₂.val) at hy
  have hfield := recover_the_input_of_the_core_graph S hGeom m b v (hb.symm.trans hx)
  have hvar : ASDLinearization.physicalVariation E S.adjoint S.atlas g S.measure
      S.reference S.nativeAdjoint m S.weight b =
      ASDLinearization.physicalVariation E S.adjoint S.atlas g S.measure
      S.reference S.nativeAdjoint m S.weight v := by
    funext q
    exact congrArg (fun z => S.weight q • z) (congrFun hfield q)
  rw [hvar] at hext hdiv
  refine ⟨r₀,F,hext,hdiv,?_⟩
  change (fun q => CovariantWeakSobolev.weightedTensor ad g
      ASDDomains.coefficientBasis (fun _ => 1) r₀ q) =ᵐ[S.measure]
    fun q => S.weight q • u₀.val 0 q at h₀
  change (fun q => CovariantWeakSobolev.weightedTensor ad g
      ASDDomains.coefficientBasis (fun _ => 1) r₂ q) =ᵐ[S.measure]
    fun q => S.weight q • u₂.val 0 q at h₂
  filter_upwards [hread (T x),h₀,h₂,hsd] with q hr hr₀ hr₂ hself
  change targetFrame q (Aall (T x) q) =
    WithLp.toLp 2 ((WithLp.ofLp (T x).val).1 0 q, (WithLp.ofLp (T x).val).2 0 q) at hr
  change CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
    (fun _ => 1) r₀ q = S.weight q • u₀.val 0 q at hr₀
  change CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
    (fun _ => 1) r₂ q = S.weight q • u₂.val 0 q at hr₂
  rw [hy] at hr
  rw [hr]
  have hscalar : S.weight q • u₀.val 0 q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        (p := 0) ad g q ASDDomains.coefficientBasis (r₀ q) := by
    exact hr₀.symm.trans (by
      simp [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout]
      rfl)
  have htwo : S.weight q • u₂.val 0 q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        (p := 2) ad g q ASDDomains.coefficientBasis (r₂ q) := by
    exact hr₂.symm.trans (by
      simp [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout]
      rfl)
  change r₂ q = (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap at hself
  rw [hself] at htwo
  apply WithLp.ofLp_injective 2
  exact Prod.ext hscalar htwo

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions),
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
      (_hTY₁ : (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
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
    ∀ (X : Submodule ℝ (XT m)) (Y : Submodule ℝ (YT m)) (T : X →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m S.weight a X Y T →
    ∀ (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure),
      (∀ y : Y, ∀ᵐ q ∂S.measure, targetFrame q (Aall y q) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 q, (WithLp.ofLp y.val).2 0 q)) →
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 m;
    let E := S.bundle;
    let g := S.metricData.metric;
    let ad := ASDAdjoint.AdjointModel;
    let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
        (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
      (WithLp.toLp 2
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          (p := 0) ad g q ASDDomains.coefficientBasis (a q),
         CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          (p := 2) ad g q ASDDomains.coefficientBasis
          ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
            NativePointRows);
    ∀ (v : ASDLinearization.InputCore E S.adjoint S.atlas g
      S.measure S.reference S.nativeAdjoint m) (x : X), x.val = jet v →
      ∃ (r₀ : ASDAdjoint.CovariantTensor E 0) (F : ASDClosedGraph.TwoForm E),
        ASDLinearization.ExteriorDerivativeRepresents E S.adjoint g S.measure
          S.reference S.nativeAdjoint a
          (ASDLinearization.physicalVariation E S.adjoint S.atlas g S.measure
            S.reference S.nativeAdjoint m S.weight v) F ∧
        (∀ᵐ q ∂S.measure, ∀ s : E.Fiber q,
          ASDAdjoint.AdjointFiber.toEnd _ (r₀ q (fun i => Fin.elim0 i)) s =
            ASDLinearization.negativeCodifferentialAction E S.adjoint g
              S.reference S.nativeAdjoint a
              (ASDLinearization.physicalVariation E S.adjoint S.atlas g S.measure
                S.reference S.nativeAdjoint m S.weight v) q s) ∧
        (∀ᵐ q ∂S.measure, S.weight q • targetFrame q (Aall (T x) q) = pair q r₀ (F q)) := the_actual_selected_core_value_has_both_unprojected_physical_tests.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSelectedCoreValueHasBothUnprojectedPhysicalTests
