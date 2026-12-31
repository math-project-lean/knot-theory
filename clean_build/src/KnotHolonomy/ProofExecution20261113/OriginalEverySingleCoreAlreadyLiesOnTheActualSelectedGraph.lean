import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRealizationAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeWeightedJets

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

open OriginalASDRegularSourcePRO002HigherNativeSlotReindex
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationHigherNormalizedFirstCore
open OriginalASDRegularSourcePRO002HigherWeightCoordinates
open OriginalASDRegularSourcePRO002HigherNativeTargetReturn
open OriginalASDRegularSourcePRO002HigherRegularBracketSource
open OriginalASDRegularSourcePRO002HigherProjectedCoreOutputs
open OriginalASDRegularSourcePRO002HigherNativeProjectionReads
open private originalMetricVolume_hasFinitePositiveNeighborhoods from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open private originalTensorReadout_bijective from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

namespace KnotHolonomy.ProofExecution20261113.OriginalEverySingleCoreAlreadyLiesOnTheActualSelectedGraph

universe u

/-- A core graph witness may initially name a different input. Recover the
section on a conull set using just the zeroth component of the given jet. -/
private theorem equal_core_reads :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (m : ℕ) (b v : ASDLinearization.InputCore S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint m),
      let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 m;
      jet b = jet v → ∀ᵐ q ∂S.measure, b.val.val q = v.val.val q := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro m b v jet heq
  filter_upwards [(b.val.property.2 (0 : Fin (m+1))).coeFn_toLp,
    (v.val.property.2 (0 : Fin (m+1))).coeFn_toLp] with q hb hv
  change jet b 0 q = _ at hb
  change jet v 0 q = _ at hv
  have hread : jet b 0 q = jet v 0 q := by rw [heq]
  apply (originalTensorReadout_bijective S.bundle S.adjoint S.metricData.metric q 1).1
  exact (same_original_zero_jet_is_its_actual_CFC_readout S 1 b.val.val q).symm.trans
    (hb.symm.trans (hread.trans (hv.trans
      (same_original_zero_jet_is_its_actual_CFC_readout S 1 v.val.val q))))

/-- Test on a smooth extension of each prescribed tangent slot. In a
trivialization the two continuous readings agree everywhere on the
open patch because the original volume gives positive mass to every
nonempty open subset. -/
private theorem recover_the_input_of_the_core_graph :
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
    ∀ (m : ℕ) (b v : ASDLinearization.InputCore S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint m),
      let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 m;
      jet b = jet v → b.val.val = v.val.val := by
  intro K disk ν omega S hGeom G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro m b v jet heq
  have hae := equal_core_reads S m b v heq
  let _ : Measure.IsOpenPosMeasure S.measure :=
    (originalMetricVolume_hasFinitePositiveNeighborhoods S hGeom).2
  funext q
  apply ContinuousMultilinearMap.ext
  intro vs
  let w := vs 0
  have hw : vs = fun _ => w := by
    funext i
    rw [Subsingleton.elim i 0]
  rw [hw]
  let Y := FiberBundle.extend (Model 4) w
  let ad := ASDAdjoint.AdjointModel
  let V := ASDAdjoint.Fiber S.bundle
  let e := trivializationAt ad V q
  have hb := FiberBundle.mem_baseSet_trivializationAt ad V q
  obtain ⟨D, hDQ, hD⟩ :=
    FiberBundle.exists_contMDiffOn_extend (I := 𝓡 4) (k := ∞) (Model 4) w
  obtain ⟨U, hSub, hOpen, hq⟩ := mem_nhds_iff.mp hDQ
  let read (R : ASDAdjoint.CovariantTensor S.bundle 1) (p : P) :=
    (e (⟨p,R p (fun _ => Y p)⟩ : TotalSpace ad V)).2
  let Z := U ∩ e.baseSet
  have hZ : IsOpen Z := hOpen.inter e.open_baseSet
  have hRead (R : ASDAdjoint.CovariantTensor S.bundle 1)
      (hR : CovariantSobolev.SmoothTensor ad R) : ContinuousOn (read R) Z := by
    have hc := (AdjointTensorEvaluation.tensorEvaluation_contMDiffOn
      S.bundle S.adjoint R hR U hOpen (fun _ => Y) (fun _ => hD.mono hSub)).continuousOn
    exact (e.continuousOn.comp (hc.mono (show Z ⊆ U from inter_subset_left))
      (fun _ hp => e.mem_source.mpr hp.2)).snd
  have hEq : read b.val.val =ᵐ[S.measure.restrict Z] read v.val.val := ae_restrict_of_ae (by
    filter_upwards [hae] with p hp
    change (e ⟨p,b.val.val p (fun _ => Y p)⟩).2 = (e ⟨p,v.val.val p (fun _ => Y p)⟩).2
    rw [hp])
  have he := Measure.eqOn_open_of_ae_eq hEq hZ
    (hRead b.val.val b.val.property.1) (hRead v.val.val v.val.property.1) ⟨hq,hb⟩
  change (e ⟨q,b.val.val q (fun _ => Y q)⟩).2 = (e ⟨q,v.val.val q (fun _ => Y q)⟩).2 at he
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hb,
    ← e.continuousLinearMapAt_apply_of_mem ℝ hb,
    ← Bundle.Trivialization.coe_continuousLinearEquivAt_eq' _ hb] at he
  have hYq : Y q = w := FiberBundle.extend_apply_self _ _
  simpa only [hYq] using (e.continuousLinearEquivAt ℝ q hb).injective he

/-- Use the actual high Hodge and bracket returns to get a core output.
The prescribed realization has a single value over that input, so the
output belongs to the original graph even before taking its closure. -/
theorem every_single_core_already_lies_on_the_actual_selected_graph :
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
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 m;
    let CG := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint m S.weight a;
    (∀ (v : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint m) (x : X),
      x.val = jet v → (x.val, (T x).val) ∈ CG) ∧
    ∀ x : X, (∃ v, x.val = jet v) ↔ (x.val, (T x).val) ∈ CG := by
  intro K disk ν omega S hGeom G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro XT YT isR hRegular endRegion hOpen hRegion TY₁ hTY₁ IY targetFrame hRead m hm
  cases m with
  | zero => omega
  | succ k =>
    intro a aHigher haHigher X Y T hT jet CG
    have hTYm := hT.2.1
    obtain ⟨hφ,_hiφ,_hJets⟩ :=
      same_regular_source_bounds_every_original_normalized_scalar_jet_coordinate
        S hGeom isR hRegular endRegion hOpen hRegion
    obtain ⟨_hEnd,hPositive,_hBounds⟩ :=
      OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
        S hGeom isR hRegular endRegion hOpen hRegion
    let Z := originalNativeSobolevSubmodule S 2 k
    have hZ : (Z : Set (ASDDomains.JetSpace S.measure 2 k)) =
        ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 k :=
      originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 2 k
    obtain ⟨R,hR⟩ := same_actual_all_order_hodge_rows_supply_the_original_high_target_return
      S hGeom
        (OriginalASDRegularSourcePRO002HigherHodgeWeightedJets.same_physical_selfdual_antisym_has_all_original_weighted_jet_rows
          S hGeom) TY₁ hTY₁ IY targetFrame hRead (k+1) Z hZ Y hTYm
    obtain ⟨B,block,hBlock,hB⟩ :=
      same_regular_source_constructs_the_original_high_bracket_with_its_actual_core_reads
        S hGeom isR hRegular endRegion hOpen hRegion TY₁ hTY₁ IY targetFrame hRead
          (k+1) (Nat.succ_pos k) aHigher a haHigher
    obtain ⟨D,hD,hFirst⟩ :=
      same_regular_source_constructs_its_bounded_original_normalized_first_cores
        S hGeom isR hRegular endRegion hOpen hRegion TY₁ hTY₁ IY targetFrame hRead k
    have hPrincipal (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (k+1)) :
        ∃ U : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 2 k,
          (∀ q w, U.val.val q w = (S.weight q)⁻¹ •
            CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val (fun z => S.weight z • b.val.val z) 1 q w) ∧
          ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 2 k U‖ ≤ D *
            ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 1 (k+1) b‖ := by
      obtain ⟨cb,U,hcb,hU,hNorm⟩ := hFirst b
      refine ⟨U,?_,hNorm⟩
      intro q w
      rw [hU]
      change (S.weight q)⁻¹ •
        AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint cb.val.val cb.val.property.1 1 q w = _
      have hv := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value
        S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint
          cb.val.val cb.val.property.1 1 q) w
      rw [hv,hcb]
    obtain ⟨_C,_hC,hOutputs⟩ :=
      same_bounded_native_principal_and_bracket_return_supply_actual_high_core_outputs
        S k hφ hPositive a Y hTYm R hR B block hBlock hB D hD hPrincipal
    have onCore (v : ASDLinearization.InputCore S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint (k+1))
        (x : X) (hx : x.val = jet v) : (x.val, (T x).val) ∈ CG := by
      obtain ⟨y,hy,_⟩ := hOutputs v
      have hg : (x.val,y) ∈ CG := by
        rw [hx]
        exact hy
      have hcl : (x.val,y) ∈ ASDLinearization.ClosedGraph S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference S.nativeAdjoint (k+1) S.weight a :=
        subset_closure hg
      rw [← hT.2.2.2.2] at hcl
      obtain ⟨z,hz⟩ := hcl
      have hzx : z = x := Subtype.ext (congrArg Prod.fst hz)
      subst z
      have hval : (T x).val = y := congrArg Prod.snd hz
      rw [hval]
      exact hg
    refine ⟨onCore, ?_⟩
    intro x
    constructor
    · rintro ⟨v,hv⟩
      exact onCore v x hv
    · rintro ⟨v,_,_,_,_,_,hv,_⟩
      exact ⟨v,hv⟩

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
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 m;
    let CG := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint m S.weight a;
    (∀ (v : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint m) (x : X),
      x.val = jet v → (x.val, (T x).val) ∈ CG) ∧
    ∀ x : X, (∃ v, x.val = jet v) ↔ (x.val, (T x).val) ∈ CG := every_single_core_already_lies_on_the_actual_selected_graph.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEverySingleCoreAlreadyLiesOnTheActualSelectedGraph
