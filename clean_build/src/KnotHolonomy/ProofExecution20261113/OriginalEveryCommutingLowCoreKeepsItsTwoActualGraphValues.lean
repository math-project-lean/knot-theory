import KnotHolonomy.ProofExecution20261113.OriginalTheActualReferenceGraphHasBothLiteralNormalizedCoreRows
import KnotHolonomy.ProofExecution20261113.OriginalAllHighArgumentsHaveOneFaithfulPhysicalColorReadAtEveryTangentSlot

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open scoped Topology ContDiff Manifold BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
set_option synthInstance.maxHeartbeats 900000

open OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.GaugeGeometry
open OriginalASDRegularSourcePRO002RealizationReferenceCore
open private originalTensorReadout_bijective from KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryCommutingLowCoreKeepsItsTwoActualGraphValues

universe u

/-- The representatives of the two input cores agree as entire one-forms
on one conull set. No choice of a pointwise version of an Lp class is needed. -/
private theorem same_zero_slot :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let g := S.metricData.metric
      letI : MeasurableSpace P := borel P
      let μ := S.measure
      let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas g μ
        S.reference S.nativeAdjoint 1
      let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ
        S.reference.val.val S.nativeAdjoint 1 1
      ∀ b c : Core, jet b = jet c → ∀ᵐ q ∂μ, b.val.val q = c.val.val q := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g
  let _ : MeasurableSpace P := borel P
  intro μ Core jet b c h
  let R := fun q : P => CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) (p := 1) ASDAdjoint.AdjointModel
    g q ASDDomains.coefficientBasis
  have read (t : Core) : ∀ᵐ q ∂μ, jet t (0 : Fin 2) q = R q (t.val.val q) := by
    filter_upwards [(t.val.property.2 (0 : Fin 2)).coeFn_toLp] with q hq
    change jet t (0 : Fin 2) q = _ at hq
    refine hq.trans ?_
    calc
      _ = (1 : ℝ) • R q (t.val.val q) :=
        LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
          ASDAdjoint.AdjointModel g S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun _ => 1) t.val.val 0 q (t.val.val q) (by
            funext v
            change t.val.val q (fun i => FiberBundle.extend (Model 4) (v i) q) = t.val.val q v
            exact congrArg (t.val.val q) (funext fun i => FiberBundle.extend_apply_self _ _))
      _ = R q (t.val.val q) := one_smul ℝ _
  filter_upwards [read b, read c] with q hb hc
  have hinj : Function.Injective (R q) :=
    (originalTensorReadout_bijective S.bundle S.adjoint g q 1).1
  apply hinj
  rw [h] at hb
  exact hb.symm.trans hc

/-- Both terms of the extra action scale by the same real weight. The
derivative term always acts on the original weighted variation. -/
private theorem same_physical_action :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let g := S.metricData.metric
      letI : MeasurableSpace P := borel P
      let μ := S.measure
      let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas g μ
        S.reference S.nativeAdjoint 1
      ∀ β : ASDAdjoint.CovariantTensor S.bundle 1,
      let commute := fun b : Core => ∀ᵐ q ∂μ,
        ∀ (v w : TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q),
          let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
          op (β q ![v]) (op (b.val.val q ![w]) s) =
            op (b.val.val q ![w]) (op (β q ![v]) s)
      ∀ b : Core, commute b →
      let B := ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas g μ
        S.reference S.nativeAdjoint 1 S.weight b
      let action := ASDLinearization.covariantAction S.bundle S.adjoint g
        S.reference S.nativeAdjoint
      ∀ᵐ q ∂μ, ∀ (v w : TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q),
        action β B q v w s = action 0 B q v w s := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g
  let _ : MeasurableSpace P := borel P
  intro μ Core β commute b hb B action
  filter_upwards [hb] with q hq
  intro v w s
  let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
  let L := ASDAdjoint.AdjointFiber.realEndInclusion (S.bundle.Fiber q)
  have hlin : op (β q ![v]) (op (B q ![w]) s) =
      op (B q ![w]) (op (β q ![v]) s) := by
    change L (β q ![v]) (L (S.weight q • b.val.val q ![w]) s) =
      L (S.weight q • b.val.val q ![w]) (L (β q ![v]) s)
    simp only [map_smul, _root_.smul_apply]
    exact congrArg (fun z : S.bundle.Fiber q => S.weight q • z) (hq v w s)
  let T := op (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g
    S.nativeAdjoint.val B 1 q ![v,w]) s
  have hβ : action β B q v w s = T := by
    change T + op (β q ![v]) (op (B q ![w]) s) -
      op (B q ![w]) (op (β q ![v]) s) = T
    rw [hlin, add_sub_cancel_right]
  have hzero : action 0 B q v w s = T := by
    change T + (0 : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q) (op (B q ![w]) s) -
      op (B q ![w]) ((0 : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q) s) = T
    simp only [_root_.zero_apply, map_zero, add_zero, sub_zero]
  exact hβ.trans hzero.symm

/-- Keep both completed representatives and the very same exterior form.
Only the two equations that mention the background require transport. -/
private theorem transfer_core_output :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let g := S.metricData.metric
      letI : MeasurableSpace P := borel P
      let μ := S.measure
      let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas g μ
        S.reference S.nativeAdjoint 1
      let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ
        S.reference.val.val S.nativeAdjoint 1 1
      let CG := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas g μ
        S.reference S.nativeAdjoint 1 S.weight
      ∀ β : ASDAdjoint.CovariantTensor S.bundle 1,
      let commute := fun b : Core => ∀ᵐ q ∂μ,
        ∀ (v w : TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q),
          let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
          op (β q ![v]) (op (b.val.val q ![w]) s) =
            op (b.val.val q ![w]) (op (β q ![v]) s)
      ∀ b : Core, commute b → ∀ y, (jet b, y) ∈ CG 0 → (jet b, y) ∈ CG β := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g
  let _ : MeasurableSpace P := borel P
  intro μ Core jet CG β commute b hb y hy
  obtain ⟨c, u₀, u₂, r₀, r₂, F, hc, hout, ht, hr₀, hr₂, hext, htrace, hsd⟩ := hy
  have heq := same_zero_slot S b c hc
  have hcomm : commute c := by
    filter_upwards [hb, heq] with q hq he
    intro v w s
    rw [← he]
    exact hq v w s
  have hact := same_physical_action S β c hcomm
  refine ⟨c, u₀, u₂, r₀, r₂, F, hc, hout, ht, hr₀, hr₂, ?_, ?_, hsd⟩
  · filter_upwards [hext, hact] with q hq ha
    intro v w s
    exact (hq v w s).trans (congrArg₂ (· - ·) (ha v w s).symm (ha w v s).symm)
  · filter_upwards [htrace, hact] with q hq ha
    intro s
    refine (hq s).trans ?_
    unfold ASDLinearization.negativeCodifferentialAction
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun z : S.bundle.Fiber q =>
      ((CovariantSobolev.metricGram g q)⁻¹ i j) • z)
      (ha (CovariantSobolev.tangentFrame q i)
        (CovariantSobolev.tangentFrame q j) s).symm

theorem every_commuting_low_core_keeps_its_two_actual_graph_values :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let g := S.metricData.metric
      letI : MeasurableSpace P := borel P
      let μ := S.measure
      S.GeometryConditions →
      let XT := ASDLinearization.SourceSpace μ 1
      let YT := ASDLinearization.TargetSpace μ 1
      ∀ (isR : Bool → Prop),
        KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
        ∀ (endRegion : Bool → Set P),
          (∀ e, IsOpen (endRegion e)) →
          (∀ e p, p ∈ endRegion e ↔
            ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
              (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
              1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT),
        (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
          S.metricData.metric μ S.reference S.nativeAdjoint 1 →
      (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas g μ
        S.reference S.nativeAdjoint 1 →
      ∀ (Pref : SX →L[ℝ] TY),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
        let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
        let nativeRead : YT → P → NativePointRows := fun y q =>
          WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)
        ∀ (IY : H ≃L[ℝ] TY)
          (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
          (∀ y : H, nativeRead (IY y) =ᵐ[μ] fun q => targetFrame q (y q)) →
      ∀ (β : ASDAdjoint.CovariantTensor S.bundle 1) (Pa : SX →L[ℝ] TY),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas g μ
          S.reference S.nativeAdjoint 1 S.weight β SX TY Pa →
      let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas g μ
        S.reference S.nativeAdjoint 1
      let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ
        S.reference.val.val S.nativeAdjoint 1 1
      let CG := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas g μ
        S.reference S.nativeAdjoint 1 S.weight
      let commute := fun b : Core => ∀ᵐ q ∂μ,
        ∀ (v w : TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q),
          let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
          op (β q ![v]) (op (b.val.val q ![w]) s) =
            op (b.val.val q ![w]) (op (β q ![v]) s)
      ∀ b : Core, commute b →
        (∀ y, (jet b, y) ∈ CG 0 → (jet b, y) ∈ CG β) ∧
        ∀ x : SX, x.val = jet b →
          Pref x = Pa x ∧ (x.val, (Pref x).val) ∈ CG 0 ∧ (x.val, (Pref x).val) ∈ CG β := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g
  let _ : MeasurableSpace P := borel P
  intro μ hGeom XT YT isR hReg endRegion hOpen hRegion SX TY hTY hSX
    Pref hPref H nativeRead IY targetFrame hframe β Pa hPa Core jet CG commute b hb
  have transfer : ∀ y, (jet b, y) ∈ CG 0 → (jet b, y) ∈ CG β :=
    transfer_core_output S β b hb
  refine ⟨transfer, ?_⟩
  intro x hx
  obtain ⟨y, hy, _⟩ :=
    regular_source_supplies_actual_reference_rows_with_the_same_two_jets
      S hGeom isR hReg endRegion hOpen hRegion TY hTY IY targetFrame hframe b
  have hzero : (x.val, y) ∈ CG 0 := by
    rw [hx]
    exact hy
  have hbeta : (x.val, y) ∈ CG β := by
    rw [hx]
    exact transfer y hy
  have value (a : ASDAdjoint.CovariantTensor S.bundle 1) (L : SX →L[ℝ] TY)
      (hL : ASDLinearization.Realizes S.bundle S.adjoint S.atlas g μ
        S.reference S.nativeAdjoint 1 S.weight a SX TY L)
      (hg : (x.val, y) ∈ CG a) : (L x).val = y := by
    have hcl : (x.val, y) ∈ ASDLinearization.ClosedGraph S.bundle S.adjoint
        S.atlas g μ S.reference S.nativeAdjoint 1 S.weight a :=
      subset_closure hg
    rw [← hL.2.2.2.2] at hcl
    obtain ⟨z, hz⟩ := hcl
    have hzx : z = x := Subtype.ext (congrArg Prod.fst hz)
    subst z
    exact congrArg Prod.snd hz
  have hr := value 0 Pref hPref hzero
  have ha := value β Pa hPa hbeta
  refine ⟨Subtype.ext (hr.trans ha.symm), ?_⟩
  rw [hr]
  exact ⟨hzero, hbeta⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let g := S.metricData.metric
      letI : MeasurableSpace P := borel P
      let μ := S.measure
      S.GeometryConditions →
      let XT := ASDLinearization.SourceSpace μ 1
      let YT := ASDLinearization.TargetSpace μ 1
      ∀ (isR : Bool → Prop),
        KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
        ∀ (endRegion : Bool → Set P),
          (∀ e, IsOpen (endRegion e)) →
          (∀ e p, p ∈ endRegion e ↔
            ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
              (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
              1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT),
        (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
          S.metricData.metric μ S.reference S.nativeAdjoint 1 →
      (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas g μ
        S.reference S.nativeAdjoint 1 →
      ∀ (Pref : SX →L[ℝ] TY),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
        let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
        let nativeRead : YT → P → NativePointRows := fun y q =>
          WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)
        ∀ (IY : H ≃L[ℝ] TY)
          (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
          (∀ y : H, nativeRead (IY y) =ᵐ[μ] fun q => targetFrame q (y q)) →
      ∀ (β : ASDAdjoint.CovariantTensor S.bundle 1) (Pa : SX →L[ℝ] TY),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas g μ
          S.reference S.nativeAdjoint 1 S.weight β SX TY Pa →
      let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas g μ
        S.reference S.nativeAdjoint 1
      let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ
        S.reference.val.val S.nativeAdjoint 1 1
      let CG := ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas g μ
        S.reference S.nativeAdjoint 1 S.weight
      let commute := fun b : Core => ∀ᵐ q ∂μ,
        ∀ (v w : TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q),
          let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
          op (β q ![v]) (op (b.val.val q ![w]) s) =
            op (b.val.val q ![w]) (op (β q ![v]) s)
      ∀ b : Core, commute b →
        (∀ y, (jet b, y) ∈ CG 0 → (jet b, y) ∈ CG β) ∧
        ∀ x : SX, x.val = jet b →
          Pref x = Pa x ∧ (x.val, (Pref x).val) ∈ CG 0 ∧ (x.val, (Pref x).val) ∈ CG β := every_commuting_low_core_keeps_its_two_actual_graph_values.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryCommutingLowCoreKeepsItsTwoActualGraphValues
