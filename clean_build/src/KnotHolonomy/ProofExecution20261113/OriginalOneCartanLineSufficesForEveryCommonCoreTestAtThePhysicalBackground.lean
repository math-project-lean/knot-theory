import KnotHolonomy.ProofExecution20261113.OriginalEveryCommutingLowCoreKeepsItsTwoActualGraphValues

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
open OriginalEveryCommutingLowCoreKeepsItsTwoActualGraphValues

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCartanLineSufficesForEveryCommonCoreTestAtThePhysicalBackground

universe u

theorem one_cartan_line_suffices_for_every_common_core_test_at_the_physical_background :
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
      ∀ j : ASDAdjoint.CovariantTensor S.bundle 0,
        (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ c : ℝ, β q ![v] = c • j q 0) →
        ∀ b : Core,
          (∀ᵐ q ∂μ, ∀ w : TangentSpace (𝓡 4) q,
            ∃ c : ℝ, b.val.val q ![w] = c • j q 0) →
          ∀ x : SX, x.val = jet b →
            Pref x = Pa x ∧
            ∀ (W₀ : Type) [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
              (test : H →L[ℝ] W₀), (∀ z, test (IY.symm (Pa z)) = 0) →
                test (IY.symm (Pref x)) = 0 := by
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
    Pref hPref H nativeRead IY targetFrame hframe β Pa hPa Core jet j hj b hb x hx
  have hcomm : ∀ᵐ q ∂μ,
      ∀ (v w : TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q),
        let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
        op (β q ![v]) (op (b.val.val q ![w]) s) =
          op (b.val.val q ![w]) (op (β q ![v]) s) := by
    filter_upwards [hj, hb] with q hq ht
    intro v w s
    obtain ⟨a, ha⟩ := hq v
    obtain ⟨c, hc⟩ := ht w
    let L := ASDAdjoint.AdjointFiber.realEndInclusion (S.bundle.Fiber q)
    change L (β q ![v]) (L (b.val.val q ![w]) s) =
      L (b.val.val q ![w]) (L (β q ![v]) s)
    rw [ha, hc]
    simp only [map_smul, _root_.smul_apply]
    exact smul_comm c a (L (j q 0) (L (j q 0) s))
  have hgraphs :=
    every_commuting_low_core_keeps_its_two_actual_graph_values
      S hGeom isR hReg endRegion hOpen hRegion SX TY hTY hSX
      Pref hPref IY targetFrame hframe β Pa hPa b hcomm
  have hvalue : Pref x = Pa x := (hgraphs.2 x hx).1
  refine ⟨hvalue, ?_⟩
  intro W₀ _ _ test htest
  rw [hvalue]
  exact htest x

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
      ∀ j : ASDAdjoint.CovariantTensor S.bundle 0,
        (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ c : ℝ, β q ![v] = c • j q 0) →
        ∀ b : Core,
          (∀ᵐ q ∂μ, ∀ w : TangentSpace (𝓡 4) q,
            ∃ c : ℝ, b.val.val q ![w] = c • j q 0) →
          ∀ x : SX, x.val = jet b →
            Pref x = Pa x ∧
            ∀ (W₀ : Type) [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
              (test : H →L[ℝ] W₀), (∀ z, test (IY.symm (Pa z)) = 0) →
                test (IY.symm (Pref x)) = 0 := one_cartan_line_suffices_for_every_common_core_test_at_the_physical_background.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCartanLineSufficesForEveryCommonCoreTestAtThePhysicalBackground
