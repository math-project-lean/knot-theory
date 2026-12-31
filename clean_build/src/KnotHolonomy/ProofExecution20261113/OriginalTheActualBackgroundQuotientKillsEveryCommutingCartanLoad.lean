import KnotHolonomy.ProofExecution20261113.OriginalAllReciprocalCartanCutsRetainTheSameActualCoreAndBothLowValues
import KnotHolonomy.ProofExecution20261113.OriginalOneUniformPhysicalCutoffEstimateDominatesTheTwoLowRows
import KnotHolonomy.ProofExecution20261113.OriginalTheSameLowPreimageNeedsOnlyDominatedErrorsOnTheTwoEnds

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
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 900000

open OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.GaugeGeometry
open Pro002V004.OriginalActualCutoffLocalSlot
open KnotHolonomy.ProofExecution20261113.OriginalAllReciprocalCartanCutsRetainTheSameActualCoreAndBothLowValues
open KnotHolonomy.ProofExecution20261113.OriginalOneUniformPhysicalCutoffEstimateDominatesTheTwoLowRows
open KnotHolonomy.ProofExecution20261113.OriginalTheSameLowPreimageNeedsOnlyDominatedErrorsOnTheTwoEnds
open private dominatedErrors from KnotHolonomy.ProofExecution20261113.OriginalTheSameLowPreimageNeedsOnlyDominatedErrorsOnTheTwoEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualBackgroundQuotientKillsEveryCommutingCartanLoad

universe u

theorem the_actual_background_quotient_kills_every_commuting_cartan_load :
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
      let ad := ASDAdjoint.AdjointModel
      0 < ν → S.GeometryConditions →
      let F := ASDAdjoint.AdjointModel
      let W := ASDAdjoint.Fiber S.bundle
      let Ztan := Model 4
      let Tan := TangentSpace (𝓡 4) (M := P)
      let FiberMap := F →L[ℝ] F
      let TangentMap := Ztan →L[ℝ] Ztan
      (∀ a : P,
        @Measurable P FiberMap (borel P) (borel FiberMap)
          (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F W a).symmL ℝ q)) ∧
        @Measurable P FiberMap (borel P) (borel FiberMap)
          (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F W q).symmL ℝ q)) ∧
        @Measurable P TangentMap (borel P) (borel TangentMap)
          (fun q => ((trivializationAt Ztan Tan q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Ztan Tan a).symmL ℝ q)) ∧
        @Measurable P TangentMap (borel P) (borel TangentMap)
          (fun q => ((trivializationAt Ztan Tan a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Ztan Tan q).symmL ℝ q))) →
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
        CovariantSobolev.SmoothTensor ad T →
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T →
        ∀ (j : ASDAdjoint.CovariantTensor S.bundle 0)
          (γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ q : P,
            let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q;
            -(∑ i : Fin 4, J ![CovariantSobolev.metricFrame g q i,
              CovariantSobolev.metricFrame g q i]) = 0) →
          (∀ q : P,
            let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q
            ∃ a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
              a + ASDGeometry.hodgeAt G g q a = 0 ∧
              ∀ u v, J ![u,v] - J ![v,u] + γ q ![u,v] • j q 0 = a ![u,v] • j q 0) →
          let F : ASDClosedGraph.TwoForm S.bundle := fun q => (γ q).smulRight (j q 0)
          let W : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
            -(ASDClosedGraph.selfDualPart S.bundle g F q).toContinuousMultilinearMap
          let val := fun (q : P) (p : ℕ) (X : ASDAdjoint.CovariantTensor S.bundle p) =>
            CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (X q)
          let target := fun q => (WithLp.toLp 2 (0, val q 2 W) : NativePointRows)
          let φ := S.weight
          let z := fun q => (φ q)⁻¹ • val q 1 T
          letI : MeasurableSpace P := borel P
          let μ := S.measure
          let XT := ASDLinearization.SourceSpace μ 1
          let YT := ASDLinearization.TargetSpace μ 1
          MemLp z 2 μ →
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
              ∀ sourceIndex : CovariantSobolev.JetIndex
                  (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12,
              let re := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ sourceIndex
              ∀ value : SX →L[ℝ] H,
                (∀ x : SX, ⇑(value x) =ᵐ[μ] fun q => re (x.val 0 q)) →
      ∀ (β : ASDAdjoint.CovariantTensor S.bundle 1) (Pa : SX →L[ℝ] TY),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas g μ
          S.reference S.nativeAdjoint 1 S.weight β SX TY Pa →
      (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ r : ℝ, β q ![v] = r • j q 0) →
      (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ r : ℝ, T q ![v] = r • j q 0) →
      ∀ f : H, (nativeRead (IY f) =ᵐ[μ] fun q => (φ q)⁻¹ • target q) →
        ∃ x : ℕ → SX, (∀ n, Pref (x n) = Pa (x n)) ∧
          Tendsto (fun n => IY.symm (Pa (x n))) atTop (𝓝 f) ∧
          ∀ (W₀ : Type) [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
            (test : H →L[ℝ] W₀), (∀ y, test (IY.symm (Pa y)) = 0) → test f = 0 := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g ad hν hG _F _W _Ztan _Tan _FiberMap _TangentMap hBorel T hT hOrbT
    j γ hdiag hcurl F W val target φ z
  let _ : MeasurableSpace P := borel P
  intro μ XT YT hz isR hReg endRegion hOpen hRegion SX TY hTY hSX Pref hPref
    H nativeRead IY targetFrame hframe sourceIndex re _value _hvalue
    β Pa hPa hβ hTline f htarget
  obtain ⟨x, hx⟩ :=
    all_reciprocal_cartan_cuts_retain_the_same_actual_core_and_both_low_values
      S hν hG hBorel T hT hOrbT j hz isR hReg endRegion hOpen hRegion
        SX TY hTY hSX Pref hPref IY targetFrame hframe sourceIndex β Pa hPa hβ hTline
  have heq (n : ℕ) : Pref (x n) = Pa (x n) := (hx n).2.1
  obtain ⟨C, _, hcut⟩ :=
    one_uniform_physical_cutoff_estimate_dominates_the_two_low_rows
      S hG T hT j γ hdiag hcurl isR hReg endRegion hOpen hRegion SX TY hTY Pref hPref
        IY targetFrame hframe f htarget
  have hg : MemLp (fun q => ‖f q‖ + C * ‖z q‖) 2 μ :=
    (Lp.memLp f).norm.add (hz.norm.const_mul C)
  have hlim : Tendsto (fun n => IY.symm (Pref (x n))) atTop (𝓝 f) := by
    apply dominatedErrors (fun q : P => actualCompletedHeight disk q.val)
      (fun n => IY.symm (Pref (x n))) f _ hg
    intro n
    exact (hcut n).2.2.2.2 (x n) (hx n).2.2
  have hactual : Tendsto (fun n => IY.symm (Pa (x n))) atTop (𝓝 f) := by
    exact hlim.congr' (Eventually.of_forall fun n => congrArg IY.symm (heq n))
  refine ⟨x, heq, hactual, ?_⟩
  intro W₀ _ _ test htest
  have hzero : Tendsto (fun n => test (IY.symm (Pa (x n)))) atTop (𝓝 (0 : W₀)) := by
    simp only [htest]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ((test.continuous.tendsto _).comp hactual) hzero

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
      let ad := ASDAdjoint.AdjointModel
      0 < ν → S.GeometryConditions →
      let F := ASDAdjoint.AdjointModel
      let W := ASDAdjoint.Fiber S.bundle
      let Ztan := Model 4
      let Tan := TangentSpace (𝓡 4) (M := P)
      let FiberMap := F →L[ℝ] F
      let TangentMap := Ztan →L[ℝ] Ztan
      (∀ a : P,
        @Measurable P FiberMap (borel P) (borel FiberMap)
          (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F W a).symmL ℝ q)) ∧
        @Measurable P FiberMap (borel P) (borel FiberMap)
          (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F W q).symmL ℝ q)) ∧
        @Measurable P TangentMap (borel P) (borel TangentMap)
          (fun q => ((trivializationAt Ztan Tan q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Ztan Tan a).symmL ℝ q)) ∧
        @Measurable P TangentMap (borel P) (borel TangentMap)
          (fun q => ((trivializationAt Ztan Tan a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Ztan Tan q).symmL ℝ q))) →
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
        CovariantSobolev.SmoothTensor ad T →
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T →
        ∀ (j : ASDAdjoint.CovariantTensor S.bundle 0)
          (γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ q : P,
            let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q;
            -(∑ i : Fin 4, J ![CovariantSobolev.metricFrame g q i,
              CovariantSobolev.metricFrame g q i]) = 0) →
          (∀ q : P,
            let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q
            ∃ a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
              a + ASDGeometry.hodgeAt G g q a = 0 ∧
              ∀ u v, J ![u,v] - J ![v,u] + γ q ![u,v] • j q 0 = a ![u,v] • j q 0) →
          let F : ASDClosedGraph.TwoForm S.bundle := fun q => (γ q).smulRight (j q 0)
          let W : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
            -(ASDClosedGraph.selfDualPart S.bundle g F q).toContinuousMultilinearMap
          let val := fun (q : P) (p : ℕ) (X : ASDAdjoint.CovariantTensor S.bundle p) =>
            CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (X q)
          let target := fun q => (WithLp.toLp 2 (0, val q 2 W) : NativePointRows)
          let φ := S.weight
          let z := fun q => (φ q)⁻¹ • val q 1 T
          letI : MeasurableSpace P := borel P
          let μ := S.measure
          let XT := ASDLinearization.SourceSpace μ 1
          let YT := ASDLinearization.TargetSpace μ 1
          MemLp z 2 μ →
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
              ∀ sourceIndex : CovariantSobolev.JetIndex
                  (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12,
              let re := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ sourceIndex
              ∀ value : SX →L[ℝ] H,
                (∀ x : SX, ⇑(value x) =ᵐ[μ] fun q => re (x.val 0 q)) →
      ∀ (β : ASDAdjoint.CovariantTensor S.bundle 1) (Pa : SX →L[ℝ] TY),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas g μ
          S.reference S.nativeAdjoint 1 S.weight β SX TY Pa →
      (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ r : ℝ, β q ![v] = r • j q 0) →
      (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ r : ℝ, T q ![v] = r • j q 0) →
      ∀ f : H, (nativeRead (IY f) =ᵐ[μ] fun q => (φ q)⁻¹ • target q) →
        ∃ x : ℕ → SX, (∀ n, Pref (x n) = Pa (x n)) ∧
          Tendsto (fun n => IY.symm (Pa (x n))) atTop (𝓝 f) ∧
          ∀ (W₀ : Type) [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
            (test : H →L[ℝ] W₀), (∀ y, test (IY.symm (Pa y)) = 0) → test f = 0 := the_actual_background_quotient_kills_every_commuting_cartan_load.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualBackgroundQuotientKillsEveryCommutingCartanLoad
