import KnotHolonomy.ProofExecution20261113.OriginalOneCartanLineSufficesForEveryCommonCoreTestAtThePhysicalBackground
import KnotHolonomy.ProofExecution20261113.OriginalTheReciprocalCoreCutsHaveTheirActualTwelveCoordinatesAtEveryOrder
import KnotHolonomy.ProofExecution20261113.OriginalEveryBodyCutUsesTheSameSmoothLiftInEveryClosedSourceSpace
import KnotHolonomy.ProofExecution20261113.OriginalOneCompactLiftWithEveryFiniteActualJetEntersTheOriginalCore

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
open KnotHolonomy.FullContracts20261013.ASDSectors
open OriginalTheReciprocalCoreCutsHaveTheirActualTwelveCoordinatesAtEveryOrder
open OriginalOneCompactLiftWithEveryFiniteActualJetEntersTheOriginalCore
open KnotHolonomy.ProofExecution20261113.OriginalOneCartanLineSufficesForEveryCommonCoreTestAtThePhysicalBackground
open private smooth_body_product from KnotHolonomy.ProofExecution20261113.OriginalEveryBodyCutUsesTheSameSmoothLiftInEveryClosedSourceSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalAllReciprocalCartanCutsRetainTheSameActualCoreAndBothLowValues

universe u

private theorem cut_core :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  0 < ν → S.GeometryConditions →
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let Z := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := Z →L[ℝ] Z
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan q).symmL ℝ q))) →
  ∀ (T : ASDAdjoint.CovariantTensor E 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 T →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace μ 1)),
      (SX : Set _) = ASDLinearization.SourceSet E J S.atlas g μ A D 1 →
      ∀ n : ℕ,
      let κ := fun q : P =>
        1 - Real.smoothTransition (actualCompletedHeight d q.val - ((n : ℝ) + 2))
      let V : ASDAdjoint.CovariantTensor E 1 := fun q => κ q • T q
      let Core := ASDLinearization.InputCore E J S.atlas g μ A D 1
      let jet := ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 1
      ∃ (c : Core) (x : SX), c.val.val = V ∧ x.val = jet c ∧
        ∀ i : Fin (1 + 1), ⇑(x.val i) =ᵐ[μ]
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
            ASDDomains.coefficientBasis (fun _ => 1) V i.val := by
  intro K d ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  dsimp only
  intro hν hGeom hBorel T hT hOrb SX hSX n
  obtain ⟨hCuts, _⟩ :=
    OriginalASDRealBodyCutoffsPreserveTheSameRankOneJets.the_same_original_real_body_cutoffs_preserve_the_same_rank_one_jets
      S hGeom
  obtain ⟨hCompact, hSmooth, hSupport, hCover⟩ := hCuts n
  let χ : Completion.Ambient d → ℝ := fun x =>
    1 - Real.smoothTransition (actualCompletedHeight d x - ((n : ℝ) + 2))
  let band : Set (Completion.Ambient d) :=
    {x | actualCompletedHeight d x ≤ (n : ℝ) + 3}
  let V : ASDAdjoint.CovariantTensor E 1 := fun q => χ q.val • T q
  have hV : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel V :=
    smooth_body_product E J χ T hSmooth hT
  have hVZero : ∀ q : P, q.val ∉ band → V q = 0 := by
    intro q hq
    have hz : χ q.val = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hx => hq (hSupport hx))
    change χ q.val • T q = 0
    exact (congrArg (fun c : ℝ => c • T q) hz).trans (zero_smul ℝ (T q))
  have hVLift : ∀ s : Completion.Surface d,
      let C := S.atlas.charts s
      ∃ f : Model 4 → (Model 4 [×1]→L[ℝ] ASDAdjoint.AdjointModel),
        ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart) ∧
        ∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 1 → Model 4),
          f z.val v = C.fiberIsometry z (V (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := by
    intro s
    let C := S.atlas.charts s
    obtain ⟨f, hf, hRead, _⟩ := hOrb s
    let a := χ ∘ ASDGeometry.uniformizingMap G ν C.chart
    have ha : ContDiffOn ℝ ∞ a (ASDGeometry.uniformizingSource G ν C.chart) :=
      (hCover s).1
    refine ⟨fun y => a y • f y, ha.smul hf, ?_⟩
    intro z v
    change a z.val • f z.val v = C.fiberIsometry z
      (a z.val • T (ASDAdjoint.coverPoint ν C.chart z)
        (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))
    rw [hRead z v, map_smul]
  obtain ⟨b, hb, hMem, hRows⟩ :=
    (one_compact_lift_with_every_finite_actual_jet_enters_the_original_core
      S hν hGeom hBorel 1 V hV hVLift).2 band hCompact hVZero 1
  let x := ASDDomains.jetMap E J S.atlas g μ A.val.val D 1 1 b
  have hx : x ∈ (SX : Set _) := by
    rw [hSX]
    exact hMem
  exact ⟨b, ⟨x, hx⟩, hb, rfl, hRows⟩

private theorem scalar_line
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G)
    (T : ASDAdjoint.CovariantTensor E 1)
    (j : ASDAdjoint.CovariantTensor E 0) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel P
    ∀ (μ : Measure P) (a b : P → ℝ),
      (∀ᵐ q ∂μ, ∀ w : TangentSpace (𝓡 4) q, ∃ r : ℝ, T q ![w] = r • j q 0) →
      ∀ᵐ q ∂μ, ∀ w : TangentSpace (𝓡 4) q,
        ∃ r : ℝ, (a q • (b q • T q)) ![w] = r • j q 0 := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let P := ASDGeometry.Complement G
  let _ : MeasurableSpace P := borel P
  dsimp only
  intro μ a b h
  filter_upwards [h] with q hq
  intro w
  obtain ⟨r, hr⟩ := hq w
  refine ⟨a q * (b q * r), ?_⟩
  change a q • (b q • T q ![w]) = _
  simp only [hr, smul_smul]

theorem all_reciprocal_cartan_cuts_retain_the_same_actual_core_and_both_low_values :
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
        ∀ j : ASDAdjoint.CovariantTensor S.bundle 0,
          let val := fun (q : P) (p : ℕ) (X : ASDAdjoint.CovariantTensor S.bundle p) =>
            CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (X q)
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
      ∀ (β : ASDAdjoint.CovariantTensor S.bundle 1) (Pa : SX →L[ℝ] TY),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas g μ
          S.reference S.nativeAdjoint 1 S.weight β SX TY Pa →
      (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ r : ℝ, β q ![v] = r • j q 0) →
      (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ r : ℝ, T q ![v] = r • j q 0) →
      let κ := fun (n : ℕ) (q : P) =>
        1 - Real.smoothTransition (actualCompletedHeight disk q.val - ((n : ℝ) + 2))
      let b : ℕ → ASDAdjoint.CovariantTensor S.bundle 1 := fun n q =>
        (φ q)⁻¹ • (κ n q • T q)
      let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas g μ
        S.reference S.nativeAdjoint 1
      let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ
        S.reference.val.val S.nativeAdjoint 1 1
      ∃ x : ℕ → SX, ∀ n,
        (∃ c : Core, c.val.val = b n ∧ (x n).val = jet c) ∧
        Pref (x n) = Pa (x n) ∧
        ∀ i : Fin (1 + 1), ⇑((x n).val i) =ᵐ[μ]
          CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
            ASDDomains.coefficientBasis (fun _ => 1) (b n) i.val := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g ad hν hG _F _W _Ztan _Tan _FiberMap _TangentMap hBorel T hT hOrbT
    j val φ z
  let _ : MeasurableSpace P := borel P
  intro μ XT YT hz isR hReg endRegion hOpen hRegion SX TY hTY hSX Pref hPref
    H nativeRead IY targetFrame hframe sourceIndex
    β Pa hPa hβ hTline κ b Core jet
  obtain ⟨_, _, _, hφ, _⟩ :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hG isR hReg endRegion hOpen hRegion
  obtain ⟨hZ, hOrbZ, _⟩ :=
    the_reciprocal_core_cuts_have_their_actual_twelve_coordinates_at_every_order
      S hν hG hBorel isR hReg hφ T hT hOrbT hz sourceIndex
  let Z : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => (φ q)⁻¹ • T q
  have hcuts := cut_core S hν hG hBorel Z hZ hOrbZ SX hSX
  have hOne (n : ℕ) : ∃ x : SX,
      (∃ c : Core, c.val.val = b n ∧ x.val = jet c) ∧
      Pref x = Pa x ∧
      ∀ i : Fin (1 + 1), ⇑(x.val i) =ᵐ[μ]
        CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) (b n) i.val := by
    obtain ⟨c, x, hc, hx, hrows⟩ := hcuts n
    have hb : (fun q : P => κ n q • Z q) = b n := by
      funext q
      exact smul_comm (κ n q) (φ q)⁻¹ (T q)
    have hc' : c.val.val = b n := hc.trans hb
    have hline : ∀ᵐ q ∂μ, ∀ w : TangentSpace (𝓡 4) q,
        ∃ r : ℝ, c.val.val q ![w] = r • j q 0 := by
      rw [hc']
      exact scalar_line S.bundle T j μ (fun q => (φ q)⁻¹) (κ n) hTline
    have heq :=
      one_cartan_line_suffices_for_every_common_core_test_at_the_physical_background
        S hG isR hReg endRegion hOpen hRegion SX TY hTY hSX Pref hPref
          IY targetFrame hframe β Pa hPa j hβ c hline x hx
    refine ⟨x, ⟨c, hc', hx⟩, heq.1, ?_⟩
    rw [← hb]
    exact hrows
  exact ⟨fun n => (hOne n).choose, fun n => (hOne n).choose_spec⟩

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
        ∀ j : ASDAdjoint.CovariantTensor S.bundle 0,
          let val := fun (q : P) (p : ℕ) (X : ASDAdjoint.CovariantTensor S.bundle p) =>
            CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (X q)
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
      ∀ (β : ASDAdjoint.CovariantTensor S.bundle 1) (Pa : SX →L[ℝ] TY),
        ASDLinearization.Realizes S.bundle S.adjoint S.atlas g μ
          S.reference S.nativeAdjoint 1 S.weight β SX TY Pa →
      (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ r : ℝ, β q ![v] = r • j q 0) →
      (∀ᵐ q ∂μ, ∀ v : TangentSpace (𝓡 4) q, ∃ r : ℝ, T q ![v] = r • j q 0) →
      let κ := fun (n : ℕ) (q : P) =>
        1 - Real.smoothTransition (actualCompletedHeight disk q.val - ((n : ℝ) + 2))
      let b : ℕ → ASDAdjoint.CovariantTensor S.bundle 1 := fun n q =>
        (φ q)⁻¹ • (κ n q • T q)
      let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas g μ
        S.reference S.nativeAdjoint 1
      let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ
        S.reference.val.val S.nativeAdjoint 1 1
      ∃ x : ℕ → SX, ∀ n,
        (∃ c : Core, c.val.val = b n ∧ (x n).val = jet c) ∧
        Pref (x n) = Pa (x n) ∧
        ∀ i : Fin (1 + 1), ⇑((x n).val i) =ᵐ[μ]
          CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
            ASDDomains.coefficientBasis (fun _ => 1) (b n) i.val := all_reciprocal_cartan_cuts_retain_the_same_actual_core_and_both_low_values.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllReciprocalCartanCutsRetainTheSameActualCoreAndBothLowValues
