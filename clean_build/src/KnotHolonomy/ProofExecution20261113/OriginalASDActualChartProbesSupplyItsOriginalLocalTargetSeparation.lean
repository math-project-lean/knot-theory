import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

import KnotHolonomy.ProofExecution20261113.OriginalASDCompactPhysicalTwoTensorsGenerateExactTargetTests
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactOrdinaryTensorTestsExtendInTheirActualFrames
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalRankTwoTestsSpanTheirActualTargetFiber
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryTensorReturnIsItsActualFiberEquivalence
import KnotHolonomy.ProofExecution20261113.OriginalASDActualCompactProbesSeparateTheirSameNativeWindow
import KnotHolonomy.ProofExecution20261113.OriginalASDActualChartPulledScalarsGiveCompactTensorTests

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open scoped _root_.Topology Manifold ENNReal InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualChartProbesSupplyItsOriginalLocalTargetSeparation
universe u

def ExpectedOriginalASDActualChartProbesSupplyItsOriginalLocalTargetSeparation : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (_hFrame : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S)
    (_hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let N := Lp NativeTargetValue 2 μ
    let B := ASDLinearization.TargetSpace μ 1
    let core := ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference S.nativeAdjoint 1
    ∀ (pack : B ≃ₗᵢ[ℝ] N),
      (∀ y : B, (fun q => pack y q) =ᵐ[μ]
        fun q => WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)) →
      ∀ anchor : P,
        let e := extChartAt (𝓡 4) anchor
        let V := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor
        let U := e.source ∩ e ⁻¹' V
        IsOpen U ∧ anchor ∈ U ∧
        ∀ z : N, (∀ᵐ q ∂μ, z q ∈ nativeTargetValues S q) →
          (∀ y ∈ core, (∀ᵐ q ∂μ, q ∉ U → pack y q = 0) →
            (∫ q, inner ℝ (z q) (pack y q) ∂μ) = 0) →
          ∀ᵐ q ∂μ, q ∈ U → z q = 0

open OriginalASDMeasuredPRO002OrdinaryTensorChartReturn
open scoped ContDiff

local instance (p : ℕ) : NormedAddCommGroup (TensorModel p) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (TensorModel p) :=
  ContinuousMultilinearMap.normedSpace

theorem the_original_asd_actual_chart_probes_supply_its_original_local_target_separation :
    ExpectedOriginalASDActualChartProbesSupplyItsOriginalLocalTargetSeparation.{u} := by
  classical
  intro K disk ν omega S hFrame hGeom
  let G := S.completion
  let P := ASDGeometry.Complement G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  let μ := S.measure
  let core := ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
    μ S.reference S.nativeAdjoint 1
  dsimp only
  intro pack hPack anchor
  let e := extChartAt (𝓡 4) anchor
  let V := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor
  let U : Set P := e.source ∩ e ⁻¹' V
  obtain ⟨_, hU, hAnchor, hScalar⟩ := OriginalASDActualChartPulledScalarsGiveCompactTensorTests.the_actual_chart_pulled_scalars_give_compact_tensor_tests S anchor
  have hSigma : IsSigmaCompact U := by
    let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
    let _ : LocallyCompactSpace U := hU.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have hFiberMap (q : P) := OriginalASDPhysicalRankTwoTestsSpanTheirActualTargetFiber.the_original_asd_physical_rank_two_tests_span_their_actual_target_fiber S hGeom q
  dsimp only at hFiberMap
  choose Φ hΦ using hFiberMap
  let D (q : P) := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q)
    (ASDAdjoint.Fiber S.bundle q)
  let ReturnsAt (q : P) : Prop :=
    ∃ R : TensorModel 2 ≃ₗ[ℝ] D q,
      (∀ θ, R θ = actualOrdinaryTensorReturn S 2 anchor θ q) ∧
      ∀ (c : ℝ) (θ : TensorModel 2), actualOrdinaryTensorReturn S 2 anchor (c • θ) q =
        c • actualOrdinaryTensorReturn S 2 anchor θ q
  have hEquiv (q : P) (hq : q ∈ U) : ReturnsAt q := by
    obtain ⟨_, _, R, hReturn, _, hSmul⟩ := OriginalASDOrdinaryTensorReturnIsItsActualFiberEquivalence.the_original_asd_ordinary_tensor_return_is_its_actual_fiber_equivalence S 2 anchor (e q) hq.2
    have hChart : ReturnsAt (e.symm (e q)) := ⟨R, hReturn, hSmul⟩
    exact Eq.mp (congrArg ReturnsAt (e.left_inv hq.1)) hChart
  let d := Module.finrank ℝ (TensorModel 2)
  let b : Module.Basis (Fin d) ℝ (TensorModel 2) := Module.finBasis ℝ (TensorModel 2)
  let columns (i : Fin d) (q : P) : NativeTargetValue :=
    Φ q (actualOrdinaryTensorReturn S 2 anchor (b i) q)
  have hSpan : ∀ q ∈ U,
      Submodule.span ℝ (Set.range (fun i => columns i q)) = nativeTargetValues S q := by
    intro q hq
    obtain ⟨R, hReturn, _⟩ := hEquiv q hq
    let L := (Φ q).comp R.toLinearMap
    have hColumns : (fun i => columns i q) = L ∘ b := by
      funext i
      change Φ q (actualOrdinaryTensorReturn S 2 anchor (b i) q) = Φ q (R (b i))
      rw [hReturn]
    rw [hColumns, Set.range_comp, ← Submodule.map_span, b.span_eq, ← LinearMap.range_eq_map]
    change LinearMap.range ((Φ q).comp R.toLinearMap) = nativeTargetValues S q
    rw [LinearMap.range_comp_of_range_eq_top (Φ q)
      (LinearMap.range_eq_top_of_surjective R.toLinearMap R.surjective)]
    exact (hΦ q).2.1
  have hν : ν ≠ 0 := Nat.ne_of_gt hGeom.metric.1
  have hProbe (i : Fin d) (g : P → ℝ)
      (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ((⊤ : ENat) : WithTop ENat) g)
      (hgCompact : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
      ∃ y ∈ core, (fun q => pack y q) =ᵐ[μ] (fun q => g q • columns i q) := by
    let Q := e '' tsupport g
    let θ : Model 4 → TensorModel 2 := V.indicator (fun z => g (e.symm z) • b i)
    obtain ⟨hQ, hQV, hθ, hθQ, hθValue, hgOutside⟩ := hScalar g hg hgCompact hgU 2 (b i)
    let L : Set P := e.source ∩ e ⁻¹' Q
    let T : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
      @ite _ (q ∈ L) (Classical.propDecidable _) (actualOrdinaryTensorReturn S 2 anchor (θ (e q)) q) 0
    obtain ⟨hL, hSmooth, hOrb, hTZero, hTBack, _⟩ :=
      OriginalASDCompactOrdinaryTensorTestsExtendInTheirActualFrames.the_original_asd_compact_ordinary_tensor_tests_extend_in_their_actual_frames S hν 2 anchor Q hQ hQV θ hθ hθQ
    obtain ⟨_, _, _, _, _, y, hy, _, hy0, hy2, _⟩ :=
      OriginalASDCompactPhysicalTwoTensorsGenerateExactTargetTests.the_original_asd_compact_physical_two_tensors_generate_exact_target_tests S hFrame hGeom T hSmooth hOrb L hL hTZero
    have hPoint (q : P) : Φ q (T q) = g q • columns i q := by
      by_cases hq : q ∈ L
      · have hqu : q ∈ U := ⟨hq.1, hQV hq.2⟩
        obtain ⟨_, _, hSmul⟩ := hEquiv q hqu
        let BackAt (x : P) : Prop := T x = actualOrdinaryTensorReturn S 2 anchor (θ (e q)) x
        have hBack : BackAt (e.symm (e q)) := hTBack (e q) hq.2
        have hTValue : T q = actualOrdinaryTensorReturn S 2 anchor (θ (e q)) q :=
          Eq.mp (congrArg BackAt (e.left_inv hq.1)) hBack
        have hθValue' : θ (e q) = g q • b i := hθValue q hqu
        change Φ q (T q) = g q • Φ q (actualOrdinaryTensorReturn S 2 anchor (b i) q)
        rw [hTValue, hθValue', hSmul, map_smul]
      · have hg0 : g q = 0 := by
          by_cases hqu : q ∈ U
          · exact hgOutside q hqu hq
          · exact image_eq_zero_of_notMem_tsupport (fun hx => hqu (hgU hx))
        have hT0 : T q = 0 := hTZero q hq
        rw [hT0, map_zero, hg0, zero_smul]
    refine ⟨y, hy, ?_⟩
    filter_upwards [hPack y, hy0, hy2] with q hPacked h0 h2
    calc
      pack y q = WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q) := hPacked
      _ = Φ q (T q) := by
        rw [h0, h2]
        exact ((hΦ q).2.2 T).symm
      _ = g q • columns i q := hPoint q
  refine ⟨hU, hAnchor, ?_⟩
  intro z hz hZero
  exact OriginalASDActualCompactProbesSeparateTheirSameNativeWindow.the_original_asd_actual_compact_probes_separate_their_same_native_window S pack U hU hSigma d columns hSpan hProbe z hz hZero

end KnotHolonomy.ProofExecution20261113.OriginalASDActualChartProbesSupplyItsOriginalLocalTargetSeparation
