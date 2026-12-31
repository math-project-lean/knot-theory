import KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactsHaveTheirActualFiniteVolume

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open private compact_original_cover_metric_controls_ordinary_vector_norm
  true_original_tangential_normal_block_coordinates from
  KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
open private original_components_separate from
  KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11800000
set_option synthInstance.maxHeartbeats 580000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalActualConnectionCoreIsLocallyBoundedUpToTheWholeAxis

universe u

private theorem compact_norm_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) {Q U : Set X} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) : ∃ B : ℝ, ∀ z ∈ Q, ‖f z‖ ≤ B := by
  have hc : ContinuousOn (fun z => ‖f z‖) Q :=
    continuous_norm.comp_continuousOn (hf.continuousOn.mono hQU)
  obtain ⟨B,hB⟩ := hQ.bddAbove_image hc
  exact ⟨B, fun z hz => hB ⟨z,hz,rfl⟩⟩

theorem the_same_smooth_cover_lifts_bound_all_actual_unit_tangent_slots_in_an_ambient_axis_neighborhood :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI : ∀ q : ASDGeometry.Complement G, InnerProductSpace ℂ (E.Fiber q) := fun q => E.hermitianFiber q
    letI : ∀ q : ASDGeometry.Complement G, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : ASDGeometry.Complement G, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
    S.GeometryConditions →
    ∀ (a : ASDClosedGraph.ConnectionCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order) (s : Completion.Surface disk),
      ∃ (O : Set (Completion.Ambient disk)) (M : ℝ), IsOpen O ∧
        Completion.surfaceMap disk s ∈ O ∧ 0 ≤ M ∧
        ∀ (q : ASDGeometry.Complement G), q.val ∈ O →
          ∀ (v : TangentSpace (𝓡 4) q), S.metricData.metric.tensor q v v ≤ 1 →
            ‖a.val.val q ![v]‖ ≤ M := by
  classical
  intro K disk ν omega S G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ : ∀ q : ASDGeometry.Complement G, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => E.hermitianFiber q
  let _ : ∀ q : ASDGeometry.Complement G, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  let _ : ∀ q : ASDGeometry.Complement G, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  intro hS a s
  let C := S.atlas.charts s
  let b := Completion.surfaceMap disk s
  have hC : C.chart = S.metricData.normalCharts s := hS.atlasReduction.1 s
  have hb : b ∈ C.chart.chart.target := by
    rw [hC]
    exact hS.metric.2.1.1 s
  obtain ⟨ε,hε,hball⟩ : ∃ ε > 0, Metric.closedBall (C.chart.chart.symm b) ε ⊆
      C.chart.chart.source :=
    Metric.nhds_basis_closedBall.mem_iff.mp
      (C.chart.chart.open_source.mem_nhds (C.chart.chart.map_target hb))
  let O := C.chart.chart.target ∩ C.chart.chart.symm ⁻¹' Metric.ball (C.chart.chart.symm b) ε
  have hO : IsOpen O := C.chart.chart.isOpen_inter_preimage_symm Metric.isOpen_ball
  let Q := ASDGeometry.normalUniformizingCoordinates ν ⁻¹' Metric.closedBall (C.chart.chart.symm b) ε
  have hQ : IsCompact Q :=
    actual_normal_uniformizing_coordinates_preimage_isCompact ν
      (Metric.closedBall (C.chart.chart.symm b) ε) (isCompact_closedBall _ _)
  have hQU : Q ⊆ ASDGeometry.uniformizingSource G ν C.chart := fun _ hx => hball hx
  have hLift (q : ASDGeometry.Complement G) (hq : q.val ∈ O) :
      ∃ z : ASDAdjoint.OffAxisSource ν C.chart, z.val ∈ Q ∧ ASDAdjoint.coverPoint ν C.chart z = q := by
    let y := C.chart.chart.symm q.val
    obtain ⟨u,hu⟩ := coverMap_surjective (Nat.ne_of_gt C.positive_order) (ASDGeometry.normalProjection y)
    let w := ASDGeometry.tangentialProjection y + ASDGeometry.normalInclusion u
    have hw := true_original_tangential_normal_block_coordinates y u
    let x' := ASDGeometry.normalUniformizingCoordinates ν w
    have hx' := true_original_tangential_normal_block_coordinates w (coverMap ν (ASDGeometry.normalProjection w))
    have hNormW : ASDGeometry.normalProjection w = u := hw.2.2
    have hy : x' = y := original_components_separate x' y
      (hx'.1.trans hw.1) (hx'.2.1.trans hw.2.1) (by
        change ASDGeometry.normalProjection (ASDGeometry.tangentialProjection w +
          ASDGeometry.normalInclusion (coverMap ν (ASDGeometry.normalProjection w))) =
          ASDGeometry.normalProjection y
        rw [hx'.2.2,hNormW,hu])
    have hwQ : w ∈ Q := by
      change x' ∈ Metric.closedBall (C.chart.chart.symm b) ε
      rw [hy]
      exact Metric.ball_subset_closedBall hq.2
    have hval : ASDGeometry.uniformizingMap G ν C.chart w = q.val :=
      (congrArg C.chart.chart hy).trans (C.chart.chart.right_inv hq.1)
    have hoff : ASDGeometry.uniformizingMap G ν C.chart w ∉ range (Completion.surfaceMap disk) := by
      rw [hval]
      exact q.property
    exact ⟨⟨w,hQU hwQ,hoff⟩,hwQ,Subtype.ext hval⟩
  obtain ⟨f,hf,hRead,_⟩ := a.property s
  obtain ⟨B,hB⟩ := compact_norm_bound f hQ hQU hf
  obtain ⟨_,gc,_,hMetric,_⟩ := same_original_raw_supplies_all_native_cover_tensor_jet_families S hS s
  obtain ⟨η,hη,hLower⟩ := compact_original_cover_metric_controls_ordinary_vector_norm gc Q hQ
  have h0 : 0 ≤ max B 0 := le_max_right _ _
  have hInv : 0 ≤ (Real.sqrt η)⁻¹ := (inv_pos.mpr (Real.sqrt_pos.mpr hη)).le
  refine ⟨O,max B 0 * (Real.sqrt η)⁻¹,hO,⟨hb,Metric.mem_ball_self hε⟩,mul_nonneg h0 hInv,?_⟩
  intro q hq
  obtain ⟨z,hz,rfl⟩ := hLift q hq
  intro v hv
  let EqSpec (C0 : ASDGeometry.AdaptedNormalChart G) :=
    ∀ z : ASDAdjoint.OffAxisSource ν C0,
      ∃ e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν C0 z),
        ∀ w, e w = ASDAdjoint.coverTangent ν C0 z w
  have hE : EqSpec (S.metricData.normalCharts s) :=
    same_original_normal_cover_tangent_equiv G ν S.metricData hS.metric s
  obtain ⟨e,he⟩ := (Eq.mpr (congrArg EqSpec hC) hE) z
  let w := e.symm v
  have hh : ASDAdjoint.coverTangent ν C.chart z w = v := by rw [← he,e.apply_symm_apply]
  have hm := hMetric z w w
  change gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w) =
    S.metricData.metric.tensor (ASDAdjoint.coverPoint ν C.chart z)
      (ASDAdjoint.coverTangent ν C.chart z w) (ASDAdjoint.coverTangent ν C.chart z w) at hm
  rw [hh] at hm
  have hw := hLower z.val hz w
  rw [original_cover_metric_linear_value,hm] at hw
  have hw' : ‖w‖ ≤ (Real.sqrt η)⁻¹ :=
    hw.trans (mul_le_of_le_one_right hInv ((Real.sqrt_le_sqrt hv).trans_eq Real.sqrt_one))
  have hwv : (fun i => ASDAdjoint.coverTangent ν C.chart z ((![w] : Fin 1 → Model 4) i)) = ![v] := by
    funext i
    fin_cases i
    exact hh
  have hr := hRead z ![w]
  rw [hwv] at hr
  have hBz : ‖f z.val‖ ≤ max B 0 := (hB z.val hz).trans (le_max_left _ _)
  calc
    _ = ‖f z.val ![w]‖ := by rw [hr, LinearIsometryEquiv.norm_map]
    _ ≤ ‖f z.val‖ * (∏ i : Fin 1, ‖(![w] : Fin 1 → Model 4) i‖) := (f z.val).le_opNorm _
    _ = ‖f z.val‖ * ‖w‖ := by simp
    _ ≤ _ := mul_le_mul hBz hw' (norm_nonneg _) h0

end KnotHolonomy.ProofExecution20261113.OriginalActualConnectionCoreIsLocallyBoundedUpToTheWholeAxis
