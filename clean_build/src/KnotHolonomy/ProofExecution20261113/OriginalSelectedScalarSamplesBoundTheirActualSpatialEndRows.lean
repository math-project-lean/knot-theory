import KnotHolonomy.ProofExecution20261113.OriginalActualConnectionCoreIsLocallyBoundedUpToTheWholeAxis
import KnotHolonomy.ProofExecution20261113.OriginalScalarDerivativesAreBoundedInEveryMetricFrameOnCompacts
import KnotHolonomy.ProofExecution20261113.OriginalScalarEndSamplesHaveTheirActualCompactCurlTests
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame

noncomputable section
open Set Filter Function Topology MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame
open SmoothFirstCovariantTensor LocalMetricFrame PhysicalTangentMetric
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
open private compact_original_cover_metric_controls_ordinary_vector_norm
  true_original_tangential_normal_block_coordinates from
  KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
open private original_components_separate from
  KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes
open private eval_pair_sum from
  KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarGraphCoreHasItsActualSignedEndRows
open private oneTensor extract_signed_spatial_rows from
  KnotHolonomy.ProofExecution20261113.OriginalScalarEndSamplesHaveTheirActualCompactCurlTests

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 580000
set_option maxHeartbeats 22000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarSamplesBoundTheirActualSpatialEndRows

universe u

def HasActualAxisLift
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    ((q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) → Prop :=
  fun β =>
    ∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource S.completion ν chart
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v

private theorem axis_pair_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L U : Set E} (hL : IsCompact L) (hLU : L ⊆ U)
    (f : E → (E [⋀^Fin 2]→L[ℝ] ℝ)) (hf : ContinuousOn f U)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ L, ∀ v w : E, ‖v‖ ≤ R → ‖w‖ ≤ R →
      |f z ![v,w]| ≤ B := by
  obtain ⟨C,hC⟩ := hL.exists_bound_of_continuousOn (hf.mono hLU)
  refine ⟨max C 0 * (R * R), mul_nonneg (le_max_right _ _) (mul_nonneg hR hR), ?_⟩
  intro z hz v w hv hw
  have hm := (f z).toContinuousMultilinearMap.le_opNorm (![v,w] : Fin 2 → E)
  rw [← Real.norm_eq_abs]
  refine hm.trans ?_
  rw [Fin.prod_univ_two]
  exact mul_le_mul ((hC z hz).trans (le_max_left _ _))
    (mul_le_mul hv hw (norm_nonneg _) hR) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (le_max_right _ _)

private theorem bounded_in_ambient_axis_chart
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (β : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      HasActualAxisLift S β →
      ∀ s : Completion.Surface disk,
        ∃ (O : Set (Completion.Ambient disk)) (B : ℝ), IsOpen O ∧
          Completion.surfaceMap disk s ∈ O ∧ 0 ≤ B ∧
          ∀ (q : ASDGeometry.Complement G), q.val ∈ O →
            ∀ (v w : TangentSpace (𝓡 4) q),
              S.metricData.metric.tensor q v v ≤ 1 → S.metricData.metric.tensor q w w ≤ 1 →
              |β q ![v,w]| ≤ B := by
  classical
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro β hβ s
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
  let L := ASDGeometry.normalUniformizingCoordinates ν ⁻¹' Metric.closedBall (C.chart.chart.symm b) ε
  have hL : IsCompact L :=
    actual_normal_uniformizing_coordinates_preimage_isCompact ν
      (Metric.closedBall (C.chart.chart.symm b) ε) (isCompact_closedBall _ _)
  have hLU : L ⊆ ASDGeometry.uniformizingSource G ν C.chart := fun _ hx => hball hx
  have hLift (q : ASDGeometry.Complement G) (hq : q.val ∈ O) :
      ∃ z : ASDAdjoint.OffAxisSource ν C.chart, z.val ∈ L ∧ ASDAdjoint.coverPoint ν C.chart z = q := by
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
    have hwL : w ∈ L := by
      change x' ∈ Metric.closedBall (C.chart.chart.symm b) ε
      rw [hy]
      exact Metric.ball_subset_closedBall hq.2
    have hval : ASDGeometry.uniformizingMap G ν C.chart w = q.val :=
      (congrArg C.chart.chart hy).trans (C.chart.chart.right_inv hq.1)
    have hoff : ASDGeometry.uniformizingMap G ν C.chart w ∉ range (Completion.surfaceMap disk) := by
      rw [hval]
      exact q.property
    exact ⟨⟨w,hLU hwL,hoff⟩,hwL,Subtype.ext hval⟩
  obtain ⟨f,hf,hRead,_⟩ := hβ s
  obtain ⟨_,gc,_,hMetric,_⟩ := same_original_raw_supplies_all_native_cover_tensor_jet_families S hS s
  obtain ⟨η,hη,hLower⟩ := compact_original_cover_metric_controls_ordinary_vector_norm gc L hL
  let R := (Real.sqrt η)⁻¹
  have hR : 0 ≤ R := (inv_pos.mpr (Real.sqrt_pos.mpr hη)).le
  obtain ⟨B,hB,hBound⟩ := axis_pair_bound hL hLU f hf.continuousOn R hR
  refine ⟨O,B,hO,⟨hb,Metric.mem_ball_self hε⟩,hB,?_⟩
  intro q hq
  obtain ⟨z,hz,rfl⟩ := hLift q hq
  let EqSpec (C0 : ASDGeometry.AdaptedNormalChart G) :=
    ∀ z : ASDAdjoint.OffAxisSource ν C0,
      ∃ e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν C0 z),
        ∀ w, e w = ASDAdjoint.coverTangent ν C0 z w
  have hE : EqSpec (S.metricData.normalCharts s) :=
    same_original_normal_cover_tangent_equiv G ν S.metricData hS.metric s
  obtain ⟨e,he⟩ := (Eq.mpr (congrArg EqSpec hC) hE) z
  have hInv (v : TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν C.chart z)) :
      ASDAdjoint.coverTangent ν C.chart z (e.symm v) = v := by
    rw [← he,e.apply_symm_apply]
  have hPreimage (v : TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν C.chart z))
      (hv : S.metricData.metric.tensor (ASDAdjoint.coverPoint ν C.chart z) v v ≤ 1) :
      ‖e.symm v‖ ≤ R := by
    let w := e.symm v
    have hm := hMetric z w w
    change gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w) =
      S.metricData.metric.tensor (ASDAdjoint.coverPoint ν C.chart z)
        (ASDAdjoint.coverTangent ν C.chart z w) (ASDAdjoint.coverTangent ν C.chart z w) at hm
    rw [show ASDAdjoint.coverTangent ν C.chart z w = v from hInv v] at hm
    have hp := hLower z.val hz w
    rw [original_cover_metric_linear_value,hm] at hp
    exact hp.trans (mul_le_of_le_one_right hR ((Real.sqrt_le_sqrt hv).trans_eq Real.sqrt_one))
  intro v w hv hw
  have hSlots : (fun i => ASDAdjoint.coverTangent ν C.chart z
      ((![e.symm v,e.symm w] : Fin 2 → Model 4) i)) = ![v,w] := by
    funext i
    fin_cases i
    · exact hInv v
    · exact hInv w
  have hr := hRead z ![e.symm v,e.symm w]
  rw [hSlots] at hr
  rw [← hr]
  exact hBound z.val hz _ _ (hPreimage v hv) (hPreimage w hw)

private theorem unit_frame_entry_le
    {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [IsManifold (𝓡 d) ∞ M] (g : SmoothMetric (n := d) M) (a q : M)
    (hq : q ∈ (extChartAt (𝓡 d) a).source) (v : TangentSpace (𝓡 d) q)
    (hv : g.tensor q v v ≤ 1) (i : Fin d) :
    |g.tensor q v (frameField g a i q)| ≤ 1 := by
  let e := PhysicalTangent.toNative g q
  have hv' : ‖e.symm v‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [PhysicalTangent.norm_sq_eq_g]
    change g.tensor q v v ≤ (1 : ℝ)^2
    simpa only [one_pow] using hv
  have hi : ‖e.symm (frameField g a i q)‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [PhysicalTangent.norm_sq_eq_g]
    change g.tensor q (frameField g a i q) (frameField g a i q) ≤ 1^2
    rw [frameField_pair g a q hq i i, ite_eq_left rfl, one_pow]
  exact (abs_real_inner_le_norm (e.symm v) (e.symm (frameField g a i q))).trans
    (by simpa only [mul_one] using mul_le_mul hv' hi (norm_nonneg _) zero_le_one)

private theorem bounded_in_regular_chart
    {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model d) M]
    [IsManifold (𝓡 d) ∞ M] (g : SmoothMetric (n := d) M)
    (β : (q : M) → TangentSpace (𝓡 d) q [⋀^Fin 2]→L[ℝ] ℝ)
    (hβ : SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap)) (a : M) :
    ∃ O : Set M, IsOpen O ∧ a ∈ O ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ q ∈ O, ∀ v w : TangentSpace (𝓡 d) q,
        g.tensor q v v ≤ 1 → g.tensor q w w ≤ 1 → |β q ![v,w]| ≤ B := by
  classical
  let U := (extChartAt (𝓡 d) a).source
  have ho : IsOpen U := isOpen_extChartAt_source a
  have ha : a ∈ U := mem_extChartAt_source a
  let e (i : Fin d) := frameField g a i
  let F (q : M) := ∑ i : Fin d, ∑ j : Fin d, |β q ![e i q,e j q]|
  have hCont (i j : Fin d) : ContinuousOn (fun q => β q ![e i q,e j q]) U := by
    let X : Fin 2 → CovariantSobolev.VectorField (n := d) (M := M) := ![e i,e j]
    have hX (k : Fin 2) : ContMDiffOn (𝓡 d) (𝓡 d).tangent ∞
        (fun q => (⟨q,X k q⟩ : TangentBundle (𝓡 d) M)) U := by
      fin_cases k
      · exact frameField_contMDiffOn g a i
      · exact frameField_contMDiffOn g a j
    have h := tensorEvaluation_contMDiffOn ℝ (fun q => (β q).toContinuousMultilinearMap)
      hβ U ho X hX
    have hs : ContMDiffOn (𝓡 d) 𝓘(ℝ,ℝ) ∞
        (fun q => (β q).toContinuousMultilinearMap (fun k => X k q)) U := by
      intro q hq
      exact ((contMDiffAt_trivial_section_iff (𝓡 d) ℝ _ q).mp
        ((h q hq).contMDiffAt (ho.mem_nhds hq))).contMDiffWithinAt
    exact hs.continuousOn.congr fun q _ => by
      apply congrArg (β q)
      funext k
      fin_cases k <;> rfl
  have hF : ContinuousOn F U := by
    unfold F
    exact continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => (hCont i j).abs
  let O := U ∩ F ⁻¹' Iio (F a + 1)
  have hO : IsOpen O := hF.isOpen_inter_preimage ho isOpen_Iio
  have hFa : 0 ≤ F a := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have ha' : a ∈ F ⁻¹' Iio (F a + 1) := by
    change F a < F a + 1
    exact lt_add_one _
  refine ⟨O,hO,⟨ha,ha'⟩,F a + 1,add_nonneg hFa zero_le_one,?_⟩
  intro q hq v w hv hw
  refine le_trans ?_ hq.2.le
  let s (i : Fin d) := g.tensor q v (e i q)
  let t (j : Fin d) := g.tensor q w (e j q)
  have hs : v = ∑ i : Fin d, s i • e i q := frameField_expansion g a q hq.1 v
  have ht : w = ∑ j : Fin d, t j • e j q := frameField_expansion g a q hq.1 w
  have h := eval_pair_sum (β q).toContinuousMultilinearMap.toMultilinearMap
    s t (fun i => e i q) (fun j => e j q)
  rw [← hs, ← ht] at h
  change β q ![v,w] =
    ∑ i : Fin d, ∑ j : Fin d, s i * t j * β q ![e i q,e j q] at h
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simp only [abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  exact (mul_le_mul (unit_frame_entry_le g a q hq.1 v hv i)
    (unit_frame_entry_le g a q hq.1 w hw j) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul (1 : ℝ))

/-- A single original smooth compactly supported sample, with its actual
axis lift, is bounded on pairs of metric-unit tangents on the whole complement. -/
theorem the_same_original_compact_scalar_sample_is_bounded_on_its_actual_two_unit_slots
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (β : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
      (∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
        ∀ q : ASDGeometry.Complement G, q.val ∉ Q → β q = 0) →
      HasActualAxisLift S β →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ (q : ASDGeometry.Complement G) (v w : TangentSpace (𝓡 4) q),
        S.metricData.metric.tensor q v v ≤ 1 → S.metricData.metric.tensor q w w ≤ 1 →
        |β q ![v,w]| ≤ B := by
  classical
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro β hSmooth hSupport hAxis
  obtain ⟨Q,hQ,hZero⟩ := hSupport
  let M := Completion.Ambient disk
  let P := ASDGeometry.Complement G
  let g := S.metricData.metric
  let Good (O : Set M) (B : ℝ) :=
    ∀ (q : P), q.val ∈ O → ∀ (v w : TangentSpace (𝓡 4) q),
      g.tensor q v v ≤ 1 → g.tensor q w w ≤ 1 → |β q ![v,w]| ≤ B
  have hLocal (p : M) : ∃ O : Set M, IsOpen O ∧ p ∈ O ∧ ∃ B : ℝ, 0 ≤ B ∧ Good O B := by
    by_cases hp : p ∈ range (Completion.surfaceMap disk)
    · obtain ⟨s,rfl⟩ := hp
      obtain ⟨O,B,hO,hs,hB,h⟩ := bounded_in_ambient_axis_chart S hS β hAxis s
      exact ⟨O,hO,hs,B,hB,h⟩
    · let a : P := ⟨p,hp⟩
      obtain ⟨O,hO,ha,B,hB,h⟩ := bounded_in_regular_chart g β hSmooth a
      refine ⟨(Subtype.val : P → M) '' O,
        G.complementOpen.isOpen.isOpenMap_subtype_val O hO, ⟨a,ha,rfl⟩, B,hB,?_⟩
      intro q hq v w hv hw
      obtain ⟨z,hz,hEq⟩ := hq
      exact h q ((Subtype.ext hEq : z = q) ▸ hz) v w hv hw
  choose O hOpen hPoint B hB hb using hLocal
  obtain ⟨I,hI⟩ := hQ.elim_finite_subcover O hOpen (fun p _ => mem_iUnion.mpr ⟨p,hPoint p⟩)
  have hnonneg : 0 ≤ ∑ p ∈ I, B p := Finset.sum_nonneg (fun p _ => hB p)
  refine ⟨∑ p ∈ I, B p,hnonneg,?_⟩
  intro q v w hv hw
  by_cases hq : q.val ∈ Q
  · obtain ⟨p,hp⟩ := mem_iUnion.mp (hI hq)
    obtain ⟨hIp,hOp⟩ := mem_iUnion.mp hp
    exact (hb p q hOp v w hv hw).trans (Finset.single_le_sum (fun p _ => hB p) hIp)
  · rw [hZero q hq]
    simpa only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply, abs_zero] using hnonneg

private theorem same_signed_frame_column_sq
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      ∀ (w : NativeEndCylinder K side) (i : Fin 4),
        S.metricData.metric.tensor (c w).val (frame (c w) i) (frame (c w) i) = 1 := by
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro frame hframe w i
  let p : UnitS3 × Completion.PositiveTime :=
    (w.1.val,⟨w.2.val,lt_trans (by norm_num : (0 : ℝ) < 1) w.2.property⟩)
  have ht : 1 < p.2.val := w.2.property
  obtain ⟨hp,hpoint,hcols⟩ := hframe w
  obtain ⟨e,he,hmetric,_⟩ :=
    the_original_perturbed_ends_have_their_actual_signed_physical_frame S hS side p ht hp
  let ax (j : Fin 4) := EuclideanSpace.single j (1 : ℝ)
  have hcol : (frame (c w) i : Model 4) = e (ax i) :=
    (eq_of_heq (hcols i)).trans (he i).symm
  let u : Model 4 := e (ax i)
  have hu : (frame (c w) i : Model 4) = u := hcol
  have hm : S.metricData.metric.tensor (ASDGeometry.endPoint G side p hp) u u = 1 := by
    change S.metricData.metric.tensor (ASDGeometry.endPoint G side p hp)
      (e (ax i)) (e (ax i)) = 1
    have hdiag : (if i = i then (1 : ℝ) else 0) = 1 := by simp
    exact (hmetric i i).trans hdiag
  calc
    _ = S.metricData.metric.tensor (c w).val u u :=
      congrArg (fun v : Model 4 => S.metricData.metric.tensor (c w).val v v) hu
    _ = S.metricData.metric.tensor (ASDGeometry.endPoint G side p hp) u u :=
      congrArg (fun q : ASDGeometry.Complement G => S.metricData.metric.tensor q u u) hpoint.symm
    _ = 1 := hm

private theorem spatial_row_bound (a : EuclideanSpace ℝ (Fin 3)) (σ B : ℝ)
    (hs : |σ| = 1) (h : ∀ i, |σ * a i| ≤ B) : ‖a‖ ≤ Real.sqrt (3 * B ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  have ht (i : Fin 3) : ‖a i‖ ^ 2 ≤ B ^ 2 := by
    have hi := h i
    rw [abs_mul, hs, one_mul, ← Real.norm_eq_abs] at hi
    exact pow_le_pow_left₀ (norm_nonneg _) hi 2
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i))

/-- On both genuine signed ends this is the same selected smooth temporal
pullback, with a samplewise physical magnitude bound and all nine spatial
covariant first-jet slots (before taking curl). -/
theorem the_same_original_supported_sample_has_bounded_actual_spatial_value_and_every_signed_jet
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let Kb := ASDGeometry.endKnot (K := K) side
    let hn : (ν : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hS.metric.1)
    let e := patchedConeFrame Kb (ν : ℝ) 1
    let σ := ASDGeometry.endTimeSign side
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      ∀ (β : (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
        SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
        (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
        (∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) →
        (∀ s : Completion.Surface disk,
          let chart := (S.atlas.charts s).chart
          let U := ASDGeometry.uniformizingSource S.completion ν chart
          ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
            ContDiffOn ℝ ∞ lift U ∧
            (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
              lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
                (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
            ∀ (k : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
              lift (ASDAdjoint.deckCoordinates ν k z)
                (fun j => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v j)) = lift z v) →
        ∃ (a : Completion.PositiveTime → (q : EndBase K side) →
              TangentSpace (𝓡 3) q →L[ℝ] ℝ) (B : ℝ),
          0 ≤ B ∧ (∀ t, SmoothTensor ℝ (oneTensor (a t))) ∧
          ∀ (t : ℝ) (ht : 1 < t) (q : EndBase K side),
            let τ : Completion.PositiveTime := ⟨t,(by norm_num : (0 : ℝ) < 1).trans ht⟩
            let z := c (endTimeCylinder K side (t,q))
            let V : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i => a τ q (e q i))
            let J := fun j i => jetAt ℝ (BoundaryConeMetric.metric Kb (ν : ℝ) hn)
              (trivialNativeCovariantDerivative (M := EndBase K side) (𝓡 3) ℝ)
              (oneTensor (a τ)) 1 q ![e q j,e q i]
            ‖V‖ ≤ B ∧
            (∀ i : Fin 3, β z.val ![frame z 0,frame z i.succ] = σ * V i) ∧
            ∀ j i : Fin 3,
              jetAt ℝ g D (fun w => (β w).toContinuousMultilinearMap) 1 z.val
                ![frame z j.succ,frame z 0,frame z i.succ] = σ * J j i := by
  classical
  intro G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g D Kb hn e σ frame hFrame β hSmooth hStar hSupport hLift
  obtain ⟨Braw,_,hBound⟩ :=
    the_same_original_compact_scalar_sample_is_bounded_on_its_actual_two_unit_slots
      S hS β hSmooth hSupport hLift
  obtain ⟨a,ha,hRows⟩ := extract_signed_spatial_rows S hS hn side c
    frame hFrame β hSmooth hStar
  have hσ : |σ| = 1 := by cases side <;> norm_num [σ, ASDGeometry.endTimeSign]
  refine ⟨a,Real.sqrt (3 * Braw ^ 2),Real.sqrt_nonneg _,ha,?_⟩
  intro t ht q τ z V J
  have h := hRows t ht q
  refine ⟨spatial_row_bound V σ Braw hσ ?_,h.1,h.2⟩
  intro i
  have h0 := same_signed_frame_column_sq S hS side c frame hFrame (endTimeCylinder K side (t,q)) 0
  have hi := same_signed_frame_column_sq S hS side c frame hFrame (endTimeCylinder K side (t,q)) i.succ
  rw [← h.1 i]
  exact hBound z.val (frame z 0) (frame z i.succ) h0.le hi.le

end KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarSamplesBoundTheirActualSpatialEndRows
