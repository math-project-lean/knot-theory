import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.EndGaugeClosureSequences
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactAnchorScalarCoulomb
import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
import KnotHolonomy.ProofExecution20261113.OriginalSobolevGaugeActionAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Topology.Constructions
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

universe u v

section ActualNativeScalarDifferentialCoverValues

set_option maxHeartbeats 600000 in
/-- The native scalar differential on the original coverTangent reads
the ordinary differential of the same supplied full-axis representative.
No independent differential coefficient is postulated. -/
theorem original_native_scalar_differential_reads_same_full_axis_lift
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    {ν : ℕ} (hν : ν ≠ 0) (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (φ : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (F : Model 4 → ℝ),
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C, F z.val = φ (ASDAdjoint.coverPoint ν C z)) →
    ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C) (v : Model 4),
      mvfderiv (𝓡 4) φ (ASDAdjoint.coverPoint ν C z) (ASDAdjoint.coverTangent ν C z v) = fderiv ℝ F z.val v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro φ hφ F hread z v
  obtain ⟨e,U,hU,hz,hUOff,hUe,hdata⟩ := original_complement_cover_local_differential_data G hν C z
  have he : (φ ∘ e) =ᶠ[𝓝 z.val] F := by
    filter_upwards [hU.mem_nhds hz] with w hw
    change φ (e w) = F w
    rw [(hdata ⟨w,hUOff hw⟩ hw).1]
    exact (hread ⟨w,hUOff hw⟩).symm
  have hder := original_mvfderiv_eq_of_scalar_germ he
  have hbase (a : Model 4) : mvfderiv (𝓡 4) φ (e z.val) a = mvfderiv (𝓡 4) φ (ASDAdjoint.coverPoint ν C z) a :=
    congrArg (fun p : ASDGeometry.Complement G => (show ℝ from mvfderiv (𝓡 4) φ p a)) (hdata z hz).1
  have hval : mvfderiv (𝓡 4) F z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) = fderiv ℝ F z.val v := by
    rw [mvfderiv_eq_fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply]
  symm
  calc
    _ = mvfderiv (𝓡 4) F z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) := hval.symm
    _ = mvfderiv (𝓡 4) (φ ∘ e) z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) :=
      (DFunLike.congr_fun hder _).symm
    _ = mvfderiv (𝓡 4) φ (e z.val) (mfderiv (𝓡 4) (𝓡 4) e z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) :=
      mvfderiv_comp_apply z.val (hφ.contMDiffAt.mdifferentiableAt (by simp))
        ((hdata z hz).2.1.mdifferentiableAt (by simp)) _
    _ = mvfderiv (𝓡 4) φ (e z.val) (ASDAdjoint.coverTangent ν C z v) := by rw [(hdata z hz).2.2 v]
    _ = _ := hbase _

#print axioms original_native_scalar_differential_reads_same_full_axis_lift
run_cmd Lean.logInfo "AGY30:ORIGINAL_NATIVE_SCALAR_DIFFERENTIAL_EXACT_SAME_FULL_AXIS_REPRESENTATIVE_NOT_PASS"
end ActualNativeScalarDifferentialCoverValues

section ActualCompactNativeWeightDifferentialBounds

set_option maxHeartbeats 300000 in
theorem original_full_axis_normalized_weight_differential_metric_unit_bound
    (g : SmoothMetric (n := 4) (Model 4)) (U K : Set (Model 4)) (hU : IsOpen U)
    (φ : Model 4 → ℝ) (hφ : ContDiffOn ℝ ∞ φ U) (hp : ∀ z ∈ U, 0 < φ z)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ u : Model 4,
      g.tensor z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u) ≤ 1 →
      ‖(φ z)⁻¹ * fderiv ℝ φ z u‖ ≤ C := by
  letI : NormedAddCommGroup (Model 4 →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Model 4 →L[ℝ] ℝ) := inferInstance
  let N : Model 4 → Model 4 →L[ℝ] ℝ := fun z => (φ z)⁻¹ • fderiv ℝ φ z
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ φ) U := hφ.fderiv_of_isOpen (m := ∞) hU (by simp)
  have hN : ContDiffOn ℝ ∞ N U := (hφ.inv (fun z hz => (hp z hz).ne')).smul hd
  have hc : ContinuousOn (fun z => ‖N z‖) U := hN.continuousOn.norm
  obtain ⟨A,hA⟩ := hK.bddAbove_image (hc.mono hKU)
  obtain ⟨B,hB,hcoord⟩ := original_full_axis_metric_unit_coordinates_bounded_on_compact g K hK
  refine ⟨(max A 0+1)*B,by positivity,?_⟩
  intro z hz u hu
  have hn : ‖N z‖ ≤ max A 0+1 := (hA ⟨z,hz,rfl⟩).trans (by have := le_max_left A 0; linarith)
  change ‖N z u‖ ≤ (max A 0+1)*B
  calc
    _ ≤ ‖N z‖*‖u‖ := (N z).le_opNorm u
    _ ≤ _ := mul_le_mul hn (hcoord z hz u hu) (norm_nonneg _) (by positivity)

set_option maxHeartbeats 900000 in
/-- The normalized first derivative of the same original scalar weight
is uniformly bounded on physical unit vectors over each compact full-axis
chart source, using its actual supplied positive representative. -/
theorem same_original_scalar_full_axis_lift_has_native_compact_differential_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    ∀ (φ : ASDGeometry.Complement S.completion → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (s : Completion.Surface disk) (F : Model 4 → ℝ),
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) →
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        F z.val = φ (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) →
      (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < F z) →
    ∀ C : Set (Model 4), IsCompact C → C ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ B : ℝ, 0 < B ∧
    ∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart), z.val ∈ C →
    ∀ v : TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z),
      S.metricData.metric.tensor (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) v v ≤ 1 →
      ‖(φ (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))⁻¹ *
        mvfderiv (𝓡 4) φ (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) v‖ ≤ B := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro φ hφ s F hF hread hp C hC hCU
  obtain ⟨gc,hgc,hdata⟩ := same_original_raw_scalar_hessian_full_axis_data S hS φ hφ s F hF hread
  obtain ⟨B,hB,hbound⟩ := original_full_axis_normalized_weight_differential_metric_unit_bound gc
    (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) C
    (S.atlas.charts s).uniformizing_open F hF hp hC hCU
  refine ⟨B,hB,?_⟩
  intro z hz v hv
  obtain ⟨e,he,hf,hfi,hslot,hhess⟩ := hdata z
  let W : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement S.completion) := FiberBundle.extend (Model 4) v
  let u := NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e W z.val)
  have hslotv : ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z u = v := by
    have hh := hslot W
    simpa only [W,FiberBundle.extend_apply_self] using hh
  have hu : gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u) ≤ 1 := by
    have heq := hgc z u u
    rw [hslotv] at heq
    exact heq.symm.trans_le hv
  have hd := original_native_scalar_differential_reads_same_full_axis_lift S.completion
    (Nat.ne_of_gt hS.metric.1) (S.atlas.charts s).chart φ hφ F hread z u
  rw [hslotv] at hd
  have hb := hbound z.val hz u hu
  rw [hread z,← hd] at hb
  exact hb

#print axioms same_original_scalar_full_axis_lift_has_native_compact_differential_bound
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_WEIGHT_HAS_ACTUAL_NATIVE_PHYSICAL_UNIT_COMPACT_CHART_FIRST_DERIVATIVE_BOUND_NOT_PASS"
end ActualCompactNativeWeightDifferentialBounds

section OriginalCompletionCompactBody

set_option maxHeartbeats 300000 in
/-- The original attached ambient core is compact in the literal
completion topology.  This is the actual old compact blow-up image. -/
theorem original_completion_ambient_core_isCompact
    {K : Representative} (disk : ImmersedDisk K) :
    IsCompact (Set.range (Completion.ambientCore disk)) := by
  exact isCompact_range (Completion.core_continuous (Completion.AmbientBoundary disk))

#print axioms original_completion_ambient_core_isCompact
run_cmd Lean.logInfo "AGY30:ORIGINAL_COMPLETION_ACTUAL_AMBIENT_CORE_COMPACT_NOT_PASS"
end OriginalCompletionCompactBody

section OriginalCompactTruncatedCompletion

def originalCompletionCompactBody
    {K : Representative} (disk : ImmersedDisk K) (T : ℝ) : Set (Completion.Ambient disk) :=
  Set.range (Completion.ambientCore disk) ∪
    Completion.ambientEnd disk '' (Set.univ ×ˢ {t : Completion.EndTime | t.val ≤ T})

set_option maxHeartbeats 300000 in
theorem original_completion_end_time_le_isCompact (T : ℝ) :
    IsCompact {t : Completion.EndTime | t.val ≤ T} := by
  let ι : Set.Icc (0 : ℝ) T → Completion.EndTime := fun t => ⟨t.val,t.property.1⟩
  have hc : Continuous ι := continuous_subtype_val.subtype_mk _
  have he : Set.range ι = {t : Completion.EndTime | t.val ≤ T} := by
    ext t
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property.2
    · intro ht
      exact ⟨⟨t.val,t.property,ht⟩,Subtype.ext rfl⟩
  rw [← he]
  exact isCompact_range hc

set_option maxHeartbeats 300000 in
/-- The original compact blow-up together with both bounded cylindrical
time slabs is compact in the literal attached ambient completion. -/
theorem original_completion_compact_body_isCompact
    {K : Representative} (disk : ImmersedDisk K) (T : ℝ) :
    IsCompact (originalCompletionCompactBody disk T) := by
  have hA : IsCompact ((𝓡∂ 4).boundary (GlobalBlowup disk)) :=
    ((𝓡∂ 4).isClosed_boundary (M := GlobalBlowup disk) (n := ∞) (by simp)).isCompact
  letI : CompactSpace (Completion.AmbientBoundary disk) := isCompact_iff_compactSpace.mp hA
  exact (original_completion_ambient_core_isCompact disk).union
    ((isCompact_univ.prod (original_completion_end_time_le_isCompact T)).image
      (Completion.endMap_continuous (Completion.AmbientBoundary disk)))

set_option maxHeartbeats 300000 in
/-- Every actual ambient point outside the truncated compact body is
represented by an original cylinder point at time greater than T. -/
theorem original_completion_outside_compact_body_is_end
    {K : Representative} (disk : ImmersedDisk K) (T : ℝ) (x : Completion.Ambient disk)
    (hx : x ∉ originalCompletionCompactBody disk T) :
    ∃ p : Completion.AmbientBoundary disk × Completion.EndTime,
      T < p.2.val ∧ Completion.ambientEnd disk p = x := by
  induction x using Quotient.inductionOn with
  | h a =>
    cases a with
    | inl m =>
      exact False.elim (hx (Or.inl ⟨m,rfl⟩))
    | inr p =>
      have ht : ¬ p.2.val ≤ T := by
        intro ht
        exact hx (Or.inr ⟨p,⟨Set.mem_univ _,ht⟩,rfl⟩)
      exact ⟨p,lt_of_not_ge ht,rfl⟩

#print axioms original_completion_compact_body_isCompact
#print axioms original_completion_outside_compact_body_is_end
run_cmd Lean.logInfo "AGY30:ACTUAL_COMPLETION_TRUNCATED_COMPACT_BODY_AND_ORIGINAL_END_COVER_NOT_PASS"
end OriginalCompactTruncatedCompletion

section OriginalCompactBodyAndTheTwoActualEnds

set_option maxHeartbeats 300000 in
theorem original_completion_boundary_has_only_two_original_components
    {K : Representative} (disk : ImmersedDisk K) (a : Completion.AmbientBoundary disk) :
    (∃ s : UnitS3, Completion.outerBoundary disk s = a) ∨
      (∃ s : UnitS3, Completion.innerBoundary disk s = a) := by
  have ha := a.property
  change a.val ∈ (𝓡∂ 4).boundary (GlobalBlowup disk) at ha
  rw [global_boundary_collar_ends disk] at ha
  rcases ha with ⟨s,hs⟩ | ⟨s,hs⟩
  · exact Or.inl ⟨s,Subtype.ext hs⟩
  · exact Or.inr ⟨s,Subtype.ext hs⟩

set_option maxHeartbeats 300000 in
theorem original_completion_outside_compact_body_on_original_open_end
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (T : ℝ) (hT : 0 ≤ T) (x : ASDGeometry.Complement G)
    (hx : x.val ∉ originalCompletionCompactBody disk T) :
    ∃ (side : Bool) (z : UnitS3 × Completion.PositiveTime),
      T < z.2.val ∧ ASDGeometry.openEndMap (d := disk) side z = x.val := by
  obtain ⟨⟨a,t⟩,ht,he⟩ := original_completion_outside_compact_body_is_end disk T x.val hx
  have hp : 0 < t.val := lt_of_le_of_lt hT ht
  have htime : Completion.positiveTimeToEndTime (⟨t.val,hp⟩ : Completion.PositiveTime) = t := Subtype.ext rfl
  rcases original_completion_boundary_has_only_two_original_components disk a with ⟨s,hs⟩ | ⟨s,hs⟩
  · refine ⟨true,(s,⟨t.val,hp⟩),ht,?_⟩
    change Completion.ambientEnd disk (Completion.outerBoundary disk s,
      Completion.positiveTimeToEndTime (⟨t.val,hp⟩ : Completion.PositiveTime)) = x.val
    rw [hs,htime]
    exact he
  · refine ⟨false,(s,⟨t.val,hp⟩),ht,?_⟩
    change Completion.ambientEnd disk (Completion.innerBoundary disk s,
      Completion.positiveTimeToEndTime (⟨t.val,hp⟩ : Completion.PositiveTime)) = x.val
    rw [hs,htime]
    exact he

set_option maxHeartbeats 300000 in
/-- Outside one actual compact ambient body every original complement
point lies in one of the contract's two actual ends, with its very same
radius greater than the truncation time. -/
theorem original_two_end_regions_cover_outside_actual_compact_body
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (region : Bool → Set (ASDGeometry.Complement G)) (r : Bool → ASDGeometry.Complement G → ℝ)
    (hregion : ∀ e p, p ∈ region e ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p)
    (hr : ∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val)
    (T : ℝ) (hT : 1 < T) (x : ASDGeometry.Complement G)
    (hx : x.val ∉ originalCompletionCompactBody disk T) :
    ∃ e : Bool, x ∈ region e ∧ T < r e x := by
  obtain ⟨e,z,ht,he⟩ := original_completion_outside_compact_body_on_original_open_end G T
    (le_trans (by norm_num : (0 : ℝ) ≤ 1) hT.le) x hx
  have hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk) := by
    rw [he]
    change x.val ∈ G.complementOpen
    exact x.property
  have hzt : 1 < z.2.val := hT.trans ht
  have hp : ASDGeometry.endPoint G e z hz = x := Subtype.ext he
  have hrad := hr e z hz hzt
  rw [hp] at hrad
  refine ⟨e,(hregion e x).mpr ⟨z,hz,hzt,hp⟩,?_⟩
  rw [hrad]
  exact ht

#print axioms original_two_end_regions_cover_outside_actual_compact_body
run_cmd Lean.logInfo "AGY30:ACTUAL_CONTRACT_TWO_END_REGIONS_AND_RADIUS_COVER_COMPLEMENT_OUTSIDE_ORIGINAL_COMPACT_BODY_NOT_PASS"
end OriginalCompactBodyAndTheTwoActualEnds

section OriginalCompactBodyAxisAtlas

set_option maxHeartbeats 300000 in
/-- The actual portion of the original singular surface in the
truncated compact ambient body is compact on the same source surface. -/
theorem original_surface_axis_in_compact_body_isCompact
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) (T : ℝ) :
    IsCompact (Completion.surfaceMap disk ⁻¹' originalCompletionCompactBody disk T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hs : IsClosedEmbedding (Completion.surfaceMap disk) := ⟨G.surfaceEmbedding.isEmbedding,G.surfaceClosed⟩
  exact hs.isCompact_preimage (original_completion_compact_body_isCompact disk T)

set_option maxHeartbeats 600000 in
/-- The same actual normal atlas has a finite chart-target subcover
of the singular surface portion in the original compact body. -/
theorem same_original_raw_compact_body_axis_has_finite_normal_chart_cover
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) (T : ℝ) :
    ∃ t : Finset (Completion.Surface disk),
      ∀ p : Completion.Surface disk, Completion.surfaceMap disk p ∈ originalCompletionCompactBody disk T →
        ∃ s ∈ t, Completion.surfaceMap disk p ∈ (S.atlas.charts s).chart.chart.target := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  let V := fun s : Completion.Surface disk => Completion.surfaceMap disk ⁻¹' (S.atlas.charts s).chart.chart.target
  have hf : Continuous (Completion.surfaceMap disk) := S.completion.surfaceEmbedding.isEmbedding.continuous
  have hV (s : Completion.Surface disk) : IsOpen (V s) := (S.atlas.charts s).chart.chart.open_target.preimage hf
  have hcover : Completion.surfaceMap disk ⁻¹' originalCompletionCompactBody disk T ⊆ ⋃ s, V s := by
    intro p hp
    apply Set.mem_iUnion.mpr
    refine ⟨p,?_⟩
    change Completion.surfaceMap disk p ∈ (S.atlas.charts p).chart.chart.target
    rw [hS.atlasReduction.1 p]
    exact hS.metric.2.1.1 p
  obtain ⟨t,ht⟩ := (original_surface_axis_in_compact_body_isCompact S.completion T).elim_finite_subcover V hV hcover
  refine ⟨t,?_⟩
  intro p hp
  obtain ⟨s,hs⟩ := Set.mem_iUnion.mp (ht hp)
  obtain ⟨hst,hsp⟩ := Set.mem_iUnion.mp hs
  exact ⟨s,hst,hsp⟩

#print axioms same_original_raw_compact_body_axis_has_finite_normal_chart_cover
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_COMPACT_BODY_AXIS_HAS_FINITE_ACTUAL_NORMAL_ATLAS_CHART_TARGET_COVER_NOT_PASS"
end OriginalCompactBodyAxisAtlas

section OriginalNormalCoverCompactBallLifts
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

set_option maxHeartbeats 300000 in
/-- Surjectivity uses the actual radius-preserving integer-angle cover. -/
theorem original_normal_uniformizing_surjective {ν : ℕ} (hν : ν ≠ 0) :
    Function.Surjective (ASDGeometry.normalUniformizingCoordinates ν) := by
  intro w
  obtain ⟨n,hn⟩ := coverMap_surjective hν (ASDGeometry.normalProjection w)
  let z := ASDGeometry.tangentialProjection w+ASDGeometry.normalInclusion n
  have hb : ASDGeometry.baseCoordinates z = ASDGeometry.baseCoordinates w := by
    ext i
    fin_cases i <;> simp [z,ASDGeometry.baseCoordinates,ASDGeometry.tangentialProjection,
      ASDGeometry.normalInclusion,EuclideanSpace.inner_single_left]
  have hz : ASDGeometry.normalProjection z = n := by
    ext i
    fin_cases i <;> simp [z,ASDGeometry.normalProjection,ASDGeometry.tangentialProjection,
      ASDGeometry.normalInclusion,EuclideanSpace.inner_single_left]
  exact ⟨z,original_base_and_normal_joint_injective
    ((original_normal_uniformizing_base_and_normal ν z).1.trans hb)
    ((original_normal_uniformizing_base_and_normal ν z).2.trans (by rw [hz,hn]))⟩

set_option maxHeartbeats 300000 in
theorem original_base_normal_norm_square (z : Model 4) :
    ‖z‖^2 = ‖ASDGeometry.baseCoordinates z‖^2+‖ASDGeometry.normalProjection z‖^2 := by
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,ASDGeometry.baseCoordinates,
    original_normal_projection_coordinates]
  <;> ring

set_option maxHeartbeats 300000 in
/-- Distances from an axis point are unchanged by the genuine base cover. -/
theorem original_normal_uniformizing_dist_from_axis (ν : ℕ) (a z : Model 4)
    (ha : ASDGeometry.normalProjection a = 0) :
    dist (ASDGeometry.normalUniformizingCoordinates ν z) a = dist z a := by
  have hb : ASDGeometry.baseCoordinates (ASDGeometry.normalUniformizingCoordinates ν z-a) =
      ASDGeometry.baseCoordinates (z-a) := by
    simp only [← original_base_linear_value,map_sub]
    simp only [original_base_linear_value,(original_normal_uniformizing_base_and_normal ν z).1]
  have hn : ‖ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates ν z-a)‖ =
      ‖ASDGeometry.normalProjection (z-a)‖ := by
    simp only [map_sub,ha,sub_zero,(original_normal_uniformizing_base_and_normal ν z).2,coverMap_norm]
  have hs := original_base_normal_norm_square (ASDGeometry.normalUniformizingCoordinates ν z-a)
  rw [hb,hn,← original_base_normal_norm_square] at hs
  rw [dist_eq_norm,dist_eq_norm]
  nlinarith [norm_nonneg (ASDGeometry.normalUniformizingCoordinates ν z-a),norm_nonneg (z-a)]

set_option maxHeartbeats 300000 in
theorem original_normal_uniformizing_image_ball {ν : ℕ} (hν : ν ≠ 0)
    (a : Model 4) (ha : ASDGeometry.normalProjection a = 0) (r : ℝ) :
    ASDGeometry.normalUniformizingCoordinates ν '' Metric.ball a r = Metric.ball a r := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    simpa only [Metric.mem_ball,original_normal_uniformizing_dist_from_axis ν a z ha] using hz
  · intro hw
    obtain ⟨z,rfl⟩ := original_normal_uniformizing_surjective hν w
    refine ⟨z,?_,rfl⟩
    simpa only [Metric.mem_ball,original_normal_uniformizing_dist_from_axis ν a z ha] using hw

set_option maxHeartbeats 300000 in
theorem original_normal_uniformizing_image_closedBall {ν : ℕ} (hν : ν ≠ 0)
    (a : Model 4) (ha : ASDGeometry.normalProjection a = 0) (r : ℝ) :
    ASDGeometry.normalUniformizingCoordinates ν '' Metric.closedBall a r = Metric.closedBall a r := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    simpa only [Metric.mem_closedBall,original_normal_uniformizing_dist_from_axis ν a z ha] using hz
  · intro hw
    obtain ⟨z,rfl⟩ := original_normal_uniformizing_surjective hν w
    refine ⟨z,?_,rfl⟩
    simpa only [Metric.mem_closedBall,original_normal_uniformizing_dist_from_axis ν a z ha] using hw

#print axioms original_normal_uniformizing_image_closedBall
run_cmd Lean.logInfo "AGY30:ACTUAL_RADIUS_PRESERVING_NORMAL_COVER_SURJECTIVE_WITH_SAME_AXIS_CENTERED_BALL_IMAGES_NOT_PASS"
end OriginalNormalCoverCompactBallLifts

section OriginalNormalAxisNeighborhoodCompactLift
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

set_option maxHeartbeats 600000 in
/-- Every actual surface point in an adapted chart has an ambient open
neighborhood whose points lift through the same normal cover into one
compact source ball, including its axis. -/
theorem original_axis_point_has_compact_normal_source_neighborhood
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    {ν : ℕ} (hν : ν ≠ 0) (C : ASDGeometry.AdaptedNormalChart G)
    (x : Completion.Ambient disk) (hx : x ∈ C.chart.target)
    (haxis : x ∈ Set.range (Completion.surfaceMap disk)) :
    ∃ (a : Model 4) (r : ℝ) (V : Set (Completion.Ambient disk)),
      0 < r ∧ ASDGeometry.normalProjection a = 0 ∧
      IsCompact (Metric.closedBall a r) ∧
      Metric.closedBall a r ⊆ ASDGeometry.uniformizingSource G ν C ∧
      IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, ∃ z ∈ Metric.closedBall a r, ASDGeometry.uniformizingMap G ν C z = y := by
  let a := C.chart.symm x
  have has : a ∈ C.chart.source := C.chart.map_target hx
  have hax : C.chart a = x := C.chart.right_inv hx
  have ha23 : a 2 = 0 ∧ a 3 = 0 := (C.surface_iff a has).mp (hax ▸ haxis)
  have ha : ASDGeometry.normalProjection a = 0 := by
    rw [original_normal_projection_coordinates]
    ext i
    fin_cases i <;> simp [ha23.1,ha23.2]
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp (C.chart.open_source.mem_nhds has)
  let r := ε/2
  have hr : 0 < r := half_pos hε
  have hrs : Metric.closedBall a r ⊆ C.chart.source :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεs
  have hsource : Metric.closedBall a r ⊆ ASDGeometry.uniformizingSource G ν C := by
    intro z hz
    apply hrs
    have he := Set.mem_image_of_mem (ASDGeometry.normalUniformizingCoordinates ν) hz
    rw [original_normal_uniformizing_image_closedBall hν a ha r] at he
    exact he
  let V := C.chart '' Metric.ball a r
  have hV : IsOpen V := C.chart.isOpen_image_of_subset_source Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans hrs)
  refine ⟨a,r,V,hr,ha,isCompact_closedBall a r,hsource,hV,?_,?_⟩
  · exact ⟨a,Metric.mem_ball_self hr,hax⟩
  · intro y hy
    obtain ⟨w,hw,hwy⟩ := hy
    have hwim : w ∈ ASDGeometry.normalUniformizingCoordinates ν '' Metric.ball a r := by
      rw [original_normal_uniformizing_image_ball hν a ha r]
      exact hw
    obtain ⟨z,hz,hzw⟩ := hwim
    exact ⟨z,Metric.ball_subset_closedBall hz,(congrArg C.chart hzw).trans hwy⟩

#print axioms original_axis_point_has_compact_normal_source_neighborhood
run_cmd Lean.logInfo "AGY30:ACTUAL_AXIS_AMBIENT_OPEN_NEIGHBORHOOD_LIFTS_INTO_SAME_COMPACT_FULL_AXIS_NORMAL_SOURCE_NOT_PASS"
end OriginalNormalAxisNeighborhoodCompactLift

section OriginalFiniteCompactNormalSourceCover

set_option maxHeartbeats 600000 in
/-- A finite family from the actual Raw atlas covers the entire axis
portion of the actual compact body by ambient open sets, each with lifts
in one compact subset of its own original full-axis source. -/
theorem same_original_raw_compact_axis_has_finite_compact_source_cover
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) (T : ℝ) :
    ∃ (t : Finset (Completion.Surface disk))
      (A : Completion.Surface disk → Set (Model 4))
      (V : Completion.Surface disk → Set (Completion.Ambient disk)),
      (∀ s, IsCompact (A s) ∧
        A s ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart ∧
        IsOpen (V s) ∧
        ∀ y ∈ V s, ∃ z ∈ A s, ASDGeometry.uniformizingMap S.completion ν (S.atlas.charts s).chart z = y) ∧
      ∀ p : Completion.Surface disk, Completion.surfaceMap disk p ∈ originalCompletionCompactBody disk T →
        ∃ s ∈ t, Completion.surfaceMap disk p ∈ V s := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  have hlocal (p : Completion.Surface disk) :=
    original_axis_point_has_compact_normal_source_neighborhood S.completion
      (Nat.ne_of_gt hS.metric.1) (S.atlas.charts p).chart (Completion.surfaceMap disk p)
      (by rw [hS.atlasReduction.1 p]; exact hS.metric.2.1.1 p) ⟨p,rfl⟩
  choose a r V h using hlocal
  let A := fun p => Metric.closedBall (a p) (r p)
  let W := fun p => Completion.surfaceMap disk ⁻¹' V p
  have hV (s : Completion.Surface disk) : IsOpen (W s) :=
    (h s).2.2.2.2.1.preimage S.completion.surfaceEmbedding.isEmbedding.continuous
  have hcover : Completion.surfaceMap disk ⁻¹' originalCompletionCompactBody disk T ⊆ ⋃ s, W s := by
    intro p hp
    exact Set.mem_iUnion.mpr ⟨p,(h p).2.2.2.2.2.1⟩
  obtain ⟨t,ht⟩ := (original_surface_axis_in_compact_body_isCompact S.completion T).elim_finite_subcover W hV hcover
  refine ⟨t,A,V,?_,?_⟩
  · intro s
    exact ⟨(h s).2.2.1,(h s).2.2.2.1,(h s).2.2.2.2.1,(h s).2.2.2.2.2.2⟩
  · intro p hp
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp (ht hp)
    obtain ⟨hst,hsp⟩ := Set.mem_iUnion.mp hs
    exact ⟨s,hst,hsp⟩

set_option maxHeartbeats 300000 in
/-- Removing any open neighborhood of the actual compact-body axis
leaves a compact subset of the same original native complement. -/
theorem original_body_away_from_axis_neighborhood_isCompact_in_complement
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (T : ℝ) (V : Set (Completion.Ambient disk)) (hV : IsOpen V)
    (haxis : ∀ p : Completion.Surface disk,
      Completion.surfaceMap disk p ∈ originalCompletionCompactBody disk T → Completion.surfaceMap disk p ∈ V) :
    IsCompact ((fun x : ASDGeometry.Complement G => x.val) ⁻¹'
      (originalCompletionCompactBody disk T \ V)) := by
  have hc := (original_completion_compact_body_isCompact disk T).diff hV
  apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hc
  intro x hx
  refine ⟨⟨x,?_⟩,rfl⟩
  change x ∉ Set.range (Completion.surfaceMap disk)
  rintro ⟨p,rfl⟩
  exact hx.2 (haxis p hx.1)

#print axioms same_original_raw_compact_axis_has_finite_compact_source_cover
#print axioms original_body_away_from_axis_neighborhood_isCompact_in_complement
run_cmd Lean.logInfo "AGY30:FINITE_SAME_RAW_FULL_AXIS_COMPACT_SOURCE_LIFTS_AND_ACTUAL_COMPACT_REGULAR_BODY_REMAINDER_NOT_PASS"
end OriginalFiniteCompactNormalSourceCover

section OriginalAxisNeighborhoodNativeCoefficientBounds

/-- The literal scalar Hessian with the original native LC correction. -/
def originalNativeScalarHessian
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (φ : M → ℝ)
    (X Y : CovariantSobolev.VectorField (n := 4) (M := M)) (p : M) : ℝ :=
  mvfderiv (𝓡 4) (fun q => mvfderiv (𝓡 4) φ q (Y q)) p (X p)-
    mvfderiv (𝓡 4) φ p (CovariantSobolev.leviCivitaFormula g Y X p)

/-- A bound on the actual normalized native differential and Hessian,
using the original metric to specify unit tangent inputs. -/
def originalScalarMetricUnitCoefficientBound
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (φ : M → ℝ) (U : Set M) (B : ℝ) : Prop :=
  ∀ p ∈ U,
    (∀ v : TangentSpace (𝓡 4) p, g.tensor p v v ≤ 1 →
      ‖(φ p)⁻¹ * mvfderiv (𝓡 4) φ p v‖ ≤ B) ∧
    (∀ X Y : CovariantSobolev.VectorField (n := 4) (M := M),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) M)) →
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) M)) →
      g.tensor p (X p) (X p) ≤ 1 → g.tensor p (Y p) (Y p) ≤ 1 →
      ‖(φ p)⁻¹ * originalNativeScalarHessian g φ X Y p‖ ≤ B)

set_option maxHeartbeats 900000 in
/-- Compact source estimates from the same Raw give one actual native
coefficient bound on an ambient open neighborhood of the whole compact
body axis. Its complement in the body is genuinely compact in the same
native punctured manifold. -/
theorem same_original_raw_compact_body_has_bounded_axis_neighborhood
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    ∀ (φ : ASDGeometry.Complement S.completion → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    (∀ s : Completion.Surface disk, ∃ F : Model 4 → ℝ,
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        F z.val = φ (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < F z)) →
    ∀ T : ℝ, ∃ (V : Set (Completion.Ambient disk)) (B : ℝ),
      IsOpen V ∧ 0 < B ∧
      (∀ p : Completion.Surface disk, Completion.surfaceMap disk p ∈ originalCompletionCompactBody disk T →
        Completion.surfaceMap disk p ∈ V) ∧
      IsCompact ((fun x : ASDGeometry.Complement S.completion => x.val) ⁻¹'
        (originalCompletionCompactBody disk T \ V)) ∧
      originalScalarMetricUnitCoefficientBound S.metricData.metric φ
        ((fun x : ASDGeometry.Complement S.completion => x.val) ⁻¹' V) B := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro φ hφ hF T
  obtain ⟨t,A,V,hAV,hcover⟩ := same_original_raw_compact_axis_has_finite_compact_source_cover S hS T
  have hlocal (s : Completion.Surface disk) : ∃ B : ℝ, 0 < B ∧
      originalScalarMetricUnitCoefficientBound S.metricData.metric φ
        ((fun x : ASDGeometry.Complement S.completion => x.val) ⁻¹' V s) B := by
    obtain ⟨F,hFs,hread,hp⟩ := hF s
    obtain ⟨B₁,hB₁,hfirst⟩ := same_original_scalar_full_axis_lift_has_native_compact_differential_bound
      S hS φ hφ s F hFs hread hp (A s) (hAV s).1 (hAV s).2.1
    obtain ⟨B₂,hB₂,hsecond⟩ := same_original_scalar_full_axis_lift_has_native_compact_hessian_bound
      S hS φ hφ s F hFs hread hp (A s) (hAV s).1 (hAV s).2.1
    refine ⟨B₁+B₂,add_pos hB₁ hB₂,?_⟩
    intro q hq
    obtain ⟨z,hz,hzq⟩ := (hAV s).2.2.2 q.val hq
    have hzo : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart := by
      refine ⟨(hAV s).2.1 hz,?_⟩
      rw [hzq]
      exact q.property
    let zz : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart := ⟨z,hzo⟩
    have hpoint : ASDAdjoint.coverPoint ν (S.atlas.charts s).chart zz = q := Subtype.ext hzq
    have hd := hfirst zz hz
    have hh := hsecond zz hz
    rw [hpoint] at hd hh
    constructor
    · intro v hv
      exact (hd v hv).trans (le_add_of_nonneg_right hB₂.le)
    · intro X Y hX hY hXX hYY
      exact (hh X Y hX hY hXX hYY).trans (le_add_of_nonneg_left hB₁.le)
  choose b hb using hlocal
  let N := ⋃ s ∈ t, V s
  have hN : IsOpen N := isOpen_iUnion (fun s => isOpen_iUnion (fun hs => (hAV s).2.2.1))
  have haxis (p : Completion.Surface disk) (hp : Completion.surfaceMap disk p ∈ originalCompletionCompactBody disk T) :
      Completion.surfaceMap disk p ∈ N := by
    obtain ⟨s,hst,hp⟩ := hcover p hp
    exact Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨hst,hp⟩⟩
  let B := 1+∑ s ∈ t, b s
  have hsum : 0 ≤ ∑ s ∈ t, b s := Finset.sum_nonneg (fun s hs => (hb s).1.le)
  refine ⟨N,B,hN,by dsimp [B]; linarith,haxis,
    original_body_away_from_axis_neighborhood_isCompact_in_complement S.completion T N hN haxis,?_⟩
  intro q hq
  obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hq
  obtain ⟨hst,hqs⟩ := Set.mem_iUnion.mp hs
  have hle : b s ≤ B := by
    have hl := Finset.single_le_sum (fun i hi => (hb i).1.le) hst
    dsimp [B]
    linarith
  have hc := (hb s).2 q hqs
  exact ⟨fun v hv => (hc.1 v hv).trans hle,
    fun X Y hX hY hXX hYY => (hc.2 X Y hX hY hXX hYY).trans hle⟩

#print axioms same_original_raw_compact_body_has_bounded_axis_neighborhood
run_cmd Lean.logInfo "AGY30:SAME_RAW_ACTUAL_NORMALIZED_NATIVE_WEIGHT_COEFFICIENT_BOUND_ON_OPEN_NEIGHBORHOOD_OF_ENTIRE_COMPACT_BODY_AXIS_NOT_PASS"
end OriginalAxisNeighborhoodNativeCoefficientBounds


/- The fixed import closure contains the generic first-tensor algebra but
not the later generic smooth iteration module. These same native proofs
are instantiated inside this owned namespace, without changing imports. -/
namespace OriginalRealTensorSmooth
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
open KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {p : ℕ}
theorem tensorEvaluation_contMDiffOn
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p) (hT : SmoothTensor F T)
    (U : Set M) (hU : IsOpen U) (Y : Fin p → VectorField (n := n) (M := M))
    (hY : ∀ j, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 n) M)) U) :
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, T x (fun j => Y j x)⟩ : TotalSpace F (Bundle.Trivial M F))) U := by
  intro q hq
  let e := extChartAt (𝓡 n) q
  let c (β : Fin p → Fin n) (x : M) :=
    ∏ j : Fin p, (chartVector q (Y j) (e x)) (β j)
  let s (β : Fin p → Fin n) (x : M) :=
    T x (fun j => nativeChartCoordinateField (𝓡 n) q
      (EuclideanSpace.basisFun (Fin n) ℝ (β j)) x)
  have he : ContMDiffAt (𝓡 n) 𝓘(ℝ, Model n) ∞ e q :=
    contMDiffAt_extChartAt' (n := ∞) (mem_chart_source (Model n) q)
  have hz : e q ∈ e.target := e.map_source (mem_extChartAt_source q)
  have hqu : e.symm (e q) ∈ U := by simpa only [e, extChartAt_to_inv] using hq
  have hc (β : Fin p → Fin n) : ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ (c β) q := by
    change ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞
      (fun x => ∏ j : Fin p, (chartVector q (Y j) (e x)) (β j)) q
    apply ContMDiffAt.prod
    intro j hj
    have hv := (EuclideanSpace.proj (𝕜 := ℝ) (β j)).contDiff.contDiffAt.comp _
      (chartVector_smoothAt q (Y j) U hU (hY j) hz hqu)
    exact hv.contMDiffAt.comp q he
  have hs (β : Fin p → Fin n) :
      ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
        (fun x => (⟨x, s β x⟩ : TotalSpace F (Bundle.Trivial M F))) q :=
    chartComponent_smoothAt F T hT q β
  have hsum : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, ∑ β : Fin p → Fin n, c β x • s β x⟩ :
        TotalSpace F (Bundle.Trivial M F))) q := by
    apply ContMDiffAt.sum_section
    intro β hβ
    exact (hc β).smul_section (hs β)
  apply ContMDiffAt.contMDiffWithinAt
  apply hsum.congr_of_eventuallyEq
  filter_upwards [tensorEvaluation_eventually F T q Y] with x hx
  exact congrArg (fun a : F => (⟨x, a⟩ : TotalSpace F (Bundle.Trivial M F))) hx


private theorem covariantStep_contMDiffOn (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p) (hT : SmoothTensor F T)
    (U : Set M) (hU : IsOpen U)
    (hA : ContMDiffCovariantDerivativeOn (F := F) ∞ A.toFun U)
    (X : Fin (p + 1) → VectorField (n := n) (M := M))
    (hX : ∀ j, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, X j x⟩ : TangentBundle (𝓡 n) M)) U) :
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, covariantStep F g A p
        (fun Y x => T x (fun j => Y j x)) X x⟩ : TotalSpace F (Bundle.Trivial M F))) U := by
  let tail : Fin p → VectorField (n := n) (M := M) := fun i => X i.succ
  let σ : M → F := fun x => T x (fun j => tail j x)
  have hσ := tensorEvaluation_contMDiffOn F T hT U hU tail (fun j => hX j.succ)
  have hcov := hA.contMDiff (σ := σ) (by simpa using hσ)
  have happ := hcov.clm_bundle_apply (hX 0)
  have hcor (i : Fin p) : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, T x (fun j => Function.update tail i
        (leviCivitaFormula g (tail i) (X 0)) j x)⟩ : TotalSpace F (Bundle.Trivial M F))) U := by
    apply tensorEvaluation_contMDiffOn F T hT U hU
    intro j
    by_cases hji : j = i
    · subst j
      simpa using leviCivitaFormula_contMDiffOn g U hU (X 0) (tail i) (hX 0) (hX i.succ)
    · simpa [Function.update, hji] using hX j.succ
  have hsum : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, ∑ i : Fin p, T x (fun j => Function.update tail i
        (leviCivitaFormula g (tail i) (X 0)) j x)⟩ : TotalSpace F (Bundle.Trivial M F))) U := by
    apply ContMDiffOn.sum_section
    intro i hi
    exact hcor i
  simpa only [covariantStep, tail, σ, Pi.sub_apply] using happ.sub_section hsum


theorem firstTensor_smooth (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p) (hT : SmoothTensor F T)
    (hAlocal : ∀ (U : Set M), IsOpen U →
      ContMDiffCovariantDerivativeOn (F := F) ∞ A.toFun U) :
    SmoothTensor F (fun q => firstTensor F g A T hT q) := by
  apply (original_smooth_iff_chart F _).2
  intro a β z hz
  let e := extChartAt (𝓡 n) a
  let U := e.source
  let X : Fin (p + 1) → VectorField (n := n) (M := M) := fun j =>
    nativeChartCoordinateField (𝓡 n) a (EuclideanSpace.basisFun (Fin n) ℝ (β j))
  have hU : IsOpen U := isOpen_extChartAt_source (I := 𝓡 n) a
  have hX : ∀ j, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, X j x⟩ : TangentBundle (𝓡 n) M)) U := by
    intro j x hx
    exact (coordinateField_smoothAt a _ hx).contMDiffWithinAt
  have hs := covariantStep_contMDiffOn F g A T hT U hU (hAlocal U hU) X hX
  have hx : e.symm z ∈ U := e.map_target hz
  have hat := (hs _ hx).contMDiffAt (hU.mem_nhds hx)
  have hval := (contMDiffAt_trivial_section_iff (𝓡 n) F _ _).mp hat
  have he := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) a z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds hz)
  have hc := (hval.comp z he).contDiffAt
  apply (hc.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds hz] with w hw
  have hxw : e.symm w ∈ U := e.map_target hw
  have hlocal : ∀ j, ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, X j x⟩ : TangentBundle (𝓡 n) M)) (e.symm w) :=
    fun j => (hX j _ hxw).contMDiffAt (hU.mem_nhds hxw)
  change firstTensor F g A T hT (e.symm w) (fun j => chartFrame a w (β j)) =
    covariantStep F g A p (fun Y x => T x (fun j => Y j x)) X (e.symm w)
  rw [covariantStep_eq_firstTensor F g A T hT (e.symm w) X hlocal]
  congr 1
  funext j
  exact (nativeChartCoordinateField_inverseChart (𝓡 n) a _ hw).symm


end OriginalRealTensorSmooth

namespace OriginalRealHigherJets
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
open OriginalRealTensorSmooth
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {p : ℕ}
variable (g : SmoothMetric (n := n) M)
  (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
  (T : Tensor (n := n) (V := Bundle.Trivial M F) p) (hT : SmoothTensor F T)
  (hAlocal : ∀ (U : Set M), IsOpen U → ContMDiffCovariantDerivativeOn (F := F) ∞ A.toFun U)

private def smoothJetData : (k : ℕ) →
    {S : Tensor (n := n) (V := Bundle.Trivial M F) (tensorRank p k) // SmoothTensor F S}
  | 0 => ⟨T, hT⟩
  | k + 1 =>
    let prev := smoothJetData k
    ⟨fun q => firstTensor F g A prev.1 prev.2 q,
      firstTensor_smooth F g A prev.1 prev.2 hAlocal⟩

def smoothJetTensor (k : ℕ) : Tensor (n := n) (V := Bundle.Trivial M F) (tensorRank p k) :=
  (smoothJetData F g A T hT hAlocal k).1

theorem smoothJetTensor_zero : smoothJetTensor F g A T hT hAlocal 0 = T := by
  rfl

theorem smoothJetTensor_smooth (k : ℕ) : SmoothTensor F (smoothJetTensor F g A T hT hAlocal k) :=
  (smoothJetData F g A T hT hAlocal k).2

theorem smoothJetTensor_succ (k : ℕ) :
    smoothJetTensor F g A T hT hAlocal (k + 1) =
      fun q => firstTensor F g A (smoothJetTensor F g A T hT hAlocal k)
        (smoothJetTensor_smooth F g A T hT hAlocal k) q := by
  rfl


theorem iteratedCovariantJet_eq_smoothJetTensor_on (k : ℕ) (U : Set M) (hU : IsOpen U)
    (X : Fin (tensorRank p k) → VectorField (n := n) (M := M))
    (hX : ∀ i, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 n) M)) U)
    (q : M) (hq : q ∈ U) :
    iteratedCovariantJet F g A T k X q =
      smoothJetTensor F g A T hT hAlocal k q (fun i => X i q) := by
  induction k generalizing U q with
  | zero => rfl
  | succ k ih =>
    change Fin (tensorRank p k + 1) → VectorField (n := n) (M := M) at X
    let Y : Fin (tensorRank p k) → VectorField (n := n) (M := M) := fun i => X i.succ
    let S := smoothJetTensor F g A T hT hAlocal k
    have hY : ∀ i, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
        (fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 n) M)) U := fun i => hX i.succ
    have heval := tensorEvaluation_contMDiffOn F S
      (smoothJetTensor_smooth F g A T hT hAlocal k) U hU Y hY
    have heq : ∀ x ∈ U, iteratedCovariantJet F g A T k Y x = S x (fun i => Y i x) := by
      intro x hx
      exact ih U hU Y hY x hx
    have hsection : (fun x => iteratedCovariantJet F g A T k Y x) =ᶠ[𝓝 q]
        (fun x => S x (fun i => Y i x)) := by
      filter_upwards [hU.mem_nhds hq] with x hx
      exact heq x hx
    have htotal : (fun x => (⟨x, iteratedCovariantJet F g A T k Y x⟩ :
        TotalSpace F (Bundle.Trivial M F))) =ᶠ[𝓝 q]
        (fun x => (⟨x, S x (fun i => Y i x)⟩ : TotalSpace F (Bundle.Trivial M F))) := by
      filter_upwards [hsection] with x hx
      rw [hx]
    have hnew := (heval q hq).contMDiffAt (hU.mem_nhds hq)
    have hold := hnew.congr_of_eventuallyEq htotal
    have hcov := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hold.mdifferentiableAt (by simp)) (hnew.mdifferentiableAt (by simp))
      (Filter.univ_mem : (Set.univ : Set M) ∈ 𝓝 q) hsection
    have hupdate (i : Fin (tensorRank p k)) :
        ∀ j, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
          (fun x => (⟨x, Function.update Y i (leviCivitaFormula g (Y i) (X 0)) j x⟩ :
            TangentBundle (𝓡 n) M)) U := by
      intro j
      by_cases h : j = i
      · subst j
        simpa using leviCivitaFormula_contMDiffOn g U hU (X 0) (Y i) (hX (show Fin (tensorRank p k + 1) from 0)) (hY i)
      · simpa [Function.update, h] using hY j
    have hcorr (i : Fin (tensorRank p k)) :
        iteratedCovariantJet F g A T k (Function.update Y i (leviCivitaFormula g (Y i) (X 0))) q =
          S q (fun j => Function.update Y i (leviCivitaFormula g (Y i) (X 0)) j q) :=
      ih U hU _ (hupdate i) q hq
    have hstep : covariantStep F g A (tensorRank p k) (iteratedCovariantJet F g A T k) X q =
        covariantStep F g A (tensorRank p k) (fun Z x => S x (fun i => Z i x)) X q := by
      simp only [covariantStep]
      change A (iteratedCovariantJet F g A T k Y) q (X 0 q) - _ =
        A (fun x => S x (fun i => Y i x)) q (X 0 q) - _
      rw [hcov]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact hcorr i
    change covariantStep F g A (tensorRank p k) (iteratedCovariantJet F g A T k) X q = _
    rw [hstep, smoothJetTensor_succ]
    exact covariantStep_eq_firstTensor F g A S
      (smoothJetTensor_smooth F g A T hT hAlocal k) q X
      (fun i => (hX i q hq).contMDiffAt (hU.mem_nhds hq))


theorem smoothJetTensor_full_value (k : ℕ) (q : M) :
    ⇑(smoothJetTensor F g A T hT hAlocal k q) = fun v => jetAt F g A T k q v := by
  funext v
  have hex (i : Fin (tensorRank p k)) :=
    FiberBundle.exists_contMDiffOn_extend (I := 𝓡 n) (k := ∞) (Model n) (v i)
  choose s hs hsmooth using hex
  have hsall : (⋂ i, s i) ∈ 𝓝 q := Filter.iInter_mem.mpr hs
  obtain ⟨U, hUsub, hU, hq⟩ := mem_nhds_iff.mp hsall
  have hX : ∀ i, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x => (⟨x, FiberBundle.extend (Model n) (v i) x⟩ : TangentBundle (𝓡 n) M)) U := by
    intro i
    exact (hsmooth i).mono (fun x hx => (Set.mem_iInter.mp (hUsub hx)) i)
  have h := iteratedCovariantJet_eq_smoothJetTensor_on F g A T hT hAlocal k U hU
    (fun i => FiberBundle.extend (Model n) (v i)) hX q hq
  simpa [jetAt, FiberBundle.extend_apply_self] using h.symm

end OriginalRealHigherJets

section OriginalRealScalarNativeJets
open KnotHolonomy.Dots.Development.GaugeGeometry
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]

def originalRealScalarTensor (φ : M → ℝ) :
    CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial M ℝ) 0 :=
  fun p => ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) p) (φ p)

set_option maxHeartbeats 300000 in
theorem original_real_scalar_tensor_smooth (φ : M → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ) :
    CovariantSobolev.SmoothTensor ℝ (originalRealScalarTensor φ) := by
  apply (TrivialTensorChartSmoothness.original_smooth_iff_chart ℝ _).mpr
  intro a β
  have hc := hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a)
  simpa [originalRealScalarTensor,Function.comp_def] using hc.contDiffOn

set_option maxHeartbeats 300000 in
/-- The actual trivial real derivative preserves local native smoothness. -/
theorem original_real_trivial_covariant_derivative_smooth_on (U : Set M) (hU : IsOpen U) :
    ContMDiffCovariantDerivativeOn (F := ℝ) ∞
      (trivialNativeCovariantDerivative (M := M) (𝓡 4) ℝ).toFun U := by
  refine ⟨?_⟩
  intro σ hσ
  have hs : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ σ U := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_trivial_section_iff (𝓡 4) ℝ σ x).mp
    exact (hσ x hx).contMDiffAt (hU.mem_nhds hx)
  exact LocalTangentCalculus.local_tangentForm_section_contMDiffOn_of_evaluation U hU _
    (LocalTangentCalculus.local_mvfderiv_evaluation_contMDiffOn U hU σ hs)

def originalRealScalarJet (g : SmoothMetric (n := 4) M) (φ : M → ℝ)
    (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ) (k : ℕ) :
    CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial M ℝ) (CovariantSobolev.tensorRank 0 k) :=
  OriginalRealHigherJets.smoothJetTensor ℝ g (trivialNativeCovariantDerivative (𝓡 4) ℝ)
    (originalRealScalarTensor φ) (original_real_scalar_tensor_smooth φ hφ)
    original_real_trivial_covariant_derivative_smooth_on k

theorem original_real_scalar_jet_smooth (g : SmoothMetric (n := 4) M) (φ : M → ℝ)
    (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ) (k : ℕ) :
    CovariantSobolev.SmoothTensor ℝ (originalRealScalarJet g φ hφ k) :=
  OriginalRealHigherJets.smoothJetTensor_smooth ℝ g (trivialNativeCovariantDerivative (𝓡 4) ℝ)
    (originalRealScalarTensor φ) (original_real_scalar_tensor_smooth φ hφ)
    original_real_trivial_covariant_derivative_smooth_on k

set_option maxHeartbeats 600000 in
/-- The constructed real scalar second jet has precisely the original
native Hessian value on every pair of globally smooth native fields. -/
theorem original_real_second_scalar_jet_eq_native_hessian
    (g : SmoothMetric (n := 4) M) (φ : M → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (X Y : CovariantSobolev.VectorField (n := 4) (M := M))
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) M)))
    (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) M))) (p : M) :
    originalRealScalarJet g φ hφ 2 p ![X p,Y p] = originalNativeScalarHessian g φ X Y p := by
  have h := OriginalRealHigherJets.iteratedCovariantJet_eq_smoothJetTensor_on ℝ g
    (trivialNativeCovariantDerivative (𝓡 4) ℝ) (originalRealScalarTensor φ)
    (original_real_scalar_tensor_smooth φ hφ) original_real_trivial_covariant_derivative_smooth_on
    2 Set.univ isOpen_univ ![X,Y] (by intro i; fin_cases i; exact hX.contMDiffOn; exact hY.contMDiffOn) p (Set.mem_univ p)
  have hslots : (fun i : Fin 2 => ![X,Y] i p) = ![X p,Y p] := by
    funext i
    fin_cases i <;> rfl
  change _ = originalRealScalarJet g φ hφ 2 p (fun i : Fin 2 => ![X,Y] i p) at h
  rw [hslots] at h
  have hfirst (Z : Fin 1 → CovariantSobolev.VectorField (n := 4) (M := M)) :
      CovariantSobolev.iteratedCovariantJet ℝ g (trivialNativeCovariantDerivative (𝓡 4) ℝ)
        (originalRealScalarTensor φ) 1 Z = fun q => mvfderiv (𝓡 4) φ q (Z 0 q) := by
    funext q
    simp [CovariantSobolev.iteratedCovariantJet,CovariantSobolev.covariantStep,
      CovariantSobolev.tensorRank,originalRealScalarTensor,trivialNativeCovariantDerivative]
  apply h.symm.trans
  change CovariantSobolev.covariantStep ℝ g (trivialNativeCovariantDerivative (𝓡 4) ℝ) 1
    (CovariantSobolev.iteratedCovariantJet ℝ g (trivialNativeCovariantDerivative (𝓡 4) ℝ)
      (originalRealScalarTensor φ) 1) ![X,Y] p = _
  rw [CovariantSobolev.covariantStep]
  simp only [hfirst]
  simp [originalNativeScalarHessian,trivialNativeCovariantDerivative,Fin.sum_univ_succ]

#print axioms original_real_second_scalar_jet_eq_native_hessian
run_cmd Lean.logInfo "AGY30:GENUINE_REAL_SCALAR_SMOOTH_SECOND_TENSOR_HAS_SAME_NATIVE_HESSIAN_VALUES_NOT_PASS"
end OriginalRealScalarNativeJets

section OriginalSmoothRealTensorMetricUnitBounds
open PhysicalTangentMetric
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]

set_option maxHeartbeats 600000 in
/-- The original metric-unit tensor bound is obtained from the same
local physical ONB, without assigning a replacement native tangent norm. -/
theorem original_metric_unit_tensor_value_bound {k : ℕ}
    (g : SmoothMetric (n := 4) M) (T : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial M ℝ) k)
    (a q : M) (hq : q ∈ (extChartAt (𝓡 4) a).source)
    (v : Fin k → TangentSpace (𝓡 4) q) (hv : ∀ i, g.tensor q (v i) (v i) ≤ 1) :
    ‖T q v‖ ≤ ∑ β : Fin k → Fin 4, ‖T q (fun i => LocalMetricFrame.frameField g a (β i) q)‖ := by
  classical
  let V := fun i : Fin 4 => LocalMetricFrame.frameField g a i q
  let f := fun i : Fin 4 => (PhysicalTangent.toNative g q).symm (V i)
  have hf : Orthonormal ℝ f := by
    apply orthonormal_iff_ite.mpr
    intro i j
    exact LocalMetricFrame.frameField_pair g a q hq i j
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) :=
    (hf.linearIndependent.span_eq_top_of_card_eq_finrank' (PhysicalTensorReadout.physical_finrank g q).symm).ge
  let b : OrthonormalBasis (Fin 4) ℝ (PhysicalTangent g q) := OrthonormalBasis.mk hf hsp
  let ξ := fun i => (PhysicalTangent.toNative g q).symm (v i)
  let c := fun i j => inner ℝ (b j) (ξ i)
  have hξ (i : Fin k) : ‖ξ i‖ ≤ 1 := by
    have hs : ‖ξ i‖^2 ≤ 1 := by
      rw [PhysicalTangent.norm_sq_eq_g]
      exact hv i
    nlinarith [norm_nonneg (ξ i)]
  have hc (i : Fin k) (j : Fin 4) : ‖c i j‖ ≤ 1 := by
    exact (norm_inner_le_norm _ _).trans (by rw [b.norm_eq_one,one_mul]; exact hξ i)
  have hb (j : Fin 4) : PhysicalTangent.toNative g q (b j) = V j := by
    simp only [b,OrthonormalBasis.coe_mk]
    rfl
  have he : v = fun i => ∑ j : Fin 4, c i j • V j := by
    funext i
    have hh := congrArg (PhysicalTangent.toNative g q) (b.sum_repr' (ξ i))
    have hξv : PhysicalTangent.toNative g q (ξ i) = v i := LinearEquiv.apply_symm_apply _ _
    simpa only [map_sum,map_smul,hb,hξv,c] using hh.symm
  rw [he,ContinuousMultilinearMap.map_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro β hβ
  rw [ContinuousMultilinearMap.map_smul_univ,norm_smul]
  have hprod : ‖∏ i : Fin k, c i (β i)‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i hi => norm_nonneg _) (fun i hi => hc i (β i))
  exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans_eq (one_mul _)

set_option maxHeartbeats 600000 in
/-- Smoothness of the actual tensor gives continuous coefficients in
the same smooth local orthonormal metric frame on its actual chart. -/
theorem original_smooth_real_tensor_metric_frame_coefficients_continuousOn {k : ℕ}
    (g : SmoothMetric (n := 4) M) (T : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial M ℝ) k)
    (hT : CovariantSobolev.SmoothTensor ℝ T) (a : M) (β : Fin k → Fin 4) :
    ContinuousOn (fun q => T q (fun i => LocalMetricFrame.frameField g a (β i) q))
      (extChartAt (𝓡 4) a).source := by
  have hh := OriginalRealTensorSmooth.tensorEvaluation_contMDiffOn ℝ T hT
    (extChartAt (𝓡 4) a).source (isOpen_extChartAt_source (I := 𝓡 4) a)
    (fun i => LocalMetricFrame.frameField g a (β i)) (fun i => LocalMetricFrame.frameField_contMDiffOn g a (β i))
  intro q hq
  have hs := (hh q hq).contMDiffAt ((isOpen_extChartAt_source (I := 𝓡 4) a).mem_nhds hq)
  have hc := (KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_trivial_section_iff
    (𝓡 4) ℝ (fun q => T q (fun i => LocalMetricFrame.frameField g a (β i) q)) q).mp hs
  exact hc.continuousAt.continuousWithinAt

#print axioms original_metric_unit_tensor_value_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_REAL_TENSOR_METRIC_UNIT_BOUND_AND_CONTINUOUS_SMOOTH_LOCAL_FRAME_COEFFICIENTS_NOT_PASS"
end OriginalSmoothRealTensorMetricUnitBounds

section OriginalSmoothRealTensorCompactBounds
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]

set_option maxHeartbeats 600000 in
/-- Every actual smooth real tensor has a uniform physical metric-unit
bound on each compact subset of the original native manifold. -/
theorem original_smooth_real_tensor_has_metric_unit_compact_bound {k : ℕ}
    (g : SmoothMetric (n := 4) M) (T : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial M ℝ) k)
    (hT : CovariantSobolev.SmoothTensor ℝ T) (C : Set M) (hC : IsCompact C) :
    ∃ B : ℝ, 0 < B ∧ ∀ q ∈ C, ∀ v : Fin k → TangentSpace (𝓡 4) q,
      (∀ i, g.tensor q (v i) (v i) ≤ 1) → ‖T q v‖ ≤ B := by
  classical
  have hlocal (p : M) : ∃ (U : Set M) (B : ℝ), IsOpen U ∧ p ∈ U ∧ 0 < B ∧
      ∀ q ∈ U, ∀ v : Fin k → TangentSpace (𝓡 4) q,
        (∀ i, g.tensor q (v i) (v i) ≤ 1) → ‖T q v‖ ≤ B := by
    let P := fun q => ∑ β : Fin k → Fin 4, ‖T q (fun i => LocalMetricFrame.frameField g p (β i) q)‖
    have hP : ContinuousOn P (extChartAt (𝓡 4) p).source := by
      exact continuousOn_finsetSum _ (fun β hβ =>
        (original_smooth_real_tensor_metric_frame_coefficients_continuousOn g T hT p β).norm)
    have hc : ContinuousAt P p := hP.continuousAt
      ((isOpen_extChartAt_source (I := 𝓡 4) p).mem_nhds (mem_extChartAt_source p))
    have hbound : {q | P q < P p+1} ∈ 𝓝 p :=
      hc.preimage_mem_nhds (Iio_mem_nhds (lt_add_one (P p)))
    obtain ⟨U,hUsub,hU,hp⟩ := mem_nhds_iff.mp
      (Filter.inter_mem ((isOpen_extChartAt_source (I := 𝓡 4) p).mem_nhds (mem_extChartAt_source p)) hbound)
    have hPnonneg : 0 ≤ P p := Finset.sum_nonneg (fun β hβ => norm_nonneg _)
    refine ⟨U,P p+1,hU,hp,by linarith,?_⟩
    intro q hq v hv
    exact (original_metric_unit_tensor_value_bound g T p q (hUsub hq).1 v hv).trans (hUsub hq).2.le
  choose U b h using hlocal
  have hcover : C ⊆ ⋃ p, U p := by
    intro p hp
    exact Set.mem_iUnion.mpr ⟨p,(h p).2.1⟩
  obtain ⟨t,ht⟩ := hC.elim_finite_subcover U (fun p => (h p).1) hcover
  let B := 1+∑ p ∈ t, b p
  have hsum : 0 ≤ ∑ p ∈ t, b p := Finset.sum_nonneg (fun p hp => (h p).2.2.1.le)
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro q hq v hv
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (ht hq)
  obtain ⟨hpt,hpq⟩ := Set.mem_iUnion.mp hp
  have hle : b p ≤ B := by
    have hh := Finset.single_le_sum (fun a ha => (h a).2.2.1.le) hpt
    dsimp [B]
    linarith
  exact ((h p).2.2.2 q hpq v hv).trans hle

#print axioms original_smooth_real_tensor_has_metric_unit_compact_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_SMOOTH_NATIVE_REAL_TENSOR_HAS_UNIFORM_METRIC_UNIT_BOUND_ON_EVERY_COMPACT_SUBSET_NOT_PASS"
end OriginalSmoothRealTensorCompactBounds

section OriginalRealScalarCompactCoefficientBounds
open KnotHolonomy.Dots.Development.GaugeGeometry
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]

set_option maxHeartbeats 300000 in
theorem original_real_first_scalar_jet_eq_native_differential
    (g : SmoothMetric (n := 4) M) (φ : M → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (p : M) (v : TangentSpace (𝓡 4) p) :
    originalRealScalarJet g φ hφ 1 p ![v] = mvfderiv (𝓡 4) φ p v := by
  have h := congrFun (OriginalRealHigherJets.smoothJetTensor_full_value ℝ g
    (trivialNativeCovariantDerivative (𝓡 4) ℝ) (originalRealScalarTensor φ)
    (original_real_scalar_tensor_smooth φ hφ) original_real_trivial_covariant_derivative_smooth_on 1 p) ![v]
  simpa [originalRealScalarJet,CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,
    CovariantSobolev.covariantStep,CovariantSobolev.tensorRank,originalRealScalarTensor,
    trivialNativeCovariantDerivative_apply] using h

set_option maxHeartbeats 900000 in
/-- The actual positive smooth scalar has bounded normalized native
first and second derivatives on every compact part of the native
complement. This does not assume any derivative bound as input. -/
theorem original_positive_smooth_scalar_has_normalized_compact_coefficients
    (g : SmoothMetric (n := 4) M) (φ : M → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (hp : ∀ p, 0 < φ p) (C : Set M) (hC : IsCompact C) :
    ∃ B : ℝ, 0 < B ∧ originalScalarMetricUnitCoefficientBound g φ C B := by
  obtain ⟨B₁,hB₁,hfirst⟩ := original_smooth_real_tensor_has_metric_unit_compact_bound g
    (originalRealScalarJet g φ hφ 1) (original_real_scalar_jet_smooth g φ hφ 1) C hC
  obtain ⟨B₂,hB₂,hsecond⟩ := original_smooth_real_tensor_has_metric_unit_compact_bound g
    (originalRealScalarJet g φ hφ 2) (original_real_scalar_jet_smooth g φ hφ 2) C hC
  have hci : Continuous (fun p => ‖(φ p)⁻¹‖) :=
    (hφ.continuous.inv₀ (fun p => ne_of_gt (hp p))).norm
  obtain ⟨A,hA⟩ := hC.bddAbove_image hci.continuousOn
  let D := max A 0+1
  have hD : 0 < D := by dsimp [D]; positivity
  have hnorm (q : M) (hq : q ∈ C) : ‖(φ q)⁻¹‖ ≤ D :=
    (hA ⟨q,hq,rfl⟩).trans (by dsimp [D]; have := le_max_left A 0; linarith)
  refine ⟨D*(B₁+B₂),by positivity,?_⟩
  intro q hq
  constructor
  · intro v hv
    have hb := hfirst q hq ![v] (by intro i; fin_cases i; exact hv)
    rw [original_real_first_scalar_jet_eq_native_differential] at hb
    rw [norm_mul]
    exact (mul_le_mul (hnorm q hq) hb (norm_nonneg _) hD.le).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB₂.le) hD.le)
  · intro X Y hX hY hXX hYY
    have hb := hsecond q hq ![X q,Y q] (by intro i; fin_cases i; exact hXX; exact hYY)
    rw [original_real_second_scalar_jet_eq_native_hessian g φ hφ X Y hX hY] at hb
    rw [norm_mul]
    exact (mul_le_mul (hnorm q hq) hb (norm_nonneg _) hD.le).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hB₁.le) hD.le)

#print axioms original_positive_smooth_scalar_has_normalized_compact_coefficients
run_cmd Lean.logInfo "AGY30:ACTUAL_POSITIVE_NATIVE_SMOOTH_SCALAR_NORMALIZED_FIRST_AND_SECOND_PHYSICAL_UNIT_DERIVATIVES_BOUNDED_ON_EVERY_COMPACT_NOT_PASS"
end OriginalRealScalarCompactCoefficientBounds

section OriginalWholeCompactBodyWeightCoefficients

set_option maxHeartbeats 900000 in
/-- The actual full-axis bounds and the genuinely compact native
regular remainder together control the entire original compact body. -/
theorem same_original_positive_full_axis_scalar_has_native_body_coefficients
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    ∀ (φ : ASDGeometry.Complement S.completion → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    (∀ p, 0 < φ p) →
    (∀ s : Completion.Surface disk, ∃ F : Model 4 → ℝ,
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        F z.val = φ (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < F z)) →
    ∀ T : ℝ, ∃ B : ℝ, 0 < B ∧
      originalScalarMetricUnitCoefficientBound S.metricData.metric φ
        {q : ASDGeometry.Complement S.completion | q.val ∈ originalCompletionCompactBody disk T} B := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro φ hφ hp hF T
  obtain ⟨N,B₁,hN,hB₁,haxis,hregular,hbound₁⟩ :=
    same_original_raw_compact_body_has_bounded_axis_neighborhood S hS φ hφ hF T
  obtain ⟨B₂,hB₂,hbound₂⟩ := original_positive_smooth_scalar_has_normalized_compact_coefficients
    S.metricData.metric φ hφ hp _ hregular
  refine ⟨B₁+B₂,add_pos hB₁ hB₂,?_⟩
  intro q hq
  by_cases hn : q.val ∈ N
  · have hb := hbound₁ q hn
    exact ⟨fun v hv => (hb.1 v hv).trans (le_add_of_nonneg_right hB₂.le),
      fun X Y hX hY hXX hYY => (hb.2 X Y hX hY hXX hYY).trans (le_add_of_nonneg_right hB₂.le)⟩
  · have hb := hbound₂ q ⟨hq,hn⟩
    exact ⟨fun v hv => (hb.1 v hv).trans (le_add_of_nonneg_left hB₁.le),
      fun X Y hX hY hXX hYY => (hb.2 X Y hX hY hXX hYY).trans (le_add_of_nonneg_left hB₁.le)⟩

#print axioms same_original_positive_full_axis_scalar_has_native_body_coefficients
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_POSITIVE_FULL_AXIS_SCALAR_HAS_ACTUAL_NORMALIZED_NATIVE_FIRST_AND_SECOND_DERIVATIVE_BOUNDS_ON_WHOLE_COMPACT_BODY_NOT_PASS"
end OriginalWholeCompactBodyWeightCoefficients

section OriginalActualCylinderEndDifferential

set_option maxHeartbeats 600000 in
/-- Each original open cylinder has an invertible actual differential;
the original immersion and the real four-dimensional tangent ranks
supply this, with the product source model kept literally unchanged. -/
theorem original_actual_open_end_mfderiv_invertible
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
      (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) side) p).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p
  have himm : IsImmersion Completion.ambientEndModel (𝓡 4) ∞
      (ASDGeometry.openEndMap (d := disk) side) := by
    cases side
    · exact G.innerOpenEnd_immersion
    · exact G.outerOpenEnd_immersion
  let Src := TangentSpace Completion.ambientEndModel p
  let Dst := TangentSpace (𝓡 4) (ASDGeometry.openEndMap (d := disk) side p)
  let cS := tangentSpaceCastModel Completion.ambientEndModel p
  let cT := tangentSpaceCastModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) side p)
  letI : FiniteDimensional ℝ Src := FiniteDimensional.of_injective cS.toLinearMap cS.injective
  letI : FiniteDimensional ℝ Dst := FiniteDimensional.of_injective cT.toLinearMap cT.injective
  let L := mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) side) p
  have hi : Function.Injective L := himm.mfderiv_injective (by simp) p
  have hdim : Module.finrank ℝ Src = Module.finrank ℝ Dst := by
    rw [cS.toLinearEquiv.finrank_eq,cT.toLinearEquiv.finrank_eq]
    change Module.finrank ℝ (Model 3 × ℝ) = Module.finrank ℝ (Model 4)
    simp
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

set_option maxHeartbeats 600000 in
/-- Every native end tangent vector has a unique literal original
product tangent lift through the actual endVector map. -/
theorem original_actual_endVector_is_continuous_linear_equivalence
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)),
      ∃ e : TangentSpace Completion.ambientEndModel p ≃L[ℝ]
        TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp),
        ∀ u, e u = ASDGeometry.endVector G side p hp u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p hp
  obtain ⟨a,ha⟩ := original_actual_open_end_mfderiv_invertible G side p
  obtain ⟨b,hb⟩ := original_open_inclusion_mfderiv_invertible G.complementOpen (ASDGeometry.endPoint G side p hp)
  refine ⟨a.trans b.symm,?_⟩
  intro u
  change b.symm (a u) =
    (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk)
      (ASDGeometry.endPoint G side p hp)).inverse
      (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) side) p u)
  rw [← ha,← hb,ContinuousLinearMap.inverse_equiv]
  rfl

#print axioms original_actual_endVector_is_continuous_linear_equivalence
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_OPEN_CYLINDER_AND_SAME_ENDVECTOR_INVERTIBLE_NATIVE_DIFFERENTIAL_PRODUCT_SOURCE_MODEL_PRESERVED_NOT_PASS"
end OriginalActualCylinderEndDifferential

section OriginalConstantEndNativeCoefficients
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]

set_option maxHeartbeats 300000 in
/-- On an actual open constant end both literal native coefficients
vanish, including the original LC correction in the second derivative. -/
theorem original_constant_on_open_has_zero_normalized_native_coefficients
    (g : SmoothMetric (n := 4) M) (φ : M → ℝ) (U : Set M) (hU : IsOpen U)
    (c : ℝ) (hval : Set.EqOn φ (fun _ => c) U) :
    originalScalarMetricUnitCoefficientBound g φ U 0 := by
  intro q hq
  have he : φ =ᶠ[𝓝 q] fun _ => c := by
    filter_upwards [hU.mem_nhds hq] with p hp
    exact hval hp
  have hd : mvfderiv (𝓡 4) φ q = 0 := by
    rw [original_mvfderiv_eq_of_scalar_germ he]
    ext v
    simp [mvfderiv]
  constructor
  · intro v hv
    simp [hd]
  · intro X Y hX hY hXX hYY
    have hh := original_native_scalar_hessian_eq_of_local_values g φ (fun _ => c) U hU hval q hq X Y
    simp only [originalNativeScalarHessian]
    rw [hh]
    simp only [mvfderiv_const,ContinuousLinearMap.zero_apply,sub_zero,mul_zero,norm_zero,le_refl]

#print axioms original_constant_on_open_has_zero_normalized_native_coefficients
run_cmd Lean.logInfo "AGY30:ACTUAL_CONSTANT_OUTGOING_END_HAS_ZERO_NORMALIZED_NATIVE_DIFFERENTIAL_AND_HESSIAN_NOT_PASS"
end OriginalConstantEndNativeCoefficients

section OriginalActualProductEndTimeUnitBounds

set_option maxHeartbeats 600000 in
/-- The same original product metric controls the literal time component
of every physical unit tangent lift by one, with the actual patched
cone metric providing the nonnegative spatial summand. -/
theorem original_actual_end_metric_unit_time_component_bound
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G ν D) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (u : TangentSpace Completion.ambientEndModel p),
      D.metric.tensor (ASDGeometry.endPoint G side p hp)
        (ASDGeometry.endVector G side p hp u) (ASDGeometry.endVector G side p hp u) ≤ 1 →
      |u.2| ≤ 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p ht hp u hu
  have hn : (ν : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD.1
  let b := BoundaryConeMetric.metric (ASDGeometry.endKnot (K := K) side) (ν : ℝ) hn
  let w := ASDGeometry.endSpatialVector G side p hp u
  have hsp : 0 ≤ b.tensor (ASDGeometry.endBoundaryPoint G side p hp) w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (b.positive _ w hw).le
  have he := hD.2.2 side p ht hp u u
  change D.metric.tensor (ASDGeometry.endPoint G side p hp)
      (ASDGeometry.endVector G side p hp u) (ASDGeometry.endVector G side p hp u) =
    u.2*u.2+b.tensor (ASDGeometry.endBoundaryPoint G side p hp) w w at he
  apply abs_le.mpr
  constructor <;> nlinarith

set_option maxHeartbeats 600000 in
theorem original_actual_end_native_unit_vector_has_unit_time_lift
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G ν D) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (v : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)),
      D.metric.tensor (ASDGeometry.endPoint G side p hp) v v ≤ 1 →
      ∃ u : TangentSpace Completion.ambientEndModel p, ASDGeometry.endVector G side p hp u = v ∧ |u.2| ≤ 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p ht hp v hv
  obtain ⟨e,he⟩ := original_actual_endVector_is_continuous_linear_equivalence G side p hp
  let u := e.symm v
  have hval : ASDGeometry.endVector G side p hp u = v := (he u).symm.trans (e.apply_symm_apply v)
  refine ⟨u,hval,?_⟩
  apply original_actual_end_metric_unit_time_component_bound G ν D hD side p ht hp u
  simpa only [hval] using hv

#print axioms original_actual_end_native_unit_vector_has_unit_time_lift
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_PRODUCT_END_METRIC_GIVES_ACTUAL_NATIVE_UNIT_TANGENT_LIFT_WITH_TIME_COMPONENT_AT_MOST_ONE_NOT_PASS"
end OriginalActualProductEndTimeUnitBounds

section OriginalLiteralCylinderTimeDerivative

set_option maxHeartbeats 300000 in
/-- The inclusion of an actual real open set has its literal identity
native derivative in the inherited real model. -/
theorem original_open_real_inclusion_has_native_derivative
    (U : TopologicalSpace.Opens ℝ) (q : U) :
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : U → ℝ) q (ContinuousLinearMap.id ℝ ℝ) := by
  have he := (TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq (H := ℝ) U (x := q)).symm
  have he' : writtenInExtChartAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) q (Subtype.val : U → ℝ) =ᶠ[𝓝 q.val] id := by
    simpa [writtenInExtChartAt,extChartAt,chartAt_self_eq,Function.comp_def] using he
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) q.val).congr_of_eventuallyEq he').hasFDerivWithinAt (s := Set.univ)
  convert hd using 1 <;> first | rfl | (ext v; rfl) | simp [ModelWithCorners.range_eq_univ]

set_option maxHeartbeats 300000 in
/-- The derivative of the original positive cylinder time is exactly
the time slot of its original product tangent, with no reparametrization. -/
theorem original_actual_cylinder_time_native_derivative
    (p : UnitS3 × Completion.PositiveTime) (u : TangentSpace Completion.ambientEndModel p) :
    mvfderiv Completion.ambientEndModel (fun z : UnitS3 × Completion.PositiveTime => z.2.val) p u = u.2 := by
  have ht := original_open_real_inclusion_has_native_derivative Completion.positiveTimeOpen p.2
  have hs := hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ)) p
  have hd := (ht.comp p hs).mfderiv
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2.val
    (mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ)
      ((Subtype.val : Completion.PositiveTime → ℝ) ∘ Prod.snd) p u) = u.2
  rw [hd]
  rfl

#print axioms original_actual_cylinder_time_native_derivative
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_DIFFERENTIAL_OF_LITERAL_POSITIVE_CYLINDER_TIME_IS_SAME_PRODUCT_TIME_SLOT_NOT_PASS"
end OriginalLiteralCylinderTimeDerivative

section SameOriginalRawActualWeightBodyCoefficients

set_option maxHeartbeats 600000 in
/-- The contract's same actual end weight and its given positive
full-axis representatives supply the whole compact-body coefficient
bound. No new global derivative estimate is imposed as a premise. -/
theorem same_original_raw_weight_has_native_body_coefficients
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    (∀ s : Completion.Surface disk, ∃ F : Model 4 → ℝ,
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        F z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      (∀ (k : ℤ) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        F (ASDAdjoint.deckCoordinates ν k z) = F z) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < F z)) →
    ∀ T : ℝ, ∃ B : ℝ, 0 < B ∧
      originalScalarMetricUnitCoefficientBound S.metricData.metric S.weight
        {q : ASDGeometry.Complement S.completion | q.val ∈ originalCompletionCompactBody disk T} B := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hF T
  apply same_original_positive_full_axis_scalar_has_native_body_coefficients S hS S.weight
    hW.1.1 (fun p => (hW.1.2.1 p).1) _ T
  intro s
  obtain ⟨F,hFs,hread,hdeck,hpos⟩ := hF s
  exact ⟨F,hFs,hread,hpos⟩

#print axioms same_original_raw_weight_has_native_body_coefficients
run_cmd Lean.logInfo "AGY30:SAME_ACTUAL_RAW_END_WEIGHT_HAS_WHOLE_ORIGINAL_COMPACT_BODY_NATIVE_COEFFICIENT_BOUND_FROM_EXACT_CONTRACT_INPUTS_NOT_PASS"
end SameOriginalRawActualWeightBodyCoefficients

section OriginalActualComplementEndLocalMap

set_option maxHeartbeats 900000 in
/-- The original cylinder admits an actual local map into the literal
complement, with the very same ambient values and the very same
endVector differential at the given point. -/
theorem original_actual_end_has_same_complement_smooth_local_map
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)),
      ∃ (U : Set (UnitS3 × Completion.PositiveTime))
        (f : UnitS3 × Completion.PositiveTime → ASDGeometry.Complement G),
        IsOpen U ∧ p ∈ U ∧
        (∀ z ∈ U, (f z).val = ASDGeometry.openEndMap (d := disk) side z) ∧
        (∀ z ∈ U, ContMDiffAt Completion.ambientEndModel (𝓡 4) ∞ f z) ∧
        (∀ u : TangentSpace Completion.ambientEndModel p,
          mfderiv Completion.ambientEndModel (𝓡 4) f p u = ASDGeometry.endVector G side p hp u) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p hp
  have himm : IsImmersion Completion.ambientEndModel (𝓡 4) ∞
      (ASDGeometry.openEndMap (d := disk) side) := by
    cases side
    · exact G.innerOpenEnd_immersion
    · exact G.outerOpenEnd_immersion
  let q0 := ASDGeometry.endPoint G side p hp
  let e := G.complementOpen.openPartialHomeomorphSubtypeCoe ⟨q0⟩
  let f := e.symm ∘ ASDGeometry.openEndMap (d := disk) side
  let U := ASDGeometry.openEndMap (d := disk) side ⁻¹' (G.complementOpen : Set (Completion.Ambient disk))
  have hU : IsOpen U := G.complementOpen.isOpen.preimage himm.contMDiff.continuous
  have hpU : p ∈ U := hp
  have hval (z : UnitS3 × Completion.PositiveTime) (hz : z ∈ U) :
      (f z).val = ASDGeometry.openEndMap (d := disk) side z := by
    have ht : ASDGeometry.openEndMap (d := disk) side z ∈ e.target := by simpa [e,U] using hz
    exact e.right_inv ht
  have hgerm (z : UnitS3 × Completion.PositiveTime) (hz : z ∈ U) :
      (Subtype.val ∘ f : UnitS3 × Completion.PositiveTime → Completion.Ambient disk) =ᶠ[𝓝 z]
        ASDGeometry.openEndMap (d := disk) side := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hval w hw
  have hf (z : UnitS3 × Completion.PositiveTime) (hz : z ∈ U) :
      ContMDiffAt Completion.ambientEndModel (𝓡 4) ∞ f z := by
    apply (ContMDiffAt.subtypeVal_comp_iff G.complementOpen f z).mp
    exact himm.contMDiff.contMDiffAt.congr_of_eventuallyEq (hgerm z hz)
  refine ⟨U,f,hU,hpU,hval,hf,?_⟩
  intro u
  let inc := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk)
  have hinc : ContMDiffAt (𝓡 4) (𝓡 4) ∞ inc (f p) :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)).contMDiffAt
  have hi : (mfderiv (𝓡 4) (𝓡 4) inc (f p)).IsInvertible :=
    original_open_inclusion_mfderiv_invertible G.complementOpen (f p)
  have hpoint : f p = q0 := Subtype.ext (hval p hpU)
  have hd := (hgerm p hpU).mfderiv_eq (I := Completion.ambientEndModel) (I' := 𝓡 4)
  rw [mfderiv_comp p (hinc.mdifferentiableAt (by simp)) ((hf p hpU).mdifferentiableAt (by simp))] at hd
  have hv : mfderiv (𝓡 4) (𝓡 4) inc (f p)
      (mfderiv Completion.ambientEndModel (𝓡 4) f p u) =
      mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) side) p u := by
    have hh := congrArg (fun L => L u) hd
    simpa [inc,ContinuousLinearMap.comp_apply,tangentSpaceCast] using hh
  have htransport (a : Model 4) : ASDGeometry.inclusionDerivativeInverse G (f p) a =
      ASDGeometry.inclusionDerivativeInverse G q0 a :=
    congrArg (fun q : ASDGeometry.Complement G => (show Model 4 from ASDGeometry.inclusionDerivativeInverse G q a)) hpoint
  calc
    _ = (mfderiv (𝓡 4) (𝓡 4) inc (f p)).inverse
        (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) side) p u) :=
      (hi.inverse_apply_eq.mpr hv.symm).symm
    _ = _ := htransport _

#print axioms original_actual_end_has_same_complement_smooth_local_map
run_cmd Lean.logInfo "AGY30:ACTUAL_CYLINDER_HAS_GENUINE_COMPLEMENT_SMOOTH_LOCAL_MAP_WITH_EXACT_ORIGINAL_ENDVALUES_AND_ENDVECTOR_DIFFERENTIAL_NOT_PASS"
end OriginalActualComplementEndLocalMap

section OriginalActualEndExponentialNativeDifferential

set_option maxHeartbeats 300000 in
theorem original_cylinder_mvfderiv_eq_of_scalar_germ
    {f g : UnitS3 × Completion.PositiveTime → ℝ} {p : UnitS3 × Completion.PositiveTime}
    (he : f =ᶠ[𝓝 p] g) : mvfderiv Completion.ambientEndModel f p = mvfderiv Completion.ambientEndModel g p := by
  have hd := he.mfderiv_eq (I := Completion.ambientEndModel) (I' := 𝓘(ℝ,ℝ))
  ext u
  have hv := congrArg (fun L => L u) hd
  have hto (x a : ℝ) : NormedSpace.fromTangentSpace (𝕜 := ℝ) x a = a := rfl
  simpa [mvfderiv,hto,tangentSpaceCast] using hv

set_option maxHeartbeats 300000 in
theorem original_cylinder_exp_time_native_differential (δ : ℝ)
    (p : UnitS3 × Completion.PositiveTime) (u : TangentSpace Completion.ambientEndModel p) :
    mvfderiv Completion.ambientEndModel (fun z : UnitS3 × Completion.PositiveTime => Real.exp (-δ*z.2.val)) p u =
      (-δ*Real.exp (-δ*p.2.val))*u.2 := by
  have ht := (original_open_real_inclusion_has_native_derivative Completion.positiveTimeOpen p.2).comp p
    (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ)) p)
  have hr := (Real.hasDerivAt_exp (-δ*p.2.val)).comp p.2.val ((hasDerivAt_id p.2.val).const_mul (-δ))
  have hd := (hr.hasFDerivAt.hasMFDerivAt.comp p ht).mfderiv
  have he := congrArg (fun L => NormedSpace.fromTangentSpace (𝕜 := ℝ) (Real.exp (-δ*p.2.val)) (L u)) hd
  change mvfderiv Completion.ambientEndModel
    (fun z : UnitS3 × Completion.PositiveTime => Real.exp (-δ*z.2.val)) p u =
      u.2*(Real.exp (-δ*p.2.val)*(-δ*1)) at he
  exact he.trans (by ring)

set_option maxHeartbeats 900000 in
/-- Differentiating the actual incoming exponential values through the
same original end map gives the exact native differential on endVector. -/
theorem original_native_scalar_end_exponential_differential
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (φ : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (side : Bool) (δ : ℝ),
    (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
      (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
      φ (ASDGeometry.endPoint G side z hz) = Real.exp (-δ*z.2.val)) →
    ∀ (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (u : TangentSpace Completion.ambientEndModel p),
      mvfderiv (𝓡 4) φ (ASDGeometry.endPoint G side p hp) (ASDGeometry.endVector G side p hp u) =
        (-δ*φ (ASDGeometry.endPoint G side p hp))*u.2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro φ hφ side δ htail p ht hp u
  obtain ⟨U,f,hU,hpU,hval,hf,hdf⟩ := original_actual_end_has_same_complement_smooth_local_map G side p hp
  have htime : IsOpen {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val} :=
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  have hgerm : φ ∘ f =ᶠ[𝓝 p] fun z : UnitS3 × Completion.PositiveTime => Real.exp (-δ*z.2.val) := by
    filter_upwards [(hU.inter htime).mem_nhds ⟨hpU,ht⟩] with z hz
    have hpz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
      rw [← hval z hz.1]
      exact (f z).property
    have hpoint : f z = ASDGeometry.endPoint G side z hpz := Subtype.ext (hval z hz.1)
    change φ (f z) = _
    rw [hpoint]
    exact htail z hz.2 hpz
  have hpoint : f p = ASDGeometry.endPoint G side p hp := Subtype.ext (hval p hpU)
  have hchain := mvfderiv_comp_apply p (hφ.contMDiffAt.mdifferentiableAt (by simp))
    ((hf p hpU).mdifferentiableAt (by simp)) u
  have hder := DFunLike.congr_fun (original_cylinder_mvfderiv_eq_of_scalar_germ hgerm) u
  have htransport : mvfderiv (𝓡 4) φ (f p) (ASDGeometry.endVector G side p hp u) =
      mvfderiv (𝓡 4) φ (ASDGeometry.endPoint G side p hp) (ASDGeometry.endVector G side p hp u) :=
    congrArg (fun q : ASDGeometry.Complement G =>
      mvfderiv (𝓡 4) φ q (show Model 4 from ASDGeometry.endVector G side p hp u)) hpoint
  calc
    _ = mvfderiv (𝓡 4) φ (f p) (ASDGeometry.endVector G side p hp u) := htransport.symm
    _ = mvfderiv Completion.ambientEndModel (φ ∘ f) p u := by
      simpa only [hdf u] using hchain.symm
    _ = mvfderiv Completion.ambientEndModel
        (fun z : UnitS3 × Completion.PositiveTime => Real.exp (-δ*z.2.val)) p u := hder
    _ = (-δ*Real.exp (-δ*p.2.val))*u.2 := original_cylinder_exp_time_native_differential δ p u
    _ = _ := by rw [htail p ht hp]

#print axioms original_native_scalar_end_exponential_differential
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_NATIVE_END_WEIGHT_DIFFERENTIAL_IS_EXACT_EXPONENTIAL_TIME_DERIVATIVE_ON_ACTUAL_ENDVECTOR_NOT_PASS"
end OriginalActualEndExponentialNativeDifferential

section OriginalActualExponentialEndUnitDifferentialBound

set_option maxHeartbeats 900000 in
/-- The actual exponential end values and the same product metric imply
the normalized first derivative bound on every physical unit tangent.
The actual end coordinate and endVector are retained. -/
theorem original_actual_exponential_end_has_unit_native_differential_bound
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G ν D) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (φ : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (side : Bool) (δ : ℝ),
    (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
      (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
      φ (ASDGeometry.endPoint G side z hz) = Real.exp (-δ*z.2.val)) →
    ∀ (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (v : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp)),
      D.metric.tensor (ASDGeometry.endPoint G side p hp) v v ≤ 1 →
      ‖(φ (ASDGeometry.endPoint G side p hp))⁻¹ *
        mvfderiv (𝓡 4) φ (ASDGeometry.endPoint G side p hp) v‖ ≤ |δ| := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro φ hφ side δ htail p ht hp v hv
  obtain ⟨u,hu,huTime⟩ := original_actual_end_native_unit_vector_has_unit_time_lift G ν D hD side p ht hp v hv
  have hn : φ (ASDGeometry.endPoint G side p hp) ≠ 0 := by
    rw [htail p ht hp]
    exact Real.exp_ne_zero _
  rw [← hu,original_native_scalar_end_exponential_differential G φ hφ side δ htail p ht hp u]
  have halg : (φ (ASDGeometry.endPoint G side p hp))⁻¹ *
      ((-δ*φ (ASDGeometry.endPoint G side p hp))*u.2) = -δ*u.2 := by
    field_simp [hn]
  rw [halg,norm_mul,norm_neg,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left huTime (abs_nonneg δ)).trans_eq (mul_one _)

set_option maxHeartbeats 600000 in
theorem same_original_raw_incoming_weight_has_unit_native_differential_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    ∀ (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) false p ∉ Set.range (Completion.surfaceMap disk))
      (v : TangentSpace (𝓡 4) (ASDGeometry.endPoint S.completion false p hp)),
      S.metricData.metric.tensor (ASDGeometry.endPoint S.completion false p hp) v v ≤ 1 →
      ‖(S.weight (ASDGeometry.endPoint S.completion false p hp))⁻¹ *
        mvfderiv (𝓡 4) S.weight (ASDGeometry.endPoint S.completion false p hp) v‖ ≤ |S.delta false| := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  apply original_actual_exponential_end_has_unit_native_differential_bound S.completion ν S.metricData hS.metric
    S.weight hW.1.1 false (S.delta false)
  intro z ht hz
  simpa using hW.1.2.2.2 false z ht hz

#print axioms same_original_raw_incoming_weight_has_unit_native_differential_bound
run_cmd Lean.logInfo "AGY30:SAME_ACTUAL_RAW_INCOMING_WEIGHT_NORMALIZED_NATIVE_DIFFERENTIAL_IS_BOUNDED_BY_ITS_EXACT_DECAY_PARAMETER_ON_ALL_PHYSICAL_UNIT_TANGENTS_NOT_PASS"
end OriginalActualExponentialEndUnitDifferentialBound

section OriginalActualCylinderSmoothInverseCoordinates

set_option maxHeartbeats 900000 in
/-- The same original open cylinder embedding has a smooth local
inverse everywhere on its actual ambient image. The original immersion
criterion proves inverse smoothness without rebuilding any parent. -/
theorem original_actual_open_end_has_smooth_inverse_coordinates
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
      ∃ e : OpenPartialHomeomorph (UnitS3 × Completion.PositiveTime) (Completion.Ambient disk),
        (∀ z, e z = ASDGeometry.openEndMap (d := disk) side z) ∧
        e.source = Set.univ ∧
        ContMDiff Completion.ambientEndModel (𝓡 4) ∞ e ∧
        ∀ x ∈ e.target, ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ e.symm x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p
  letI : Nonempty (UnitS3 × Completion.PositiveTime) := ⟨p⟩
  have himm : IsImmersion Completion.ambientEndModel (𝓡 4) ∞
      (ASDGeometry.openEndMap (d := disk) side) := by
    cases side
    · exact G.innerOpenEnd_immersion
    · exact G.outerOpenEnd_immersion
  have hEmb : IsOpenEmbedding (ASDGeometry.openEndMap (d := disk) side) := by
    cases side
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  let e := hEmb.toOpenPartialHomeomorph (ASDGeometry.openEndMap (d := disk) side)
  have hefun : (e : UnitS3 × Completion.PositiveTime → Completion.Ambient disk) =
      ASDGeometry.openEndMap (d := disk) side := rfl
  refine ⟨e,fun _ => rfl,?_,?_,?_⟩
  · rfl
  · rw [hefun]
    exact himm.contMDiff
  · intro x hx
    apply (ContMDiffAt.iff_comp_isImmersionAt (himm.isImmersionAt (e.symm x))).mpr
    refine ⟨e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hx),?_⟩
    have he : ASDGeometry.openEndMap (d := disk) side ∘ e.symm =ᶠ[𝓝 x] id := by
      filter_upwards [e.open_target.mem_nhds hx] with y hy
      exact e.right_inv hy
    exact contMDiffAt_id.congr_of_eventuallyEq he

#print axioms original_actual_open_end_has_smooth_inverse_coordinates
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_OPEN_CYLINDER_IMMERSION_AND_EMBEDDING_SUPPLY_ACTUAL_SMOOTH_INVERSE_COORDINATES_NOT_PASS"
end OriginalActualCylinderSmoothInverseCoordinates

section OriginalPositiveCylinderTranslations

def originalPositiveTimeShift (a : ℝ) (ha : 0 ≤ a) (t : Completion.PositiveTime) : Completion.PositiveTime :=
  ⟨t.val+a,add_pos_of_pos_of_nonneg t.property ha⟩

def originalCylinderTimeShift (a : ℝ) (ha : 0 ≤ a) (p : UnitS3 × Completion.PositiveTime) :
    UnitS3 × Completion.PositiveTime := (p.1,originalPositiveTimeShift a ha p.2)

set_option maxHeartbeats 300000 in
theorem original_positive_time_shift_smooth (a : ℝ) (ha : 0 ≤ a) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (originalPositiveTimeShift a ha) := by
  intro t
  apply (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen (originalPositiveTimeShift a ha) t).mp
  exact ((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := Completion.positiveTimeOpen)).add contMDiff_const).contMDiffAt

set_option maxHeartbeats 600000 in
theorem original_positive_time_shift_has_identity_native_derivative (a : ℝ) (ha : 0 ≤ a)
    (t : Completion.PositiveTime) :
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (originalPositiveTimeShift a ha) t (ContinuousLinearMap.id ℝ ℝ) := by
  have hf : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (originalPositiveTimeShift a ha) t :=
    (original_positive_time_shift_smooth a ha).contMDiffAt.mdifferentiableAt (by simp)
  have hi := original_open_real_inclusion_has_native_derivative Completion.positiveTimeOpen (originalPositiveTimeShift a ha t)
  have hplus := (original_open_real_inclusion_has_native_derivative Completion.positiveTimeOpen t).add
    (hasMFDerivAt_const (I := 𝓘(ℝ,ℝ)) (x := t) a)
  have he : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (originalPositiveTimeShift a ha) t = ContinuousLinearMap.id ℝ ℝ := by
    have hd := mfderiv_comp t hi.mdifferentiableAt hf
    have hplusD := hplus.mfderiv
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      ((Subtype.val : Completion.PositiveTime → ℝ) ∘ originalPositiveTimeShift a ha) t = _ at hplusD
    rw [hd,hi.mfderiv] at hplusD
    apply ContinuousLinearMap.ext
    intro v
    have hv := congrArg (fun L => L v) hplusD
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.zero_apply,add_zero] at hv
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (originalPositiveTimeShift a ha) t v = v at hv
    exact hv
  rw [← he]
  exact hf.hasMFDerivAt

set_option maxHeartbeats 300000 in
theorem original_cylinder_time_shift_smooth (a : ℝ) (ha : 0 ≤ a) :
    ContMDiff Completion.ambientEndModel Completion.ambientEndModel ∞ (originalCylinderTimeShift a ha) :=
  contMDiff_fst.prodMk ((original_positive_time_shift_smooth a ha).comp contMDiff_snd)

set_option maxHeartbeats 600000 in
theorem original_cylinder_time_shift_native_derivative_is_identity (a : ℝ) (ha : 0 ≤ a)
    (p : UnitS3 × Completion.PositiveTime) (u : TangentSpace Completion.ambientEndModel p) :
    mfderiv Completion.ambientEndModel Completion.ambientEndModel (originalCylinderTimeShift a ha) p u = u := by
  have hfirst := hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ)) p
  have hsecond := (original_positive_time_shift_has_identity_native_derivative a ha p.2).comp p
    (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ)) p)
  have hd := (hfirst.prodMk hsecond).mfderiv
  have hv := congrArg (fun L => L u) hd
  change mfderiv Completion.ambientEndModel Completion.ambientEndModel (originalCylinderTimeShift a ha) p u = u at hv
  exact hv

#print axioms original_cylinder_time_shift_native_derivative_is_identity
run_cmd Lean.logInfo "AGY30:ORIGINAL_POSITIVE_TIME_TRANSLATIONS_ARE_ACTUALLY_SMOOTH_WITH_LITERAL_IDENTITY_PRODUCT_TANGENT_DIFFERENTIAL_NOT_PASS"
end OriginalPositiveCylinderTranslations

section OriginalCylinderTranslationPreservesActualData

set_option maxHeartbeats 300000 in
theorem original_actual_end_time_shift_preserves_complement
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
    (a : ℝ) (ha : 0 ≤ a) :
    ASDGeometry.openEndMap (d := disk) side (originalCylinderTimeShift a ha p) ∉
      Set.range (Completion.surfaceMap disk) := by
  cases side with
  | false =>
    change originalCylinderTimeShift a ha p ∉ Completion.innerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk)
    rw [G.innerOpenEnd_surface_preimage]
    change p ∉ Completion.innerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk) at hp
    rw [G.innerOpenEnd_surface_preimage] at hp
    exact hp
  | true =>
    change originalCylinderTimeShift a ha p ∉ Completion.outerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk)
    rw [G.outerOpenEnd_surface_preimage]
    change p ∉ Completion.outerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk) at hp
    rw [G.outerOpenEnd_surface_preimage] at hp
    exact hp

set_option maxHeartbeats 600000 in
/-- Original time translation preserves the same native product metric
on the same actual endVectors, with the same patched boundary metric. -/
theorem original_actual_end_metric_is_time_translation_invariant
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G ν D) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (a : ℝ) (ha : 0 ≤ a)
      (hps : ASDGeometry.openEndMap (d := disk) side (originalCylinderTimeShift a ha p) ∉ Set.range (Completion.surfaceMap disk))
      (u v : TangentSpace Completion.ambientEndModel p),
      D.metric.tensor (ASDGeometry.endPoint G side (originalCylinderTimeShift a ha p) hps)
        (ASDGeometry.endVector G side (originalCylinderTimeShift a ha p) hps u)
        (ASDGeometry.endVector G side (originalCylinderTimeShift a ha p) hps v) =
      D.metric.tensor (ASDGeometry.endPoint G side p hp)
        (ASDGeometry.endVector G side p hp u) (ASDGeometry.endVector G side p hp v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p ht hp a ha hps u v
  have hts : 1 < (originalCylinderTimeShift a ha p).2.val :=
    lt_of_lt_of_le ht (le_add_of_nonneg_right ha)
  have hpoint : ASDGeometry.endBoundaryPoint G side (originalCylinderTimeShift a ha p) hps =
      ASDGeometry.endBoundaryPoint G side p hp := Subtype.ext rfl
  have hspatial (w : TangentSpace Completion.ambientEndModel p) :
      ASDGeometry.endSpatialVector G side (originalCylinderTimeShift a ha p) hps w =
        ASDGeometry.endSpatialVector G side p hp w := by
    unfold ASDGeometry.endSpatialVector
    rw [hpoint]
  rw [hD.2.2 side (originalCylinderTimeShift a ha p) hts hps u v,hD.2.2 side p ht hp u v,
    hpoint,hspatial u,hspatial v]

set_option maxHeartbeats 300000 in
theorem original_actual_end_exponential_values_under_time_translation
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (φ : ASDGeometry.Complement G → ℝ) (side : Bool) (δ : ℝ)
    (htail : ∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
      (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
      φ (ASDGeometry.endPoint G side z hz) = Real.exp (-δ*z.2.val))
    (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
    (a : ℝ) (ha : 0 ≤ a)
    (hps : ASDGeometry.openEndMap (d := disk) side (originalCylinderTimeShift a ha p) ∉ Set.range (Completion.surfaceMap disk)) :
    φ (ASDGeometry.endPoint G side (originalCylinderTimeShift a ha p) hps) =
      Real.exp (-δ*a)*φ (ASDGeometry.endPoint G side p hp) := by
  have hts : 1 < (originalCylinderTimeShift a ha p).2.val :=
    lt_of_lt_of_le ht (le_add_of_nonneg_right ha)
  rw [htail (originalCylinderTimeShift a ha p) hts hps,htail p ht hp,← Real.exp_add]
  congr 1
  dsimp [originalCylinderTimeShift,originalPositiveTimeShift]
  ring

#print axioms original_actual_end_metric_is_time_translation_invariant
run_cmd Lean.logInfo "AGY30:ORIGINAL_CYLINDER_TIME_TRANSLATION_PRESERVES_ACTUAL_COMPLEMENT_AND_SAME_PRODUCT_METRIC_AND_SCALES_SAME_EXPONENTIAL_WEIGHT_NOT_PASS"
end OriginalCylinderTranslationPreservesActualData

section OriginalNativeScalarConstantScaling
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]

set_option maxHeartbeats 300000 in
theorem original_native_scalar_differential_const_mul
    (c : ℝ) (φ : M → ℝ) (p : M) (hφ : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) φ p) :
    mvfderiv (𝓡 4) (fun q => c*φ q) p = c • mvfderiv (𝓡 4) φ p := by
  have h := mvfderiv_mul (f := fun _ : M => c) (g := φ) mdifferentiableAt_const hφ
  have hfun : ((fun _ : M => c)*φ) = (fun q => c*φ q) := rfl
  rw [hfun] at h
  rw [mvfderiv_const] at h
  simpa only [smul_zero,add_zero] using h

set_option maxHeartbeats 600000 in
/-- Literal native Hessians scale by the same real constant. Only the
actual differentiability needed at the point is required of the
directional derivative; local smoothness will supply it. -/
theorem original_native_scalar_hessian_const_mul
    (g : SmoothMetric (n := 4) M) (c : ℝ) (φ : M → ℝ)
    (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (X Y : CovariantSobolev.VectorField (n := 4) (M := M)) (p : M)
    (hYφ : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) (fun q => mvfderiv (𝓡 4) φ q (Y q)) p) :
    originalNativeScalarHessian g (fun q => c*φ q) X Y p = c*originalNativeScalarHessian g φ X Y p := by
  have he : (fun q => mvfderiv (𝓡 4) (fun z => c*φ z) q (Y q)) =
      fun q => c*mvfderiv (𝓡 4) φ q (Y q) := by
    funext q
    rw [original_native_scalar_differential_const_mul c φ q (hφ.contMDiffAt.mdifferentiableAt (by simp))]
    rfl
  unfold originalNativeScalarHessian
  rw [he,original_native_scalar_differential_const_mul c _ p hYφ,
    original_native_scalar_differential_const_mul c φ p (hφ.contMDiffAt.mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

#print axioms original_native_scalar_hessian_const_mul
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_SCALAR_DIFFERENTIAL_AND_LC_CORRECTED_HESSIAN_SCALE_BY_THE_SAME_REAL_CONSTANT_NOT_PASS"
end OriginalNativeScalarConstantScaling

section OriginalActualNativeEndInverseCoordinates

set_option maxHeartbeats 900000 in
/-- One actual inverse cylinder coordinate function works at every
point of the same original end. Its native derivative is the inverse
of the literal original endVector at each such point. -/
theorem original_actual_end_has_same_native_inverse_coordinates
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p0 : UnitS3 × Completion.PositiveTime),
      ∃ τ : ASDGeometry.Complement G → UnitS3 × Completion.PositiveTime,
        ∀ (p : UnitS3 × Completion.PositiveTime)
          (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)),
          τ (ASDGeometry.endPoint G side p hp) = p ∧
          ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ τ (ASDGeometry.endPoint G side p hp) ∧
          ∀ u : TangentSpace Completion.ambientEndModel p,
            mfderiv (𝓡 4) Completion.ambientEndModel τ (ASDGeometry.endPoint G side p hp)
              (ASDGeometry.endVector G side p hp u) = u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p0
  obtain ⟨e,he,hsource,hesmooth,heinverse⟩ := original_actual_open_end_has_smooth_inverse_coordinates G side p0
  let τ := e.symm ∘ (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk)
  refine ⟨τ,?_⟩
  intro p hp
  have hpSource : p ∈ e.source := by rw [hsource]; exact Set.mem_univ p
  have hpTarget : ASDGeometry.openEndMap (d := disk) side p ∈ e.target := by
    rw [← he p]
    exact e.map_source hpSource
  have hτval : τ (ASDGeometry.endPoint G side p hp) = p := by
    change e.symm (ASDGeometry.openEndMap (d := disk) side p) = p
    rw [← he p]
    exact e.left_inv hpSource
  have hτ : ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ τ (ASDGeometry.endPoint G side p hp) :=
    (heinverse _ hpTarget).comp (ASDGeometry.endPoint G side p hp)
      (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)).contMDiffAt
  refine ⟨hτval,hτ,?_⟩
  intro u
  obtain ⟨U,f,hU,hpU,hval,hf,hdf⟩ := original_actual_end_has_same_complement_smooth_local_map G side p hp
  have hpoint : f p = ASDGeometry.endPoint G side p hp := Subtype.ext (hval p hpU)
  have hgerm : τ ∘ f =ᶠ[𝓝 p] id := by
    filter_upwards [hU.mem_nhds hpU] with z hz
    change e.symm (f z).val = z
    rw [hval z hz,← he z]
    exact e.left_inv (by rw [hsource]; exact Set.mem_univ z)
  have hτf : ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ τ (f p) := by
    rw [hpoint]
    exact hτ
  have hd := hgerm.mfderiv_eq (I := Completion.ambientEndModel) (I' := Completion.ambientEndModel)
  rw [mfderiv_comp p (hτf.mdifferentiableAt (by simp)) ((hf p hpU).mdifferentiableAt (by simp))] at hd
  have hv : mfderiv (𝓡 4) Completion.ambientEndModel τ (f p) (ASDGeometry.endVector G side p hp u) = u := by
    have hh := congrArg (fun L => L u) hd
    simpa [ContinuousLinearMap.comp_apply,mfderiv_id,tangentSpaceCast,hdf u] using hh
  have htransport : mfderiv (𝓡 4) Completion.ambientEndModel τ (f p) (ASDGeometry.endVector G side p hp u) =
      mfderiv (𝓡 4) Completion.ambientEndModel τ (ASDGeometry.endPoint G side p hp)
        (ASDGeometry.endVector G side p hp u) :=
    congrArg (fun q : ASDGeometry.Complement G => (show Model 3 × ℝ from
      mfderiv (𝓡 4) Completion.ambientEndModel τ q (show Model 4 from ASDGeometry.endVector G side p hp u))) hpoint
  exact htransport.symm.trans hv

#print axioms original_actual_end_has_same_native_inverse_coordinates
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_END_HAS_ONE_NATIVE_SMOOTH_INVERSE_COORDINATE_FUNCTION_WITH_EXACT_INVERSE_ENDVECTOR_DIFFERENTIAL_AT_EVERY_ACTUAL_END_POINT_NOT_PASS"
end OriginalActualNativeEndInverseCoordinates

section OriginalLocallySmoothNativeScalarHessians
open KnotHolonomy.Dots.Development.GaugeGeometry
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]

set_option maxHeartbeats 900000 in
/-- The same real scalar second tensor evaluates the literal native
Hessian for fields smooth on an actual open neighborhood as well. -/
theorem original_real_second_scalar_jet_eq_native_hessian_on
    (g : SmoothMetric (n := 4) M) (φ : M → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (U : Set M) (hU : IsOpen U) (X Y : CovariantSobolev.VectorField (n := 4) (M := M))
    (hX : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) M)) U)
    (hY : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) M)) U)
    (p : M) (hp : p ∈ U) :
    originalRealScalarJet g φ hφ 2 p ![X p,Y p] = originalNativeScalarHessian g φ X Y p := by
  have h := OriginalRealHigherJets.iteratedCovariantJet_eq_smoothJetTensor_on ℝ g
    (trivialNativeCovariantDerivative (𝓡 4) ℝ) (originalRealScalarTensor φ)
    (original_real_scalar_tensor_smooth φ hφ) original_real_trivial_covariant_derivative_smooth_on
    2 U hU ![X,Y] (by intro i; fin_cases i; exact hX; exact hY) p hp
  have hslots : (fun i : Fin 2 => ![X,Y] i p) = ![X p,Y p] := by
    funext i
    fin_cases i <;> rfl
  change _ = originalRealScalarJet g φ hφ 2 p (fun i : Fin 2 => ![X,Y] i p) at h
  rw [hslots] at h
  have hfirst (Z : Fin 1 → CovariantSobolev.VectorField (n := 4) (M := M)) :
      CovariantSobolev.iteratedCovariantJet ℝ g (trivialNativeCovariantDerivative (𝓡 4) ℝ)
        (originalRealScalarTensor φ) 1 Z = fun q => mvfderiv (𝓡 4) φ q (Z 0 q) := by
    funext q
    simp [CovariantSobolev.iteratedCovariantJet,CovariantSobolev.covariantStep,
      CovariantSobolev.tensorRank,originalRealScalarTensor,trivialNativeCovariantDerivative]
  apply h.symm.trans
  change CovariantSobolev.covariantStep ℝ g (trivialNativeCovariantDerivative (𝓡 4) ℝ) 1
    (CovariantSobolev.iteratedCovariantJet ℝ g (trivialNativeCovariantDerivative (𝓡 4) ℝ)
      (originalRealScalarTensor φ) 1) ![X,Y] p = _
  rw [CovariantSobolev.covariantStep]
  simp only [hfirst]
  simp [originalNativeScalarHessian,trivialNativeCovariantDerivative,Fin.sum_univ_succ]

set_option maxHeartbeats 900000 in
/-- The actual coefficient bound also applies to locally smooth fields.
Their pointwise second-tensor value is tested using genuine globally
smooth fields with the identical native tangent values. -/
theorem original_normalized_native_hessian_bound_applies_to_local_fields
    [T2Space M] (g : SmoothMetric (n := 4) M) (φ : M → ℝ)
    (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ) (C : Set M) (B : ℝ)
    (hB : originalScalarMetricUnitCoefficientBound g φ C B)
    (U : Set M) (hU : IsOpen U) (X Y : CovariantSobolev.VectorField (n := 4) (M := M))
    (hX : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) M)) U)
    (hY : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) M)) U)
    (p : M) (hpC : p ∈ C) (hpU : p ∈ U)
    (hXX : g.tensor p (X p) (X p) ≤ 1) (hYY : g.tensor p (Y p) (Y p) ≤ 1) :
    ‖(φ p)⁻¹ * originalNativeScalarHessian g φ X Y p‖ ≤ B := by
  obtain ⟨X0,hX0,hXval⟩ := original_global_smooth_vector_field_with_value p (X p)
  obtain ⟨Y0,hY0,hYval⟩ := original_global_smooth_vector_field_with_value p (Y p)
  have hb := (hB p hpC).2 X0 Y0 hX0 hY0 (by simpa only [hXval] using hXX) (by simpa only [hYval] using hYY)
  rw [← original_real_second_scalar_jet_eq_native_hessian g φ hφ X0 Y0 hX0 hY0 p,hXval,hYval] at hb
  rw [original_real_second_scalar_jet_eq_native_hessian_on g φ hφ U hU X Y hX hY p hpU] at hb
  exact hb

#print axioms original_normalized_native_hessian_bound_applies_to_local_fields
run_cmd Lean.logInfo "AGY30:SAME_NORMALIZED_NATIVE_HESSIAN_BOUND_TRANSPORTS_FROM_GLOBAL_TEST_FIELDS_TO_ACTUAL_LOCALLY_SMOOTH_FIELDS_VIA_SAME_SECOND_JET_VALUES_NOT_PASS"
end OriginalLocallySmoothNativeScalarHessians

section OriginalLocalIsometryWeightHessianTransport
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]

set_option maxHeartbeats 900000 in
/-- A genuine native local isometry which multiplies the same scalar
weight by a nonzero constant transports its normalized Hessian bound
unchanged. All derivative and LC values are the literal native ones. -/
theorem original_native_weight_scaled_local_isometry_transports_hessian_bound
    (g : SmoothMetric (n := 4) M) (φ : M → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (C : Set M) (B : ℝ) (hB : originalScalarMetricUnitCoefficientBound g φ C B)
    (f : M → M) (U : Set M) (hU : IsOpen U) (q : M) (hqU : q ∈ U) (hqC : q ∈ C)
    (hf : ∀ p ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ f p)
    (hfi : ∀ p ∈ U, (mfderiv (𝓡 4) (𝓡 4) f p).IsInvertible)
    (hmetric : ∀ p ∈ U, ∀ u v : TangentSpace (𝓡 4) p,
      g.tensor p u v = g.tensor (f p) (mfderiv (𝓡 4) (𝓡 4) f p u) (mfderiv (𝓡 4) (𝓡 4) f p v))
    (c : ℝ) (hc : c ≠ 0) (hφq : φ q ≠ 0) (hval : Set.EqOn (φ ∘ f) (fun p => c*φ p) U) :
    ∀ X Y : CovariantSobolev.VectorField (n := 4) (M := M),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p => (⟨p,X p⟩ : TangentBundle (𝓡 4) M)) →
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) M)) →
      g.tensor (f q) (X (f q)) (X (f q)) ≤ 1 → g.tensor (f q) (Y (f q)) (Y (f q)) ≤ 1 →
      ‖(φ (f q))⁻¹ * originalNativeScalarHessian g φ X Y (f q)‖ ≤ B := by
  intro X Y hX hY hXX hYY
  let pX := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X
  let pY := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y
  have hPX : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p,pX p⟩ : TangentBundle (𝓡 4) M)) U := by
    intro p hp
    exact (hX.contMDiffAt.mpullback_vectorField_preimage (hf p hp) (hfi p hp) (by simp)).contMDiffWithinAt
  have hPY : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p,pY p⟩ : TangentBundle (𝓡 4) M)) U := by
    intro p hp
    exact (hY.contMDiffAt.mpullback_vectorField_preimage (hf p hp) (hfi p hp) (by simp)).contMDiffWithinAt
  have hPXX : g.tensor q (pX q) (pX q) ≤ 1 :=
    (original_native_metric_pullback_pairing_germ g g f U hU q hqU hfi hmetric X X).eq_of_nhds.trans_le hXX
  have hPYY : g.tensor q (pY q) (pY q) ≤ 1 :=
    (original_native_metric_pullback_pairing_germ g g f U hU q hqU hfi hmetric Y Y).eq_of_nhds.trans_le hYY
  have hb := original_normalized_native_hessian_bound_applies_to_local_fields g φ hφ C B hB
    U hU pX pY hPX hPY q hqC hqU hPXX hPYY
  have hψ := LocalTangentCalculus.local_mvfderiv_apply_contMDiffOn U hU φ hφ.contMDiffOn pY hPY
  have hψq : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) (fun p => mvfderiv (𝓡 4) φ p (pY p)) q :=
    ((hψ q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
  have hnatural : originalNativeScalarHessian g (φ ∘ f) pX pY q =
      originalNativeScalarHessian g φ X Y (f q) :=
    original_native_scalar_hessian_pullback g g f U hU q hqU hf hfi hmetric φ hφ X Y hX hY
  have hgerm : originalNativeScalarHessian g (φ ∘ f) pX pY q =
      originalNativeScalarHessian g (fun p => c*φ p) pX pY q :=
    original_native_scalar_hessian_eq_of_local_values g (φ ∘ f) (fun p => c*φ p) U hU hval q hqU pX pY
  have hscale := original_native_scalar_hessian_const_mul g c φ hφ pX pY q hψq
  have hcompare : originalNativeScalarHessian g φ X Y (f q) =
      c*originalNativeScalarHessian g φ pX pY q := hnatural.symm.trans (hgerm.trans hscale)
  have hvalue : φ (f q) = c*φ q := hval hqU
  have halg : (c*φ q)⁻¹*(c*originalNativeScalarHessian g φ pX pY q) =
      (φ q)⁻¹*originalNativeScalarHessian g φ pX pY q := by
    field_simp [hc,hφq]
  rw [hvalue,hcompare,halg]
  exact hb

#print axioms original_native_weight_scaled_local_isometry_transports_hessian_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_LOCAL_ISOMETRY_AND_SAME_CONSTANT_SCALED_WEIGHT_TRANSPORT_NORMALIZED_HESSIAN_BOUND_WITHOUT_NEW_ESTIMATE_INPUT_NOT_PASS"
end OriginalLocalIsometryWeightHessianTransport

section OriginalActualEndMapDifferentialFromGerm

set_option maxHeartbeats 600000 in
/-- Any actual complement-valued map with the same original end germ
has the original endVector as its native differential. -/
theorem original_complement_end_map_mfderiv_eq_actual_endVector
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (f : UnitS3 × Completion.PositiveTime → ASDGeometry.Complement G),
      (Subtype.val ∘ f : UnitS3 × Completion.PositiveTime → Completion.Ambient disk) =ᶠ[𝓝 p]
        ASDGeometry.openEndMap (d := disk) side →
      ∀ u : TangentSpace Completion.ambientEndModel p,
        mfderiv Completion.ambientEndModel (𝓡 4) f p u = ASDGeometry.endVector G side p hp u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p hp f hgerm u
  obtain ⟨U,f0,hU,hpU,hval,hf,hdf⟩ := original_actual_end_has_same_complement_smooth_local_map G side p hp
  have he : f =ᶠ[𝓝 p] f0 := by
    filter_upwards [hgerm,hU.mem_nhds hpU] with z hz hUz
    exact Subtype.ext (hz.trans (hval z hUz).symm)
  have hd := he.mfderiv_eq (I := Completion.ambientEndModel) (I' := 𝓡 4)
  have hv := congrArg (fun L => L u) hd
  simpa [tangentSpaceCast,hdf u] using hv

#print axioms original_complement_end_map_mfderiv_eq_actual_endVector
end OriginalActualEndMapDifferentialFromGerm

section OriginalActualNativeCylinderLocalTranslation

set_option maxHeartbeats 900000 in
/-- The same native end admits an actual local time translation. The
map is smooth on an actual ambient-complement neighborhood and sends
every original end point in that neighborhood to its literal time shift. -/
theorem original_actual_end_has_native_smooth_local_time_translation
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement G)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
    ∀ (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (a : ℝ) (ha : 0 ≤ a),
      ∃ (F : ASDGeometry.Complement G → ASDGeometry.Complement G) (U : Set (ASDGeometry.Complement G)),
        IsOpen U ∧ ASDGeometry.endPoint G side p hp ∈ U ∧ U ⊆ region ∧
        (∀ q ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ F q) ∧
        ∀ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          ASDGeometry.endPoint G side z hz ∈ U →
          F (ASDGeometry.endPoint G side z hz) =
            ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
              (original_actual_end_time_shift_preserves_complement G side z hz a ha) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side region hregion hread p ht hp a ha
  obtain ⟨τ,hτ⟩ := original_actual_end_has_same_native_inverse_coordinates G side p
  let ps := originalCylinderTimeShift a ha p
  have hps := original_actual_end_time_shift_preserves_complement G side p hp a ha
  obtain ⟨V,f,hV,hpsV,hval,hf,hdf⟩ := original_actual_end_has_same_complement_smooth_local_map G side ps hps
  let F := f ∘ originalCylinderTimeShift a ha ∘ τ
  let q0 := ASDGeometry.endPoint G side p hp
  have hqRegion : q0 ∈ region := (hread q0).mpr ⟨p,hp,ht,rfl⟩
  have hshift : ContinuousAt (originalCylinderTimeShift a ha ∘ τ) q0 :=
    (original_cylinder_time_shift_smooth a ha).continuous.continuousAt.comp (hτ p hp).2.1.continuousAt
  have hshiftV : originalCylinderTimeShift a ha (τ q0) ∈ V := by
    rw [(hτ p hp).1]
    exact hpsV
  obtain ⟨U,hUsub,hU,hqU⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hregion.mem_nhds hqRegion) (hshift.preimage_mem_nhds (hV.mem_nhds hshiftV)))
  refine ⟨F,U,hU,hqU,fun q hq => (hUsub hq).1,?_,?_⟩
  · intro q hq
    obtain ⟨z,hz,htz,hzq⟩ := (hread q).mp (hUsub hq).1
    have hτq : ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ τ q := by
      rw [← hzq]
      exact (hτ z hz).2.1
    exact (hf _ (hUsub hq).2).comp q ((original_cylinder_time_shift_smooth a ha).contMDiffAt.comp q hτq)
  · intro z hz hzU
    have hτz := (hτ z hz).1
    have hszV : originalCylinderTimeShift a ha z ∈ V := by
      have hh : originalCylinderTimeShift a ha (τ (ASDGeometry.endPoint G side z hz)) ∈ V := (hUsub hzU).2
      simpa only [hτz] using hh
    change f (originalCylinderTimeShift a ha (τ (ASDGeometry.endPoint G side z hz))) = _
    rw [hτz]
    exact Subtype.ext (hval _ hszV)

#print axioms original_actual_end_has_native_smooth_local_time_translation
run_cmd Lean.logInfo "AGY30:ORIGINAL_END_HAS_GENUINE_NATIVE_SMOOTH_LOCAL_TIME_TRANSLATION_WITH_LITERAL_ENDPOINT_VALUES_ON_WHOLE_LOCAL_DOMAIN_NOT_PASS"
end OriginalActualNativeCylinderLocalTranslation

section OriginalNativeCylinderTranslationDifferential

set_option maxHeartbeats 900000 in
/-- The literal local translation values force the actual native
differential to carry each original endVector to its unchanged product
tangent at the shifted time. -/
theorem original_actual_native_end_translation_differential
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (a : ℝ) (ha : 0 ≤ a)
      (F : ASDGeometry.Complement G → ASDGeometry.Complement G)
      (U : Set (ASDGeometry.Complement G)), IsOpen U →
      (∀ q ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ F q) →
      (∀ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        ASDGeometry.endPoint G side z hz ∈ U →
        F (ASDGeometry.endPoint G side z hz) =
          ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement G side z hz a ha)) →
      ∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)),
        ASDGeometry.endPoint G side p hp ∈ U →
        ∀ u : TangentSpace Completion.ambientEndModel p,
          mfderiv (𝓡 4) (𝓡 4) F (ASDGeometry.endPoint G side p hp) (ASDGeometry.endVector G side p hp u) =
            ASDGeometry.endVector G side (originalCylinderTimeShift a ha p)
              (original_actual_end_time_shift_preserves_complement G side p hp a ha) u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side a ha F U hU hF hvalues p hp hpU u
  let ps := originalCylinderTimeShift a ha p
  have hps := original_actual_end_time_shift_preserves_complement G side p hp a ha
  obtain ⟨V,f,hV,hpV,hval,hf,hdf⟩ := original_actual_end_has_same_complement_smooth_local_map G side p hp
  obtain ⟨W,g,hW,hpsW,hgval,hg,hgd⟩ := original_actual_end_has_same_complement_smooth_local_map G side ps hps
  have hpoint : f p = ASDGeometry.endPoint G side p hp := Subtype.ext (hval p hpV)
  have hfU : f p ∈ U := by rw [hpoint]; exact hpU
  have hmapU : f ⁻¹' U ∈ 𝓝 p := (hf p hpV).continuousAt.preimage_mem_nhds (hU.mem_nhds hfU)
  have hshiftW : originalCylinderTimeShift a ha ⁻¹' W ∈ 𝓝 p :=
    (original_cylinder_time_shift_smooth a ha).continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds hpsW)
  have hcommute : F ∘ f =ᶠ[𝓝 p] g ∘ originalCylinderTimeShift a ha := by
    filter_upwards [hV.mem_nhds hpV,hmapU,hshiftW] with z hz hFz hsz
    have hpz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
      rw [← hval z hz]
      exact (f z).property
    have hpointz : f z = ASDGeometry.endPoint G side z hpz := Subtype.ext (hval z hz)
    have hszPoint : g (originalCylinderTimeShift a ha z) =
        ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
          (original_actual_end_time_shift_preserves_complement G side z hpz a ha) := Subtype.ext (hgval _ hsz)
    change F (f z) = g (originalCylinderTimeShift a ha z)
    rw [hpointz,hvalues z hpz (by rw [← hpointz]; exact hFz),hszPoint]
  have hd := hcommute.mfderiv_eq (I := Completion.ambientEndModel) (I' := 𝓡 4)
  rw [mfderiv_comp p ((hF (f p) hfU).mdifferentiableAt (by simp)) ((hf p hpV).mdifferentiableAt (by simp)),
    mfderiv_comp p ((hg ps hpsW).mdifferentiableAt (by simp))
      ((original_cylinder_time_shift_smooth a ha).contMDiffAt.mdifferentiableAt (by simp))] at hd
  have hv : mfderiv (𝓡 4) (𝓡 4) F (f p) (ASDGeometry.endVector G side p hp u) =
      ASDGeometry.endVector G side ps hps u := by
    have hh := congrArg (fun L => L u) hd
    have hgdu := hgd u
    dsimp only [ps] at hgdu
    simpa [ContinuousLinearMap.comp_apply,tangentSpaceCast,hdf u,hgdu,
      original_cylinder_time_shift_native_derivative_is_identity] using hh
  have htransport : mfderiv (𝓡 4) (𝓡 4) F (f p) (ASDGeometry.endVector G side p hp u) =
      mfderiv (𝓡 4) (𝓡 4) F (ASDGeometry.endPoint G side p hp) (ASDGeometry.endVector G side p hp u) :=
    congrArg (fun q : ASDGeometry.Complement G => (show Model 4 from
      mfderiv (𝓡 4) (𝓡 4) F q (show Model 4 from ASDGeometry.endVector G side p hp u))) hpoint
  exact htransport.symm.trans hv

#print axioms original_actual_native_end_translation_differential
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_END_TRANSLATION_DIFFERENTIAL_CARRIES_ORIGINAL_ENDVECTORS_TO_SAME_PRODUCT_SLOTS_AT_SHIFTED_TIME_NOT_PASS"
end OriginalNativeCylinderTranslationDifferential

section OriginalNativeCylinderTranslationIsometry

set_option maxHeartbeats 900000 in
/-- Original time translation is an actual native local isometry of
the same metric, with invertible native differential everywhere on its
actual open domain. All data are supplied by the original geometry. -/
theorem original_actual_end_has_native_local_time_translation_isometry
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G ν D) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement G)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
    ∀ (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (a : ℝ) (ha : 0 ≤ a),
      ∃ (F : ASDGeometry.Complement G → ASDGeometry.Complement G) (U : Set (ASDGeometry.Complement G)),
        IsOpen U ∧ ASDGeometry.endPoint G side p hp ∈ U ∧ U ⊆ region ∧
        (∀ q ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ F q) ∧
        (∀ q ∈ U, (mfderiv (𝓡 4) (𝓡 4) F q).IsInvertible) ∧
        (∀ q ∈ U, ∀ u v : TangentSpace (𝓡 4) q,
          D.metric.tensor q u v = D.metric.tensor (F q)
            (mfderiv (𝓡 4) (𝓡 4) F q u) (mfderiv (𝓡 4) (𝓡 4) F q v)) ∧
        ∀ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          ASDGeometry.endPoint G side z hz ∈ U →
          F (ASDGeometry.endPoint G side z hz) =
            ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
              (original_actual_end_time_shift_preserves_complement G side z hz a ha) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side region hregion hread p ht hp a ha
  obtain ⟨F,U,hU,hpU,hUregion,hF,hvalues⟩ :=
    original_actual_end_has_native_smooth_local_time_translation G side region hregion hread p ht hp a ha
  have hmetric (q : ASDGeometry.Complement G) (hq : q ∈ U) (u v : TangentSpace (𝓡 4) q) :
      D.metric.tensor q u v = D.metric.tensor (F q)
        (mfderiv (𝓡 4) (𝓡 4) F q u) (mfderiv (𝓡 4) (𝓡 4) F q v) := by
    obtain ⟨z,hz,htz,hzq⟩ := (hread q).mp (hUregion hq)
    have hzU : ASDGeometry.endPoint G side z hz ∈ U := by rw [hzq]; exact hq
    obtain ⟨e,he⟩ := original_actual_endVector_is_continuous_linear_equivalence G side z hz
    let us := e.symm u
    let vs := e.symm v
    have hu : ASDGeometry.endVector G side z hz us = u := (he us).symm.trans (e.apply_symm_apply u)
    have hv : ASDGeometry.endVector G side z hz vs = v := (he vs).symm.trans (e.apply_symm_apply v)
    have hDFu := original_actual_native_end_translation_differential G side a ha F U hU hF hvalues z hz hzU us
    have hDFv := original_actual_native_end_translation_differential G side a ha F U hU hF hvalues z hz hzU vs
    rw [hzq,hu] at hDFu
    rw [hzq,hv] at hDFv
    have hFq := hvalues z hz hzU
    rw [hzq] at hFq
    calc
      _ = D.metric.tensor (ASDGeometry.endPoint G side z hz)
          (ASDGeometry.endVector G side z hz us) (ASDGeometry.endVector G side z hz vs) := by rw [hzq,hu,hv]
      _ = D.metric.tensor (ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement G side z hz a ha))
          (ASDGeometry.endVector G side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement G side z hz a ha) us)
          (ASDGeometry.endVector G side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement G side z hz a ha) vs) :=
        (original_actual_end_metric_is_time_translation_invariant G ν D hD side z htz hz a ha _ us vs).symm
      _ = _ := by
        have hpair := congrArg₂ (fun a b : Model 4 => D.metric.tensor (F q) a b) hDFu hDFv
        have hpoint := congrArg (fun x : ASDGeometry.Complement G => D.metric.tensor x
          (show Model 4 from ASDGeometry.endVector G side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement G side z hz a ha) us)
          (show Model 4 from ASDGeometry.endVector G side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement G side z hz a ha) vs)) hFq
        exact (hpair.trans hpoint).symm
  refine ⟨F,U,hU,hpU,hUregion,hF,?_,hmetric,hvalues⟩
  intro q hq
  exact original_native_metric_isometry_invertible D.metric D.metric q (F q)
    (mfderiv (𝓡 4) (𝓡 4) F q) (hmetric q hq)

#print axioms original_actual_end_has_native_local_time_translation_isometry
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_PRODUCT_END_SUPPLIES_GENUINE_NATIVE_LOCAL_TIME_TRANSLATION_ISOMETRY_WITH_INVERTIBLE_ACTUAL_DIFFERENTIAL_NOT_PASS"
end OriginalNativeCylinderTranslationIsometry

section OriginalFixedTimeEndSliceInActualBody

set_option maxHeartbeats 300000 in
theorem original_actual_end_same_spatial_point_avoids_surface
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
    (t : Completion.PositiveTime) :
    ASDGeometry.openEndMap (d := disk) side (p.1,t) ∉ Set.range (Completion.surfaceMap disk) := by
  cases side with
  | false =>
    change (p.1,t) ∉ Completion.innerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk)
    rw [G.innerOpenEnd_surface_preimage]
    change p ∉ Completion.innerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk) at hp
    rw [G.innerOpenEnd_surface_preimage] at hp
    exact hp
  | true =>
    change (p.1,t) ∉ Completion.outerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk)
    rw [G.outerOpenEnd_surface_preimage]
    change p ∉ Completion.outerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk) at hp
    rw [G.outerOpenEnd_surface_preimage] at hp
    exact hp

set_option maxHeartbeats 300000 in
theorem original_actual_endPoint_mem_compact_body_of_time_le
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
    (T : ℝ) (ht : p.2.val ≤ T) :
    (ASDGeometry.endPoint G side p hp).val ∈ originalCompletionCompactBody disk T := by
  cases side
  · exact Or.inr ⟨(Completion.innerBoundary disk p.1,Completion.positiveTimeToEndTime p.2),⟨Set.mem_univ _,ht⟩,rfl⟩
  · exact Or.inr ⟨(Completion.outerBoundary disk p.1,Completion.positiveTimeToEndTime p.2),⟨Set.mem_univ _,ht⟩,rfl⟩

#print axioms original_actual_endPoint_mem_compact_body_of_time_le
end OriginalFixedTimeEndSliceInActualBody

section OriginalActualExponentialEndHessianFromFixedBody

set_option maxHeartbeats 900000 in
/-- The actual normalized Hessian on the whole original exponential
end is controlled by the same compact-body bound. A genuine native
time-translation isometry carries time two to any farther point. -/
theorem original_actual_exponential_end_native_hessian_bound_from_body
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G ν D) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement G)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
    ∀ (φ : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ δ : ℝ,
      (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        φ (ASDGeometry.endPoint G side z hz) = Real.exp (-δ*z.2.val)) →
    ∀ B : ℝ, originalScalarMetricUnitCoefficientBound D.metric φ
      {q : ASDGeometry.Complement G | q.val ∈ originalCompletionCompactBody disk 3} B →
    ∀ (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)),
    ∀ X Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      D.metric.tensor (ASDGeometry.endPoint G side p hp) (X (ASDGeometry.endPoint G side p hp)) (X (ASDGeometry.endPoint G side p hp)) ≤ 1 →
      D.metric.tensor (ASDGeometry.endPoint G side p hp) (Y (ASDGeometry.endPoint G side p hp)) (Y (ASDGeometry.endPoint G side p hp)) ≤ 1 →
      ‖(φ (ASDGeometry.endPoint G side p hp))⁻¹ *
        originalNativeScalarHessian D.metric φ X Y (ASDGeometry.endPoint G side p hp)‖ ≤ B := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  intro side region hregion hread φ hφ δ htail B hBody p ht hp X Y hX hY hXX hYY
  by_cases hpt : p.2.val ≤ 3
  · exact (hBody _ (original_actual_endPoint_mem_compact_body_of_time_le G side p hp 3 hpt)).2 X Y hX hY hXX hYY
  · let pbase : UnitS3 × Completion.PositiveTime := (p.1,⟨2,by change (0 : ℝ) < 2; norm_num⟩)
    have hbase : ASDGeometry.openEndMap (d := disk) side pbase ∉ Set.range (Completion.surfaceMap disk) :=
      original_actual_end_same_spatial_point_avoids_surface G side p hp ⟨2,by change (0 : ℝ) < 2; norm_num⟩
    have hbaseTime : 1 < pbase.2.val := by norm_num [pbase]
    let a := p.2.val-2
    have ha : 0 ≤ a := by dsimp [a]; have := lt_of_not_ge hpt; linarith
    have hshift : originalCylinderTimeShift a ha pbase = p := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        dsimp [originalCylinderTimeShift,originalPositiveTimeShift,pbase,a]
        ring
    obtain ⟨F,U,hU,hbaseU,hUregion,hF,hfi,hmetric,hvalues⟩ :=
      original_actual_end_has_native_local_time_translation_isometry G ν D hD side region hregion hread pbase hbaseTime hbase a ha
    let q0 := ASDGeometry.endPoint G side pbase hbase
    have hq0Body : q0.val ∈ originalCompletionCompactBody disk 3 :=
      original_actual_endPoint_mem_compact_body_of_time_le G side pbase hbase 3 (by norm_num [pbase])
    have htarget : F q0 = ASDGeometry.endPoint G side p hp := by
      have hv := congrArg Subtype.val (hvalues pbase hbase hbaseU)
      change (F q0).val = ASDGeometry.openEndMap (d := disk) side (originalCylinderTimeShift a ha pbase) at hv
      rw [hshift] at hv
      exact Subtype.ext hv
    let c := Real.exp (-δ*a)
    have hc : c ≠ 0 := Real.exp_ne_zero _
    have hφq0 : φ q0 ≠ 0 := by
      rw [htail pbase hbaseTime hbase]
      exact Real.exp_ne_zero _
    have hweightValues : Set.EqOn (φ ∘ F) (fun q => c*φ q) U := by
      intro q hq
      obtain ⟨z,hz,htz,hzq⟩ := (hread q).mp (hUregion hq)
      have hzU : ASDGeometry.endPoint G side z hz ∈ U := by rw [hzq]; exact hq
      have hFq := hvalues z hz hzU
      rw [hzq] at hFq
      change φ (F q) = c*φ q
      rw [hFq,← hzq]
      exact original_actual_end_exponential_values_under_time_translation G φ side δ htail z htz hz a ha _
    have hbound := original_native_weight_scaled_local_isometry_transports_hessian_bound D.metric φ hφ
      {q : ASDGeometry.Complement G | q.val ∈ originalCompletionCompactBody disk 3} B hBody
      F U hU q0 hbaseU hq0Body hF hfi hmetric c hc hφq0 hweightValues
    rw [htarget] at hbound
    exact hbound X Y hX hY hXX hYY

#print axioms original_actual_exponential_end_native_hessian_bound_from_body
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_EXPONENTIAL_END_NORMALIZED_NATIVE_HESSIAN_IS_CONTROLLED_BY_SAME_TIME_TWO_COMPACT_BODY_BOUND_VIA_GENUINE_LOCAL_ISOMETRY_NOT_PASS"
end OriginalActualExponentialEndHessianFromFixedBody

section SameOriginalRawGlobalNativeWeightCoefficients

set_option maxHeartbeats 900000 in
/-- Original Raw geometry, the actual end weight and its same positive
full-axis representatives imply one global bound for the literal
normalized native differential and Hessian. The compact body and both
actual infinite ends are all covered. -/
theorem same_original_raw_weight_has_global_native_first_second_coefficients
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    (∀ s : Completion.Surface disk, ∃ F : Model 4 → ℝ,
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        F z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      (∀ (k : ℤ) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        F (ASDAdjoint.deckCoordinates ν k z) = F z) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < F z)) →
    ∀ (region : Bool → Set (ASDGeometry.Complement S.completion)),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
    ∃ B : ℝ, 0 < B ∧
      originalScalarMetricUnitCoefficientBound S.metricData.metric S.weight Set.univ B := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hF region hopen hread
  obtain ⟨B,hB,hBody⟩ := same_original_raw_weight_has_native_body_coefficients S hS hW hF 3
  let δ := fun e : Bool => if e then (0 : ℝ) else S.delta false
  have htail (e : Bool) (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)) :
      S.weight (ASDGeometry.endPoint S.completion e z hz) = Real.exp (-δ e*z.2.val) := by
    have hh := hW.1.2.2.2 e z ht hz
    cases e <;> simpa [δ] using hh
  have hδ (e : Bool) : |δ e| ≤ |S.delta false| := by
    cases e
    · exact le_rfl
    · simpa [δ] using (abs_nonneg (S.delta false))
  refine ⟨B+|S.delta false|,add_pos_of_pos_of_nonneg hB (abs_nonneg _),?_⟩
  intro q hq
  by_cases hqBody : q.val ∈ originalCompletionCompactBody disk 3
  · have hb := hBody q hqBody
    exact ⟨fun v hv => (hb.1 v hv).trans (le_add_of_nonneg_right (abs_nonneg _)),
      fun X Y hX hY hXX hYY => (hb.2 X Y hX hY hXX hYY).trans (le_add_of_nonneg_right (abs_nonneg _))⟩
  · obtain ⟨e,z,htz,he⟩ := original_completion_outside_compact_body_on_original_open_end S.completion 3 (by norm_num) q hqBody
    have hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk) := by
      rw [he]
      exact q.property
    have hpoint : ASDGeometry.endPoint S.completion e z hz = q := Subtype.ext he
    have ht1 : 1 < z.2.val := lt_trans (by norm_num) htz
    have hfirst := original_actual_exponential_end_has_unit_native_differential_bound S.completion ν S.metricData hS.metric
      S.weight hW.1.1 e (δ e) (htail e) z ht1 hz
    have hsecond := original_actual_exponential_end_native_hessian_bound_from_body S.completion ν S.metricData hS.metric
      e (region e) (hopen e) (hread e) S.weight hW.1.1 (δ e) (htail e) B hBody z ht1 hz
    rw [hpoint] at hfirst hsecond
    constructor
    · intro v hv
      exact (hfirst v hv).trans ((hδ e).trans (le_add_of_nonneg_left hB.le))
    · intro X Y hX hY hXX hYY
      exact (hsecond X Y hX hY hXX hYY).trans (le_add_of_nonneg_right (abs_nonneg _))

#print axioms same_original_raw_weight_has_global_native_first_second_coefficients
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_END_WEIGHT_ACTUAL_NORMALIZED_NATIVE_FIRST_AND_SECOND_DERIVATIVES_HAVE_ONE_GLOBAL_PHYSICAL_UNIT_BOUND_FROM_ORIGINAL_BODY_AND_BOTH_ENDS_NOT_PASS"
end SameOriginalRawGlobalNativeWeightCoefficients

section ActualPreferredMetricFrameWeightBounds
open PhysicalTangentMetric
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]

set_option maxHeartbeats 300000 in
/-- The exact CFC frame appearing in the original coefficient formulas
has physical unit length for the very same metric. -/
theorem original_preferred_metric_frame_has_native_unit_length
    (g : SmoothMetric (n := 4) M) (q : M) (i : Fin 4) :
    g.tensor q (CovariantSobolev.metricFrame g q i) (CovariantSobolev.metricFrame g q i) = 1 := by
  let b := CFCMetricReadout.originalMetricONB g q
  have hval : (b i).val = CovariantSobolev.metricFrame g q i := by
    change (CFCMetricReadout.originalMetricONB g q i).val = _
    rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i]
    rfl
  have hg := PhysicalTangent.norm_sq_eq_g g q (b i)
  rw [hval,b.norm_eq_one,one_pow] at hg
  exact hg.symm

set_option maxHeartbeats 600000 in
/-- The global normalized physical-unit differential estimate controls
the actual four preferred scalar coefficients used by the original
weighted-gradient construction. -/
theorem original_global_weight_bound_controls_actual_preferred_first_coefficients
    (g : SmoothMetric (n := 4) M) (φ : M → ℝ) (hp : ∀ p, 0 < φ p ∧ φ p ≤ 1)
    (B : ℝ) (hB : 0 ≤ B) (hbound : originalScalarMetricUnitCoefficientBound g φ Set.univ B) :
    ∀ q : M, ‖fun i : Fin 4 => mvfderiv (𝓡 4) φ q (CovariantSobolev.metricFrame g q i)‖ ≤ B := by
  intro q
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro i
  let v := CovariantSobolev.metricFrame g q i
  have hv : g.tensor q v v ≤ 1 := (original_preferred_metric_frame_has_native_unit_length g q i).le
  have hb := (hbound q (Set.mem_univ q)).1 v hv
  have hn : φ q ≠ 0 := ne_of_gt (hp q).1
  have hφnorm : ‖φ q‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_pos (hp q).1]; exact (hp q).2
  have he : mvfderiv (𝓡 4) φ q v = φ q*((φ q)⁻¹*mvfderiv (𝓡 4) φ q v) := by
    rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  calc
    _ = ‖φ q*((φ q)⁻¹*mvfderiv (𝓡 4) φ q v)‖ := congrArg norm he
    _ = ‖φ q‖*‖(φ q)⁻¹*mvfderiv (𝓡 4) φ q v‖ := norm_mul _ _
    _ ≤ 1*B := mul_le_mul hφnorm hb (norm_nonneg _) (by norm_num)
    _ = B := one_mul _

#print axioms original_global_weight_bound_controls_actual_preferred_first_coefficients
run_cmd Lean.logInfo "AGY30:GLOBAL_ORIGINAL_WEIGHT_ESTIMATE_BOUNDS_SAME_ACTUAL_CFC_PREFERRED_FIRST_COEFFICIENTS_FOR_WEIGHTED_REFERENCE_GRADIENT_NOT_PASS"
end ActualPreferredMetricFrameWeightBounds

section ActualPreferredTVSFrameBorelValues
universe w z

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- The same countable-patch proof requires only the actual topological
vector-space fibers. In particular it does not install a norm on native
tangent or cotangent fibers. -/
theorem actual_preferred_TVS_bundle_coordinates_measurable
    {P : Type u} {H : Type v} {F : Type w} {V : P → Type z}
    [TopologicalSpace P] [TopologicalSpace H] [ChartedSpace H P] [SecondCountableTopology P]
    [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    [SecondCountableTopology (F →L[ℝ] F)]
    [∀ p, AddCommGroup (V p)] [∀ p, TopologicalSpace (V p)] [∀ p, Module ℝ (V p)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    (s : ∀ p, V p) (hs : Continuous (fun p => (⟨p,s p⟩ : TotalSpace F V)))
    (hframe : ∀ a : P,
      @Measurable P (F →L[ℝ] F) ‹MeasurableSpace P› (borel (F →L[ℝ] F))
        (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt F V a).symmL ℝ q))) :
    @Measurable P F ‹MeasurableSpace P› (borel F)
      (fun q => (trivializationAt F V q).continuousLinearMapAt ℝ q (s q)) := by
  letI : MeasurableSpace F := borel F
  letI : BorelSpace F := ⟨rfl⟩
  letI : MeasurableSpace (F →L[ℝ] F) := borel (F →L[ℝ] F)
  letI : BorelSpace (F →L[ℝ] F) := ⟨rfl⟩
  let U := CountableChartCover.patches (H := H) (F := F) (V := V)
  let f := fun q => (trivializationAt F V q).continuousLinearMapAt ℝ q (s q)
  have hcover : ∀ q, ∃ n, q ∈ U n := CountableChartCover.patches_cover
  have hU : ∀ n, MeasurableSet (U n) := CountableChartCover.patches_measurable
  have hlocal (n : ℕ) : CountableBorelPatch.LocalMeasurable (U n) f := by
    change Measurable (fun q : U n => f q.val)
    cases hc : CountableChartCover.centers (H := H) (F := F) (V := V) n with
    | none =>
      intro B hB
      have he : (fun q : U n => f q.val) ⁻¹' B = ∅ := by
        ext q
        have hq := q.property
        simp [U,CountableChartCover.patches,hc] at hq
      rw [he]
      exact MeasurableSet.empty
    | some a =>
      let e := trivializationAt F V a
      have hbase (q : U n) : q.val ∈ e.baseSet := by
        have hq := q.property
        have hq' : q.val ∈ (chartAt H a).source ∩ e.baseSet := by
          simpa only [U,CountableChartCover.patches,hc,CountableChartCover.neighborhood] using hq
        exact hq'.2
      have hfixed : Continuous (fun q : U n => e.continuousLinearMapAt ℝ q.val (s q.val)) := by
        have he : (fun q : U n => e.continuousLinearMapAt ℝ q.val (s q.val)) =
            (fun q : U n => (e (⟨q.val,s q.val⟩ : TotalSpace F V)).2) := by
          funext q
          exact e.continuousLinearMapAt_apply_of_mem ℝ (hbase q) (s q.val)
        rw [he]
        exact (e.continuousOn.comp_continuous (hs.comp continuous_subtype_val)
          (fun q => e.mem_source.mpr (hbase q))).snd
      have hop : Measurable (fun q : U n =>
          ((trivializationAt F V q.val).continuousLinearMapAt ℝ q.val).comp
            (e.symmL ℝ q.val)) := (hframe a).comp measurable_subtype_coe
      have hm : Measurable (fun q : U n =>
          (((trivializationAt F V q.val).continuousLinearMapAt ℝ q.val).comp
            (e.symmL ℝ q.val)) (e.continuousLinearMapAt ℝ q.val (s q.val))) :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := F)).continuous.measurable.comp
          (hop.prodMk hfixed.measurable)
      have he : (fun q : U n => f q.val) =
          (fun q : U n => (((trivializationAt F V q.val).continuousLinearMapAt ℝ q.val).comp
            (e.symmL ℝ q.val)) (e.continuousLinearMapAt ℝ q.val (s q.val))) := by
        funext q
        dsimp only [ContinuousLinearMap.comp_apply]
        rw [e.symmL_continuousLinearMapAt (hbase q)]
      rw [he]
      exact hm
  have hm := CountableBorelPatch.patch_measurable U hcover hU (fun _ => f) hlocal
  exact hm

#print axioms actual_preferred_TVS_bundle_coordinates_measurable
run_cmd Lean.logInfo "AGY30:ACTUAL_PREFERRED_BUNDLE_COORDINATES_BOREL_FOR_NATIVE_TVS_FIBERS_WITHOUT_NEW_NATIVE_NORM_NOT_PASS"
end ActualPreferredTVSFrameBorelValues

section OriginalRealScalarLaplacianWeightCoefficient
open KnotHolonomy.Dots.Development.GaugeGeometry
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]

/-- The original negative metric trace of the genuine native scalar
second jet, on the same preferred CFC frame. -/
def originalRealScalarLaplacian (g : SmoothMetric (n := 4) M) (φ : M → ℝ)
    (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ) (q : M) : ℝ :=
  -(∑ i : Fin 4, originalRealScalarJet g φ hφ 2 q
    ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q i])

set_option maxHeartbeats 900000 in
/-- Independence of the actual orthonormal trace lets smooth local
metric frames prove smoothness of this literal preferred-frame value. -/
theorem original_real_scalar_laplacian_smooth
    (g : SmoothMetric (n := 4) M) (φ : M → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ) :
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (originalRealScalarLaplacian g φ hφ) := by
  intro a
  let U := (extChartAt (𝓡 4) a).source
  have hU : IsOpen U := isOpen_extChartAt_source (I := 𝓡 4) a
  have ha : a ∈ U := mem_extChartAt_source a
  let T := originalRealScalarJet g φ hφ 2
  have hT : CovariantSobolev.SmoothTensor ℝ T := original_real_scalar_jet_smooth g φ hφ 2
  let L := fun q => -(∑ i : Fin 4, T q
    ![LocalMetricFrame.frameField g a i q,LocalMetricFrame.frameField g a i q])
  have hL : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ L U := by
    apply ContMDiffOn.neg
    apply contMDiffOn_finsetSum
    intro i hi
    have hh := OriginalRealTensorSmooth.tensorEvaluation_contMDiffOn ℝ T hT U hU
      (fun _ : Fin 2 => LocalMetricFrame.frameField g a i) (fun _ => LocalMetricFrame.frameField_contMDiffOn g a i)
    intro q hq
    have hs := (hh q hq).contMDiffAt (hU.mem_nhds hq)
    have hv := (contMDiffAt_trivial_section_iff (𝓡 4) ℝ
      (fun z => T z (fun _ : Fin 2 => LocalMetricFrame.frameField g a i z)) q).mp hs
    have he : (fun z => T z ![LocalMetricFrame.frameField g a i z,LocalMetricFrame.frameField g a i z]) =ᶠ[𝓝 q]
        fun z => T z (fun _ : Fin 2 => LocalMetricFrame.frameField g a i z) := by
      apply Filter.Eventually.of_forall
      intro z
      apply congrArg (T z)
      funext j
      fin_cases j <;> rfl
    exact (hv.congr_of_eventuallyEq he).contMDiffWithinAt
  have he : originalRealScalarLaplacian g φ hφ =ᶠ[𝓝 a] L := by
    filter_upwards [hU.mem_nhds ha] with q hq
    exact congrArg Neg.neg (original_metric_trace_equals_smooth_local_frame g a q hq (T q))
  exact ((hL a ha).contMDiffAt (hU.mem_nhds ha)).congr_of_eventuallyEq he

theorem original_normalized_real_scalar_laplacian_continuous
    (g : SmoothMetric (n := 4) M) (φ : M → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (hp : ∀ q, φ q ≠ 0) :
    Continuous (fun q => (φ q)⁻¹*originalRealScalarLaplacian g φ hφ q) :=
  (hφ.continuous.inv₀ hp).mul (original_real_scalar_laplacian_smooth g φ hφ).continuous

set_option maxHeartbeats 900000 in
/-- The actual zero-order weight coefficient is bounded by four times
the same normalized native Hessian bound. -/
theorem original_normalized_real_scalar_laplacian_bound
    [T2Space M] (g : SmoothMetric (n := 4) M) (φ : M → ℝ)
    (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ) (B : ℝ)
    (hB : originalScalarMetricUnitCoefficientBound g φ Set.univ B) :
    ∀ q : M, ‖(φ q)⁻¹*originalRealScalarLaplacian g φ hφ q‖ ≤ 4*B := by
  intro q
  have hdiag (i : Fin 4) :
      ‖(φ q)⁻¹*originalRealScalarJet g φ hφ 2 q
        ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q i]‖ ≤ B := by
    obtain ⟨Y,hY,hYval⟩ := original_global_smooth_vector_field_with_value q (CovariantSobolev.metricFrame g q i)
    have hYY : g.tensor q (Y q) (Y q) ≤ 1 := by
      rw [hYval]
      exact (original_preferred_metric_frame_has_native_unit_length g q i).le
    have hb := (hB q (Set.mem_univ q)).2 Y Y hY hY hYY hYY
    rw [← original_real_second_scalar_jet_eq_native_hessian g φ hφ Y Y hY hY q,hYval] at hb
    exact hb
  have he : (φ q)⁻¹*originalRealScalarLaplacian g φ hφ q =
      -(∑ i : Fin 4, (φ q)⁻¹*originalRealScalarJet g φ hφ 2 q
        ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q i]) := by
    simp only [originalRealScalarLaplacian,mul_neg,Finset.mul_sum]
  rw [he,norm_neg]
  calc
    _ ≤ ∑ i : Fin 4, ‖(φ q)⁻¹*originalRealScalarJet g φ hφ 2 q
        ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q i]‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, B := Finset.sum_le_sum (fun i hi => hdiag i)
    _ = 4*B := by simp [nsmul_eq_mul]

#print axioms original_real_scalar_laplacian_smooth
#print axioms original_normalized_real_scalar_laplacian_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_REAL_WEIGHT_LAPLACIAN_TRACE_IS_SMOOTH_AND_ITS_NORMALIZED_ZERO_ORDER_COEFFICIENT_HAS_SAME_GLOBAL_HESSIAN_BOUND_TIMES_FOUR_NOT_PASS"
end OriginalRealScalarLaplacianWeightCoefficient

section ActualPreferredTVSFrameInverseBorelValues
universe w z

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
/-- Measurable preferred model coordinates define an actual Borel
section when the same fixed-from-preferred transitions are Borel.
Only the given topological vector-space fibers are used. -/
theorem actual_preferred_TVS_section_from_measurable_coordinates
    {P : Type u} {H : Type v} {F : Type w} {V : P → Type z}
    [TopologicalSpace P] [TopologicalSpace H] [ChartedSpace H P] [SecondCountableTopology P]
    [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    [SecondCountableTopology (F →L[ℝ] F)]
    [∀ p, AddCommGroup (V p)] [∀ p, TopologicalSpace (V p)] [∀ p, Module ℝ (V p)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    (z : P → F) (hz : @Measurable P F ‹MeasurableSpace P› (borel F) z)
    (hframe : ∀ a : P,
      @Measurable P (F →L[ℝ] F) ‹MeasurableSpace P› (borel (F →L[ℝ] F))
        (fun q => ((trivializationAt F V a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt F V q).symmL ℝ q))) :
    @Measurable P (TotalSpace F V) ‹MeasurableSpace P› (borel (TotalSpace F V))
      (fun q => (⟨q,(trivializationAt F V q).symmL ℝ q (z q)⟩ : TotalSpace F V)) := by
  letI : MeasurableSpace F := borel F
  letI : BorelSpace F := ⟨rfl⟩
  letI : MeasurableSpace (F →L[ℝ] F) := borel (F →L[ℝ] F)
  letI : BorelSpace (F →L[ℝ] F) := ⟨rfl⟩
  letI : MeasurableSpace (TotalSpace F V) := borel (TotalSpace F V)
  letI : BorelSpace (TotalSpace F V) := ⟨rfl⟩
  let U := CountableChartCover.patches (H := H) (F := F) (V := V)
  let val := fun q => (⟨q,(trivializationAt F V q).symmL ℝ q (z q)⟩ : TotalSpace F V)
  have hcover : ∀ q, ∃ n, q ∈ U n := CountableChartCover.patches_cover
  have hU : ∀ n, MeasurableSet (U n) := CountableChartCover.patches_measurable
  have hlocal (n : ℕ) : CountableBorelPatch.LocalMeasurable (U n) val := by
    change Measurable (fun q : U n => val q.val)
    cases hc : CountableChartCover.centers (H := H) (F := F) (V := V) n with
    | none =>
      intro B hB
      have he : (fun q : U n => val q.val) ⁻¹' B = ∅ := by
        ext q
        have hq := q.property
        simp [U,CountableChartCover.patches,hc] at hq
      rw [he]
      exact MeasurableSet.empty
    | some a =>
      let e := trivializationAt F V a
      have hbase (q : U n) : q.val ∈ e.baseSet := by
        have hq := q.property
        have hq' : q.val ∈ (chartAt H a).source ∩ e.baseSet := by
          simpa only [U,CountableChartCover.patches,hc,CountableChartCover.neighborhood] using hq
        exact hq'.2
      let x := fun q : U n => ((e.continuousLinearMapAt ℝ q.val).comp
        ((trivializationAt F V q.val).symmL ℝ q.val)) (z q.val)
      have hx : Measurable x :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := F)).continuous.measurable.comp
          (((hframe a).comp measurable_subtype_coe).prodMk (hz.comp measurable_subtype_coe))
      have hInv : Continuous (fun w : U n × F => e.toOpenPartialHomeomorph.symm (w.1.val,w.2)) :=
        e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
          (fun w => e.mem_target.mpr (hbase w.1))
      have hm := hInv.measurable.comp (measurable_id.prodMk hx)
      have he : (fun q : U n => val q.val) =
          fun q : U n => e.toOpenPartialHomeomorph.symm (q.val,x q) := by
        funext q
        dsimp only [val,x,ContinuousLinearMap.comp_apply]
        rw [← e.mk_symm (hbase q),← e.symmL_apply (R := ℝ) (hbase q),
          e.symmL_continuousLinearMapAt (hbase q)]
      rw [he]
      exact hm
  exact CountableBorelPatch.patch_measurable U hcover hU (fun _ => val) hlocal

#print axioms actual_preferred_TVS_section_from_measurable_coordinates
run_cmd Lean.logInfo "AGY30:MEASURABLE_PREFERRED_MODEL_COORDINATES_GIVE_ACTUAL_BOREL_NATIVE_TVS_SECTION_VIA_SAME_FIXED_TRANSITIONS_NO_NEW_NATIVE_NORM_NOT_PASS"
end ActualPreferredTVSFrameInverseBorelValues

section ActualNativeTangentPreferredFrameValues
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]

theorem original_native_tangent_preferred_inverse_value (q : M) (v : Model 4) :
    (CovariantSobolev.tangentCoordinates q).symm v =
      (trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) q).symmL ℝ q v := by
  exact congrFun ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) q).symm_continuousLinearEquivAt_eq
    (R := ℝ) (mem_baseSet_trivializationAt _ _ q)) v

set_option maxHeartbeats 300000 in
theorem original_native_tangent_preferred_inverse_in_fixed_frame
    (a q : M) (hq : q ∈ (trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a).baseSet) (v : Model 4) :
    (CovariantSobolev.tangentCoordinates q).symm v =
      (trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a).symmL ℝ q
        (((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) q).symmL ℝ q) v) := by
  rw [ContinuousLinearMap.comp_apply,
    (trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a).symmL_continuousLinearMapAt hq]
  exact original_native_tangent_preferred_inverse_value q v

set_option maxHeartbeats 600000 in
/-- A fixed actual tangent trivialization gives genuinely smooth
native test fields on its actual base set. -/
theorem original_fixed_tangent_model_field_smooth_on (a : M) (v : Model 4) :
    ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q => (⟨q,(trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a).symmL ℝ q v⟩ : TangentBundle (𝓡 4) M))
      (trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a).baseSet := by
  let e := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a
  intro q hq
  have hqv : (q,v) ∈ e.target := e.mem_target.mpr hq
  have he := ((e.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)) (q,v) hqv).contMDiffAt
    (e.open_target.mem_nhds hqv)
  have hf := he.comp q (contMDiffAt_id.prodMk (contMDiffAt_const (c := v)))
  have hgerm : (fun p => (⟨p,e.symmL ℝ p v⟩ : TangentBundle (𝓡 4) M)) =ᶠ[𝓝 q]
      (fun p => e.toOpenPartialHomeomorph.symm (p,v)) := by
    filter_upwards [e.open_baseSet.mem_nhds hq] with p hp
    rw [e.symmL_apply hp]
    exact e.mk_symm hp v
  exact (hf.congr_of_eventuallyEq hgerm).contMDiffWithinAt

set_option maxHeartbeats 600000 in
theorem original_metric_fixed_tangent_frame_gram_smooth_on
    (g : SmoothMetric (n := 4) M) (a : M) (i j : Fin 4) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞
      (fun q => g.tensor q
        ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a).symmL ℝ q (EuclideanSpace.basisFun (Fin 4) ℝ i))
        ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a).symmL ℝ q (EuclideanSpace.basisFun (Fin 4) ℝ j)))
      (trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a).baseSet :=
  LeviCivitaSmooth.metric_pairing_contMDiffOn g _
    (trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a).open_baseSet
    _ _ (original_fixed_tangent_model_field_smooth_on a _) (original_fixed_tangent_model_field_smooth_on a _)

#print axioms original_metric_fixed_tangent_frame_gram_smooth_on
run_cmd Lean.logInfo "AGY30:SAME_NATIVE_PREFERRED_AND_FIXED_TANGENT_FRAME_VALUES_AND_ACTUAL_FIXED_FRAME_METRIC_GRAM_SMOOTHNESS_NOT_PASS"
end ActualNativeTangentPreferredFrameValues

-- The fixed imported parents predate the optional matrix-measurable
-- module. These local instances are exactly the original finite-Pi
-- measurable structure and its existing product Borel topology.
local instance originalRealFourMatrixMeasurableSpace :
    MeasurableSpace (Matrix (Fin 4) (Fin 4) ℝ) :=
  inferInstanceAs (MeasurableSpace (Fin 4 → Fin 4 → ℝ))
local instance originalRealFourMatrixBorelSpace :
    BorelSpace (Matrix (Fin 4) (Fin 4) ℝ) :=
  inferInstanceAs (BorelSpace (Fin 4 → Fin 4 → ℝ))

section ActualPreferredMetricGramBorelValues
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]

set_option maxHeartbeats 600000 in
theorem original_fixed_tangent_metric_bilinear_coordinates
    (g : SmoothMetric (n := 4) M) (a q : M) (v w : Model 4) :
    let e := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a
    g.tensor q (e.symmL ℝ q v) (e.symmL ℝ q w) =
      ∑ k : Fin 4, ∑ l : Fin 4,
        g.tensor q (e.symmL ℝ q (EuclideanSpace.basisFun (Fin 4) ℝ k))
          (e.symmL ℝ q (EuclideanSpace.basisFun (Fin 4) ℝ l))*v k*w l := by
  dsimp only
  let e := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a
  have hv : (∑ k : Fin 4, v k • EuclideanSpace.basisFun (Fin 4) ℝ k) = v :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  have hw : (∑ l : Fin 4, w l • EuclideanSpace.basisFun (Fin 4) ℝ l) = w :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w
  conv_lhs => rw [← hv,← hw]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  ring

set_option maxHeartbeats 900000 in
theorem original_actual_preferred_metric_gram_measurable
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric (n := 4) M)
    (hframe : ∀ a : M,
      @Measurable M (Model 4 →L[ℝ] Model 4) ‹MeasurableSpace M› (borel (Model 4 →L[ℝ] Model 4))
        (fun q => ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) q).symmL ℝ q))) :
    Measurable (CovariantSobolev.metricGram g) := by
  letI : MeasurableSpace (Model 4) := borel (Model 4)
  letI : BorelSpace (Model 4) := ⟨rfl⟩
  letI : MeasurableSpace (Model 4 →L[ℝ] Model 4) := borel (Model 4 →L[ℝ] Model 4)
  letI : BorelSpace (Model 4 →L[ℝ] Model 4) := ⟨rfl⟩
  let U := CountableChartCover.patches (H := Model 4) (F := Model 4) (V := TangentSpace (𝓡 4) (M := M))
  have hcover : ∀ q, ∃ n, q ∈ U n := CountableChartCover.patches_cover
  have hU : ∀ n, MeasurableSet (U n) := CountableChartCover.patches_measurable
  have hlocal (n : ℕ) : CountableBorelPatch.LocalMeasurable (U n) (CovariantSobolev.metricGram g) := by
    change Measurable (fun q : U n => CovariantSobolev.metricGram g q.val)
    cases hc : CountableChartCover.centers (H := Model 4) (F := Model 4) (V := TangentSpace (𝓡 4) (M := M)) n with
    | none =>
      intro B hB
      have he : (fun q : U n => CovariantSobolev.metricGram g q.val) ⁻¹' B = ∅ := by
        ext q
        have hq := q.property
        simp [U,CountableChartCover.patches,hc] at hq
      rw [he]
      exact MeasurableSet.empty
    | some a =>
      let e := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a
      have hbase (q : U n) : q.val ∈ e.baseSet := by
        have hq' : q.val ∈ (chartAt (Model 4) a).source ∩ e.baseSet := by
          simpa only [U,CountableChartCover.patches,hc,CountableChartCover.neighborhood] using q.property
        exact hq'.2
      let R := fun q : U n => (e.continuousLinearMapAt ℝ q.val).comp
        ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) q.val).symmL ℝ q.val)
      have hR : Measurable R := (hframe a).comp measurable_subtype_coe
      have hcR (i k : Fin 4) : Measurable (fun q : U n => R q (EuclideanSpace.basisFun (Fin 4) ℝ i) k) := by
        exact ((EuclideanSpace.proj k).continuous.comp
          (ContinuousLinearMap.apply ℝ (Model 4) (EuclideanSpace.basisFun (Fin 4) ℝ i)).continuous).measurable.comp hR
      have hG (k l : Fin 4) : Measurable (fun q : U n => g.tensor q.val
          (e.symmL ℝ q.val (EuclideanSpace.basisFun (Fin 4) ℝ k))
          (e.symmL ℝ q.val (EuclideanSpace.basisFun (Fin 4) ℝ l))) :=
        ((original_metric_fixed_tangent_frame_gram_smooth_on g a k l).continuousOn.comp_continuous
          continuous_subtype_val hbase).measurable
      apply measurable_pi_lambda
      intro i
      apply measurable_pi_lambda
      intro j
      have he : (fun q : U n => CovariantSobolev.metricGram g q.val i j) =
          fun q : U n => ∑ k : Fin 4, ∑ l : Fin 4,
            g.tensor q.val (e.symmL ℝ q.val (EuclideanSpace.basisFun (Fin 4) ℝ k))
              (e.symmL ℝ q.val (EuclideanSpace.basisFun (Fin 4) ℝ l))*
              R q (EuclideanSpace.basisFun (Fin 4) ℝ i) k*R q (EuclideanSpace.basisFun (Fin 4) ℝ j) l := by
        funext q
        dsimp only [CovariantSobolev.metricGram,CovariantSobolev.tangentFrame]
        rw [original_native_tangent_preferred_inverse_in_fixed_frame a q.val (hbase q),
          original_native_tangent_preferred_inverse_in_fixed_frame a q.val (hbase q)]
        exact original_fixed_tangent_metric_bilinear_coordinates g a q.val _ _
      rw [he]
      exact Finset.measurable_sum _ (fun k hk => Finset.measurable_sum _
        (fun l hl => ((hG k l).mul (hcR i k)).mul (hcR j l)))
  exact CountableBorelPatch.patch_measurable U hcover hU (fun _ => CovariantSobolev.metricGram g) hlocal

theorem original_real_matrix_nonsingular_inverse_measurable :
    Measurable (fun A : Matrix (Fin 4) (Fin 4) ℝ => A⁻¹) := by
  have h : Measurable (fun A : Matrix (Fin 4) (Fin 4) ℝ => A.det⁻¹ • A.adjugate) :=
    (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable
  simpa only [Matrix.inv_def,Ring.inverse_eq_inv] using h

#print axioms original_actual_preferred_metric_gram_measurable
run_cmd Lean.logInfo "AGY30:SAME_ACTUAL_PREFERRED_NATIVE_METRIC_GRAM_BOREL_VIA_FIXED_SMOOTH_GRAM_AND_GIVEN_TANGENT_TRANSITIONS_NOT_PASS"
end ActualPreferredMetricGramBorelValues

section ActualPreferredCFCMetricFrameBorelValues
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Same CFC sqrt, with its Borel proof supplied locally because the
fixed imported parents do not expose the optional measurable module. -/
theorem original_real_four_matrix_cfc_sqrt_measurable :
    Measurable (CFC.sqrt : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ) := by
  have hs : MeasurableSet {S : Matrix (Fin 4) (Fin 4) ℝ | 0 ≤ S} :=
    (isClosed_le continuous_const continuous_id).measurableSet
  classical
  convert CFC.continuousOn_sqrt.measurable_piecewise (continuousOn_const (c := 0)) hs using 1
  ext S
  by_cases hS : 0 ≤ S
  · simp [hS]
  · simp [hS,CFC.sqrt_of_not_nonneg]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 900000 in
/-- The literal inverse CFC square-root formula for the original metric
frame is Borel, using only the actual fixed-from-preferred tangent
transitions. Native tangent norms and the original frame are unchanged. -/
theorem original_actual_preferred_CFC_metric_frame_measurable
    (g : SmoothMetric (n := 4) M)
    (hframe : ∀ a : M,
      @Measurable M (Model 4 →L[ℝ] Model 4) ‹MeasurableSpace M› (borel (Model 4 →L[ℝ] Model 4))
        (fun q => ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) q).symmL ℝ q)))
    (i : Fin 4) :
    @Measurable M (TangentBundle (𝓡 4) M) ‹MeasurableSpace M› (borel (TangentBundle (𝓡 4) M))
      (fun q => (⟨q,CovariantSobolev.metricFrame g q i⟩ : TangentBundle (𝓡 4) M)) := by
  letI : MeasurableSpace (Model 4) := borel (Model 4)
  letI : BorelSpace (Model 4) := ⟨rfl⟩
  have hG := original_actual_preferred_metric_gram_measurable g hframe
  have hS : Measurable (fun q => CFC.sqrt (CovariantSobolev.metricGram g q)) :=
    original_real_four_matrix_cfc_sqrt_measurable.comp hG
  have hR : Measurable (fun q => (CFC.sqrt (CovariantSobolev.metricGram g q))⁻¹) :=
    original_real_matrix_nonsingular_inverse_measurable.comp hS
  let z := fun q => ∑ j : Fin 4,
    ((CFC.sqrt (CovariantSobolev.metricGram g q))⁻¹ j i) • EuclideanSpace.basisFun (Fin 4) ℝ j
  have hz : Measurable z := Finset.measurable_sum _
    (fun j hj => hR.eval.eval.smul measurable_const)
  have hm := actual_preferred_TVS_section_from_measurable_coordinates
    (H := Model 4) (V := TangentSpace (𝓡 4) (M := M)) z hz hframe
  have hv (q : M) :
      (trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) q).symmL ℝ q (z q) =
        CovariantSobolev.metricFrame g q i := by
    rw [← original_native_tangent_preferred_inverse_value]
    simp only [z,map_sum,map_smul,CovariantSobolev.metricFrame,CovariantSobolev.tangentFrame]
  simpa only [hv] using hm

set_option maxHeartbeats 900000 in
/-- Actual directional derivatives on the same preferred CFC frame are
Borel coefficients; smoothness is used on the native tangent bundle. -/
theorem original_actual_preferred_scalar_differential_coefficients_measurable
    (g : SmoothMetric (n := 4) M)
    (hframe : ∀ a : M,
      @Measurable M (Model 4 →L[ℝ] Model 4) ‹MeasurableSpace M› (borel (Model 4 →L[ℝ] Model 4))
        (fun q => ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) q).symmL ℝ q)))
    (φ : M → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ) :
    Measurable (fun q => fun i : Fin 4 => mvfderiv (𝓡 4) φ q (CovariantSobolev.metricFrame g q i)) := by
  letI : MeasurableSpace (TangentBundle (𝓡 4) M) := borel (TangentBundle (𝓡 4) M)
  letI : BorelSpace (TangentBundle (𝓡 4) M) := ⟨rfl⟩
  have hE : ContMDiff (𝓡 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 4) M => mvfderiv (𝓡 4) φ z.proj z.2) := by
    apply contMDiffOn_univ.mp
    simpa only [Set.preimage_univ] using
      LocalTangentCalculus.local_mvfderiv_evaluation_contMDiffOn Set.univ isOpen_univ φ hφ.contMDiffOn
  apply measurable_pi_lambda
  intro i
  exact hE.continuous.measurable.comp (original_actual_preferred_CFC_metric_frame_measurable g hframe i)

#print axioms original_actual_preferred_CFC_metric_frame_measurable
#print axioms original_actual_preferred_scalar_differential_coefficients_measurable
run_cmd Lean.logInfo "AGY30:ACTUAL_CFC_NATIVE_ORTHONORMAL_FRAME_AND_ORIGINAL_WEIGHT_DIRECTIONAL_COEFFICIENTS_BOREL_FROM_SAME_FIXED_TANGENT_TRANSITIONS_NOT_PASS"
end ActualPreferredCFCMetricFrameBorelValues

section ActualNormalizedWeightCoefficientValues
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 900000 in
/-- Actual first and zero-order coefficients of the original conjugated
reference scalar operator have their own Borel values and the same
proved global native bounds. No operator estimate is an input. -/
theorem original_actual_normalized_weight_coefficients_measurable_bounded
    [T2Space M] (g : SmoothMetric (n := 4) M)
    (hframe : ∀ a : M,
      @Measurable M (Model 4 →L[ℝ] Model 4) ‹MeasurableSpace M› (borel (Model 4 →L[ℝ] Model 4))
        (fun q => ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) q).symmL ℝ q)))
    (φ : M → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ) (hp : ∀ q, 0 < φ q ∧ φ q ≤ 1)
    (B : ℝ) (hB : 0 ≤ B) (hb : originalScalarMetricUnitCoefficientBound g φ Set.univ B) :
    let a := fun q => fun i : Fin 4 => mvfderiv (𝓡 4) φ q (CovariantSobolev.metricFrame g q i)
    let b := fun q => fun i : Fin 4 => (φ q)⁻¹*a q i
    let c := fun q => (φ q)⁻¹*originalRealScalarLaplacian g φ hφ q
    Measurable a ∧ Measurable b ∧ Measurable c ∧
      (∀ q, ‖a q‖ ≤ B) ∧ (∀ q, ‖b q‖ ≤ B) ∧ (∀ q, ‖c q‖ ≤ 4*B) := by
  dsimp only
  have ha := original_actual_preferred_scalar_differential_coefficients_measurable g hframe φ hφ
  have hbm : Measurable (fun q => fun i : Fin 4 =>
      (φ q)⁻¹*mvfderiv (𝓡 4) φ q (CovariantSobolev.metricFrame g q i)) := by
    apply measurable_pi_lambda
    intro i
    exact hφ.continuous.measurable.inv.mul ha.eval
  refine ⟨ha,hbm,(original_normalized_real_scalar_laplacian_continuous g φ hφ
    (fun q => ne_of_gt (hp q).1)).measurable,
    original_global_weight_bound_controls_actual_preferred_first_coefficients g φ hp B hB hb,?_,
    original_normalized_real_scalar_laplacian_bound g φ hφ B hb⟩
  intro q
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro i
  exact (hb q (Set.mem_univ q)).1 (CovariantSobolev.metricFrame g q i)
    (original_preferred_metric_frame_has_native_unit_length g q i).le

#print axioms original_actual_normalized_weight_coefficients_measurable_bounded
run_cmd Lean.logInfo "AGY30:ACTUAL_UNNORMALIZED_AND_NORMALIZED_PREFERRED_WEIGHT_DIFFERENTIAL_AND_NATIVE_SCALAR_LAPLACIAN_COEFFICIENTS_BOREL_AND_GLOBALLY_BOUNDED_NOT_PASS"
end ActualNormalizedWeightCoefficientValues

section ActualFirstJetMetricContraction

/-- The literal mixed first-order term in phi^(-1) Delta(phi*u),
with the original negative metric trace and its factor of two. -/
def scalarFirstJetMetricContraction (r : ℕ) (a : Fin 4 → ℝ) :
    CovariantSobolev.JetValue (n := 4) (r := r) 0 1 →L[ℝ]
      CovariantSobolev.JetValue (n := 4) (r := r) 0 0 := by
  let L : CovariantSobolev.JetValue (n := 4) (r := r) 0 1 →ₗ[ℝ]
      CovariantSobolev.JetValue (n := 4) (r := r) 0 0 := {
    toFun := fun v => WithLp.toLp 2 fun idx : (Fin 0 → Fin 4) × Fin r =>
      -2*(∑ i : Fin 4, a i*v ((fun _ => i),idx.2))
    map_add' := by
      intro v w
      apply PiLp.ext
      intro idx
      change -2*(∑ i : Fin 4, a i*(v ((fun _ => i),idx.2)+w ((fun _ => i),idx.2))) =
        -2*(∑ i : Fin 4, a i*v ((fun _ => i),idx.2)) + -2*(∑ i : Fin 4, a i*w ((fun _ => i),idx.2))
      simp only [mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro c v
      apply PiLp.ext
      intro idx
      change -2*(∑ i : Fin 4, a i*(c*v ((fun _ => i),idx.2))) =
        c*(-2*(∑ i : Fin 4, a i*v ((fun _ => i),idx.2)))
      simp_rw [show ∀ i : Fin 4, a i*(c*v ((fun _ => i),idx.2)) = c*(a i*v ((fun _ => i),idx.2)) by intro i;ring]
      rw [← Finset.mul_sum]
      ring }
  exact L.toContinuousLinearMap

theorem scalarFirstJetMetricContraction_value (r : ℕ) (a : Fin 4 → ℝ)
    (v : CovariantSobolev.JetValue (n := 4) (r := r) 0 1)
    (idx : (Fin 0 → Fin 4) × Fin r) :
    scalarFirstJetMetricContraction r a v idx =
      -2*(∑ i : Fin 4, a i*v ((fun _ => i),idx.2)) := rfl

def scalarFirstJetMetricContractionFamily (r : ℕ) :
    (Fin 4 → ℝ) →L[ℝ]
      (CovariantSobolev.JetValue (n := 4) (r := r) 0 1 →L[ℝ]
        CovariantSobolev.JetValue (n := 4) (r := r) 0 0) := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ]
      (CovariantSobolev.JetValue (n := 4) (r := r) 0 1 →L[ℝ]
        CovariantSobolev.JetValue (n := 4) (r := r) 0 0) := {
    toFun := scalarFirstJetMetricContraction r
    map_add' := by
      intro a b
      apply ContinuousLinearMap.ext
      intro v
      apply PiLp.ext
      intro idx
      change -2*(∑ i : Fin 4, (a i+b i)*v ((fun _ => i),idx.2)) =
        -2*(∑ i : Fin 4, a i*v ((fun _ => i),idx.2)) + -2*(∑ i : Fin 4, b i*v ((fun _ => i),idx.2))
      simp only [add_mul,Finset.sum_add_distrib,mul_add]
    map_smul' := by
      intro c a
      apply ContinuousLinearMap.ext
      intro v
      apply PiLp.ext
      intro idx
      change -2*(∑ i : Fin 4, (c*a i)*v ((fun _ => i),idx.2)) =
        c*(-2*(∑ i : Fin 4, a i*v ((fun _ => i),idx.2)))
      simp only [mul_assoc,← Finset.mul_sum]
      ring }
  exact L.toContinuousLinearMap

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 300000 in
theorem actual_bounded_first_jet_metric_contraction_L2_operator
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    (r : ℕ) (a : P → Fin 4 → ℝ) (ha : Measurable a)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ p, ‖a p‖ ≤ B) :
    ∃ T : Lp (CovariantSobolev.JetValue (n := 4) (r := r) 0 1) 2 μ →L[ℝ]
        Lp (CovariantSobolev.JetValue (n := 4) (r := r) 0 0) 2 μ,
      ‖T‖ ≤ ‖scalarFirstJetMetricContractionFamily r‖*B ∧
      ∀ u, (fun p => T u p) =ᵐ[μ] fun p => scalarFirstJetMetricContraction r (a p) (u p) := by
  let F := scalarFirstJetMetricContractionFamily r
  have hm : Measurable (fun p => F (a p)) := F.continuous.measurable.comp ha
  have hn (p : P) : ‖F (a p)‖ ≤ ‖F‖*B :=
    (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb p) (norm_nonneg _))
  exact bounded_real_operator_L2_multiplier μ (fun p => F (a p)) hm.aestronglyMeasurable
    (‖F‖*B) (mul_nonneg (norm_nonneg F) hB) hn

#print axioms actual_bounded_first_jet_metric_contraction_L2_operator
run_cmd Lean.logInfo "AGY30:ACTUAL_NEGATIVE_TWO_TIMES_NORMALIZED_WEIGHT_FIRST_JET_CONTRACTION_HAS_BOUNDED_L2_OPERATOR_FROM_SAME_COEFFICIENTS_NOT_PASS"
end ActualFirstJetMetricContraction

section OriginalWeightConjugatedReferenceDeltaOrbifold

set_option maxHeartbeats 600000 in
/-- The actual normalized reference expression preserves smoothness
and the full-axis orbifold values. Inverse-weight orbifold regularity
is supplied by the same positive full-axis lift lemma above. This does
not assert finite L2 norm or boundedness on a completion. -/
theorem same_original_raw_weight_conjugated_reference_delta_smooth_orbifold
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    ASDDomains.OrbifoldScalar S.bundle S.atlas (fun q => (S.weight q)⁻¹) →
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 T →
    let U := fun q => (S.weight q)⁻¹ •
      scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint
        (fun p => S.weight p • T p) q
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U ∧
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 U := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hInv T hT hTo
  have hprod := original_smooth_scalar_mul_tensor S.bundle S.adjoint S.weight hW.1.1 0 T hT
  have hprodo := original_orbifold_scalar_mul_tensor S.bundle S.atlas S.weight hW.2 0 T hTo
  obtain ⟨hΔ,hΔo⟩ := same_original_raw_literal_scalar_delta_orbifold S hS _ hprod hprodo
  have hinv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (S.weight q)⁻¹) :=
    hW.1.1.inv₀ (fun q => ne_of_gt (hW.1.2.1 q).1)
  exact ⟨original_smooth_scalar_mul_tensor S.bundle S.adjoint _ hinv 0 _ hΔ,
    original_orbifold_scalar_mul_tensor S.bundle S.atlas _ hInv 0 _ hΔo⟩

#print axioms same_original_raw_weight_conjugated_reference_delta_smooth_orbifold
run_cmd Lean.logInfo "AGY30:LITERAL_PHI_INVERSE_REFERENCE_DELTA_PHI_TIMES_T_HAS_SAME_NATIVE_SMOOTH_AND_FULL_AXIS_ORBIFOLD_VALUES_FROM_ORIGINAL_RAW_NOT_Y_MEMBERSHIP_OR_OPERATOR_BOUND_NOT_PASS"
end OriginalWeightConjugatedReferenceDeltaOrbifold

section OriginalAdjointScalarSecondJetNativeValue

set_option maxHeartbeats 600000 in
/-- The same original adjoint-valued second jet evaluated on global
smooth fields is precisely the literal native connection Hessian. -/
theorem original_adjoint_scalar_second_jet_native_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (X Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
    ∀ p : ASDGeometry.Complement G,
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 2 p ![X p,Y p] =
        D.val (fun q => D.val (fun z => T z 0) q (Y q)) p (X p)-
          D.val (fun z => T z 0) p (CovariantSobolev.leviCivitaFormula g Y X p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hT X Y hX hY p
  have h := AdjointHigherCovariantJets.iteratedCovariantJet_eq_smoothJetTensor_on E J g A D T hT
    2 Set.univ isOpen_univ ![X,Y]
    (by intro i;fin_cases i;exact hX.contMDiffOn;exact hY.contMDiffOn) p (Set.mem_univ p)
  rw [AdjointHigherCovariantJets.smoothJetTensor_full_value] at h
  change CovariantSobolev.iteratedCovariantJet ASDAdjoint.AdjointModel g D.val T 2 ![X,Y] p =
    CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 2 p (fun i : Fin 2 => ![X,Y] i p) at h
  have hslots : (fun i : Fin 2 => ![X,Y] i p) = ![X p,Y p] := by
    funext i
    fin_cases i <;> rfl
  rw [hslots] at h
  have hfirst (Z : Fin 1 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)) :
      CovariantSobolev.iteratedCovariantJet ASDAdjoint.AdjointModel g D.val T 1 Z =
        fun q => D.val (fun z => T z 0) q (Z 0 q) := by
    funext q
    simp [CovariantSobolev.iteratedCovariantJet,CovariantSobolev.covariantStep,CovariantSobolev.tensorRank]
    apply congrArg (fun σ : ASDAdjoint.Section E => D.val σ q (Z 0 q))
    funext z
    exact congrArg (T z) (Subsingleton.elim _ _)
  apply h.symm.trans
  change CovariantSobolev.covariantStep ASDAdjoint.AdjointModel g D.val 1
    (CovariantSobolev.iteratedCovariantJet ASDAdjoint.AdjointModel g D.val T 1) ![X,Y] p = _
  rw [CovariantSobolev.covariantStep]
  simp only [hfirst]
  simp [Fin.sum_univ_succ]

#print axioms original_adjoint_scalar_second_jet_native_value
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_ADJOINT_SCALAR_SECOND_NATIVE_JET_EQUALS_ACTUAL_CONNECTION_HESSIAN_ON_GLOBAL_SMOOTH_FIELDS_NOT_PASS"
end OriginalAdjointScalarSecondJetNativeValue

section OriginalScalarWeightSecondJetPointwiseProduct

set_option maxHeartbeats 900000 in
/-- The actual second jet of the weighted original scalar tensor has
both mixed first terms and the genuine scalar Hessian lower term.
All slots are the literal native tangent vectors at the same point. -/
theorem original_scalar_weight_second_jet_pointwise_product
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (φ : ASDGeometry.Complement G → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ),
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (p : ASDGeometry.Complement G) (v w : TangentSpace (𝓡 4) p),
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val (fun q => φ q • T q) 2 p ![v,w] =
        φ p • CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 2 p ![v,w]+
        mvfderiv (𝓡 4) φ p v • CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 p ![w]+
        mvfderiv (𝓡 4) φ p w • CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 p ![v]+
        originalRealScalarJet g φ hφ 2 p ![v,w] • T p 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro φ hφ T hT p v w
  obtain ⟨X,hX,hXv⟩ := original_global_smooth_vector_field_with_value p v
  obtain ⟨Y,hY,hYw⟩ := original_global_smooth_vector_field_with_value p w
  rw [← hXv,← hYw]
  have hprod := original_smooth_scalar_mul_tensor E J φ hφ 0 T hT
  rw [original_adjoint_scalar_second_jet_native_value E J g A D _ hprod X Y hX hY,
    original_adjoint_scalar_second_jet_native_value E J g A D T hT X Y hX hY,
    original_real_second_scalar_jet_eq_native_hessian g φ hφ X Y hX hY]
  have hfirst (b : Fin 1 → TangentSpace (𝓡 4) p) :
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 p b = D.val (fun z => T z 0) p (b 0) := by
    simp [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,CovariantSobolev.covariantStep,
      CovariantSobolev.tensorRank,FiberBundle.extend_apply_self]
    apply congrArg (fun σ : ASDAdjoint.Section E => D.val σ p (b 0))
    funext q
    exact congrArg (T q) (Subsingleton.elim _ _)
  rw [hfirst,hfirst]
  exact actual_native_second_scalar_weight_product_rule E J g A D φ hφ T hT X Y hY p

#print axioms original_scalar_weight_second_jet_pointwise_product
run_cmd Lean.logInfo "AGY30:EXACT_ORIGINAL_NATIVE_SECOND_JET_WEIGHT_PRODUCT_ON_ARBITRARY_TANGENT_SLOTS_WITH_BOTH_MIXED_TERMS_AND_SAME_REAL_HESSIAN_NOT_PASS"
end OriginalScalarWeightSecondJetPointwiseProduct

section OriginalScalarWeightNativeDeltaProduct

set_option maxHeartbeats 900000 in
/-- Taking the original negative trace of the exact second-jet
Leibniz formula gives the literal native weighted scalar formula. -/
theorem original_scalar_weight_native_delta_product
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (φ : ASDGeometry.Complement G → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ),
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ p : ASDGeometry.Complement G,
      scalarNativeDeltaCore E J g A D (fun q => φ q • T q) p 0 =
        φ p • scalarNativeDeltaCore E J g A D T p 0+
        (-2 : ℝ) • (∑ i : Fin 4, mvfderiv (𝓡 4) φ p (CovariantSobolev.metricFrame g p i) •
          CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 p ![CovariantSobolev.metricFrame g p i])+
        originalRealScalarLaplacian g φ hφ p • T p 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro φ hφ T hT p
  have hprod := original_smooth_scalar_mul_tensor E J φ hφ 0 T hT
  have htrace (U : ASDAdjoint.CovariantTensor E 0)
      (hU : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U) :
      scalarNativeDeltaCore E J g A D U p 0 =
        -(∑ i : Fin 4, CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val U 2 p
          ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p i]) := by
    change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g p)⁻¹ i j •
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val U 2 p
        ![CovariantSobolev.tangentFrame p i,CovariantSobolev.tangentFrame p j]) = _
    exact congrArg Neg.neg (original_scalar_second_jet_trace E J g A D U hU p).symm
  rw [htrace _ hprod,htrace T hT]
  simp_rw [original_scalar_weight_second_jet_pointwise_product E J g A D φ hφ T hT]
  simp only [originalRealScalarLaplacian,Finset.sum_add_distrib,← Finset.smul_sum,← Finset.sum_smul,
    smul_neg,neg_smul,neg_add,two_smul]
  abel

#print axioms original_scalar_weight_native_delta_product
run_cmd Lean.logInfo "AGY30:ORIGINAL_LITERAL_NATIVE_WEIGHTED_SCALAR_DELTA_HAS_NEGATIVE_TWO_MIXED_FIRST_TERM_AND_SAME_REAL_SCALAR_LAPLACIAN_TERM_NOT_PASS"
end OriginalScalarWeightNativeDeltaProduct

section OriginalScalarWeightConjugatedNativeDeltaProduct

set_option maxHeartbeats 600000 in
/-- The precise physical-realization conjugation is phi^(-1) Delta(phi*u).
Its native pointwise formula uses the same normalized coefficients. -/
theorem original_scalar_weight_conjugated_native_delta_product
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (φ : ASDGeometry.Complement G → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ),
    (∀ p, φ p ≠ 0) →
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ p : ASDGeometry.Complement G,
      (φ p)⁻¹ • scalarNativeDeltaCore E J g A D (fun q => φ q • T q) p 0 =
        scalarNativeDeltaCore E J g A D T p 0+
        (-2 : ℝ) • (∑ i : Fin 4, ((φ p)⁻¹*mvfderiv (𝓡 4) φ p (CovariantSobolev.metricFrame g p i)) •
          CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 p ![CovariantSobolev.metricFrame g p i])+
        ((φ p)⁻¹*originalRealScalarLaplacian g φ hφ p) • T p 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro φ hφ hn T hT p
  rw [original_scalar_weight_native_delta_product E J g A D φ hφ T hT,smul_add,smul_add]
  have hfirst : (φ p)⁻¹ • ((-2 : ℝ) • (∑ i : Fin 4,
        mvfderiv (𝓡 4) φ p (CovariantSobolev.metricFrame g p i) •
          CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 p ![CovariantSobolev.metricFrame g p i])) =
      (-2 : ℝ) • (∑ i : Fin 4, ((φ p)⁻¹*mvfderiv (𝓡 4) φ p (CovariantSobolev.metricFrame g p i)) •
          CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 p ![CovariantSobolev.metricFrame g p i]) := by
    rw [smul_comm,Finset.smul_sum]
    simp only [smul_smul]
  rw [hfirst]
  simp only [smul_smul,inv_mul_cancel₀ (hn p),one_smul]

#print axioms original_scalar_weight_conjugated_native_delta_product
run_cmd Lean.logInfo "AGY30:EXACT_ORIGINAL_PHYSICAL_CONJUGATION_PHI_INVERSE_DELTA_PHI_U_EQUALS_REFERENCE_DELTA_MINUS_TWO_NORMALIZED_FIRST_TERM_PLUS_NORMALIZED_REAL_LAPLACIAN_TERM_NOT_PASS"
end OriginalScalarWeightConjugatedNativeDeltaProduct

section OriginalWeightConjugatedDeltaCoefficientIdentity

set_option maxHeartbeats 900000 in
/-- The literal normalized native formula has exactly the original
zeroth readout, negative second-jet trace, mixed first-jet contraction,
and real scalar Laplacian multiplier. This identifies values before
the ambient L2 assembly or original-Y closed-range argument. -/
theorem original_weight_conjugated_delta_coefficient_identity
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (φ : ASDGeometry.Complement G → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ),
    (∀ p, φ p ≠ 0) →
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ p : ASDGeometry.Complement G,
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1)
        (fun q => (φ q)⁻¹ • scalarNativeDeltaCore E J g A D (fun z => φ z • T z) q) 0 p =
      scalarSecondJetTrace ASDDomains.coefficientDimension
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) T 2 p)+
      scalarFirstJetMetricContraction ASDDomains.coefficientDimension
        (fun i => (φ p)⁻¹*mvfderiv (𝓡 4) φ p (CovariantSobolev.metricFrame g p i))
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) T 1 p)+
      ((φ p)⁻¹*originalRealScalarLaplacian g φ hφ p) •
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) T 0 p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro φ hφ hn T hT p
  have ht : scalarSecondJetTrace ASDDomains.coefficientDimension
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) T 2 p) =
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1)
        (scalarNativeDeltaCore E J g A D T) 0 p := by
    rw [original_zero_weighted_jet_eq_weighted_tensor]
    exact original_scalar_delta_core_trace_readout E J g A D T hT p
  rw [ht]
  apply PiLp.ext
  intro idx
  let C : ASDAdjoint.Fiber E p →L[ℝ] ℝ :=
    (EuclideanSpace.proj idx.2).comp
      (CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel p ASDDomains.coefficientBasis).toContinuousLinearMap
  have h0 (U : ASDAdjoint.CovariantTensor E 0) :
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) U 0 p idx = C (U p 0) := by
    simp only [CovariantSobolev.weightedJet,CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,
      CovariantSobolev.tensorRank,PiLp.toLp_apply,one_mul,FiberBundle.extend_apply_self]
    rw [show (fun i : Fin 0 => CovariantSobolev.metricFrame g p (idx.1 i)) = 0 from Subsingleton.elim _ _]
    rfl
  have h1 (i : Fin 4) :
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) T 1 p ((fun _ => i),idx.2) =
      C (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 p ![CovariantSobolev.metricFrame g p i]) := by
    change 1*CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis p
      (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 p (fun _ => CovariantSobolev.metricFrame g p i)) idx.2 = _
    rw [one_mul]
    have he : (fun _ : Fin 1 => CovariantSobolev.metricFrame g p i) = ![CovariantSobolev.metricFrame g p i] := by
      funext j
      fin_cases j
      rfl
    change C (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 p
      (fun _ => CovariantSobolev.metricFrame g p i)) = _
    exact congrArg (fun v : Fin 1 → TangentSpace (𝓡 4) p =>
      C (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 p v)) he
  let b := fun i : Fin 4 => (φ p)⁻¹*mvfderiv (𝓡 4) φ p (CovariantSobolev.metricFrame g p i)
  let c := (φ p)⁻¹*originalRealScalarLaplacian g φ hφ p
  have hsum : (∑ i : Fin 4, b i*C (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 p
      ![CovariantSobolev.metricFrame g p i])) =
      ∑ i : Fin 4, b i*CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) T 1 p ((fun _ => i),idx.2) :=
    Finset.sum_congr rfl (fun i hi => congrArg (fun z => b i*z) (h1 i).symm)
  have hr : C (scalarNativeDeltaCore E J g A D T p 0)+
      (-2*(∑ i : Fin 4, b i*C (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 p
        ![CovariantSobolev.metricFrame g p i])))+c*C (T p 0) =
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1)
        (scalarNativeDeltaCore E J g A D T) 0 p idx+
      (-2*(∑ i : Fin 4, b i*CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) T 1 p ((fun _ => i),idx.2)))+
      c*CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) T 0 p idx :=
    congrArg₂ (fun u v : ℝ => u+v)
      (congrArg₂ (fun u v : ℝ => u+(-2*v)) (h0 (scalarNativeDeltaCore E J g A D T)).symm hsum)
      (congrArg (fun v => c*v) (h0 T).symm)
  have h := congrArg C (original_scalar_weight_conjugated_native_delta_product E J g A D φ hφ hn T hT p)
  simp only [map_add,map_smul,map_sum,smul_eq_mul] at h
  have hstart := h0 (fun q => (φ q)⁻¹ • scalarNativeDeltaCore E J g A D (fun z => φ z • T z) q)
  simp only [ContinuousMultilinearMap.smul_apply,map_smul,smul_eq_mul] at hstart
  simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,scalarFirstJetMetricContraction_value,b,c]
    using hstart.trans (h.trans hr)

#print axioms original_weight_conjugated_delta_coefficient_identity
run_cmd Lean.logInfo "AGY30:LITERAL_NORMALIZED_NATIVE_REFERENCE_DELTA_HAS_EXACT_ORIGINAL_JET_COORDINATE_TRACE_FIRST_CONTRACTION_AND_SCALAR_COEFFICIENT_VALUES_NOT_PASS"
end OriginalWeightConjugatedDeltaCoefficientIdentity

section OriginalWeightConjugatedReferenceDeltaAmbientAssembly

set_option maxHeartbeats 900000 in
/-- The actual normalized coefficients assemble a bounded ambient L2
operator on the SAME supplied original scalar H2 carrier. Its value on
each original core is the literal normalized native reference Delta.
Membership in the supplied original target Y is a separate next step. -/
theorem original_reference_weight_conjugated_delta_ambient_from_actual_coefficients
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (hμ : ASDGeometry.MetricVolumeCondition G g μ)
      (φ : ASDGeometry.Complement G → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ),
      (∀ p, φ p ≠ 0) →
    let b := fun p => fun i : Fin 4 => (φ p)⁻¹*mvfderiv (𝓡 4) φ p (CovariantSobolev.metricFrame g p i);
    let c := fun p => (φ p)⁻¹*originalRealScalarLaplacian g φ hφ p;
      Measurable b → Measurable c →
      (∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ (∀ p, ‖b p‖ ≤ B) ∧ ∀ p, ‖c p‖ ≤ C) →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (enc : X ≃ₜ ASDDomains.Sobolev E J atlas g μ A D 0 2)
      (read : X → ASDAdjoint.CovariantTensor E 0),
      (∀ x, ASDDomains.PhysicalRealization E J atlas g μ A D 0 2 φ (enc x) (read x)) →
      (∀ x y (a : ℝ), read (x+a•y) = read x+a•read y) →
    ∃ N : X →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0) 2 μ,
      ∀ t : ASDDomains.OrbifoldCore E J atlas g μ A D 0 2,
        (fun p => N (enc.symm (ASDDomains.ofCore E J atlas g μ A D 0 2 t)) p) =ᵐ[μ]
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1)
            (fun q => (φ q)⁻¹ • scalarNativeDeltaCore E J g A D (fun z => φ z • t.val.val z) q) 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ν omega atlas g μ A D hμ φ hφ hn b c hb hc hbd X _ _ enc read hPhys hlin
  obtain ⟨B,C,hB,hC,hBb,hCb⟩ := hbd
  obtain ⟨F,hFi,hFval,hFrange,hFclosed⟩ := original_carrier_full_jet_clm E J atlas g μ A D hμ
    0 2 φ hn X enc read hPhys hlin
  let j0 : Fin (2+1) := 0
  let j1 : Fin (2+1) := 1
  let j2 : Fin (2+1) := 2
  let Z0 := originalJetComponent μ F j0
  let Z1 := originalJetComponent μ F j1
  let Z2 := originalJetComponent μ F j2
  let tr := scalarSecondJetTrace ASDDomains.coefficientDimension
  obtain ⟨R,hRnorm,hRval⟩ := actual_bounded_first_jet_metric_contraction_L2_operator μ
    ASDDomains.coefficientDimension b hb B hB hBb
  obtain ⟨M,hMnorm,hMval⟩ := bounded_real_scalar_L2_multiplier μ
    (F := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0) c hc C hC hCb
  let N := (tr.compLpL 2 μ).comp Z2 + R.comp Z1 + M.comp Z0
  refine ⟨N,?_⟩
  intro t
  let x := enc.symm (ASDDomains.ofCore E J atlas g μ A D 0 2 t)
  have hcore (j : Fin (2+1)) :
      (fun p => originalJetComponent μ F j x p) =ᵐ[μ]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
          (fun _ => 1) t.val.val j.val := by
    have he : originalJetComponent μ F j x = (t.val.property.2 j).toLp
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
          (fun _ => 1) t.val.val j.val) := by
      rw [originalJetComponent_value,hFval]
      change (enc (enc.symm _)).val j = _
      rw [enc.apply_symm_apply]
      rfl
    exact he.symm ▸ (t.val.property.2 j).coeFn_toLp
  filter_upwards [tr.coeFn_compLpL (Z2 x),hRval (Z1 x),hMval (Z0 x),hcore j0,hcore j1,hcore j2,
    Lp.coeFn_add (tr.compLpL 2 μ (Z2 x)) (R (Z1 x)),
    Lp.coeFn_add (tr.compLpL 2 μ (Z2 x)+R (Z1 x)) (M (Z0 x))]
    with p htr hr hm h0 h1 h2 hadd1 hadd2
  change (tr.compLpL 2 μ (Z2 x)+R (Z1 x)+M (Z0 x)) p = _
  change (tr.compLpL 2 μ (Z2 x)+R (Z1 x)+M (Z0 x)) p =
    (tr.compLpL 2 μ (Z2 x)+R (Z1 x)) p+M (Z0 x) p at hadd2
  change (tr.compLpL 2 μ (Z2 x)+R (Z1 x)) p =
    tr.compLpL 2 μ (Z2 x) p+R (Z1 x) p at hadd1
  rw [hadd2,hadd1,htr,hr,hm,h0,h1,h2]
  exact (original_weight_conjugated_delta_coefficient_identity E J g A D φ hφ hn t.val.val t.val.property.1 p).symm

#print axioms original_reference_weight_conjugated_delta_ambient_from_actual_coefficients
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_H2_CARRIER_HAS_BOUNDED_AMBIENT_L2_WEIGHT_CONJUGATED_REFERENCE_DELTA_WITH_LITERAL_CORE_VALUES_ORIGINAL_Y_RANGE_PENDING_NOT_PASS"
end OriginalWeightConjugatedReferenceDeltaAmbientAssembly

section SameOriginalRawActualWeightCoefficientSupply

set_option maxHeartbeats 900000 in
/-- All original normalized reference weight coefficients are supplied
from the actual Raw geometry, weight, same positive full-axis lifts,
and the original Borel transitions. No derivative bound is assumed. -/
theorem same_original_raw_supplies_actual_normalized_weight_coefficients
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    (∀ a : ASDGeometry.Complement S.completion,
      @Measurable (ASDGeometry.Complement S.completion) (Model 4 →L[ℝ] Model 4) (borel _) (borel _)
        (fun q => ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).symmL ℝ q))) →
    (∀ s : Completion.Surface disk, ∃ F : Model 4 → ℝ,
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        F z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      (∀ (k : ℤ) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        F (ASDAdjoint.deckCoordinates ν k z) = F z) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < F z)) →
    ∀ (region : Bool → Set (ASDGeometry.Complement S.completion)),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
    let a := fun q => fun i : Fin 4 => mvfderiv (𝓡 4) S.weight q (CovariantSobolev.metricFrame S.metricData.metric q i)
    let b := fun q => fun i : Fin 4 => (S.weight q)⁻¹*a q i
    let c := fun q => (S.weight q)⁻¹*originalRealScalarLaplacian S.metricData.metric S.weight hW.1.1 q
    ∃ B : ℝ, 0 < B ∧ Measurable a ∧ Measurable b ∧ Measurable c ∧
      (∀ q, ‖a q‖ ≤ B) ∧ (∀ q, ‖b q‖ ≤ B) ∧ (∀ q, ‖c q‖ ≤ 4*B) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.completion.ambientSecondCountable
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro hframe hF region hopen hread
  obtain ⟨B,hB,hbound⟩ := same_original_raw_weight_has_global_native_first_second_coefficients
    S hS hW hF region hopen hread
  exact ⟨B,hB,original_actual_normalized_weight_coefficients_measurable_bounded
    S.metricData.metric hframe S.weight hW.1.1 hW.1.2.1 B hB.le hbound⟩

#print axioms same_original_raw_supplies_actual_normalized_weight_coefficients
run_cmd Lean.logInfo "AGY30:ORIGINAL_RAW_GEOMETRY_AND_SAME_FULL_AXIS_WEIGHT_LIFTS_SUPPLY_ALL_ACTUAL_NORMALIZED_REFERENCE_WEIGHT_COEFFICIENTS_BOREL_AND_GLOBALLY_BOUNDED_NO_NEW_ESTIMATE_INPUT_NOT_PASS"
end SameOriginalRawActualWeightCoefficientSupply

section OriginalWeightConjugatedReferenceDeltaCoreMembership

set_option maxHeartbeats 600000 in
/-- Once the actual ambient L2 estimate is supplied, the already proved
full-axis values put the SAME normalized expression in the original
order-zero core. No surjectivity of an arbitrary coefficient readout
or replacement target space is used. -/
theorem same_original_raw_weight_conjugated_reference_delta_core_of_memLp
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ASDDomains.OrbifoldScalar S.bundle S.atlas (fun q => (S.weight q)⁻¹) →
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 T →
    let U := fun q => (S.weight q)⁻¹ •
      scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint
        (fun p => S.weight p • T p) q
    MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) U 0) 2 S.measure →
    ∃ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 0, b.val.val = U := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro hInv T hT hTo U hmem
  obtain ⟨hs,ho⟩ := same_original_raw_weight_conjugated_reference_delta_smooth_orbifold S hS hW hInv T hT hTo
  refine ⟨⟨⟨U,hs,?_⟩,ho⟩,rfl⟩
  intro j
  have hj : j = 0 := Fin.ext (by have h := j.isLt;omega)
  subst j
  exact hmem

/-- A bounded map whose actual dense core lands in the original closed
readout range lifts through the existing left inverse. -/
theorem original_closed_readout_range_lift_from_dense_core
    {X : Type u} {Y : Type v} {Z : Type*} {C : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (R : Y →L[ℝ] Z) (W : Z →L[ℝ] Y)
    (hW : W.comp R = ContinuousLinearMap.id ℝ Y) (hclosed : IsClosed (Set.range R))
    (N : X →L[ℝ] Z) (core : C → X) (hd : DenseRange core)
    (hc : ∀ c, N (core c) ∈ Set.range R) :
    ∃ L : X →L[ℝ] Y, L = W.comp N ∧ R.comp L = N := by
  have hN (x : X) : N x ∈ Set.range R := by
    have hset : IsClosed {x : X | N x ∈ Set.range R} := hclosed.preimage N.continuous
    apply closure_minimal (s := Set.range core) ?_ hset (hd x)
    rintro y ⟨c,rfl⟩
    exact hc c
  refine ⟨W.comp N,rfl,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y,hy⟩ := hN x
  change R (W (N x)) = N x
  rw [← hy]
  exact congrArg R (DFunLike.congr_fun hW y)

#print axioms same_original_raw_weight_conjugated_reference_delta_core_of_memLp
#print axioms original_closed_readout_range_lift_from_dense_core
run_cmd Lean.logInfo "AGY30:LITERAL_NORMALIZED_REFERENCE_DELTA_FINITE_L2_AND_FULL_AXIS_VALUES_GIVE_SAME_ORIGINAL_ZERO_CORE_AND_DENSE_CORE_CLOSED_RANGE_LIFT_NOT_PASS"
end OriginalWeightConjugatedReferenceDeltaCoreMembership

section SameOriginalRawConjugatedReferenceScalarTarget

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
/-- Original Raw data supply a bounded normalized reference scalar
operator into the SAME original Y, with its literal values on every
original scalar H2 core. Global coefficient bounds, finite L2 core
membership, and the closed coefficient range are proved above. -/
theorem same_original_raw_weight_conjugated_reference_delta_into_original_target
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    (∀ a : ASDGeometry.Complement S.completion,
      @Measurable (ASDGeometry.Complement S.completion) (Model 4 →L[ℝ] Model 4) (borel _) (borel _)
        (fun q => ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).symmL ℝ q))) →
    (∀ s : Completion.Surface disk, ∃ F : Model 4 → ℝ,
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        F z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      (∀ (k : ℤ) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        F (ASDAdjoint.deckCoordinates ν k z) = F z) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < F z)) →
    ∀ (region : Bool → Set (ASDGeometry.Complement S.completion)),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
    ∀ (X Y : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (encX : X ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 2)
      (encY : Y ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 0)
      (readX : X → ASDAdjoint.CovariantTensor S.bundle 0)
      (readY : Y → ASDAdjoint.CovariantTensor S.bundle 0),
      (∀ x, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 2 S.weight (encX x) (readX x)) →
      (∀ y, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 0 S.weight (encY y) (readY y)) →
      (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
      (∀ x y (c : ℝ), readY (x+c•y) = readY x+c•readY y) →
    ∃ N0 : X →L[ℝ] Y,
      ∀ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 2,
        ∃ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 0 0,
          b.val.val = (fun q => (S.weight q)⁻¹ •
            scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint
              (fun z => S.weight z • a.val.val z) q) ∧
          N0 (encX.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 0 2 a)) =
            encY.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 0 0 b) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro hframe hF region hopen hread X Y _ _ _ _ _ encX encY readX readY hPhysX hPhysY hlinX hlinY
  have hn : ∀ p, S.weight p ≠ 0 := fun p => ne_of_gt (hW.1.2.1 p).1
  obtain ⟨B,hB,ha,hb,hc,hBa,hBb,hCb⟩ :=
    same_original_raw_supplies_actual_normalized_weight_coefficients S hS hW hframe hF region hopen hread
  obtain ⟨N,hNcore⟩ := original_reference_weight_conjugated_delta_ambient_from_actual_coefficients
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume
    S.weight hW.1.1 hn hb hc ⟨B,4*B,hB.le,mul_nonneg (by norm_num) hB.le,hBb,hCb⟩
    X encX readX hPhysX hlinX
  have hInv := same_full_positive_lift_supplies_the_same_inverse_weight S hF
  obtain ⟨Z,W,dual,hZi,hZclosed,hZval,hWleft,hdual,hWnorm⟩ :=
    original_zero_order_carrier_has_coefficient_dual S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint hS.volume 0 S.weight hn Y encY readY hPhysY hlinY
  let core := fun a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 2 =>
    encX.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 2 a)
  have hcore (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 2) :
      ∃ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 0,
        b.val.val = (fun q => (S.weight q)⁻¹ •
          scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint
            (fun z => S.weight z • a.val.val z) q) ∧
        N (core a) = Z (encY.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 0 b)) := by
    have hmem := (memLp_congr_ae (hNcore a)).mp (Lp.memLp (N (core a)))
    obtain ⟨b,hb⟩ := same_original_raw_weight_conjugated_reference_delta_core_of_memLp
      S hS hW hInv a.val.val a.val.property.1 a.property hmem
    refine ⟨b,hb,?_⟩
    have hbcoef : (fun p => Z (encY.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 0 b)) p) =ᵐ[S.measure]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0 := by
      rw [hZval,encY.apply_symm_apply]
      change (fun p => ((b.val.property.2 (0 : Fin 1)).toLp
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0)) p) =ᵐ[S.measure] _
      exact (b.val.property.2 (0 : Fin 1)).coeFn_toLp
    rw [hb] at hbcoef
    exact Lp.ext ((hNcore a).trans hbcoef.symm)
  have hd : DenseRange core := original_core_dense_in_carrier S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 0 2 X encX
  obtain ⟨N0,hN0def,hN0⟩ := original_closed_readout_range_lift_from_dense_core Z W hWleft hZclosed N core hd
    (fun a => by obtain ⟨b,hb,he⟩ := hcore a;exact ⟨_,he.symm⟩)
  refine ⟨N0,?_⟩
  intro a
  obtain ⟨b,hb,he⟩ := hcore a
  refine ⟨b,hb,hZi ?_⟩
  exact (DFunLike.congr_fun hN0 (core a)).trans he

#print axioms same_original_raw_weight_conjugated_reference_delta_into_original_target
run_cmd Lean.logInfo "AGY30:ORIGINAL_RAW_AND_FIXED_FULL_AXIS_WEIGHT_SUPPLY_BOUNDED_NORMALIZED_REFERENCE_DELTA_INTO_SAME_ORIGINAL_Y_WITH_LITERAL_ORIGINAL_CORE_VALUES_NOT_AC_OR_FREDHOLM_OR_WHOLE_PASS"
end SameOriginalRawConjugatedReferenceScalarTarget

end KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
