import KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalAtlasCutBoxesHaveTheirActualSignedReparametrizedFaces
import KnotHolonomy.ProofExecution20261113.OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues
import KnotHolonomy.ProofExecution20261113.OriginalWeightedAxisIntegralsKeepTheirActualOrientedChartValues
import KnotHolonomy.ProofExecution20261113.CompletionGeometryAssembly
import KnotHolonomy.ProofExecution20261113.CompletionNativeNormalOrientation

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle Topology
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace Manifold Matrix.Norms.Elementwise ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalAtlasCutBoxesHaveTheirActualSignedReparametrizedFaces
open KnotHolonomy.ProofExecution20261113.OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues
open KnotHolonomy.ProofExecution20261113.OriginalWeightedAxisIntegralsKeepTheirActualOrientedChartValues

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedSeamFacesCancelWithTheirActualChartSigns
universe u v

/-- The same outward radial collar parameter on both actual completed ends.
The analytic global signed time still uses ASDGeometry.endTimeSign. -/
def ambientNativeSeam {knot : Representative} (disk : ImmersedDisk knot) (e : Bool) :
    UnitS3 × Completion.SeamTime disk → Completion.Ambient disk :=
  if e then Completion.outerSeam disk else Completion.innerSeam disk

def sourceNativeSeam {knot : Representative} (disk : ImmersedDisk knot) (e : Bool) :
    Circle × Completion.SeamTime disk → Completion.Surface disk :=
  if e then Completion.outerSurfaceSeam disk else Completion.innerSurfaceSeam disk

theorem actual_ordered_source_is_the_same_ambient_seam {knot : Representative}
    (disk : ImmersedDisk knot) (e : Bool) (z : Circle) (t : Completion.SeamTime disk) :
    Completion.surfaceMap disk (sourceNativeSeam disk e (z,t)) =
      ambientNativeSeam disk e (ASDGeometry.endKnot (K:=knot) e z,t) := by
  by_cases h : (t : ℝ) ≤ 0
  · cases e
    · simp only [sourceNativeSeam, ambientNativeSeam, Bool.false_eq_true, ite_false,
        ASDGeometry.endKnot, Completion.innerSurfaceSeam, Completion.innerSeam, dite_eq_left h,
        Completion.surfaceMap_core]
      exact congrArg (Completion.ambientCore disk)
        (globalProperTransform_inner_collar disk (z,Completion.compactSeamTime disk t h))
    · simp only [sourceNativeSeam, ambientNativeSeam, ite_true,
        ASDGeometry.endKnot, Completion.outerSurfaceSeam, Completion.outerSeam, dite_eq_left h,
        Completion.surfaceMap_core]
      exact congrArg (Completion.ambientCore disk)
        (globalProperTransform_outer_collar disk (z,Completion.compactSeamTime disk t h))
  · cases e <;>
    simp only [sourceNativeSeam, ambientNativeSeam, Bool.false_eq_true, ite_false,
      ite_true, ASDGeometry.endKnot, Completion.innerSurfaceSeam, Completion.innerSeam,
      Completion.outerSurfaceSeam, Completion.outerSeam, dite_eq_right h,
      Completion.surfaceMap_outerEnd, Completion.surfaceMap_innerEnd]

theorem actual_ambient_seam_is_open_immersion {knot : Representative} {disk : ImmersedDisk knot}
    (G : Completion.Geometry disk) (e : Bool) :
    letI := G.ambientCharts
    IsOpenEmbedding (ambientNativeSeam disk e) ∧
      IsImmersion Completion.ambientEndModel (𝓡 4) ∞ (ambientNativeSeam disk e) := by
  cases e
  · exact ⟨G.innerSeam_openEmbedding,G.innerSeam_immersion⟩
  · exact ⟨G.outerSeam_openEmbedding,G.outerSeam_immersion⟩

theorem actual_source_seam_is_open_immersion {knot : Representative} {disk : ImmersedDisk knot}
    (G : Completion.Geometry disk) (e : Bool) :
    letI := G.surfaceCharts
    IsOpenEmbedding (sourceNativeSeam disk e) ∧
      IsImmersion Completion.surfaceEndModel (𝓡 2) ∞ (sourceNativeSeam disk e) := by
  cases e
  · exact ⟨G.innerSurfaceSeam_openEmbedding,G.innerSurfaceSeam_immersion⟩
  · exact ⟨G.outerSurfaceSeam_openEmbedding,G.outerSurfaceSeam_immersion⟩

def actualSeamZero {knot : Representative} (disk : ImmersedDisk knot) :
    Completion.SeamTime disk :=
  ⟨0, by
    change -globalCollarWidth disk < 0
    linarith [(globalCollarWidth_properties disk).1]⟩

/-- Actual tangent coordinate transition, with the target source restriction
retained before differentiating. -/
def nativeChartOverlap {n : ℕ} {Y : Type u} [TopologicalSpace Y] [ChartedSpace (Model n) Y]
    (a b : Y) : Set (Model n) :=
  (chartAt (Model n) a).target ∩
    (chartAt (Model n) a).symm ⁻¹' (chartAt (Model n) b).source

def nativeTangentialTransition {n : ℕ} {Y : Type u} [TopologicalSpace Y] [ChartedSpace (Model n) Y]
    (a b : Y) : Model n → Model n :=
  (chartAt (Model n) b) ∘ (chartAt (Model n) a).symm

section NativeChart
variable {n : ℕ} {Y : Type u} [TopologicalSpace Y] [ChartedSpace (Model n) Y]
  [IsManifold (𝓡 n) ∞ Y]

omit [IsManifold (𝓡 n) ∞ Y] in
private theorem native_chart_overlap_open (a b : Y) :
    IsOpen (nativeChartOverlap (n:=n) a b) := by
  exact (chartAt (Model n) a).symm.continuousOn.isOpen_inter_preimage
    (chartAt (Model n) a).open_target (chartAt (Model n) b).open_source

omit [IsManifold (𝓡 n) ∞ Y] in
private theorem native_transition_recovers_same_point (a b : Y) :
    EqOn ((chartAt (Model n) b).symm ∘ nativeTangentialTransition (n:=n) a b)
      (chartAt (Model n) a).symm (nativeChartOverlap (n:=n) a b) := by
  intro x hx
  exact (chartAt (Model n) b).left_inv hx.2

omit [IsManifold (𝓡 n) ∞ Y] in
private theorem native_transition_maps (a b : Y) :
    MapsTo (nativeTangentialTransition (n:=n) a b) (nativeChartOverlap (n:=n) a b) (nativeChartOverlap (n:=n) b a) := by
  intro x hx
  refine ⟨(chartAt (Model n) b).map_source hx.2,?_⟩
  change (chartAt (Model n) b).symm (nativeTangentialTransition (n:=n) a b x) ∈ (chartAt (Model n) a).source
  have hh := native_transition_recovers_same_point (n:=n) a b hx
  change (chartAt (Model n) b).symm (nativeTangentialTransition (n:=n) a b x) = (chartAt (Model n) a).symm x at hh
  rw [hh]
  exact (chartAt (Model n) a).map_target hx.1

omit [IsManifold (𝓡 n) ∞ Y] in
private theorem native_reverse_transition (a b : Y) :
    EqOn (nativeTangentialTransition (n:=n) b a ∘ nativeTangentialTransition (n:=n) a b)
      (id : Model n → Model n) (nativeChartOverlap (n:=n) a b) := by
  intro x hx
  change (chartAt (Model n) a) ((chartAt (Model n) b).symm (nativeTangentialTransition (n:=n) a b x)) = x
  have hh := native_transition_recovers_same_point (n:=n) a b hx
  change (chartAt (Model n) b).symm (nativeTangentialTransition (n:=n) a b x) = (chartAt (Model n) a).symm x at hh
  rw [hh]
  exact (chartAt (Model n) a).right_inv hx.1

omit [IsManifold (𝓡 n) ∞ Y] in
private theorem native_transition_inj (a b : Y) :
    InjOn (nativeTangentialTransition (n:=n) a b) (nativeChartOverlap (n:=n) a b) := by
  intro x hx y hy hxy
  have h := congrArg (nativeTangentialTransition (n:=n) b a) hxy
  exact (native_reverse_transition (n:=n) a b hx).symm.trans (h.trans (native_reverse_transition (n:=n) a b hy))

private theorem native_transition_smooth (a b : Y) :
    ContDiffOn ℝ ∞ (nativeTangentialTransition (n:=n) a b) (nativeChartOverlap (n:=n) a b) := by
  simpa [nativeTangentialTransition,nativeChartOverlap,extChartAt,OpenPartialHomeomorph.extend,
    modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_def] using
    (contDiffOn_ext_coord_change (I := 𝓡 n) (n := ∞) b a)

private theorem native_transition_differentiable (a b : Y) (x : Model n)
    (hx : x ∈ nativeChartOverlap (n:=n) a b) : DifferentiableAt ℝ (nativeTangentialTransition (n:=n) a b) x :=
  ((native_transition_smooth (n:=n) a b).contDiffAt ((native_chart_overlap_open (n:=n) a b).mem_nhds hx)).differentiableAt (by simp)

private theorem actual_tangential_transition_jacobian_ne_zero (a b : Y) (x : Model n)
    (hx : x ∈ nativeChartOverlap (n:=n) a b) :
    LinearMap.det (fderiv ℝ (nativeTangentialTransition (n:=n) a b) x).toLinearMap ≠ 0 := by
  let Q := nativeTangentialTransition (n:=n) a b
  let R := nativeTangentialTransition (n:=n) b a
  have e : R ∘ Q =ᶠ[𝓝 x] (id : Model n → Model n) := by
    filter_upwards [(native_chart_overlap_open (n:=n) a b).mem_nhds hx] with y hy
    exact native_reverse_transition (n:=n) a b hy
  have hF := (native_transition_differentiable a b x hx).hasFDerivAt
  have hG := (native_transition_differentiable b a (Q x) (native_transition_maps (n:=n) a b hx)).hasFDerivAt
  have h := (hG.comp x hF).fderiv
  rw [e.fderiv_eq,fderiv_id] at h
  have hd := congrArg (fun f : Model n →L[ℝ] Model n => LinearMap.det f.toLinearMap) h.symm
  intro hz
  change LinearMap.det (fderiv ℝ Q x).toLinearMap = 0 at hz
  change LinearMap.det ((fderiv ℝ R (Q x)).toLinearMap.comp (fderiv ℝ Q x).toLinearMap) =
    LinearMap.det (LinearMap.id : Model n →ₗ[ℝ] Model n) at hd
  rw [LinearMap.det_comp,LinearMap.det_id,hz,mul_zero] at hd
  exact zero_ne_one hd

end NativeChart


open private seamSampleTime native_seam_chart_apply
    outer_sample_chart_covers_full_time inner_sample_chart_covers_full_time
    outer_actual_transition_formula inner_actual_transition_formula
    outer_seam_jacobian_at inner_seam_jacobian_at from
  KnotHolonomy.ProofExecution20261113.CompletionAmbientOrientation
open private outerSeamChart_on_seam innerSeamChart_on_seam
    outerSeamTransition_det_time_independent innerSeamTransition_det_time_independent
    outerSeamTransition_eventually innerSeamTransition_eventually from
  KnotHolonomy.ProofExecution20261113.CompletionSourceOrientation

abbrev packAmbient := CompletionAmbientSmoothAtlas.productToModel4
abbrev packSource := CompletionSourceSmoothAtlas.productToModel2

/-- The original B79 chart, not an unrelated chart of the same dimension. -/
noncomputable def ambientNativeChart {knot : Representative} (disk : ImmersedDisk knot) (e : Bool)
    (a : UnitS3) : OpenPartialHomeomorph (Completion.Ambient disk) (Model 4) :=
  if e then CompletionAmbientSmoothAtlas.outerSeamChart disk (a,seamSampleTime disk)
  else CompletionAmbientSmoothAtlas.innerSeamChart disk (a,seamSampleTime disk)

/-- The original B89 chart on the unchanged source component. -/
noncomputable def sourceNativeChart {knot : Representative} (disk : ImmersedDisk knot) (e : Bool)
    (a : Circle) : OpenPartialHomeomorph (Completion.Surface disk) (Model 2) :=
  if e then CompletionSourceSmoothAtlas.outerSourceSeamChart disk (a,seamSampleTime disk)
  else CompletionSourceSmoothAtlas.innerSourceSeamChart disk (a,seamSampleTime disk)

def ambientFaceInsert (x : Model 3) : Model 4 := packAmbient (x,0)
def sourceFaceInsert (x : Model 1) : Model 2 := packSource (x,0)

private theorem actual_ambient_b79_maximal {knot : Representative} (disk : ImmersedDisk knot)
    (e : Bool) (a : UnitS3) :
    let G := CompletionGeometryAssembly.geometryData disk
    letI := G.ambientCharts
    letI := G.ambientManifold
    ambientNativeChart disk e a ∈ IsManifold.maximalAtlas (𝓡 4) ∞ (Completion.Ambient disk) := by
  cases e
  · exact (CompletionAmbientSmoothAtlas.ambientSmoothAtlasData disk).inner_charts _
  · exact (CompletionAmbientSmoothAtlas.ambientSmoothAtlasData disk).outer_charts _

private theorem actual_source_b89_maximal {knot : Representative} (disk : ImmersedDisk knot)
    (e : Bool) (a : Circle) :
    let G := CompletionGeometryAssembly.geometryData disk
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    sourceNativeChart disk e a ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Completion.Surface disk) := by
  cases e
  · exact (CompletionSourceSmoothAtlas.surfaceSmoothAtlasData disk).inner_charts _
  · exact (CompletionSourceSmoothAtlas.surfaceSmoothAtlasData disk).outer_charts _

private theorem native_angular_actual_membership {knot : Representative} (disk : ImmersedDisk knot)
    (e : Bool) (a y : UnitS3) (t : Completion.SeamTime disk)
    (hy : y ∈ (chartAt (Model 3) a).source) :
    ambientNativeSeam disk e (y,t) ∈ (ambientNativeChart disk e a).source := by
  cases e
  · exact inner_sample_chart_covers_full_time disk a y t hy
  · exact outer_sample_chart_covers_full_time disk a y t hy

private theorem native_longitude_actual_membership {knot : Representative} (disk : ImmersedDisk knot)
    (e : Bool) (a y : Circle) (t : Completion.SeamTime disk)
    (hy : y ∈ (chartAt (Model 1) a).source) :
    sourceNativeSeam disk e (y,t) ∈ (sourceNativeChart disk e a).source := by
  have hn : (y,t) ∈ (chartAt (ModelProd (Model 1) ℝ) (a,seamSampleTime disk)).source := by
    rw [prodChartedSpace_chartAt,OpenPartialHomeomorph.prod_source]
    refine ⟨hy,?_⟩
    simp [TopologicalSpace.Opens.chartAt_eq,chartAt_self_eq]
  cases e
  · change Completion.innerSurfaceSeam disk (y,t) ∈
      (CompletionSourceSmoothAtlas.innerSourceSeamChart disk (a,seamSampleTime disk)).source
    rw [CompletionSourceSmoothAtlas.innerSourceSeamChart,OpenPartialHomeomorph.lift_openEmbedding_source]
    refine ⟨(y,t),?_,rfl⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hn,by simp⟩
  · change Completion.outerSurfaceSeam disk (y,t) ∈
      (CompletionSourceSmoothAtlas.outerSourceSeamChart disk (a,seamSampleTime disk)).source
    rw [CompletionSourceSmoothAtlas.outerSourceSeamChart,OpenPartialHomeomorph.lift_openEmbedding_source]
    refine ⟨(y,t),?_,rfl⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hn,by simp⟩

private theorem actual_ambient_chart_coordinates_at_seam {knot : Representative} (disk : ImmersedDisk knot)
    (e : Bool) (a y : UnitS3) (t : Completion.SeamTime disk) :
    ambientNativeChart disk e a (ambientNativeSeam disk e (y,t)) =
      packAmbient (chartAt (Model 3) a y,(t : ℝ)) := by
  cases e
  · change CompletionAmbientSmoothAtlas.innerSeamChart disk (a,seamSampleTime disk)
      (Completion.innerSeam disk (y,t)) = _
    rw [CompletionAmbientSmoothAtlas.innerSeamChart,OpenPartialHomeomorph.lift_openEmbedding_apply,
      OpenPartialHomeomorph.trans_apply,native_seam_chart_apply]
    rfl
  · change CompletionAmbientSmoothAtlas.outerSeamChart disk (a,seamSampleTime disk)
      (Completion.outerSeam disk (y,t)) = _
    rw [CompletionAmbientSmoothAtlas.outerSeamChart,OpenPartialHomeomorph.lift_openEmbedding_apply,
      OpenPartialHomeomorph.trans_apply,native_seam_chart_apply]
    rfl

private theorem actual_source_chart_coordinates_at_seam {knot : Representative} (disk : ImmersedDisk knot)
    (e : Bool) (a y : Circle) (t : Completion.SeamTime disk) :
    sourceNativeChart disk e a (sourceNativeSeam disk e (y,t)) =
      packSource (chartAt (Model 1) a y,(t : ℝ)) := by
  cases e
  · exact innerSeamChart_on_seam disk (a,seamSampleTime disk) y t
  · exact outerSeamChart_on_seam disk (a,seamSampleTime disk) y t

abbrev rankSeamTransition {knot : Representative} (disk : ImmersedDisk knot)
    (e : Bool) (a b : UnitS3) : OpenPartialHomeomorph (Model 4) (Model 4) :=
  (ambientNativeChart disk e a).symm ≫ₕ ambientNativeChart disk e b

abbrev lineSeamTransition {knot : Representative} (disk : ImmersedDisk knot)
    (e : Bool) (a b : Circle) : OpenPartialHomeomorph (Model 2) (Model 2) :=
  (sourceNativeChart disk e a).symm ≫ₕ sourceNativeChart disk e b

private theorem actual_ambient_face_at_native_zero {knot : Representative} (disk : ImmersedDisk knot)
    (e : Bool) (a b : UnitS3) (x : Model 3) (hx : x ∈ nativeChartOverlap (n:=3) a b) :
    let ψ := nativeTangentialTransition (n:=3) a b
    let Q := rankSeamTransition disk e a b
    let p := ambientNativeSeam disk e ((chartAt (Model 3) a).symm x,actualSeamZero disk)
    (ambientNativeChart disk e a).symm (ambientFaceInsert x) = p ∧
    (ambientNativeChart disk e b).symm (ambientFaceInsert (ψ x)) = p ∧
    ambientFaceInsert x ∈ Q.source ∧ ambientFaceInsert (ψ x) ∈ Q.target ∧
    Q (ambientFaceInsert x) = ambientFaceInsert (ψ x) ∧
    LinearMap.det (fderiv ℝ Q (ambientFaceInsert x)).toLinearMap =
      LinearMap.det (fderiv ℝ ψ x).toLinearMap := by
  let ca := ambientNativeChart disk e a
  let cb := ambientNativeChart disk e b
  let u := (chartAt (Model 3) a).symm x
  let t := actualSeamZero disk
  let p := ambientNativeSeam disk e (u,t)
  let ψ := nativeTangentialTransition (n:=3) a b
  let Q := rankSeamTransition disk e a b
  have hxa : x ∈ (chartAt (Model 3) a).target := hx.1
  have hu0 : u ∈ (chartAt (Model 3) a).source := (chartAt (Model 3) a).map_target hxa
  have hu1 : u ∈ (chartAt (Model 3) b).source := hx.2
  have ha : p ∈ ca.source := native_angular_actual_membership disk e a u t hu0
  have hb : p ∈ cb.source := native_angular_actual_membership disk e b u t hu1
  have hca : ca p = ambientFaceInsert x := by
    rw [show ca p = packAmbient (chartAt (Model 3) a u,(t : ℝ))
        from actual_ambient_chart_coordinates_at_seam disk e a u t,
      (chartAt (Model 3) a).right_inv hxa]
    exact rfl
  have hcb : cb p = ambientFaceInsert (ψ x) :=
    actual_ambient_chart_coordinates_at_seam disk e b u t
  have hl : ca.symm (ambientFaceInsert x) = p := hca ▸ ca.left_inv ha
  have hr : cb.symm (ambientFaceInsert (ψ x)) = p := hcb ▸ cb.left_inv hb
  have hSrc : ambientFaceInsert x ∈ Q.source := by
    refine ⟨hca ▸ ca.map_source ha,?_⟩
    change ca.symm (ambientFaceInsert x) ∈ cb.source
    rwa [hl]
  have hPQ : Q (ambientFaceInsert x) = ambientFaceInsert (ψ x) := by
    change cb (ca.symm (ambientFaceInsert x)) = _
    rw [hl,hcb]
  refine ⟨hl,hr,hSrc,hPQ ▸ Q.map_source hSrc,hPQ,?_⟩
  have hj : LinearMap.det (fderiv ℝ Q (ca p)).toLinearMap =
      LinearMap.det (fderiv ℝ ψ (chartAt (Model 3) a u)).toLinearMap := by
    cases e
    · exact inner_seam_jacobian_at disk a b u t hu0 hu1
    · exact outer_seam_jacobian_at disk a b u t hu0 hu1
  rwa [hca,(chartAt (Model 3) a).right_inv hxa] at hj

private theorem actual_source_face_at_native_zero {knot : Representative} (disk : ImmersedDisk knot)
    (e : Bool) (a b : Circle) (x : Model 1) (hx : x ∈ nativeChartOverlap (n:=1) a b) :
    let ψ := nativeTangentialTransition (n:=1) a b
    let Q := lineSeamTransition disk e a b
    let p := sourceNativeSeam disk e ((chartAt (Model 1) a).symm x,actualSeamZero disk)
    (sourceNativeChart disk e a).symm (sourceFaceInsert x) = p ∧
    (sourceNativeChart disk e b).symm (sourceFaceInsert (ψ x)) = p ∧
    sourceFaceInsert x ∈ Q.source ∧ sourceFaceInsert (ψ x) ∈ Q.target ∧
    Q (sourceFaceInsert x) = sourceFaceInsert (ψ x) ∧
    LinearMap.det (fderiv ℝ Q (sourceFaceInsert x)).toLinearMap =
      LinearMap.det (fderiv ℝ ψ x).toLinearMap := by
  let ca := sourceNativeChart disk e a
  let cb := sourceNativeChart disk e b
  let u := (chartAt (Model 1) a).symm x
  let t := actualSeamZero disk
  let p := sourceNativeSeam disk e (u,t)
  let ψ := nativeTangentialTransition (n:=1) a b
  let Q := lineSeamTransition disk e a b
  have hxa : x ∈ (chartAt (Model 1) a).target := hx.1
  have hu0 : u ∈ (chartAt (Model 1) a).source := (chartAt (Model 1) a).map_target hxa
  have hu1 : u ∈ (chartAt (Model 1) b).source := hx.2
  have ha : p ∈ ca.source := native_longitude_actual_membership disk e a u t hu0
  have hb : p ∈ cb.source := native_longitude_actual_membership disk e b u t hu1
  have hca : ca p = sourceFaceInsert x := by
    rw [show ca p = packSource (chartAt (Model 1) a u,(t : ℝ))
        from actual_source_chart_coordinates_at_seam disk e a u t,
      (chartAt (Model 1) a).right_inv hxa]
    exact rfl
  have hcb : cb p = sourceFaceInsert (ψ x) :=
    actual_source_chart_coordinates_at_seam disk e b u t
  have hl : ca.symm (sourceFaceInsert x) = p := hca ▸ ca.left_inv ha
  have hr : cb.symm (sourceFaceInsert (ψ x)) = p := hcb ▸ cb.left_inv hb
  have hT : sourceFaceInsert x ∈ ca.target := hca ▸ ca.map_source ha
  have hSrc : sourceFaceInsert x ∈ Q.source := by
    refine ⟨hT,?_⟩
    change ca.symm (sourceFaceInsert x) ∈ cb.source
    rwa [hl]
  have hPQ : Q (sourceFaceInsert x) = sourceFaceInsert (ψ x) := by
    change cb (ca.symm (sourceFaceInsert x)) = _
    rw [hl,hcb]
  refine ⟨hl,hr,hSrc,hPQ ▸ Q.map_source hSrc,hPQ,?_⟩
  have hs := native_transition_differentiable a b x hx
  cases e
  · exact innerSeamTransition_det_time_independent disk (a,seamSampleTime disk)
      (b,seamSampleTime disk) x 0 hT hs
  · exact outerSeamTransition_det_time_independent disk (a,seamSampleTime disk)
      (b,seamSampleTime disk) x 0 hT hs

/-- The true selected top-form coefficient in this actual atlas chart,
with the original tangent-space inclusion, not a free orientation sign. -/
def genuineNativeChartCoefficient {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Model n) M] (O : SmoothOrientation (n:=n) M)
    (c : OpenPartialHomeomorph M (Model n)) (z : Model n) : ℝ :=
  O.topForm (c.symm z) (fun i => mfderiv 𝓘(ℝ, Model n) (𝓡 n) c.symm z
      ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm (EuclideanSpace.basisFun (Fin n) ℝ i)))

def rankCutCoefficient {knot : Representative} (disk : ImmersedDisk knot) (side : Bool)
    (a : UnitS3) (z : Model 3) : ℝ := by
  let G := CompletionGeometryAssembly.geometryData disk
  letI := G.ambientCharts
  exact genuineNativeChartCoefficient G.ambientOrientation
    (ambientNativeChart disk side a) (ambientFaceInsert z)

def lineCutCoefficient {knot : Representative} (disk : ImmersedDisk knot) (side : Bool)
    (a : Circle) (z : Model 1) : ℝ := by
  let G := CompletionGeometryAssembly.geometryData disk
  letI := G.surfaceCharts
  exact genuineNativeChartCoefficient G.surfaceOrientation
    (sourceNativeChart disk side a) (sourceFaceInsert z)

local notation "E4" => Model 4
local notation "E3" => Model 3
local notation "E2" => Model 2
local notation "E1" => Model 1
abbrev LocalRankRows := Fin 4 → E4 → Matrix (Fin 2) (Fin 2) ℂ
abbrev LocalLineRows := Fin 2 → E2 → ℂ
abbrev RankGaugeMatrix := Matrix (Fin 2) (Fin 2) ℂ

private abbrev b4 (i : Fin 4) : E4 := EuclideanSpace.single i 1
private abbrev b3 (i : Fin 3) : E3 := EuclideanSpace.single i 1
private abbrev b2 (i : Fin 2) : E2 := EuclideanSpace.single i 1
private abbrev b1 : E1 := EuclideanSpace.single 0 1

/-- B2674's original relative 3-form, with its exact chart read and 8π²
normalization, not an independently chosen scalar flux. -/
def originalRankT3 : LocalRankRows → LocalRankRows → E4 → E4 [⋀^Fin 3]→L[ℝ] ℂ :=
  Classical.choose the_same_weighted_relative_integrals_keep_their_actual_oriented_chart_values

def originalRankGaugeRechart (q : E4 → E4) (g h : E4 → RankGaugeMatrix) (A : LocalRankRows) :
    LocalRankRows := fun i x =>
  g x * (∑ j : Fin 4, (fderiv ℝ q x (b4 i)) j • A j (q x)) * h x -
    fderiv ℝ g x (b4 i) * h x

def originalRankFaceRead (A B : LocalRankRows) (w : E4 → ℝ) (z : E3) : ℝ :=
  w (ambientFaceInsert z) * ((originalRankT3 A B (ambientFaceInsert z)
    (fun i => fderiv ℝ ambientFaceInsert z (b3 i))).re / (8 * Real.pi ^ 2))

def originalLineGaugeRechart (q : E2 → E2) (g : E2 → Circle) (A : LocalLineRows) :
    LocalLineRows := fun i x =>
  (g x : ℂ) * (∑ j : Fin 2, (fderiv ℝ q x (b2 i)) j • A j (q x)) * (g x : ℂ)⁻¹ -
    fderiv ℝ (fun y => (g y : ℂ)) x (b2 i) * (g x : ℂ)⁻¹

/-- The same original first-line transgression (i · Δa)/(2π) reads the
actual ordered source longitude, not a restriction of the 4D rank integral. -/
def originalSourceFaceRead (A B : LocalLineRows) (w : E2 → ℝ) (z : E1) : ℝ :=
  let p := sourceFaceInsert z
  let v := fderiv ℝ sourceFaceInsert z b1
  w p * ((Complex.I * (∑ j : Fin 2, v j • (A j p - B j p))).re / (2 * Real.pi))

/-- The finite common subdivision is allowed to be genuinely reparametrized.
Its two volumes need not be measure-preserving under ψ. Each prefix sign
is evaluated on the actual selected chart at the same physical cut point. -/
def ActualSeamBoundaryBalance {n : ℕ}
    (U : Set (Model n)) (ψ : Model n → Model n) (D : Set (Model n))
    (c₀ c₁ read₀ read₁ : Model n → ℝ) : Prop :=
  let e₀ := fun z => nativeOrientationSign (c₀ z)
  let e₁ := fun z => nativeOrientationSign (c₁ z)
  let f₀ := fun z => -(e₀ z) * read₀ z
  let f₁ := fun z => e₁ z * read₁ z
  (IsCompact (ψ '' D)) ∧
  (∀ z ∈ D, c₀ z ≠ 0 ∧ c₁ (ψ z) ≠ 0 ∧
    c₀ z = c₁ (ψ z) * LinearMap.det (fderiv ℝ ψ z).toLinearMap) ∧
  (∃ P : (Fin 2 × Fin 2) → Set (Model n),
    (∀ j, MeasurableSet (P j)) ∧ Pairwise (Disjoint on P) ∧ (⋃ j, P j) = D ∧
    (∀ j,
      let em : (Fin n → ℝ) ≃ᵐ Model n :=
        KnotHolonomy.ProofExecution20261113.OriginalPhysicalAtlasCutBoxesHaveTheirActualSignedReparametrizedFaces.pack
      SignedFaceAlignment U ψ (em.symm '' P j) (em.symm '' (ψ '' P j))
        (f₀ ∘ em) (f₁ ∘ em) read₀ read₁ ∧
      (∫ z in P j, f₀ z) = -(∫ z in ψ '' P j, f₁ z))) ∧
  (∫ z in D, f₀ z) = -(∫ z in ψ '' D, f₁ z)


/-- Totalization is used only outside the chartable real collar. On the
actual seam and a whole neighborhood of zero it retains the exact real r. -/
def actualRealSeamTime {knot : Representative} (disk : ImmersedDisk knot) (r : ℝ) :
    Completion.SeamTime disk :=
  if h : -globalCollarWidth disk < r then ⟨r,h⟩ else actualSeamZero disk

/-- True outward radial line through the native cut. The body-side upper
face points toward increasing original radius; the end-side lower face
points toward decreasing original radius. -/
def signedOutwardRadius (body : Bool) (r : ℝ) : ℝ := if body then r else -r

def rankOutwardSeamPath {knot : Representative} (disk : ImmersedDisk knot) (side body : Bool)
    (a : UnitS3) (z : Model 3) (r : ℝ) : Completion.Ambient disk :=
  ambientNativeSeam disk side
    ((chartAt (Model 3) a).symm z,actualRealSeamTime disk (signedOutwardRadius body r))

def lineOutwardSeamPath {knot : Representative} (disk : ImmersedDisk knot) (side body : Bool)
    (a : Circle) (z : Model 1) (r : ℝ) : Completion.Surface disk :=
  sourceNativeSeam disk side
    ((chartAt (Model 1) a).symm z,actualRealSeamTime disk (signedOutwardRadius body r))

def ambientCoreCollarRead {knot : Representative} (disk : ImmersedDisk knot) (side : Bool)
    (s : UnitS3) (r : Completion.SeamTime disk) (h : (r : ℝ) ≤ 0) : Completion.Ambient disk :=
  if side then
    Completion.ambientCore disk (globalOuterCollar disk (s,Completion.compactSeamTime disk r h))
  else
    Completion.ambientCore disk (globalInnerCollar disk (s,Completion.compactSeamTime disk r h))

def ambientEndCollarRead {knot : Representative} (disk : ImmersedDisk knot) (side : Bool)
    (s : UnitS3) (r : Completion.EndTime) : Completion.Ambient disk :=
  if side then Completion.outerEnd disk (s,r) else Completion.innerEndMap disk (s,r)

def sourceCoreCollarRead {knot : Representative} (disk : ImmersedDisk knot) (side : Bool)
    (s : Circle) (r : Completion.SeamTime disk) (h : (r : ℝ) ≤ 0) : Completion.Surface disk :=
  if side then
    Completion.surfaceCore disk (restrictedOuterSourceCollar disk (s,Completion.compactSeamTime disk r h))
  else
    Completion.surfaceCore disk (restrictedInnerSourceCollar disk (s,Completion.compactSeamTime disk r h))

def sourceEndCollarRead {knot : Representative} (disk : ImmersedDisk knot) (side : Bool)
    (s : Circle) (r : Completion.EndTime) : Completion.Surface disk :=
  if side then Completion.outerSurfaceEnd disk (s,r) else Completion.innerSurfaceEnd disk (s,r)

def genuineOutwardFirstCoefficient {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Model (n+1)) M]
    (O : SmoothOrientation (n:=n+1) M)
    (c : OpenPartialHomeomorph M (Model (n+1))) (z : Model (n+1)) (body : Bool) : ℝ :=
  let B := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  let D := fun v : Model (n+1) => mfderiv 𝓘(ℝ, Model (n+1)) (𝓡 (n+1)) c.symm z
      ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm v)
  O.topForm (c.symm z)
    (Fin.cons (D ((if body then (1 : ℝ) else -1) • B (Fin.last n)))
      (fun j => D (B (Fin.castSucc j))))

def rankOutwardFirstCoefficient {knot : Representative} (disk : ImmersedDisk knot)
    (side body : Bool) (a : UnitS3) (z : Model 3) : ℝ := by
  let G := CompletionGeometryAssembly.geometryData disk
  letI := G.ambientCharts
  exact genuineOutwardFirstCoefficient (n:=3) G.ambientOrientation (ambientNativeChart disk side a)
    (ambientFaceInsert z) body

def lineOutwardFirstCoefficient {knot : Representative} (disk : ImmersedDisk knot)
    (side body : Bool) (a : Circle) (z : Model 1) : ℝ := by
  let G := CompletionGeometryAssembly.geometryData disk
  letI := G.surfaceCharts
  exact genuineOutwardFirstCoefficient (n:=1) G.surfaceOrientation (sourceNativeChart disk side a)
    (sourceFaceInsert z) body

/-- Both real halves of the original attached collars meet the same
completed seam at zero. The two outward normal directions and their
induced chart traces are computed with the actual chart and orientation. -/
def GenuineOriginalSeamIncidence {knot : Representative} (disk : ImmersedDisk knot)
    (side : Bool) : Prop :=
  (∀ s : UnitS3,
    (∀ (r : Completion.SeamTime disk) (h : (r : ℝ) ≤ 0),
      ambientNativeSeam disk side (s,r) = ambientCoreCollarRead disk side s r h) ∧
    (∀ (r : Completion.SeamTime disk) (h : 0 < (r : ℝ)),
      ambientNativeSeam disk side (s,r) = ambientEndCollarRead disk side s ⟨(r : ℝ),h.le⟩) ∧
    ambientNativeSeam disk side (s,actualSeamZero disk) =
      ambientEndCollarRead disk side s Completion.endTimeZero) ∧
  (∀ s : Circle,
    (∀ (r : Completion.SeamTime disk) (h : (r : ℝ) ≤ 0),
      sourceNativeSeam disk side (s,r) = sourceCoreCollarRead disk side s r h) ∧
    (∀ (r : Completion.SeamTime disk) (h : 0 < (r : ℝ)),
      sourceNativeSeam disk side (s,r) = sourceEndCollarRead disk side s ⟨(r : ℝ),h.le⟩) ∧
    sourceNativeSeam disk side (s,actualSeamZero disk) =
      sourceEndCollarRead disk side s Completion.endTimeZero) ∧
  (∀ (a : UnitS3) (z : Model 3), z ∈ (chartAt (Model 3) a).target →
    (∀ body,
      HasDerivAt (fun r => (packAmbient.symm (ambientNativeChart disk side a
        (rankOutwardSeamPath disk side body a z r))).2) (if body then 1 else -1) 0) ∧
    rankOutwardFirstCoefficient disk side true a z = -(rankCutCoefficient disk side a z) ∧
    rankOutwardFirstCoefficient disk side false a z = rankCutCoefficient disk side a z) ∧
  (∀ (a : Circle) (z : Model 1), z ∈ (chartAt (Model 1) a).target →
    (∀ body,
      HasDerivAt (fun r => (packSource.symm (sourceNativeChart disk side a
        (lineOutwardSeamPath disk side body a z r))).2) (if body then 1 else -1) 0) ∧
    lineOutwardFirstCoefficient disk side true a z = -(lineCutCoefficient disk side a z) ∧
    lineOutwardFirstCoefficient disk side false a z = lineCutCoefficient disk side a z)

/-- One fixed original completed body/end interface. Smoothness is the
original local reference input; no ready-made alignment, sign, determinant,
or boundary equality is an input. Whole-W incidence is deliberately absent. -/
def ExpectedWholeB2786 : Prop :=
  ∀ (knot : Representative) (disk : ImmersedDisk knot) (side : Bool),
    GenuineOriginalSeamIncidence disk side ∧
    (∀ z : Circle, Completion.surfaceMap disk (sourceNativeSeam disk side (z,actualSeamZero disk)) =
      ambientNativeSeam disk side (ASDGeometry.endKnot (K:=knot) side z,actualSeamZero disk)) ∧
    (∀ (a b : UnitS3) (D : Set E3) (A B : LocalRankRows)
       (g h : E4 → RankGaugeMatrix) (χ : E4 → ℝ),
      let U := nativeChartOverlap a b
      let ψ := nativeTangentialTransition a b
      let Q := rankSeamTransition disk side a b
      let read₀ := originalRankFaceRead (originalRankGaugeRechart Q g h A)
          (originalRankGaugeRechart Q g h B) (χ ∘ Q)
      let read₁ := originalRankFaceRead A B χ
      IsCompact D → D ⊆ U →
      (∀ z ∈ D, ambientNativeSeam disk side
        ((chartAt (Model 3) a).symm z,actualSeamZero disk) ∉ range (Completion.surfaceMap disk)) →
      (∀ i, ContDiffOn ℝ ∞ (A i) Q.target ∧ ContDiffOn ℝ ∞ (B i) Q.target) →
      ContDiffOn ℝ ∞ g Q.source → ContDiffOn ℝ ∞ h Q.source →
      (∀ x ∈ Q.source, g x * h x = 1 ∧ h x * g x = 1) →
      ContDiffOn ℝ ∞ χ Q.target →
      IntegrableOn read₀ D → IntegrableOn read₁ (ψ '' D) →
      EqOn (Q ∘ ambientFaceInsert) (ambientFaceInsert ∘ ψ) U ∧
      (∀ z ∈ U, LinearMap.det (fderiv ℝ Q (ambientFaceInsert z)).toLinearMap =
        LinearMap.det (fderiv ℝ ψ z).toLinearMap) ∧
      ActualSeamBoundaryBalance U ψ D (rankCutCoefficient disk side a)
        (rankCutCoefficient disk side b) read₀ read₁) ∧
    (∀ (a b : Circle) (D : Set E1) (A B : LocalLineRows)
       (g : E2 → Circle) (χ : E2 → ℝ),
      let U := nativeChartOverlap a b
      let ψ := nativeTangentialTransition a b
      let Q := lineSeamTransition disk side a b
      let read₀ := originalSourceFaceRead (originalLineGaugeRechart Q g A)
          (originalLineGaugeRechart Q g B) (χ ∘ Q)
      let read₁ := originalSourceFaceRead A B χ
      IsCompact D → D ⊆ U →
      (∀ i, ContDiffOn ℝ ∞ (A i) Q.target ∧ ContDiffOn ℝ ∞ (B i) Q.target) →
      ContDiffOn ℝ ∞ (fun x => (g x : ℂ)) Q.source →
      ContDiffOn ℝ ∞ χ Q.target →
      IntegrableOn read₀ D → IntegrableOn read₁ (ψ '' D) →
      EqOn (Q ∘ sourceFaceInsert) (sourceFaceInsert ∘ ψ) U ∧
      (∀ z ∈ U, LinearMap.det (fderiv ℝ Q (sourceFaceInsert z)).toLinearMap =
        LinearMap.det (fderiv ℝ ψ z).toLinearMap) ∧
      ActualSeamBoundaryBalance U ψ D (lineCutCoefficient disk side a)
        (lineCutCoefficient disk side b) read₀ read₁)


private theorem realSeamTime_retains_outward_near_zero {knot : Representative}
    (disk : ImmersedDisk knot) (body : Bool) :
    (fun r => (actualRealSeamTime disk (signedOutwardRadius body r) : ℝ)) =ᶠ[𝓝 0] signedOutwardRadius body := by
  have hw := (globalCollarWidth_properties disk).1
  filter_upwards [Ioo_mem_nhds (show -globalCollarWidth disk < (0 : ℝ) by linarith) hw] with r hr
  have hTime : -globalCollarWidth disk < signedOutwardRadius body r := by
    cases body
    · change -globalCollarWidth disk < -r
      exact neg_lt_neg hr.2
    · exact hr.1
  rw [actualRealSeamTime,dite_eq_left hTime]

private theorem signed_outward_radial_derivative (body : Bool) :
    HasDerivAt (signedOutwardRadius body) (if body then 1 else -1) 0 := by
  cases body
  · exact (hasDerivAt_id (0 : ℝ)).neg
  · exact hasDerivAt_id (0 : ℝ)

private theorem rank_outward_path_actual_derivative {knot : Representative} (disk : ImmersedDisk knot)
    (side body : Bool) (a : UnitS3) (z : Model 3) (hz : z ∈ (chartAt (Model 3) a).target) :
    HasDerivAt (fun r => (packAmbient.symm (ambientNativeChart disk side a
        (rankOutwardSeamPath disk side body a z r))).2) (if body then 1 else -1) 0 := by
  have he : (fun r => (packAmbient.symm (ambientNativeChart disk side a
      (rankOutwardSeamPath disk side body a z r))).2) =ᶠ[𝓝 0] signedOutwardRadius body := by
    filter_upwards [realSeamTime_retains_outward_near_zero disk body] with r hr
    let t := actualRealSeamTime disk (signedOutwardRadius body r)
    change (packAmbient.symm (ambientNativeChart disk side a
      (ambientNativeSeam disk side ((chartAt (Model 3) a).symm z,t)))).2 = _
    have hFull : packAmbient.symm (ambientNativeChart disk side a (ambientNativeSeam disk side ((chartAt (Model 3) a).symm z,t))) = (z,(t : ℝ)) := by
      rw [actual_ambient_chart_coordinates_at_seam,packAmbient.symm_apply_apply,(chartAt (Model 3) a).right_inv hz]
    rw [hFull]
    exact hr
  exact (signed_outward_radial_derivative body).congr_of_eventuallyEq he

private theorem line_outward_path_actual_derivative {knot : Representative} (disk : ImmersedDisk knot)
    (side body : Bool) (a : Circle) (z : Model 1) (hz : z ∈ (chartAt (Model 1) a).target) :
    HasDerivAt (fun r => (packSource.symm (sourceNativeChart disk side a
        (lineOutwardSeamPath disk side body a z r))).2) (if body then 1 else -1) 0 := by
  have he : (fun r => (packSource.symm (sourceNativeChart disk side a
      (lineOutwardSeamPath disk side body a z r))).2) =ᶠ[𝓝 0] signedOutwardRadius body := by
    filter_upwards [realSeamTime_retains_outward_near_zero disk body] with r hr
    let t := actualRealSeamTime disk (signedOutwardRadius body r)
    change (packSource.symm (sourceNativeChart disk side a
      (sourceNativeSeam disk side ((chartAt (Model 1) a).symm z,t)))).2 = _
    have hFull : packSource.symm (sourceNativeChart disk side a (sourceNativeSeam disk side ((chartAt (Model 1) a).symm z,t))) = (z,(t : ℝ)) := by
      rw [actual_source_chart_coordinates_at_seam,packSource.symm_apply_apply,(chartAt (Model 1) a).right_inv hz]
    rw [hFull]
    exact hr
  exact (signed_outward_radial_derivative body).congr_of_eventuallyEq he

private theorem body_end_actual_ambient_zero {knot : Representative} (disk : ImmersedDisk knot)
    (side : Bool) (s : UnitS3) :
    ambientNativeSeam disk side (s,actualSeamZero disk) =
      ambientEndCollarRead disk side s Completion.endTimeZero := by
  have hz : (actualSeamZero disk : ℝ) ≤ 0 := le_rfl
  have H : Completion.compactSeamTime disk (actualSeamZero disk) hz = globalCollarTimeZero disk :=
    Subtype.ext (by change -(0 : ℝ) = 0; simp)
  cases side
  · change Completion.innerSeam disk (s,actualSeamZero disk) =
      Completion.innerEndMap disk (s,Completion.endTimeZero)
    rw [Completion.innerSeam,dite_eq_left hz,H]
    exact Completion.core_eq_end_zero (Completion.AmbientBoundary disk) (Completion.innerBoundary disk s)
  · change Completion.outerSeam disk (s,actualSeamZero disk) =
      Completion.outerEnd disk (s,Completion.endTimeZero)
    rw [Completion.outerSeam,dite_eq_left hz,H]
    exact Completion.core_eq_end_zero (Completion.AmbientBoundary disk) (Completion.outerBoundary disk s)

private theorem body_end_actual_source_zero {knot : Representative} (disk : ImmersedDisk knot)
    (side : Bool) (s : Circle) :
    sourceNativeSeam disk side (s,actualSeamZero disk) =
      sourceEndCollarRead disk side s Completion.endTimeZero := by
  have hz : (actualSeamZero disk : ℝ) ≤ 0 := le_rfl
  have H : Completion.compactSeamTime disk (actualSeamZero disk) hz = globalCollarTimeZero disk :=
    Subtype.ext (by change -(0 : ℝ) = 0; simp)
  cases side
  · change Completion.innerSurfaceSeam disk (s,actualSeamZero disk) =
      Completion.innerSurfaceEnd disk (s,Completion.endTimeZero)
    rw [Completion.innerSurfaceSeam,dite_eq_left hz,H,restrictedInnerSourceCollar_zero]
    exact Completion.core_eq_end_zero (Completion.SourceBoundary disk) (Completion.innerSourceBoundary disk s)
  · change Completion.outerSurfaceSeam disk (s,actualSeamZero disk) =
      Completion.outerSurfaceEnd disk (s,Completion.endTimeZero)
    rw [Completion.outerSurfaceSeam,dite_eq_left hz,H,restrictedOuterSourceCollar_zero]
    exact Completion.core_eq_end_zero (Completion.SourceBoundary disk) (Completion.outerSourceBoundary disk s)

private theorem ordered_last_normal_first_rank {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] (f : V [⋀^Fin 4]→L[ℝ] ℝ) (v : Fin 4 → V) :
    f (Fin.cons (v (Fin.last 3)) (fun j : Fin 3 => v (Fin.castSucc j))) = -f v := by
  let perm : Equiv.Perm (Fin 4) :=
    (Equiv.swap 0 3).trans ((Equiv.swap 0 2).trans (Equiv.swap 0 1))
  have h : Fin.cons (v (Fin.last 3)) (fun j : Fin 3 => v (Fin.castSucc j)) = v ∘ perm := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  change f.toAlternatingMap (v ∘ perm) = -f.toAlternatingMap v
  rw [f.toAlternatingMap.map_perm]
  simp [perm,Equiv.Perm.sign_trans]

private theorem ordered_last_normal_first_line {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] (f : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 2 → V) :
    f (Fin.cons (v (Fin.last 1)) (fun j : Fin 1 => v (Fin.castSucc j))) = -f v := by
  let perm : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have h : Fin.cons (v (Fin.last 1)) (fun j : Fin 1 => v (Fin.castSucc j)) = v ∘ perm := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  change f.toAlternatingMap (v ∘ perm) = -f.toAlternatingMap v
  rw [f.toAlternatingMap.map_perm]
  simp [perm]

private theorem actual_first_normal_flip {n : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] (f : V [⋀^Fin (n+1)]→L[ℝ] ℝ) (v : V) (u : Fin n → V) :
    f (Fin.cons (α:=fun _ : Fin (n+1) => V) (-v) u) = -f (Fin.cons v u) := by
  have hd : Fin.cons (α:=fun _ : Fin (n+1) => V) (-v) u = Function.update (Fin.cons v u) 0 (-(Fin.cons v u) 0) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp [Function.update_of_ne,Fin.succ_ne_zero]
  rw [hd]
  let vv : Fin (n+1) → V := Fin.cons v u
  change f.toAlternatingMap (Function.update vv 0 (-vv 0)) = -f.toAlternatingMap vv
  simpa only [Function.update_eq_self] using f.toAlternatingMap.map_update_neg vv 0 (vv 0)

private theorem ambient_actual_normal_and_cut {knot : Representative} (disk : ImmersedDisk knot)
    (side : Bool) (a : UnitS3) (z : Model 3) :
    rankOutwardFirstCoefficient disk side true a z = -(rankCutCoefficient disk side a z) ∧
    rankOutwardFirstCoefficient disk side false a z = rankCutCoefficient disk side a z := by
  let G := CompletionGeometryAssembly.geometryData disk
  letI := G.ambientCharts
  let ca := ambientNativeChart disk side a
  let p := ambientFaceInsert z
  let T := G.ambientOrientation.topForm (ca.symm p)
  let E := EuclideanSpace.basisFun (Fin 4) ℝ
  let d := fun i => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ca.symm p
    ((NormedSpace.fromTangentSpace (𝕜:=ℝ) p).symm (E i))
  have h := ordered_last_normal_first_rank T d
  constructor
  · simpa only [rankOutwardFirstCoefficient,genuineOutwardFirstCoefficient,rankCutCoefficient,
      genuineNativeChartCoefficient,ite_true,one_smul,ca,p,T,d,E,G] using h
  · change T (Fin.cons (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ca.symm p
          ((NormedSpace.fromTangentSpace (𝕜:=ℝ) p).symm ((-1 : ℝ) • E (Fin.last 3))))
        (fun j : Fin 3 => d (Fin.castSucc j))) = T d
    simp only [neg_one_smul,map_neg]
    rw [show mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ca.symm p
          ((NormedSpace.fromTangentSpace (𝕜:=ℝ) p).symm (E (Fin.last 3))) = d (Fin.last 3) from rfl]
    rw [actual_first_normal_flip,h,neg_neg]

private theorem source_actual_normal_and_cut {knot : Representative} (disk : ImmersedDisk knot)
    (side : Bool) (a : Circle) (z : Model 1) :
    lineOutwardFirstCoefficient disk side true a z = -(lineCutCoefficient disk side a z) ∧
    lineOutwardFirstCoefficient disk side false a z = lineCutCoefficient disk side a z := by
  let G := CompletionGeometryAssembly.geometryData disk
  letI := G.surfaceCharts
  let ca := sourceNativeChart disk side a
  let p := sourceFaceInsert z
  let T := G.surfaceOrientation.topForm (ca.symm p)
  let E := EuclideanSpace.basisFun (Fin 2) ℝ
  let d := fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) ca.symm p
    ((NormedSpace.fromTangentSpace (𝕜:=ℝ) p).symm (E i))
  have h := ordered_last_normal_first_line T d
  constructor
  · simpa only [lineOutwardFirstCoefficient,genuineOutwardFirstCoefficient,lineCutCoefficient,
      genuineNativeChartCoefficient,ite_true,one_smul,ca,p,T,d,E,G] using h
  · change T (Fin.cons (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) ca.symm p
          ((NormedSpace.fromTangentSpace (𝕜:=ℝ) p).symm ((-1 : ℝ) • E (Fin.last 1))))
        (fun j : Fin 1 => d (Fin.castSucc j))) = T d
    simp only [neg_one_smul,map_neg]
    rw [show mfderiv 𝓘(ℝ, Model 2) (𝓡 2) ca.symm p
          ((NormedSpace.fromTangentSpace (𝕜:=ℝ) p).symm (E (Fin.last 1))) = d (Fin.last 1) from rfl]
    rw [actual_first_normal_flip,h,neg_neg]

private theorem genuine_original_seam_incidence {knot : Representative} (disk : ImmersedDisk knot)
    (side : Bool) : GenuineOriginalSeamIncidence disk side := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s
    refine ⟨?_,?_,body_end_actual_ambient_zero disk side s⟩
    · intro r h
      cases side <;> simp [ambientNativeSeam,ambientCoreCollarRead,
        Completion.outerSeam,Completion.innerSeam,h]
    · intro r h
      cases side <;> simp [ambientNativeSeam,ambientEndCollarRead,
        Completion.outerSeam,Completion.innerSeam,not_le.mpr h]
  · intro s
    refine ⟨?_,?_,body_end_actual_source_zero disk side s⟩
    · intro r h
      cases side <;> simp [sourceNativeSeam,sourceCoreCollarRead,
        Completion.outerSurfaceSeam,Completion.innerSurfaceSeam,h]
    · intro r h
      cases side <;> simp [sourceNativeSeam,sourceEndCollarRead,
        Completion.outerSurfaceSeam,Completion.innerSurfaceSeam,not_le.mpr h]
  · intro a z hz
    exact ⟨fun body => rank_outward_path_actual_derivative disk side body a z hz,
      ambient_actual_normal_and_cut disk side a z⟩
  · intro a z hz
    exact ⟨fun body => line_outward_path_actual_derivative disk side body a z hz,
      source_actual_normal_and_cut disk side a z⟩



open KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrientationAlongSmoothMaps
open private continuousTopForm_basis_ne_zero continuousTopForm_apply_basis_det from
  KnotHolonomy.ProofExecution20261113.CompletionNativeNormalOrientation

section ActualOrientation
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]

omit [IsManifold (𝓡 n) ∞ M] in
private theorem the_native_selected_transition_is_smooth
    (a b : OpenPartialHomeomorph M (Model n))
    (ha : a ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hb : b ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) :
    ContDiffOn ℝ ∞ (a.symm ≫ₕ b) (a.symm ≫ₕ b).source := by
  have hL : ContMDiffOn 𝓘(ℝ, Model n) (𝓡 n) ∞ a.symm a.target :=
    contMDiffOn_symm_of_mem_maximalAtlas ha
  have hR : ContMDiffOn (𝓡 n) 𝓘(ℝ, Model n) ∞ b b.source :=
    contMDiffOn_of_mem_maximalAtlas hb
  exact (hR.comp (hL.mono (fun _ hx => hx.1)) (fun _ hx => hx.2)).contDiffOn

private theorem selected_native_coefficient_continuous_on
    (O : SmoothOrientation (n:=n) M) (c : OpenPartialHomeomorph M (Model n))
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) :
    ContinuousOn (genuineNativeChartCoefficient O c) c.target := by
  let I := 𝓘(ℝ, Model n)
  let Z := c.target
  let D := c.symm
  have hD : ContMDiffOn I (𝓡 n) ∞ D Z := contMDiffOn_symm_of_mem_maximalAtlas hc
  have hDAt (z : Model n) (hz : z ∈ Z) : ContMDiffAt I (𝓡 n) ∞ D z :=
    hD.contMDiffAt (c.open_target.mem_nhds hz)
  let TZ : Set (TangentBundle I (Model n)) :=
    (Bundle.TotalSpace.proj : TangentBundle I (Model n) → Model n) ⁻¹' Z
  have ho : IsOpen TZ := c.open_target.preimage
    (FiberBundle.continuous_proj (Model n) (TangentSpace I : Model n → Type))
  have hTm : ContMDiffOn I.tangent (𝓡 n).tangent ∞ (tangentMap I (𝓡 n) D) TZ := by
    have hW := hD.contMDiffOn_tangentMapWithin (m:=∞) (by simp) c.open_target.uniqueMDiffOn
    apply hW.congr
    intro w hw
    exact (tangentMapWithin_eq_tangentMap (c.open_target.uniqueMDiffOn w.proj hw)
      ((hDAt w.proj hw).mdifferentiableAt (by simp))).symm
  intro z hz
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : (x : Model n) → Fin n → TangentSpace I x :=
    fun x i => (NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm (b i)
  have frame (i : Fin n) : ContMDiffAt I (𝓡 n).tangent ∞
      (fun x => (⟨D x,mfderiv I (𝓡 n) D x (v x i)⟩ : TangentBundle (𝓡 n) M)) z := by
    have hv : ContMDiffAt I I.tangent ∞
        (fun x => (⟨x,v x i⟩ : TangentBundle I (Model n))) z := by
      apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      exact contDiffAt_const
    let p : TangentBundle I (Model n) := ⟨z,v z i⟩
    have hp : p ∈ TZ := hz
    have hAt := hTm.contMDiffAt (ho.mem_nhds hp)
    change ContMDiffAt I (𝓡 n).tangent ∞
      (fun x => tangentMap I (𝓡 n) D (⟨x,v x i⟩ : TangentBundle I (Model n))) z
    exact hAt.comp z hv
  exact (same_physical_orientation_is_smooth_along_the_given_native_vectors I O D z
    (fun x i => mfderiv I (𝓡 n) D x (v x i)) (hDAt z hz) frame).continuousAt.continuousWithinAt

omit [IsManifold (𝓡 n) ∞ M] in
private theorem genuine_selected_chart_top_coefficient_ne_zero
    (O : SmoothOrientation (n:=n) M) (c : OpenPartialHomeomorph M (Model n))
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (z : Model n) (hz : z ∈ c.target) :
    genuineNativeChartCoefficient O c z ≠ 0 := by
  let I := 𝓘(ℝ, Model n)
  have hh : c.MDifferentiable (𝓡 n) I := by
    constructor
    · exact (contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)
  have hi : Injective (mfderiv I (𝓡 n) c.symm z) := hh.symm.mfderiv_injective hz
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
    (NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm.toLinearEquiv
  let w := fun i : Fin n => mfderiv I (𝓡 n) c.symm z (b i)
  have hw : LinearIndependent ℝ w := b.linearIndependent.map'
    (mfderiv I (𝓡 n) c.symm z).toLinearMap (LinearMap.ker_eq_bot.mpr hi)
  have hdim : Fintype.card (Fin n) = Module.finrank ℝ (TangentSpace (𝓡 n) (c.symm z)) := by
    change Fintype.card (Fin n) = Module.finrank ℝ (Model n)
    simp [Model]
  let B := basisOfLinearIndependentOfCardEqFinrank' w hw hdim
  have hB : (B : Fin n → TangentSpace (𝓡 n) (c.symm z)) = w :=
    coe_basisOfLinearIndependentOfCardEqFinrank' w hw hdim
  have hn := continuousTopForm_basis_ne_zero B (O.topForm (c.symm z)) (O.nonvanishing (c.symm z))
  have hw' : O.topForm (c.symm z) w ≠ 0 := by
    rw [← hB]
    exact hn
  exact hw'

private theorem generic_ordered_determinant_on_native_coordinates (o : (Model n) [⋀^Fin n]→L[ℝ] ℝ)
    (l : Model n →L[ℝ] Model n) :
    o (fun i => l ((EuclideanSpace.basisFun (Fin n) ℝ) i)) =
      o (fun i => (EuclideanSpace.basisFun (Fin n) ℝ) i) * LinearMap.det l.toLinearMap := by
  let B : Module.Basis (Fin n) ℝ (Model n) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have h := continuousTopForm_apply_basis_det B o (fun i => l (B i))
  have hD : B.det (fun i => l (B i)) = LinearMap.det l.toLinearMap := by
    change B.det (l.toLinearMap ∘ B) = _
    rw [Module.Basis.det_comp,Module.Basis.det_self,mul_one]
  rw [hD] at h
  exact h

omit [IsManifold (𝓡 n) ∞ M] in
private theorem genuine_native_orientation_change_by_actual_det
    (O : SmoothOrientation (n:=n) M) (a b : OpenPartialHomeomorph M (Model n))
    (ha : a ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hb : b ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (x : Model n) (hx : x ∈ (a.symm ≫ₕ b).source) :
    genuineNativeChartCoefficient O a x =
      genuineNativeChartCoefficient O b ((a.symm ≫ₕ b) x) *
        LinearMap.det (fderiv ℝ (a.symm ≫ₕ b) x).toLinearMap := by
  let I := 𝓘(ℝ, Model n)
  let Q := a.symm ≫ₕ b
  let z := Q x
  have hz : z ∈ b.target := b.map_source hx.2
  have hP : a.symm x = b.symm z := (b.left_inv hx.2).symm
  have he : a.symm =ᶠ[𝓝 x] (b.symm ∘ Q) := by
    filter_upwards [Q.open_source.mem_nhds hx] with y hy
    exact (b.left_inv hy.2).symm
  have hg : MDifferentiableAt I (𝓡 n) b.symm z :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hb).contMDiffAt (b.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hQ : MDifferentiableAt I I Q x :=
    ((the_native_selected_transition_is_smooth a b ha hb).contDiffAt (Q.open_source.mem_nhds hx)).differentiableAt (by simp) |>.mdifferentiableAt
  let L := mfderiv I (𝓡 n) b.symm z
  have hh : mfderiv I (𝓡 n) a.symm x = L.comp (fderiv ℝ Q x) := by
    have e := he.mfderiv_eq (I:=I) (I':=𝓡 n)
    rw [e,mfderiv_comp x hg hQ,mfderiv_eq_fderiv]
    apply ContinuousLinearMap.ext
    intro u
    rfl
  let F := (O.topForm (b.symm z)).compContinuousLinearMap L
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have h0 : genuineNativeChartCoefficient O a x = F (fun i => fderiv ℝ Q x (e i)) := by
    unfold genuineNativeChartCoefficient
    rw [hP,hh]
    rfl
  have h1 : genuineNativeChartCoefficient O b z = F (fun i => e i) := rfl
  rw [h0,h1]
  exact generic_ordered_determinant_on_native_coordinates F (fderiv ℝ Q x)

end ActualOrientation



open private signed_face_integrals_of_alignment from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalAtlasCutBoxesHaveTheirActualSignedReparametrizedFaces
open private native_sign_abs_jacobian native_sign_either from
  KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open private image_within_compact_measurable from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk

private def branchSign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

private theorem branchSign_injective : Injective branchSign := by
  intro a b h
  have ha : a = 0 ∨ a = 1 := by omega
  have hb : b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | norm_num [branchSign] at h

private theorem branchSign_either (i : Fin 2) : branchSign i = 1 ∨ branchSign i = -1 := by
  fin_cases i <;> norm_num [branchSign]

private theorem branchSign_square (i : Fin 2) : branchSign i * branchSign i = 1 := by
  fin_cases i <;> norm_num [branchSign]

private theorem native_sign_one_iff_positive (a : ℝ) : nativeOrientationSign a = 1 ↔ 0 < a := by
  unfold nativeOrientationSign
  split_ifs with h <;> norm_num [h]

private theorem native_sign_minus_one_iff_not_positive (a : ℝ) :
    nativeOrientationSign a = -1 ↔ ¬0 < a := by
  unfold nativeOrientationSign
  split_ifs with h <;> norm_num [h]

private theorem positive_slice_is_measurable {n : ℕ} {D : Set (Model n)} {f : Model n → ℝ}
    (hD : MeasurableSet D) (hf : ContinuousOn f D) : MeasurableSet (D ∩ {z | 0 < f z}) := by
  obtain ⟨V,hV,hEq⟩ := continuousOn_iff'.mp hf (Ioi (0 : ℝ)) isOpen_Ioi
  change MeasurableSet (D ∩ f ⁻¹' Ioi (0 : ℝ))
  rw [inter_comm,hEq]
  exact hV.measurableSet.inter hD

private theorem sign_on_measurable_piece {n : ℕ} {D : Set (Model n)} {f : Model n → ℝ}
    (hD : MeasurableSet D) (hf : ContinuousOn f D) (i : Fin 2) :
    MeasurableSet {z ∈ D | nativeOrientationSign (f z) = branchSign i} := by
  have hp := positive_slice_is_measurable hD hf
  have h0 : branchSign (0 : Fin 2) = 1 := rfl
  have h1 : branchSign (1 : Fin 2) = -1 := by norm_num [branchSign]
  have hh : i = 0 ∨ i = 1 := by omega
  rcases hh with rfl | rfl
  · rw [show {z ∈ D | nativeOrientationSign (f z) = branchSign (0 : Fin 2)} =
        D ∩ {z | 0 < f z} by
      ext z
      change (z ∈ D ∧ nativeOrientationSign (f z) = branchSign 0) ↔ z ∈ D ∧ 0 < f z
      rw [h0,native_sign_one_iff_positive]]
    exact hp
  · rw [show {z ∈ D | nativeOrientationSign (f z) = branchSign (1 : Fin 2)} =
        D \ (D ∩ {z | 0 < f z}) by
      ext z
      change (z ∈ D ∧ nativeOrientationSign (f z) = branchSign 1) ↔ z ∈ D ∧ ¬ (z ∈ D ∧ 0 < f z)
      rw [h1,native_sign_minus_one_iff_not_positive]
      tauto]
    exact hD.diff hp

private theorem sum_actual_finite_signed_pieces {X ι : Type*} [MeasurableSpace X]
    [Fintype ι] {μ : Measure X} (P : ι → Set X) (D : Set X) (f : X → ℝ)
    (hU : (⋃ j, P j) = D) (hm : ∀ j, MeasurableSet (P j))
    (hp : Pairwise (Disjoint on P)) (hi : ∀ j, IntegrableOn f (P j) μ) :
    (∫ z in D, f z ∂μ) = ∑ i, (∫ z in P i, f z ∂μ) := by
  classical
  have hAd : Pairwise (AEDisjoint μ on P) := fun i j hij => (hp hij).aedisjoint
  calc
    _ = ∫ z, f z ∂(∑ i, μ.restrict (P i)) := by
      rw [← Measure.sum_fintype,← Measure.restrict_iUnion_ae hAd (fun i => (hm i).nullMeasurableSet),hU]
    _ = _ := integral_finsetSum_measure (fun i _ => hi i)

private theorem actual_c3_face_signed_subdivision {n : ℕ}
    (U : Set (Model n)) (ψ : Model n → Model n) (D : Set (Model n))
    (c₀ c₁ l r : Model n → ℝ)
    (hD : IsCompact D) (hDU : D ⊆ U)
    (hψ : ContinuousOn ψ U) (hI : InjOn ψ U)
    (hC₀ : ContinuousOn c₀ D) (hC₁ : ContinuousOn c₁ (ψ '' D))
    (hCoef : ∀ z ∈ D, c₀ z ≠ 0 ∧ c₁ (ψ z) ≠ 0 ∧
      c₀ z = c₁ (ψ z) * LinearMap.det (fderiv ℝ ψ z).toLinearMap)
    (hl : IntegrableOn l D) (hr : IntegrableOn r (ψ '' D))
    (hCOV : ∀ E σ, MeasurableSet E → E ⊆ U → InjOn ψ E →
       (σ = 1 ∨ σ = -1) → (∀ z ∈ E, 0 ≤ σ * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
       (∫ z in E, l z) = σ * (∫ y in ψ '' E, r y)) :
    ActualSeamBoundaryBalance U ψ D c₀ c₁ l r := by
  classical
  let e₀ := fun z => nativeOrientationSign (c₀ z)
  let e₁ := fun z => nativeOrientationSign (c₁ z)
  let f₀ := fun z => -(e₀ z) * l z
  let f₁ := fun z => e₁ z * r z
  let P : (Fin 2 × Fin 2) → Set (Model n) := fun i =>
    {z ∈ D | e₀ z = branchSign i.1 ∧ e₁ (ψ z) = branchSign i.2}
  let em : (Fin n → ℝ) ≃ᵐ Model n :=
    KnotHolonomy.ProofExecution20261113.OriginalPhysicalAtlasCutBoxesHaveTheirActualSignedReparametrizedFaces.pack
  let S := fun j => ψ '' P j
  have hψD := hψ.mono hDU
  have hIm := hI.mono hDU
  have hC₁' : ContinuousOn (c₁ ∘ ψ) D := hC₁.comp hψD (fun z hz => ⟨z,hz,rfl⟩)
  have hM (j : Fin 2 × Fin 2) : MeasurableSet (P j) := by
    have a := sign_on_measurable_piece hD.measurableSet hC₀ j.1
    have b := sign_on_measurable_piece hD.measurableSet hC₁' j.2
    have e : P j = {z ∈ D | e₀ z = branchSign j.1} ∩
        {z ∈ D | e₁ (ψ z) = branchSign j.2} := by
      ext z
      simp only [P,Set.mem_inter_iff,Set.mem_ofPred_eq]
      tauto
    rw [e]
    exact a.inter b
  have hPD (j : Fin 2 × Fin 2) : P j ⊆ D := fun _ hz => hz.1
  have hMS (j : Fin 2 × Fin 2) : MeasurableSet (S j) :=
    image_within_compact_measurable hD (hPD j) (hM j) hψD hIm
  have hp : Pairwise (Disjoint on P) := by
    intro a b hab
    refine Set.disjoint_left.mpr ?_
    intro z hza hzb
    exact hab (Prod.ext
      (branchSign_injective (hza.2.1.symm.trans hzb.2.1))
      (branchSign_injective (hza.2.2.symm.trans hzb.2.2)))
  have hq : Pairwise (Disjoint on S) := by
    intro a b hab
    refine Set.disjoint_left.mpr ?_
    intro z
    rintro ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have e := hIm (hPD b hy) (hPD a hx) he
    exact Set.disjoint_left.mp (hp hab) hx (e ▸ hy)
  have find (a : ℝ) : ∃ i : Fin 2, nativeOrientationSign a = branchSign i := by
    rcases native_sign_either a with h | h
    · exact ⟨0,by simpa [branchSign] using h⟩
    · exact ⟨1,by simpa [branchSign] using h⟩
  have hU₀ : (⋃ j, P j) = D := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact hPD i hi
    · intro h
      obtain ⟨i,hi⟩ := find (c₀ x)
      obtain ⟨j,hj⟩ := find (c₁ (ψ x))
      exact mem_iUnion.mpr ⟨(i,j),h,hi,hj⟩
  have hU₁ : (⋃ j, S j) = ψ '' D := by
    rw [← hU₀, image_iUnion]
  have hSide₁ (i : Fin 2 × Fin 2) (z : Model n) (hz : z ∈ S i) :
      e₁ z = branchSign i.2 := by
    obtain ⟨u,hu,rfl⟩ := hz
    exact hu.2.2
  have hPartInt₀ (i : Fin 2 × Fin 2) : IntegrableOn f₀ (P i) :=
    (Integrable.const_mul (hl.mono_set (hPD i)) (-(branchSign i.1))).congr (by
      filter_upwards [ae_restrict_mem (hM i)] with z hz
      change -(branchSign i.1) * l z = -(e₀ z) * l z
      rw [hz.2.1])
  have hPartInt₁ (i : Fin 2 × Fin 2) : IntegrableOn f₁ (S i) :=
    (Integrable.const_mul (hr.mono_set (Set.image_mono (hPD i))) (branchSign i.2)).congr (by
      filter_upwards [ae_restrict_mem (hMS i)] with z hz
      change branchSign i.2 * r z = e₁ z * r z
      rw [hSide₁ i z hz])
  have hm : MeasurePreserving em volume volume := PiLp.volume_preserving_toLp (Fin n)
  have packed_back (C : Set (Model n)) : em '' (em.symm '' C) = C := by
    rw [image_image]
    ext z
    constructor
    · rintro ⟨v,hv,hEq⟩
      simpa only [Function.comp_apply,MeasurableEquiv.apply_symm_apply] using hEq ▸ hv
    · intro hz
      exact ⟨z,hz,em.apply_symm_apply z⟩
  have packed_integral (C : Set (Model n)) (f : Model n → ℝ) :
      (∫ z in em.symm '' C, (f ∘ em) z) = ∫ y in C, f y := by
    conv_rhs => rw [← packed_back C]
    exact (hm.setIntegral_image_emb em.measurableEmbedding f (em.symm '' C)).symm
  have hEach (j : Fin 2 × Fin 2) :
      SignedFaceAlignment U ψ (em.symm '' P j) (em.symm '' S j) (f₀ ∘ em) (f₁ ∘ em) l r ∧
      (∫ z in P j, f₀ z) = -(∫ z in S j, f₁ z) := by
    let α := branchSign j.1
    let β := branchSign j.2
    have hA : SignedFaceAlignment U ψ (em.symm '' P j) (em.symm '' S j) (f₀ ∘ em) (f₁ ∘ em) l r := by
      refine ⟨em.symm.measurableEmbedding.measurableSet_image' (hM j),
        em.symm.measurableEmbedding.measurableSet_image' (hMS j),?_,?_,?_, α*β,-α,β,?_,?_,?_,?_,?_,?_,?_⟩
      · rw [packed_back]
        exact (hPD j).trans hDU
      · change ψ '' (em '' (em.symm '' P j)) = em '' (em.symm '' S j)
        rw [packed_back,packed_back]
      · rw [packed_back]
        exact hI.mono ((hPD j).trans hDU)
      · rcases branchSign_either j.1 with a | a <;> rcases branchSign_either j.2 with b | b <;>
          norm_num [α,β,a,b]
      · intro z hz
        rw [packed_back] at hz
        have h := native_sign_abs_jacobian (hCoef z hz.1).2.1 (LinearMap.det (fderiv ℝ ψ z).toLinearMap)
        rw [← (hCoef z hz.1).2.2] at h
        change e₀ z * |LinearMap.det (fderiv ℝ ψ z).toLinearMap| =
          e₁ (ψ z) * LinearMap.det (fderiv ℝ ψ z).toLinearMap at h
        rw [hz.2.1,hz.2.2] at h
        calc
          0 ≤ |LinearMap.det (fderiv ℝ ψ z).toLinearMap| := abs_nonneg _
          _ = α * (α * |LinearMap.det (fderiv ℝ ψ z).toLinearMap|) := by
            rw [← mul_assoc,show α*α=1 from branchSign_square j.1,one_mul]
          _ = α * (β * LinearMap.det (fderiv ℝ ψ z).toLinearMap) := congrArg (α * ·) h
          _ = _ := by rw [mul_assoc]
      · rcases branchSign_either j.1 with a | a <;> norm_num [α,a]
      · exact branchSign_either j.2
      · rw [neg_mul,← mul_assoc,show α*α=1 from branchSign_square j.1,one_mul]
      · intro z hz
        obtain ⟨w,hw,rfl⟩ := hz
        change -(e₀ (em (em.symm w))) * l (em (em.symm w)) = -α * l (em (em.symm w))
        rw [em.apply_symm_apply,hw.2.1]
      · intro z hz
        obtain ⟨w,hw,rfl⟩ := hz
        change e₁ (em (em.symm w)) * r (em (em.symm w)) = β * r (em (em.symm w))
        rw [em.apply_symm_apply,hSide₁ j w hw]
    have hs := signed_face_integrals_of_alignment hA hCOV
    rw [packed_integral (P j) f₀,packed_integral (S j) f₁] at hs
    exact ⟨hA,hs⟩
  refine ⟨hD.image_of_continuousOn hψD,hCoef,⟨P,hM,hp,hU₀,hEach⟩,?_⟩
  change (∫ z in D, f₀ z) = -(∫ z in ψ '' D, f₁ z)
  rw [sum_actual_finite_signed_pieces P D f₀ hU₀ hM hp hPartInt₀,
    sum_actual_finite_signed_pieces S _ f₁ hU₁ hMS hq hPartInt₁,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => (hEach i).2)



private abbrev rankFaceInsertionLinear : Model 3 →L[ℝ] Model 4 :=
  packAmbient.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Model 3) ℝ)
private abbrev lineFaceInsertionLinear : Model 1 →L[ℝ] Model 2 :=
  packSource.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Model 1) ℝ)

private theorem actual_rank_face_insertion_smooth : ContDiff ℝ ∞ ambientFaceInsert :=
  rankFaceInsertionLinear.contDiff

private theorem actual_line_face_insertion_smooth : ContDiff ℝ ∞ sourceFaceInsert :=
  lineFaceInsertionLinear.contDiff

private theorem same_rank_cut_orientation_and_continuous_coefficients {knot : Representative}
    (disk : ImmersedDisk knot) (side : Bool) (a b : UnitS3) (D : Set (Model 3))
    (hD : D ⊆ nativeChartOverlap (n:=3) a b) :
    let ψ := nativeTangentialTransition (n:=3) a b
    ContinuousOn (rankCutCoefficient disk side a) D ∧
    ContinuousOn (rankCutCoefficient disk side b) (ψ '' D) ∧
    ∀ z ∈ D, rankCutCoefficient disk side a z ≠ 0 ∧
      rankCutCoefficient disk side b (ψ z) ≠ 0 ∧
      rankCutCoefficient disk side a z = rankCutCoefficient disk side b (ψ z) *
        LinearMap.det (fderiv ℝ ψ z).toLinearMap := by
  let G := CompletionGeometryAssembly.geometryData disk
  letI := G.ambientCharts
  letI := G.ambientManifold
  let ca := ambientNativeChart disk side a
  let cb := ambientNativeChart disk side b
  let O := G.ambientOrientation
  let ψ := nativeTangentialTransition (n:=3) a b
  let Q := rankSeamTransition disk side a b
  have ha := actual_ambient_b79_maximal disk side a
  have hb := actual_ambient_b79_maximal disk side b
  have hA (z : Model 3) (hz : z ∈ D) : ambientFaceInsert z ∈ ca.target :=
    (actual_ambient_face_at_native_zero disk side a b z (hD hz)).2.2.1.1
  have hB (z : Model 3) (hz : z ∈ D) : ambientFaceInsert (ψ z) ∈ cb.target :=
    (actual_ambient_face_at_native_zero disk side a b z (hD hz)).2.2.2.1.1
  constructor
  · exact (selected_native_coefficient_continuous_on O ca ha).comp
      actual_rank_face_insertion_smooth.continuous.continuousOn hA
  constructor
  · refine (selected_native_coefficient_continuous_on O cb hb).comp
      actual_rank_face_insertion_smooth.continuous.continuousOn ?_
    rintro _ ⟨z,hz,rfl⟩
    exact hB z hz
  intro z hz
  refine ⟨genuine_selected_chart_top_coefficient_ne_zero O ca ha _ (hA z hz),
    genuine_selected_chart_top_coefficient_ne_zero O cb hb _ (hB z hz),?_⟩
  have hc := actual_ambient_face_at_native_zero disk side a b z (hD hz)
  have h := genuine_native_orientation_change_by_actual_det O ca cb ha hb (ambientFaceInsert z) hc.2.2.1
  change genuineNativeChartCoefficient O ca (ambientFaceInsert z) =
      genuineNativeChartCoefficient O cb (Q (ambientFaceInsert z)) *
      LinearMap.det (fderiv ℝ Q (ambientFaceInsert z)).toLinearMap at h
  rw [hc.2.2.2.2.1,hc.2.2.2.2.2] at h
  exact h

private theorem same_line_cut_orientation_and_continuous_coefficients {knot : Representative}
    (disk : ImmersedDisk knot) (side : Bool) (a b : Circle) (D : Set (Model 1))
    (hD : D ⊆ nativeChartOverlap (n:=1) a b) :
    let ψ := nativeTangentialTransition (n:=1) a b
    ContinuousOn (lineCutCoefficient disk side a) D ∧
    ContinuousOn (lineCutCoefficient disk side b) (ψ '' D) ∧
    ∀ z ∈ D, lineCutCoefficient disk side a z ≠ 0 ∧
      lineCutCoefficient disk side b (ψ z) ≠ 0 ∧
      lineCutCoefficient disk side a z = lineCutCoefficient disk side b (ψ z) *
        LinearMap.det (fderiv ℝ ψ z).toLinearMap := by
  let G := CompletionGeometryAssembly.geometryData disk
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let ca := sourceNativeChart disk side a
  let cb := sourceNativeChart disk side b
  let O := G.surfaceOrientation
  let ψ := nativeTangentialTransition (n:=1) a b
  let Q := lineSeamTransition disk side a b
  have ha := actual_source_b89_maximal disk side a
  have hb := actual_source_b89_maximal disk side b
  have hA (z : Model 1) (hz : z ∈ D) : sourceFaceInsert z ∈ ca.target :=
    (actual_source_face_at_native_zero disk side a b z (hD hz)).2.2.1.1
  have hB (z : Model 1) (hz : z ∈ D) : sourceFaceInsert (ψ z) ∈ cb.target :=
    (actual_source_face_at_native_zero disk side a b z (hD hz)).2.2.2.1.1
  constructor
  · exact (selected_native_coefficient_continuous_on O ca ha).comp
      actual_line_face_insertion_smooth.continuous.continuousOn hA
  constructor
  · refine (selected_native_coefficient_continuous_on O cb hb).comp
      actual_line_face_insertion_smooth.continuous.continuousOn ?_
    rintro _ ⟨z,hz,rfl⟩
    exact hB z hz
  intro z hz
  refine ⟨genuine_selected_chart_top_coefficient_ne_zero O ca ha _ (hA z hz),
    genuine_selected_chart_top_coefficient_ne_zero O cb hb _ (hB z hz),?_⟩
  have hc := actual_source_face_at_native_zero disk side a b z (hD hz)
  have h := genuine_native_orientation_change_by_actual_det O ca cb ha hb (sourceFaceInsert z) hc.2.2.1
  change genuineNativeChartCoefficient O ca (sourceFaceInsert z) =
      genuineNativeChartCoefficient O cb (Q (sourceFaceInsert z)) *
      LinearMap.det (fderiv ℝ Q (sourceFaceInsert z)).toLinearMap at h
  rw [hc.2.2.2.2.1,hc.2.2.2.2.2] at h
  exact h


open private form relative difference tripleSum form_value form_basis basis_ext from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeThreeFormIsNaturalForActualChartChanges

private theorem actual_rank_read_uses_the_original_polynomial (A B : LocalRankRows) (x : E4) :
    originalRankT3 A B x = form A B x := by
  apply basis_ext
  intro i j k
  exact ((Classical.choose_spec
    the_same_weighted_relative_integrals_keep_their_actual_oriented_chart_values).1 A B x i j k).trans
    (form_basis A B x i j k).symm

private theorem actual_rank_read_continuous_on_the_compact_cut
    (A B : LocalRankRows) (χ : E4 → ℝ) {W : Set E4} (hW : IsOpen W)
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) W ∧ ContDiffOn ℝ ∞ (B i) W)
    (hχ : ContDiffOn ℝ ∞ χ W) {U : Set E3} (hU : MapsTo ambientFaceInsert U W) :
    ContinuousOn (originalRankFaceRead A B χ) U := by
  let v : Fin 3 → E4 := fun i => rankFaceInsertionLinear (b3 i)
  have hs := (KnotHolonomy.ProofExecution20261113.OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression.the_original_relative_transgression_differentiates_to_the_curvature_square_difference W A B hW hAB).1
  have hCoeff (i j k : Fin 4) : ContinuousOn (relative (difference A B) B i j k) W :=
    (hs i j k).continuousOn
  have hV : ContinuousOn (fun x => tripleSum
      (fun i j k => relative (difference A B) B i j k x) (v 0) (v 1) (v 2)) W := by
    apply continuousOn_finsetSum
    intro i hi
    apply continuousOn_finsetSum
    intro j hj
    apply continuousOn_finsetSum
    intro k hk
    exact (show ContinuousOn (fun _ : E4 => (v 0 i * v 1 j * v 2 k : ℝ)) W from continuousOn_const).smul (hCoeff i j k)
  have hform : ContinuousOn (fun z => originalRankT3 A B (ambientFaceInsert z) v) U := by
    apply (hV.comp actual_rank_face_insertion_smooth.continuous.continuousOn hU).congr
    intro z hz
    exact (congrArg (fun F : E4 [⋀^Fin 3]→L[ℝ] ℂ => F v)
      (actual_rank_read_uses_the_original_polynomial A B (ambientFaceInsert z))).trans
      (form_value A B (ambientFaceInsert z) v)
  have hcut := hχ.continuousOn.comp actual_rank_face_insertion_smooth.continuous.continuousOn hU
  have hread := hcut.mul
    ((Complex.continuous_re.comp_continuousOn hform).div_const (8 * Real.pi ^ 2))
  apply hread.congr
  intro z hz
  simp only [originalRankFaceRead,show ambientFaceInsert = rankFaceInsertionLinear from rfl,
    ContinuousLinearMap.fderiv, v]
  rfl

private theorem actual_line_read_continuous_on_the_compact_cut
    (A B : LocalLineRows) (χ : E2 → ℝ) {W : Set E2}
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) W ∧ ContDiffOn ℝ ∞ (B i) W)
    (hχ : ContDiffOn ℝ ∞ χ W) {U : Set E1} (hU : MapsTo sourceFaceInsert U W) :
    ContinuousOn (originalSourceFaceRead A B χ) U := by
  let v := lineFaceInsertionLinear b1
  have hcomp : ContinuousOn sourceFaceInsert U := actual_line_face_insertion_smooth.continuous.continuousOn
  have hsum : ContinuousOn (fun z => ∑ j : Fin 2, v j •
      (A j (sourceFaceInsert z) - B j (sourceFaceInsert z))) U := by
    apply continuousOn_finsetSum
    intro j hj
    exact (show ContinuousOn (fun _ : E1 => (v j : ℝ)) U from continuousOn_const).smul
      (((hAB j).1.continuousOn.sub (hAB j).2.continuousOn).comp hcomp hU)
  have hcut := hχ.continuousOn.comp hcomp hU
  have hread := hcut.mul ((Complex.continuous_re.comp_continuousOn
      (continuousOn_const.mul hsum : ContinuousOn
        (fun z => Complex.I * ∑ j : Fin 2, v j •
          (A j (sourceFaceInsert z) - B j (sourceFaceInsert z))) U)).div_const (2 * Real.pi))
  apply hread.congr
  intro z hz
  simp only [originalSourceFaceRead,show sourceFaceInsert = lineFaceInsertionLinear from rfl,
    ContinuousLinearMap.fderiv,v]
  rfl

private theorem actual_tangential_determinant_continuous {n : ℕ}
    {ψ : Model n → Model n} {U : Set (Model n)} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U) :
    ContinuousOn (fun z => LinearMap.det (fderiv ℝ ψ z).toLinearMap) U := by
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ ψ) U := hψ.fderiv_of_isOpen hU (by simp)
  have he (i j : Fin n) : ContDiffOn ℝ ∞ (fun x =>
      (PiLp.proj 2 (fun _ : Fin n => ℝ) i : Model n →L[ℝ] ℝ)
        (fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin n) ℝ j))) U :=
    (PiLp.proj 2 (fun _ : Fin n => ℝ) i : Model n →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hd.clm_apply contDiffOn_const)
  have hsum : ContDiffOn ℝ ∞ (fun x => ∑ perm ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      (((Equiv.Perm.sign perm : ℤ) : ℝ)) *
        ∏ i ∈ (Finset.univ : Finset (Fin n)), (PiLp.proj 2 (fun _ : Fin n => ℝ) (perm i) : Model n →L[ℝ] ℝ)
          (fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin n) ℝ i))) U := by
    apply ContDiffOn.sum
    intro perm hperm
    refine contDiffOn_const.mul ?_
    apply contDiffOn_prod
    intro i hi
    exact he (perm i) i
  have h : ContDiffOn ℝ ∞ (fun x => e.det
      (fun i => fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin n) ℝ i))) U := by
    simpa only [e, Module.Basis.det_apply, Matrix.det_apply', Module.Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, PiLp.proj_apply] using hsum
  apply h.continuousOn.congr
  intro z hz
  change LinearMap.det (fderiv ℝ ψ z).toLinearMap =
    e.det ((fderiv ℝ ψ z).toLinearMap ∘ e)
  rw [Module.Basis.det_comp,Module.Basis.det_self,mul_one]

/-- The unsigned readouts passed to the four measured sign pieces are forced
by the actual original compact cut and smooth reference reads. No smallness,
absolute continuity, or integral equality is an assumption here. -/
private theorem native_unsigned_seam_reads_integrable {n : ℕ}
    {D U : Set (Model n)} {ψ : Model n → Model n} {read₀ read₁ : Model n → ℝ}
    (hD : IsCompact D) (hDU : D ⊆ U) (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hr : ContinuousOn read₁ (ψ '' D))
    (hrow : ∀ z ∈ U, read₀ z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * read₁ (ψ z)) :
    IntegrableOn read₀ D ∧ IntegrableOn read₁ (ψ '' D) := by
  have hψ' := hψ.continuousOn.mono hDU
  have hdet := (actual_tangential_determinant_continuous hU hψ).mono hDU
  have hcont := hdet.mul (hr.comp hψ' (mapsTo_image ψ D))
  refine ⟨(hcont.congr ?_).integrableOn_compact hD,hr.integrableOn_compact (hD.image_of_continuousOn hψ')⟩
  exact fun z hz => hrow z (hDU hz)


theorem the_same_original_body_end_seam_faces_cancel_with_their_actual_chart_signs : ExpectedWholeB2786 := by
  intro knot disk side
  refine ⟨genuine_original_seam_incidence disk side,?_,?_,?_⟩
  · intro z
    exact actual_ordered_source_is_the_same_ambient_seam disk side z (actualSeamZero disk)
  · intro a b D A B g h χ
    let G := CompletionGeometryAssembly.geometryData disk
    letI := G.ambientCharts
    letI := G.ambientManifold
    let U := nativeChartOverlap (n:=3) a b
    let U' := nativeChartOverlap (n:=3) b a
    let Q := rankSeamTransition disk side a b
    let ψ := nativeTangentialTransition (n:=3) a b
    let lt := originalRankFaceRead (originalRankGaugeRechart Q g h A)
      (originalRankGaugeRechart Q g h B) (χ ∘ Q)
    let rt := originalRankFaceRead A B χ
    dsimp only
    intro hD hDU _hReg hAB hg hh hInv hw _hl _hr
    have hU : IsOpen U := native_chart_overlap_open (n:=3) a b
    have hU' : IsOpen U' := native_chart_overlap_open (n:=3) b a
    have hψ : ContDiffOn ℝ ∞ ψ U := native_transition_smooth (n:=3) a b
    have hQ : ContDiffOn ℝ ∞ Q Q.source := the_native_selected_transition_is_smooth _ _
      (actual_ambient_b79_maximal disk side a) (actual_ambient_b79_maximal disk side b)
    have hJ : MapsTo ambientFaceInsert U Q.source := fun z hz =>
      (actual_ambient_face_at_native_zero disk side a b z hz).2.2.1
    have hJ' : MapsTo ambientFaceInsert U' Q.target := fun z hz =>
      (actual_ambient_face_at_native_zero disk side b a z hz).2.2.1
    have hm : EqOn (Q ∘ ambientFaceInsert) (ambientFaceInsert ∘ ψ) U := fun z hz =>
      (actual_ambient_face_at_native_zero disk side a b z hz).2.2.2.2.1
    have hj : ∀ z ∈ U, LinearMap.det (fderiv ℝ Q (ambientFaceInsert z)).toLinearMap =
        LinearMap.det (fderiv ℝ ψ z).toLinearMap := fun z hz =>
      (actual_ambient_face_at_native_zero disk side a b z hz).2.2.2.2.2
    have T := (Classical.choose_spec the_same_weighted_relative_integrals_keep_their_actual_oriented_chart_values).2
      Q.source Q.target Q A B g h χ Q.open_source Q.open_target (fun _ hz => Q.map_source hz) hQ hAB hg hh hInv hw
    have hR := T.2.2.2 U U' ambientFaceInsert ambientFaceInsert ψ hU hU' hJ hJ'
      (native_transition_maps (n:=3) a b) actual_rank_face_insertion_smooth.contDiffOn
      actual_rank_face_insertion_smooth.contDiffOn hψ hm
    have hRight := actual_rank_read_continuous_on_the_compact_cut A B χ Q.open_target hAB hw (hJ'.mono (Set.image_subset_iff.mpr (fun z hz => native_transition_maps (n:=3) a b (hDU hz))) Subset.rfl)
    obtain ⟨hl,hr⟩ := native_unsigned_seam_reads_integrable hD hDU hU hψ hRight hR.1
    obtain ⟨hC₀,hC₁,hCoef⟩ := same_rank_cut_orientation_and_continuous_coefficients disk side a b D hDU
    refine ⟨hm,hj,?_⟩
    exact actual_c3_face_signed_subdivision U ψ D _ _ lt rt hD hDU hψ.continuousOn
      (native_transition_inj (n:=3) a b) hC₀ hC₁ hCoef hl hr hR.2
  · intro a b D A B g χ
    let G := CompletionGeometryAssembly.geometryData disk
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let U := nativeChartOverlap (n:=1) a b
    let U' := nativeChartOverlap (n:=1) b a
    let Q := lineSeamTransition disk side a b
    let ψ := nativeTangentialTransition (n:=1) a b
    let lt := originalSourceFaceRead (originalLineGaugeRechart Q g A)
      (originalLineGaugeRechart Q g B) (χ ∘ Q)
    let rt := originalSourceFaceRead A B χ
    dsimp only
    intro hD hDU hAB hg hw _hl _hr
    have hU : IsOpen U := native_chart_overlap_open (n:=1) a b
    have hU' : IsOpen U' := native_chart_overlap_open (n:=1) b a
    have hψ : ContDiffOn ℝ ∞ ψ U := native_transition_smooth (n:=1) a b
    have hQ : ContDiffOn ℝ ∞ Q Q.source := the_native_selected_transition_is_smooth _ _
      (actual_source_b89_maximal disk side a) (actual_source_b89_maximal disk side b)
    have hJ : MapsTo sourceFaceInsert U Q.source := fun z hz =>
      (actual_source_face_at_native_zero disk side a b z hz).2.2.1
    have hJ' : MapsTo sourceFaceInsert U' Q.target := fun z hz =>
      (actual_source_face_at_native_zero disk side b a z hz).2.2.1
    have hm : EqOn (Q ∘ sourceFaceInsert) (sourceFaceInsert ∘ ψ) U := fun z hz =>
      (actual_source_face_at_native_zero disk side a b z hz).2.2.2.2.1
    have hj : ∀ z ∈ U, LinearMap.det (fderiv ℝ Q (sourceFaceInsert z)).toLinearMap =
        LinearMap.det (fderiv ℝ ψ z).toLinearMap := fun z hz =>
      (actual_source_face_at_native_zero disk side a b z hz).2.2.2.2.2
    have T := the_same_weighted_axis_integrals_keep_their_actual_oriented_chart_values
      Q.source Q.target Q A B g χ Q.open_source Q.open_target (fun _ hz => Q.map_source hz) hQ hAB hg hw
    have hR := T.2.2.2 U U' sourceFaceInsert sourceFaceInsert ψ hU hU' hJ hJ'
      (native_transition_maps (n:=1) a b) actual_line_face_insertion_smooth.contDiffOn
      actual_line_face_insertion_smooth.contDiffOn hψ hm
    have hRight := actual_line_read_continuous_on_the_compact_cut A B χ hAB hw (hJ'.mono (Set.image_subset_iff.mpr (fun z hz => native_transition_maps (n:=1) a b (hDU hz))) Subset.rfl)
    obtain ⟨hl,hr⟩ := native_unsigned_seam_reads_integrable hD hDU hU hψ hRight hR.1
    obtain ⟨hC₀,hC₁,hCoef⟩ := same_line_cut_orientation_and_continuous_coefficients disk side a b D hDU
    refine ⟨hm,hj,?_⟩
    exact actual_c3_face_signed_subdivision U ψ D _ _ lt rt hD hDU hψ.continuousOn
      (native_transition_inj (n:=1) a b) hC₀ hC₁ hCoef hl hr hR.2



private theorem actual_rank_pack_last_is_the_time_column :
    packAmbient ((0 : Model 3),1) = EuclideanSpace.basisFun (Fin 4) ℝ (Fin.last 3) := by
  apply packAmbient.symm.injective
  rw [packAmbient.symm_apply_apply]
  rw [EuclideanSpace.basisFun_apply]
  apply Prod.ext
  · ext i
    fin_cases i <;> rfl
  · rfl

private theorem actual_line_pack_last_is_the_time_column :
    packSource ((0 : Model 1),1) = EuclideanSpace.basisFun (Fin 2) ℝ (Fin.last 1) := by
  apply packSource.symm.injective
  rw [packSource.symm_apply_apply]
  rw [EuclideanSpace.basisFun_apply]
  apply Prod.ext
  · ext i
    fin_cases i
    rfl
  · rfl

private theorem physical_packed_normal_derivative {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (pack : (V × ℝ) ≃L[ℝ] E) (body : Bool) (z : V) (n : E)
    (hn : pack (0,1) = n) {f : ℝ → E}
    (hf : f =ᶠ[𝓝 0] (fun r => pack (z,signedOutwardRadius body r))) :
    HasDerivAt f ((if body then (1 : ℝ) else -1) • n) 0 := by
  have h := (hasDerivAt_const (0 : ℝ) (pack (z,0))).add
    ((signed_outward_radial_derivative body).smul_const n)
  have hE : f =ᶠ[𝓝 0] (fun r => pack (z,0) + signedOutwardRadius body r • n) := by
    filter_upwards [hf] with r hr
    rw [hr,← hn,← map_smul,← map_add]
    congr 1
    simp
  have h0 : (0 : E) + (if body then (1 : ℝ) else -1) • n =
                  (if body then (1 : ℝ) else -1) • n := zero_add _
  rw [h0] at h
  exact h.congr_of_eventuallyEq hE

/-- The *full packed derivative* of the actual seam's radial curve is the
same ordered last basis vector fed to the outward-first top-form coefficient.
Thus a sign on the named collar coordinate is not being substituted for an
unrelated normal in the pullback. -/
theorem actual_original_rank_normal_column {knot : Representative} (disk : ImmersedDisk knot)
    (side body : Bool) (a : UnitS3) (z : Model 3) (hz : z ∈ (chartAt (Model 3) a).target) :
    HasDerivAt (fun r => ambientNativeChart disk side a (rankOutwardSeamPath disk side body a z r))
      ((if body then (1 : ℝ) else -1) • EuclideanSpace.basisFun (Fin 4) ℝ (Fin.last 3)) 0 := by
  apply physical_packed_normal_derivative packAmbient body z _ actual_rank_pack_last_is_the_time_column
  filter_upwards [realSeamTime_retains_outward_near_zero disk body] with r hr
  let t := actualRealSeamTime disk (signedOutwardRadius body r)
  change ambientNativeChart disk side a
    (ambientNativeSeam disk side ((chartAt (Model 3) a).symm z,t)) = _
  rw [actual_ambient_chart_coordinates_at_seam,(chartAt (Model 3) a).right_inv hz]
  exact congrArg (fun s : ℝ => packAmbient (z,s)) hr

theorem actual_original_ordered_line_normal_column {knot : Representative} (disk : ImmersedDisk knot)
    (side body : Bool) (a : Circle) (z : Model 1) (hz : z ∈ (chartAt (Model 1) a).target) :
    HasDerivAt (fun r => sourceNativeChart disk side a (lineOutwardSeamPath disk side body a z r))
      ((if body then (1 : ℝ) else -1) • EuclideanSpace.basisFun (Fin 2) ℝ (Fin.last 1)) 0 := by
  apply physical_packed_normal_derivative packSource body z _ actual_line_pack_last_is_the_time_column
  filter_upwards [realSeamTime_retains_outward_near_zero disk body] with r hr
  let t := actualRealSeamTime disk (signedOutwardRadius body r)
  change sourceNativeChart disk side a
    (sourceNativeSeam disk side ((chartAt (Model 1) a).symm z,t)) = _
  rw [actual_source_chart_coordinates_at_seam,(chartAt (Model 1) a).right_inv hz]
  exact congrArg (fun s : ℝ => packSource (z,s)) hr

end KnotHolonomy.ProofExecution20261113.OriginalCompletedSeamFacesCancelWithTheirActualChartSigns
