import KnotHolonomy.Geometry.SurfaceRelativeMorse
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! Native intrinsic boundary charts, with unchanged subtype topology.
No collar, nonempty boundary, frame or immersion certificate is assumed. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
namespace KnotHolonomy.Geometry.SurfaceBoundaryAtlas
open SurfaceLocalGeometry SurfaceBoundaryDefiningFunction SurfaceRelativeMorse

abbrev tangentCoordinate : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1

def boundaryLine (a t : ℝ) : HalfPlane :=
  ⟨(t + a) • tangentVector, by simp [tangentVector]⟩

@[simp] theorem boundaryLine_normal (a t : ℝ) : boundaryModel (boundaryLine a t) 0 = 0 := by
  simp [boundaryLine, tangentVector]
@[simp] theorem boundaryLine_tangent (a t : ℝ) : boundaryModel (boundaryLine a t) 1 = t + a := by
  simp [boundaryLine, tangentVector]

theorem boundaryLine_continuous (a : ℝ) : Continuous (boundaryLine a) := by
  apply Continuous.subtype_mk
  fun_prop

theorem boundaryLine_contMDiff (a : ℝ) : ContMDiff 𝓘(ℝ) boundaryModel ∞ (boundaryLine a) := by
  intro t
  apply contMDiffAt_iff.mpr
  refine ⟨(boundaryLine_continuous a).continuousAt, ?_⟩
  have h : ContDiff ℝ ∞ (fun s : ℝ => (s+a) • tangentVector) := by fun_prop
  simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id,
    chartAt_self_eq, PartialEquiv.refl_coe, Function.comp_def, boundaryLine,
    mfld_simps, modelWithCornersEuclideanHalfSpace_apply] using h.contDiffAt.contDiffWithinAt (s := range 𝓘(ℝ))

variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]

abbrev Boundary := ↥(boundaryModel.boundary S)

def boundaryOffset (p : Boundary (S := S)) : ℝ := extChartAt boundaryModel (p : S) (p : S) 1

def boundaryCoordinate (p : Boundary (S := S)) (q : S) : ℝ :=
  tangentCoordinate (extChartAt boundaryModel (p : S) q) - boundaryOffset p

theorem boundaryCoordinate_contMDiffOn (p : Boundary (S := S)) :
    ContMDiffOn boundaryModel 𝓘(ℝ) ∞ (boundaryCoordinate p) (chartAt HalfPlane (p : S)).source := by
  intro q hq
  exact (tangentCoordinate.contDiff.contMDiff.contMDiffAt.comp q
    (contMDiffAt_extChartAt' (I := boundaryModel) (n := ∞) hq)).sub contMDiffAt_const |>.contMDiffWithinAt

theorem boundaryLine_boundaryCoordinate (p q : Boundary (S := S))
    (hq : (q : S) ∈ (chartAt HalfPlane (p : S)).source) :
    boundaryLine (boundaryOffset p) (boundaryCoordinate p (q : S)) =
      chartAt HalfPlane (p : S) (q : S) := by
  apply Subtype.ext
  ext i
  fin_cases i
  · have hzero := (maximalChart_boundary_iff (chartAt HalfPlane (p : S))
      (IsManifold.chart_mem_maximalAtlas (I := boundaryModel) (n := ∞) (p : S)) hq).mp q.property
    simpa [boundaryLine, tangentVector, modelWithCornersEuclideanHalfSpace_apply,
      OpenPartialHomeomorph.extend_coe, extChartAt, Function.comp_apply] using hzero.symm
  · simp [boundaryLine, boundaryCoordinate, tangentCoordinate, tangentVector]

def boundaryTarget (p : Boundary (S := S)) : Set ℝ :=
  boundaryLine (boundaryOffset p) ⁻¹' (chartAt HalfPlane (p : S)).target

omit [IsManifold boundaryModel ∞ S] in
theorem boundaryTarget_isOpen (p : Boundary (S := S)) : IsOpen (boundaryTarget p) :=
  (chartAt HalfPlane (p : S)).open_target.preimage (boundaryLine_continuous _)

theorem boundary_inverse_mem (p : Boundary (S := S)) {t : ℝ} (ht : t ∈ boundaryTarget p) :
    boundaryModel.IsBoundaryPoint ((chartAt HalfPlane (p : S)).symm (boundaryLine (boundaryOffset p) t)) := by
  apply (maximalChart_boundary_iff _
    (IsManifold.chart_mem_maximalAtlas (I := boundaryModel) (n := ∞) (p : S))
    ((chartAt HalfPlane (p : S)).map_target ht)).mpr
  change boundaryModel ((chartAt HalfPlane (p : S))
    ((chartAt HalfPlane (p : S)).symm (boundaryLine (boundaryOffset p) t))) 0 = 0
  rw [(chartAt HalfPlane (p : S)).right_inv ht]
  exact boundaryLine_normal _ _

def boundaryChartInverse (p : Boundary (S := S)) (t : ℝ) : Boundary (S := S) := by
  classical
  exact if ht : t ∈ boundaryTarget p then
    ⟨(chartAt HalfPlane (p : S)).symm (boundaryLine (boundaryOffset p) t), boundary_inverse_mem p ht⟩
  else p

theorem boundaryChartInverse_val (p : Boundary (S := S)) {t : ℝ}
    (ht : t ∈ boundaryTarget p) :
    (boundaryChartInverse p t : S) =
      (chartAt HalfPlane (p : S)).symm (boundaryLine (boundaryOffset p) t) := by
  simp only [boundaryChartInverse, dite_eq_left ht]

def boundaryChart (p : Boundary (S := S)) : OpenPartialHomeomorph (Boundary (S := S)) ℝ where
  toFun q := boundaryCoordinate p (q : S)
  invFun := boundaryChartInverse p
  source := Subtype.val ⁻¹' (chartAt HalfPlane (p : S)).source
  target := boundaryTarget p
  map_source' q hq := by
    change boundaryLine (boundaryOffset p) (boundaryCoordinate p (q : S)) ∈
      (chartAt HalfPlane (p : S)).target
    rw [boundaryLine_boundaryCoordinate p q hq]
    exact (chartAt HalfPlane (p : S)).map_source hq
  map_target' t ht := by
    rw [mem_preimage, boundaryChartInverse_val p ht]
    exact (chartAt HalfPlane (p : S)).map_target ht
  left_inv' q hq := by
    have ht : boundaryCoordinate p (q : S) ∈ boundaryTarget p := by
      change boundaryLine (boundaryOffset p) (boundaryCoordinate p (q : S)) ∈
        (chartAt HalfPlane (p : S)).target
      rw [boundaryLine_boundaryCoordinate p q hq]
      exact (chartAt HalfPlane (p : S)).map_source hq
    apply Subtype.ext
    rw [boundaryChartInverse_val p ht, boundaryLine_boundaryCoordinate p q hq]
    exact (chartAt HalfPlane (p : S)).left_inv hq
  right_inv' t ht := by
    rw [boundaryChartInverse_val p ht]
    change tangentCoordinate (boundaryModel ((chartAt HalfPlane (p : S))
      ((chartAt HalfPlane (p : S)).symm (boundaryLine (boundaryOffset p) t)))) - boundaryOffset p = t
    rw [(chartAt HalfPlane (p : S)).right_inv ht]
    simp [tangentCoordinate, boundaryLine, tangentVector]
  open_source := (chartAt HalfPlane (p : S)).open_source.preimage continuous_subtype_val
  open_target := boundaryTarget_isOpen p
  continuousOn_toFun := (boundaryCoordinate_contMDiffOn p).continuousOn.comp
    continuous_subtype_val.continuousOn (fun _ hq => hq)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_induced_rng.mpr
    have hEq : (fun t : boundaryTarget p => (boundaryChartInverse p t : S)) =
        (fun t : boundaryTarget p => (chartAt HalfPlane (p : S)).symm
          (boundaryLine (boundaryOffset p) (t : ℝ))) := by
      funext t
      exact boundaryChartInverse_val p t.property
    change Continuous (fun t : boundaryTarget p => (boundaryChartInverse p t : S))
    rw [hEq]
    exact ((chartAt HalfPlane (p : S)).continuousOn_symm.comp
      (boundaryLine_continuous _).continuousOn (fun _ ht => ht)).domRestrict

@[simp] theorem boundaryChart_apply (p q : Boundary (S := S)) :
    boundaryChart p q = boundaryCoordinate p (q : S) := rfl
@[simp] theorem boundaryChart_source (p : Boundary (S := S)) :
    (boundaryChart p).source = Subtype.val ⁻¹' (chartAt HalfPlane (p : S)).source := rfl
@[simp] theorem boundaryChart_target (p : Boundary (S := S)) :
    (boundaryChart p).target = boundaryTarget p := rfl

theorem boundaryChart_symm_val (p : Boundary (S := S)) {t : ℝ}
    (ht : t ∈ (boundaryChart p).target) :
    ((boundaryChart p).symm t : S) =
      (chartAt HalfPlane (p : S)).symm (boundaryLine (boundaryOffset p) t) :=
  boundaryChartInverse_val p ht

theorem boundaryChart_symm_val_contMDiffOn (p : Boundary (S := S)) :
    ContMDiffOn 𝓘(ℝ) boundaryModel ∞ (fun t : ℝ => ((boundaryChart p).symm t : S))
      (boundaryChart p).target := by
  have h := (contMDiffOn_chart_symm (I := boundaryModel) (n := ∞) (x := (p : S))).comp
    (boundaryLine_contMDiff (boundaryOffset p)).contMDiffOn (fun _ ht => ht)
  apply h.congr
  intro t ht
  exact boundaryChart_symm_val p ht

theorem boundaryChart_transition_contDiffOn (p q : Boundary (S := S)) :
    ContDiffOn ℝ ∞ ((boundaryChart p).symm.trans (boundaryChart q))
      ((boundaryChart p).symm.trans (boundaryChart q)).source := by
  let A := boundaryChart p
  let B := boundaryChart q
  have hMaps : MapsTo (fun t : ℝ => (A.symm t : S)) (A.symm.trans B).source
      (chartAt HalfPlane (q : S)).source := by
    intro t ht
    exact ht.2
  have hBase := (boundaryCoordinate_contMDiffOn q).comp
    ((boundaryChart_symm_val_contMDiffOn p).mono (fun _ ht => ht.1)) hMaps
  have hTrans : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (A.symm.trans B) (A.symm.trans B).source := by
    exact hBase.congr (fun _ _ => rfl)
  exact contMDiffOn_iff_contDiffOn.mp hTrans

@[instance_reducible] def nativeBoundaryChartedSpace : ChartedSpace ℝ (Boundary (S := S)) where
  atlas := range (boundaryChart (S := S))
  chartAt := boundaryChart
  mem_chart_source p := mem_chart_source HalfPlane (p : S)
  chart_mem_atlas p := ⟨p, rfl⟩

theorem native_boundary_isManifold :
    letI := nativeBoundaryChartedSpace (S := S)
    IsManifold 𝓘(ℝ) ∞ (Boundary (S := S)) := by
  let _ := nativeBoundaryChartedSpace (S := S)
  apply isManifold_of_contDiffOn 𝓘(ℝ) ∞ (Boundary (S := S))
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  simpa only [mfld_simps] using boundaryChart_transition_contDiffOn p q


/-- Tangential translation of the actual half-plane; the normal coordinate is fixed. -/
def tangentTranslation (a : ℝ) : HalfPlane ≃ₜ HalfPlane where
  toFun x := ⟨x.val - a • tangentVector, by simpa [tangentVector] using x.property⟩
  invFun x := ⟨x.val + a • tangentVector, by simpa [tangentVector] using x.property⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

theorem tangentTranslation_contMDiff (a : ℝ) :
    ContMDiff boundaryModel boundaryModel ∞ (tangentTranslation a) := by
  intro x
  apply contMDiffAt_iff.mpr
  refine ⟨(tangentTranslation a).continuous.continuousAt, ?_⟩
  have h : ContDiff ℝ ∞ (fun y : Plane => y-a • tangentVector) := by fun_prop
  have hEq : EqOn (writtenInExtChartAt boundaryModel boundaryModel x (tangentTranslation a))
      (fun y : Plane => y-a • tangentVector) (range boundaryModel) := by
    rintro y ⟨z, rfl⟩
    simp [writtenInExtChartAt, chartAt_self_eq, tangentTranslation,
      modelWithCornersEuclideanHalfSpace_apply,
      modelWithCornersEuclideanHalfSpace_symm_apply_of_le z.property]
  exact h.contDiffWithinAt.congr hEq (hEq (mem_range_self x))

theorem tangentTranslation_symm_contMDiff (a : ℝ) :
    ContMDiff boundaryModel boundaryModel ∞ (tangentTranslation a).symm := by
  convert tangentTranslation_contMDiff (-a) using 1
  funext x
  apply Subtype.ext
  simp [tangentTranslation]

/-- The target chart is centered in exactly the same tangent coordinate as the boundary chart. -/
def centeredSurfaceChart (p : Boundary (S := S)) : OpenPartialHomeomorph S HalfPlane :=
  (chartAt HalfPlane (p : S)).transHomeomorph (tangentTranslation (boundaryOffset p))

omit [IsManifold boundaryModel ∞ S] in
@[simp] theorem centeredSurfaceChart_source (p : Boundary (S := S)) :
    (centeredSurfaceChart p).source = (chartAt HalfPlane (p : S)).source := rfl

theorem centeredSurfaceChart_mem_maximalAtlas (p : Boundary (S := S)) :
    centeredSurfaceChart p ∈ IsManifold.maximalAtlas boundaryModel ∞ S := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (tangentTranslation_contMDiff _).comp_contMDiffOn
      (contMDiffOn_chart (I := boundaryModel) (n := ∞) (x := (p : S)))
  · have hMaps : MapsTo (tangentTranslation (boundaryOffset p)).symm
        (centeredSurfaceChart p).target (chartAt HalfPlane (p : S)).target := by
      intro x hx
      exact hx
    exact (contMDiffOn_chart_symm (I := boundaryModel) (n := ∞) (x := (p : S))).comp
      (tangentTranslation_symm_contMDiff _).contMDiffOn hMaps

/-- Explicit product-to-Euclidean complement; no norm identification is asserted. -/
def boundaryComplement : (ℝ × ℝ) ≃L[ℝ] Plane := by
  let A : (ℝ × ℝ) →L[ℝ] Plane :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight normalVector +
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight tangentVector
  let B : Plane →L[ℝ] (ℝ × ℝ) := tangentCoordinate.prod normalCoordinate
  apply ContinuousLinearEquiv.equivOfInverse A B
  · intro x
    apply Prod.ext <;> simp [A, B, tangentCoordinate, normalCoordinate]
  · intro x
    change x 0 • normalVector + x 1 • tangentVector = x
    exact (vector_eq_coordinates x).symm

@[simp] theorem boundaryComplement_apply (s r : ℝ) :
    boundaryComplement (s,r) = r • normalVector+s • tangentVector := rfl

/-- Exact linear normal form on the entire valid source-chart target. -/
theorem boundary_inclusion_linearEqOn (p : Boundary (S := S)) :
    EqOn ((centeredSurfaceChart p).extend boundaryModel ∘
      (Subtype.val : Boundary (S := S) → S) ∘ (boundaryChart p).symm)
      (boundaryComplement ∘ (fun s : ℝ => (s,0))) (boundaryChart p).target := by
  intro t ht
  change boundaryModel ((tangentTranslation (boundaryOffset p))
    ((chartAt HalfPlane (p : S)) ((boundaryChart p).symm t : S))) = boundaryComplement (t,0)
  rw [boundaryChart_symm_val p ht, (chartAt HalfPlane (p : S)).right_inv ht]
  ext i
  fin_cases i <;> simp [tangentTranslation, boundaryLine, boundaryComplement_apply,
    normalVector, tangentVector]

/-- Genuine fixed-complement immersion from the generated atlas and exact centered slice. -/
theorem native_boundary_inclusion_isImmersion :
    letI := nativeBoundaryChartedSpace (S := S)
    IsImmersionOfComplement ℝ 𝓘(ℝ) boundaryModel ∞
      (Subtype.val : Boundary (S := S) → S) := by
  let _ := nativeBoundaryChartedSpace (S := S)
  let _ : IsManifold 𝓘(ℝ) ∞ (Boundary (S := S)) := native_boundary_isManifold
  intro p
  apply IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    boundaryComplement (boundaryChart p) (centeredSurfaceChart p)
    (mem_chart_source HalfPlane (p : S)) (mem_chart_source HalfPlane (p : S))
    (IsManifold.chart_mem_maximalAtlas p) (centeredSurfaceChart_mem_maximalAtlas p)
  simpa only [mfld_simps] using boundary_inclusion_linearEqOn p

theorem native_boundary_inclusion_contMDiff :
    letI := nativeBoundaryChartedSpace (S := S)
    ContMDiff 𝓘(ℝ) boundaryModel ∞ (Subtype.val : Boundary (S := S) → S) := by
  let _ := nativeBoundaryChartedSpace (S := S)
  exact native_boundary_inclusion_isImmersion.contMDiff

theorem native_boundary_geometry :
    letI := nativeBoundaryChartedSpace (S := S)
    IsManifold 𝓘(ℝ) ∞ (Boundary (S := S)) ∧
    ContMDiff 𝓘(ℝ) boundaryModel ∞ (Subtype.val : Boundary (S := S) → S) ∧
    Topology.IsEmbedding (Subtype.val : Boundary (S := S) → S) ∧
    IsImmersionOfComplement ℝ 𝓘(ℝ) boundaryModel ∞
      (Subtype.val : Boundary (S := S) → S) := by
  let _ := nativeBoundaryChartedSpace (S := S)
  exact ⟨native_boundary_isManifold, native_boundary_inclusion_contMDiff,
    IsEmbedding.subtypeVal, native_boundary_inclusion_isImmersion⟩



omit [IsManifold boundaryModel ∞ S] in
/-- The whole actual inverse extended target is smooth, as a restriction of the native chart inverse. -/
theorem fixedChart_inverse_contMDiffOn (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) :
    ContMDiffOn ordinaryModel boundaryModel ∞ (e.extend boundaryModel).symm
      (e.extend boundaryModel).target := by
  have hTarget : (e.extend boundaryModel).target = boundaryModel '' e.target := by
    rw [OpenPartialHomeomorph.extend_target, boundaryModel.image_eq]
  rw [hTarget]
  exact contMDiffOn_extend_symm he

omit [ChartedSpace HalfPlane S] [IsManifold boundaryModel ∞ S] in
/-- Genuine unique differentiation on the actual extended target of a fixed chart. -/
theorem fixedChart_target_uniqueDiff (e : OpenPartialHomeomorph S HalfPlane) :
    UniqueDiffOn ℝ (e.extend boundaryModel).target := by
  rw [OpenPartialHomeomorph.extend_target]
  exact boundaryModel.uniqueDiffOn_preimage e.open_target

/-- Inverse-chart tangent vector, differentiated on the actual extended target.
The output base is identified with p by the actual inverse law on e.source. -/
def fixedChartVector (e : OpenPartialHomeomorph S HalfPlane) (p : S) (v : Plane) :
    TangentSpace boundaryModel p :=
  mfderivWithin ordinaryModel boundaryModel (e.extend boundaryModel).symm
    (e.extend boundaryModel).target (e.extend boundaryModel p)
    ((NormedSpace.fromTangentSpace (e.extend boundaryModel p)).symm v)

omit [IsManifold boundaryModel ∞ S] in
/-- On the actual source, the target derivative equals the derivative within the model range. -/
theorem fixedChartVector_eq_range (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) {p : S} (hp : p ∈ e.source) (v : Plane) :
    fixedChartVector e p v =
      mfderivWithin ordinaryModel boundaryModel (e.extend boundaryModel).symm
        (range boundaryModel) (e.extend boundaryModel p)
        ((NormedSpace.fromTangentSpace (e.extend boundaryModel p)).symm v) := by
  have hy : e.extend boundaryModel p ∈ (e.extend boundaryModel).target :=
    (e.extend boundaryModel).map_source (by simpa only [OpenPartialHomeomorph.extend_source] using hp)
  have hd := (fixedChart_inverse_contMDiffOn e he _ hy).mdifferentiableWithinAt
    (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hEq := hd.mfderivWithin_mono_of_mem_nhdsWithin
    (boundaryModel.uniqueMDiffOn _ (mem_range_self (e p)))
    (e.extend_target_mem_nhdsWithin hp)
  unfold fixedChartVector
  rw [← hEq]

omit [IsManifold boundaryModel ∞ S] in
/-- The true fixed-chart forward differential sends the inverse frame back to v. -/
theorem fixedChartVector_coordinates (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) {p : S} (hp : p ∈ e.source) (v : Plane) :
    mvfderiv boundaryModel (e.extend boundaryModel) p (fixedChartVector e p v) = v := by
  rw [fixedChartVector_eq_range e he hp v, mvfderiv]
  have hC := mfderiv_extend_comp_mfderivWithin_extend_symm'
    (e := e) (I := boundaryModel) (IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞) he)
    (by simpa only [OpenPartialHomeomorph.extend_source] using hp)
  have hV := congrArg (fun A => A ((NormedSpace.fromTangentSpace (e.extend boundaryModel p)).symm v)) hC
  have hW := congrArg (fun w => (NormedSpace.fromTangentSpace (e.extend boundaryModel p)).toContinuousLinearMap w) hV
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at hW
  convert! hW using 1

/-- Native smoothness is obtained from the actual inverse tangent map on its unique-differential
extended target. It is asserted only on the actual maximal-chart source. -/
theorem fixedChartVector_contMDiffOn (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) (v : Plane) :
    ContMDiffOn boundaryModel boundaryModel.tangent ∞
      (fun p => (⟨p, fixedChartVector e p v⟩ : TangentBundle boundaryModel S)) e.source := by
  let input : S → TangentBundle ordinaryModel Plane := fun p =>
    (tangentBundleModelSpaceHomeomorph ordinaryModel).symm (e.extend boundaryModel p,v)
  have hConstant : ContMDiff ordinaryModel ordinaryModel.tangent ∞
      (fun y : Plane => (⟨y,v⟩ : TangentBundle ordinaryModel Plane)) := by
    rw [contMDiff_vectorSpace_iff_contDiff]
    exact contDiff_const
  have hInput : ContMDiffOn boundaryModel ordinaryModel.tangent ∞ input e.source := by
    convert! hConstant.comp_contMDiffOn (e.contMDiffOn_extend he) using 1
  have hT := (fixedChart_inverse_contMDiffOn e he).contMDiffOn_tangentMapWithin
    (m := ∞) (by simp) (fixedChart_target_uniqueDiff e).uniqueMDiffOn
  have hMaps : MapsTo input e.source
      (Bundle.TotalSpace.proj ⁻¹' (e.extend boundaryModel).target) := by
    intro p hp
    change e.extend boundaryModel p ∈ (e.extend boundaryModel).target
    exact (e.extend boundaryModel).map_source (by simpa only [OpenPartialHomeomorph.extend_source] using hp)
  apply (hT.comp hInput hMaps).congr
  intro p hp
  apply Bundle.TotalSpace.ext
  · exact ((e.extend boundaryModel).left_inv (by simpa only [OpenPartialHomeomorph.extend_source] using hp)).symm
  · exact HEq.rfl

/-- At a preferred chart center the constructed fixed frame is exactly the frozen inverse-chart tangent. -/
theorem fixedChartVector_preferred (p : S) (v : Plane) :
    fixedChartVector (chartAt HalfPlane p) p v = chartTangent p v := by
  exact fixedChartVector_eq_range _ (IsManifold.chart_mem_maximalAtlas (I := boundaryModel) (n := ∞) p)
    (mem_chart_source HalfPlane p) v

omit [IsManifold boundaryModel ∞ S] in
/-- Value bound on the actual whole surface, using the real boundary/interior dichotomy. -/
theorem relative_f_le_one {f : S → ℝ} (hBC : RelativeBoundaryConditions f) (p : S) : f p ≤ 1 := by
  obtain hp | hp := boundaryModel.isInteriorPoint_or_isBoundaryPoint p
  · exact (hBC.2.1 ⟨p,hp⟩).le
  · exact (hBC.1 p hp).le

omit [IsManifold boundaryModel ∞ S] in
theorem relative_f_eq_one_iff {f : S → ℝ} (hBC : RelativeBoundaryConditions f) (p : S) :
    f p = 1 ↔ boundaryModel.IsBoundaryPoint p := by
  refine ⟨?_,hBC.1 p⟩
  intro h
  by_contra hb
  have hi := (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p).mpr hb
  have hlt := hBC.2.1 ⟨p,hi⟩
  exact (ne_of_lt hlt) h


/-- The actual boundary chart is centered at the given source point. -/
@[simp] theorem boundaryChart_self (p : Boundary (S := S)) : boundaryChart p p = 0 := by
  simp [boundaryCoordinate, boundaryOffset, tangentCoordinate]

/-- Boundary constancy and the actual whole value bound kill the genuine preferred tangential differential. -/
theorem relative_preferred_tangent_zero (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) {p : S} (hp : boundaryModel.IsBoundaryPoint p) :
    mvfderiv boundaryModel f p (chartTangent p tangentVector) = 0 := by
  let x := extChartAt boundaryModel p p
  let g := writtenInExtChartAt boundaryModel 𝓘(ℝ) p f
  have hx : x 0 = 0 := (maximalChart_boundary_iff (chartAt HalfPlane p)
    (IsManifold.chart_mem_maximalAtlas (I := boundaryModel) (n := ∞) p)
    (mem_chart_source HalfPlane p)).mp hp
  have hgx : g x = 1 := by
    change f ((extChartAt boundaryModel p).symm (extChartAt boundaryModel p p)) = 1
    rw [preferredChart_inverse_at_base]
    exact hBC.1 p hp
  have hmax : IsLocalMaxOn g (range boundaryModel) x := by
    filter_upwards [] with y
    rw [hgx]
    exact relative_f_le_one hBC ((extChartAt boundaryModel p).symm y)
  have hd := ((contMDiffAt_iff.mp (f.contMDiff p)).2.differentiableWithinAt
    (by norm_num : (∞ : ℕ∞ω) ≠ 0)).hasFDerivWithinAt
  have hz := hmax.hasFDerivWithinAt_eq_zero hd
    (mem_posTangentConeAt_halfPlane (v := tangentVector) self_mem_nhdsWithin hx (by simp))
    (mem_posTangentConeAt_halfPlane (v := -tangentVector) self_mem_nhdsWithin hx (by simp))
  rw [(f.contMDiff p).mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0) |>.mvfderiv]
  change fderivWithin ℝ g (range boundaryModel) x
    (tangentSpaceCastModel boundaryModel p (chartTangent p tangentVector)) = 0
  rw [chartTangent_coordinates]
  exact hz

/-- The fixed forward differential is the actual preferred-to-fixed transition differential. -/
theorem fixedChart_mvfderiv (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) {p : S} (hp : p ∈ e.source) :
    mvfderiv boundaryModel (e.extend boundaryModel) p =
      transitionDerivative (chartAt HalfPlane p) e (extChartAt boundaryModel p p) ∘L
        (tangentSpaceCastModel boundaryModel p).toContinuousLinearMap := by
  have hx : extChartAt boundaryModel p p ∈
      (boundaryModel.extendCoordChange (chartAt HalfPlane p) e).source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨p, ⟨mem_chart_source HalfPlane p,hp⟩,rfl⟩
  have hF := ((boundaryModel.contDiffOn_extendCoordChange
    (IsManifold.chart_mem_maximalAtlas (I := boundaryModel) (n := ∞) p) he _ hx).differentiableWithinAt
      (by norm_num : (∞ : ℕ∞ω) ≠ 0)).hasFDerivWithinAt
  have hR := hF.mono_of_mem_nhdsWithin (boundaryModel.extendCoordChange_source_mem_nhdsWithin hx)
  have hD := hR.fderivWithin (boundaryModel.uniqueDiffOn.uniqueDiffWithinAt
    (mem_range_self ((chartAt HalfPlane p) p)))
  rw [(e.contMDiffAt_extend he hp).mdifferentiableAt
    (by norm_num : (∞ : ℕ∞ω) ≠ 0) |>.mvfderiv]
  have hw : writtenInExtChartAt boundaryModel 𝓘(ℝ, Plane) p (e.extend boundaryModel) =
      boundaryModel.extendCoordChange (chartAt HalfPlane p) e := by
    funext x
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans, Function.comp_apply]
    rfl
  ext1 v
  change fderivWithin ℝ (writtenInExtChartAt boundaryModel 𝓘(ℝ, Plane) p (e.extend boundaryModel))
    (range boundaryModel) (extChartAt boundaryModel p p) (tangentSpaceCastModel boundaryModel p v) = _
  rw [hw, hD]
  rfl

/-- Literal inverse normal-coordinate formula at an actual boundary point. -/
theorem fixedChartVector_normal_coordinate (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) {p : S} (hp : p ∈ e.source)
    (hb : boundaryModel.IsBoundaryPoint p) (v : Plane) :
    tangentSpaceCastModel boundaryModel p (fixedChartVector e p v) 0 =
      v 0 / transitionDerivative (chartAt HalfPlane p) e (extChartAt boundaryModel p p) normalVector 0 := by
  let A := transitionDerivative (chartAt HalfPlane p) e (extChartAt boundaryModel p p)
  let w := tangentSpaceCastModel boundaryModel p (fixedChartVector e p v)
  obtain ⟨ha,ht,_⟩ := transition_at_boundary_point (chartAt HalfPlane p) e
    (IsManifold.chart_mem_maximalAtlas (I := boundaryModel) (n := ∞) p) he
    (mem_chart_source HalfPlane p) hp hb
  have hAw : A w = v := by
    simpa only [A, w, fixedChart_mvfderiv e he hp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using
      fixedChartVector_coordinates e he hp v
  change 0 < A normalVector 0 at ha
  change A tangentVector 0 = 0 at ht
  have hrow := linearMap_normal_coordinates A w
  rw [hAw, ht, mul_zero, add_zero] at hrow
  change w 0 = v 0 / A normalVector 0
  exact (eq_div_iff (ne_of_gt ha)).mpr hrow.symm

/-- Any genuine tangent vector has its literal normal/tangent expansion in the preferred inverse frame. -/
theorem tangent_eq_preferred_coordinates (p : S) (v : TangentSpace boundaryModel p) :
    v = (tangentSpaceCastModel boundaryModel p v) 0 • chartTangent p normalVector +
      (tangentSpaceCastModel boundaryModel p v) 1 • chartTangent p tangentVector := by
  apply (tangentSpaceCastModel boundaryModel p).injective
  simp only [map_add, map_smul, chartTangent_coordinates]
  exact vector_eq_coordinates _

/-- The raw RBC gives the strictly negative differential on every actual fixed-chart inward normal. -/
theorem relative_fixed_normal_negative (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) {p : S} (hp : p ∈ e.source)
    (hb : boundaryModel.IsBoundaryPoint p) :
    mvfderiv boundaryModel f p (fixedChartVector e p normalVector) < 0 := by
  have ha := (transition_at_boundary_point (chartAt HalfPlane p) e
    (IsManifold.chart_mem_maximalAtlas (I := boundaryModel) (n := ∞) p) he
    (mem_chart_source HalfPlane p) hp hb).1
  have hw : 0 < tangentSpaceCastModel boundaryModel p (fixedChartVector e p normalVector) 0 := by
    rw [fixedChartVector_normal_coordinate e he hp hb normalVector, normalVector_apply_zero]
    exact div_pos zero_lt_one ha
  rw [tangent_eq_preferred_coordinates p (fixedChartVector e p normalVector),
    map_add, map_smul, map_smul, relative_preferred_tangent_zero f hBC hb]
  simpa only [smul_eq_mul, mul_zero, add_zero] using mul_neg_of_pos_of_neg hw (hBC.2.2 p hb)

/-- The direct same-function bridge: exact boundary fiber, whole value bound, preferred tangent zero
and all actual fixed-chart inward negative differentials, with no collar hypothesis. -/
theorem relative_boundary_differential (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) :
    (∀ p:S, f p=1 ↔ boundaryModel.IsBoundaryPoint p) ∧
    (∀ p:S, f p≤1) ∧
    (∀ p:S, boundaryModel.IsBoundaryPoint p →
      mvfderiv boundaryModel f p (chartTangent p tangentVector)=0) ∧
    (∀ (e : OpenPartialHomeomorph S HalfPlane),
      e ∈ IsManifold.maximalAtlas boundaryModel ∞ S →
      ∀ p∈e.source, boundaryModel.IsBoundaryPoint p →
        mvfderiv boundaryModel f p (fixedChartVector e p normalVector)<0) := by
  exact ⟨relative_f_eq_one_iff hBC, relative_f_le_one hBC,
    fun _ hb => relative_preferred_tangent_zero f hBC hb,
    fun e he _ hp hb => relative_fixed_normal_negative f hBC e he hp hb⟩


/-- Each actual boundary point supplies a genuine nonempty real chart target. -/
theorem boundaryChart_zero_mem_target (p : Boundary (S := S)) : 0 ∈ (boundaryChart p).target := by
  have h := (boundaryChart p).map_source (mem_chart_source HalfPlane (p : S))
  simpa only [boundaryChart_self] using h

/-- An actual open interval around zero, generated from the relative-open boundary chart target. -/
theorem boundaryChart_exists_interval (p : Boundary (S := S)) :
    ∃ δ : ℝ, 0 < δ ∧ Ioo (-δ) δ ⊆ (boundaryChart p).target := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp (boundaryChart p).open_target 0
    (boundaryChart_zero_mem_target p)
  refine ⟨δ,hδ,fun t ht => hsub ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt, mem_Ioo] using ht

end KnotHolonomy.Geometry.SurfaceBoundaryAtlas
