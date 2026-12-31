import KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
import KnotHolonomy.ProofExecution20261113.OriginalASDSameWeakCurvatureDeterminesItsActualPhysicalNumbers
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4400000
open Set Filter Matrix Function MeasureTheory Bundle Manifold
open DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDSectors
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise ENNReal
namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCorePairSuppliesItsActualCompletedAxisCurvature
open OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
open OriginalASDSameWeakCurvatureDeterminesItsActualPhysicalNumbers
open private matrix_eq from
  KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
open private normal_uniformizer_fixes_axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDSameWeakCurvatureDeterminesItsActualPhysicalNumbers
open private actual_normal_projection_coordinates actual_off_axis_source_iff
  actual_off_axis_source_dense_in_uniformizing_source from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

universe u
private abbrev E4 := Model 4
private abbrev W2 := ASDSectors.SU2Model
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev CM2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev MA2 := E4 [⋀^Fin 2]→L[ℝ] Ad

/-- The true first projection, not a choice of one of two traces. -/
def nativeAxisOrderedProjectionMatrix : CM2 := Matrix.diagonal ![(1 : ℂ),0]

theorem native_axis_trace_of_ordered_projection_is_first_entry (M : CM2) :
    Matrix.trace (nativeAxisOrderedProjectionMatrix * M) = M 0 0 := by
  simp [nativeAxisOrderedProjectionMatrix, Matrix.trace, Matrix.diagonal_mul, Fin.sum_univ_two]

/-- No determinant-one hypothesis. The matrices arise later from actual unitary
frames of the same native point; only inverse and same ordered projector matter. -/
theorem native_ordered_axis_trace_keeps_the_actual_projector_under_inverse_frames
    (U V M : CM2) (hInv : V * U = 1)
    (hProjector : U * nativeAxisOrderedProjectionMatrix * V = nativeAxisOrderedProjectionMatrix) :
    Matrix.trace (nativeAxisOrderedProjectionMatrix * (U * M * V)) =
      Matrix.trace (nativeAxisOrderedProjectionMatrix * M) := by
  calc
    _ = Matrix.trace ((U * nativeAxisOrderedProjectionMatrix * V) * (U * M * V)) :=
      congrArg (fun P : CM2 => Matrix.trace (P * (U * M * V))) hProjector.symm
    _ = Matrix.trace (U * (nativeAxisOrderedProjectionMatrix * M) * V) := by
      congr 1
      calc
        _ = U * nativeAxisOrderedProjectionMatrix * ((V * U) * M) * V := by simp only [mul_assoc]
        _ = _ := by rw [hInv,one_mul,mul_assoc U nativeAxisOrderedProjectionMatrix M]
    _ = _ := by rw [Matrix.trace_mul_comm (U * (nativeAxisOrderedProjectionMatrix * M)),
      ←mul_assoc,hInv,one_mul]

/-- First entry as a continuous *real* coefficient of the original real su2 fiber. -/
def nativeAxisFirstRead : Ad →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun T := ASDAdjoint.modelMatrix T 0 0
    map_add' a b := by rfl
    map_smul' r a := by rfl }

@[simp] theorem native_axis_first_read_apply (T : Ad) :
    nativeAxisFirstRead T = ASDAdjoint.modelMatrix T 0 0 := rfl

theorem native_axis_first_read_is_imaginary (T : Ad) : (nativeAxisFirstRead T).re = 0 := by
  have hSu := AdjointModelIdentification.modelMatrix_mem_su2 T
  have hSkew := (KnotHolonomy.Analysis.SU2AngularConnection.mem_su2 (ASDAdjoint.modelMatrix T)).1 hSu
  have hEntry := congrArg (fun F : CM2 => (F 0 0).re) hSkew.1
  change (star (ASDAdjoint.modelMatrix T 0 0)).re =
    (-(ASDAdjoint.modelMatrix T 0 0)).re at hEntry
  rw [Complex.star_def,Complex.conj_re,Complex.neg_re] at hEntry
  change (ASDAdjoint.modelMatrix T 0 0).re = 0
  linarith

/-- At any actual surface point of this original chart, the surface coordinate
is smooth as a map of the true surface, lies on the zero-normal slice, and is
the unique genuine native-cover lift over the point in this chart. -/
theorem native_surface_coordinate_is_its_actual_unique_zero_normal_cover_lift
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (p : Completion.Surface d),
      Completion.surfaceMap d p ∈ C.chart.target →
      let x := C.chart.symm (Completion.surfaceMap d p)
      ContMDiffAt (𝓡 2) 𝓘(ℝ,Model 4) ∞ (C.chart.symm ∘ Completion.surfaceMap d) p ∧
      x ∈ ASDGeometry.uniformizingSource G ν C ∧
      x 2 = 0 ∧ x 3 = 0 ∧
      ASDGeometry.uniformizingMap G ν C x = Completion.surfaceMap d p ∧
      (∀ z ∈ ASDGeometry.uniformizingSource G ν C,
        ASDGeometry.uniformizingMap G ν C z = Completion.surfaceMap d p → z = x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro p hp
  let x := C.chart.symm (Completion.surfaceMap d p)
  have hx : x ∈ C.chart.source := C.chart.symm.map_source hp
  have hX : C.chart x = Completion.surfaceMap d p := C.chart.right_inv hp
  have hz : x 2 = 0 ∧ x 3 = 0 := (C.surface_iff x hx).1 ⟨p,hX.symm⟩
  have hfixed := normal_uniformizer_fixes_axis ν x hz
  have hU : x ∈ ASDGeometry.uniformizingSource G ν C := by
    change ASDGeometry.normalUniformizingCoordinates ν x ∈ C.chart.source
    rwa [hfixed]
  have hBack : ASDGeometry.uniformizingMap G ν C x = Completion.surfaceMap d p := by
    change C.chart (ASDGeometry.normalUniformizingCoordinates ν x) = Completion.surfaceMap d p
    rw [hfixed,hX]
  have hsmooth : ContMDiffAt (𝓡 2) 𝓘(ℝ,Model 4) ∞ (C.chart.symm ∘ Completion.surfaceMap d) p :=
    (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hp)).comp p
      G.surfaceEmbedding.contMDiff.contMDiffAt
  refine ⟨hsmooth,hU,hz.1,hz.2,hBack,?_⟩
  intro z hzU hZ
  have hzN : ASDGeometry.normalProjection z = 0 := by
    by_contra hn
    exact (((actual_off_axis_source_iff (ν := ν) C z).2 ⟨hzU,hn⟩).2) ⟨p,hZ.symm⟩
  have hz2 : z 2 = 0 := by
    rw [actual_normal_projection_coordinates] at hzN
    have h := congrArg (fun v : Model 2 => v 0) hzN
    simpa using h
  have hz3 : z 3 = 0 := by
    rw [actual_normal_projection_coordinates] at hzN
    have h := congrArg (fun v : Model 2 => v 1) hzN
    simpa using h
  have hzF := normal_uniformizer_fixes_axis ν z ⟨hz2,hz3⟩
  have hzC : z ∈ C.chart.source := by
    change ASDGeometry.normalUniformizingCoordinates ν z ∈ C.chart.source at hzU
    rwa [hzF] at hzU
  have hzA : C.chart z = Completion.surfaceMap d p := by
    change C.chart (ASDGeometry.normalUniformizingCoordinates ν z) = Completion.surfaceMap d p at hZ
    rwa [hzF] at hZ
  apply C.chart.injOn hzC hx
  exact hzA.trans hX.symm

/-- Exact source derivative, source area and native first-line sign. This scalar
calibration is separate from any connection-potential or Stokes theorem. -/
theorem same_actual_source_basis_orders_the_native_relative_first_chern_density
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (ΩA ΩB : SurfaceCurvature G) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ p : PuncturedSource d,
      let v := fun i : Fin 2 => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
        (ASDCharacteristicNumbers.sourceBasis p i)
      let ar := properSourceReferenceArea d p (ASDCharacteristicNumbers.sourceBasis p)
      ((Complex.I * (ΩA (Completion.surfaceCore d p) v -
         ΩB (Completion.surfaceCore d p) v)).re / (2 * Real.pi)) / ar =
        - (monopoleDensity G ΩA p - monopoleDensity G ΩB p) / 2 := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro p v ar
  dsimp only [monopoleDensity]
  change ((Complex.I * (ΩA (Completion.surfaceCore d p) v -
    ΩB (Completion.surfaceCore d p) v)).re / (2 * Real.pi)) / ar =
      - ((ΩA (Completion.surfaceCore d p) v).im / (Real.pi * ar) -
        (ΩB (Completion.surfaceCore d p) v).im / (Real.pi * ar)) / 2
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,Complex.sub_im]
  by_cases har : ar = 0
  · simp [har]
  · field_simp [Real.pi_ne_zero,har] <;> ring

/-- Supply full model curvature extensions for BOTH actual cores with the
same original chart, fibre, reference and curvature representatives. -/
theorem the_original_smooth_core_pair_reads_both_its_actual_full_cover_curvatures
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hS : S.GeometryConditions)
    (a b : ASDClosedGraph.ConnectionCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA FB : ASDClosedGraph.TwoForm S.bundle)
    (hA : A.val.val = ASDClosedGraph.coreConnection S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) a)
    (hB : B.val.val = ASDClosedGraph.coreConnection S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) b)
    (hFA : ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA)
    (hFB : ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB)
    (s : Completion.Surface d) :
    let G := S.completion
    let E := S.bundle
    let C := S.atlas.charts s
    letI := G.ambientCharts
    letI := G.ambientManifold
    let U := ASDGeometry.uniformizingSource G ν C.chart
    ∃ LA LB : E4 → MA2,
      ContDiffOn ℝ ∞ LA U ∧ ContDiffOn ℝ ∞ LB U ∧
      (∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 2 → E4),
        LA z.val v = C.fiberIsometry z (FA (ASDAdjoint.coverPoint ν C.chart z)
          (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) ∧
      (∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 2 → E4),
        LB z.val v = C.fiberIsometry z (FB (ASDAdjoint.coverPoint ν C.chart z)
          (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) := by
  obtain ⟨_, LA, _, hLAs, _, hLA⟩ :=
    each_original_unweighted_core_supplies_its_actual_smooth_cover_curvature S hS a A FA hA hFA s
  obtain ⟨_, LB, _, hLBs, _, hLB⟩ :=
    each_original_unweighted_core_supplies_its_actual_smooth_cover_curvature S hS b B FB hB hFB s
  exact ⟨LA,LB,hLAs,hLBs,hLA,hLB⟩

/-- Intrinsic trace of the actual normal-reduction projector followed by the
same physical adjoint curvature endomorphism. In both unitary frames this
reads the ordered first coefficient without selecting an extra frame. -/
def actualOriginalOrderedPhysicalProjectionTrace
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ S.normalReduction.neighborhood)
    (T : ASDAdjoint.Fiber S.bundle q) : ℂ :=
  let B : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q :=
    S.normalReduction.projection ⟨q.val,hq⟩
  LinearMap.trace ℂ (S.bundle.Fiber q)
    (B.comp (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) T)).toLinearMap

theorem actual_native_uniformizer_frame_first_read_is_intrinsic_projected_trace
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hS : S.GeometryConditions)
    (s : Completion.Surface d) :
    let C := S.atlas.charts s
    ∀ (z : ASDAdjoint.OffAxisSource ν C.chart)
      (hq : (ASDAdjoint.coverPoint ν C.chart z).val ∈ S.normalReduction.neighborhood)
      (T : ASDAdjoint.Fiber S.bundle (ASDAdjoint.coverPoint ν C.chart z)),
      nativeAxisFirstRead (C.fiberIsometry z T) =
        actualOriginalOrderedPhysicalProjectionTrace S (ASDAdjoint.coverPoint ν C.chart z) hq T := by
  intro C z hq T
  let q := ASDAdjoint.coverPoint ν C.chart z
  let U : S.bundle.Fiber q ≃ₗᵢ[ℂ] W2 := C.unitaryFrame z
  let e := U.toLinearEquiv
  let B : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q := S.normalReduction.projection ⟨q.val,hq⟩
  let D : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q := ASDAdjoint.AdjointFiber.toEnd _ T
  let ι := EuclideanSpace.basisFun (Fin 2) ℂ
  have hProj (v : S.bundle.Fiber q) :
       U (B v) = WithLp.toLp 2 (fun i => if i = 0 then U v 0 else 0) :=
    hS.atlasReduction.2 s z hq v
  have hDiag (i : Fin 2) : LinearMap.toMatrix ι.toBasis ι.toBasis
        (e.conj (B.comp D).toLinearMap) i i =
      if i = 0 then ASDAdjoint.modelMatrix (C.fiberIsometry z T) 0 i else 0 := by
    calc
      _ = U (B (D (U.symm (ι i)))) i := by
        simp only [LinearMap.toMatrix_apply,ι,EuclideanSpace.basisFun_repr] <;> rfl
      _ = _ := by
        rw [hProj]
        change (if i = 0 then U (D (U.symm (ι i))) 0 else 0) = _
        by_cases hi : i = 0
        · simp only [if_pos hi]
          exact congrArg (fun H : W2 →L[ℂ] W2 => H (ι i) 0) (C.frame_conjugation z T).symm
        · simp [hi]
  change ASDAdjoint.modelMatrix (C.fiberIsometry z T) 0 0 =
    LinearMap.trace ℂ (S.bundle.Fiber q) ((B.comp D).toLinearMap)
  calc
    _ = Matrix.trace (LinearMap.toMatrix ι.toBasis ι.toBasis
        (e.conj (B.comp D).toLinearMap)) := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,hDiag]
      simp [h10]
    _ = LinearMap.trace ℂ W2 (e.conj (B.comp D).toLinearMap) :=
      (LinearMap.trace_eq_matrix_trace ℂ ι.toBasis
        (e.conj (B.comp D).toLinearMap)).symm
    _ = _ := LinearMap.trace_conj' (B.comp D).toLinearMap e

/-- The actual two chosen lift coordinates on the original surface agree
locally under the real cover overlap. The derivative is of the smooth
transition Q on the full cover, not the singular angular quotient map. -/
theorem actual_native_surface_coordinate_changes_by_the_real_cover_overlap
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    {E : FramedSU2Bundle.{u} d G} {ν : ℕ} {omega : ℝ}
    (C C' : ASDAdjoint.OrbifoldChart E ν omega)
    (Q : ASDAdjoint.OrbifoldTransition E C C') :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (p : Completion.Surface d)
      (hp : Completion.surfaceMap d p ∈ C.chart.chart.target)
      (hp' : Completion.surfaceMap d p ∈ C'.chart.chart.target),
      let coord := C.chart.chart.symm ∘ Completion.surfaceMap d
      let coord' := C'.chart.chart.symm ∘ Completion.surfaceMap d
      coord p ∈ Q.change.source →
      (Q.change ∘ coord) =ᶠ[𝓝 p] coord' := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro p hp hp' coord coord' hpQ
  have hcoords := (native_surface_coordinate_is_its_actual_unique_zero_normal_cover_lift G ν C.chart p hp).1
  have hνh : ∀ᶠ x in 𝓝 p, coord x ∈ Q.change.source :=
    hcoords.continuousAt.eventually (Q.change.open_source.mem_nhds hpQ)
  have ht : ∀ᶠ x in 𝓝 p, Completion.surfaceMap d x ∈ C.chart.chart.target :=
    G.surfaceEmbedding.contMDiff.continuous.continuousAt.eventually
      (C.chart.chart.open_target.mem_nhds hp)
  have ht' : ∀ᶠ x in 𝓝 p, Completion.surfaceMap d x ∈ C'.chart.chart.target :=
    G.surfaceEmbedding.contMDiff.continuous.continuousAt.eventually
      (C'.chart.chart.open_target.mem_nhds hp')
  filter_upwards [hνh,ht,ht'] with x hxQ hx hx'
  have h₁ := native_surface_coordinate_is_its_actual_unique_zero_normal_cover_lift G ν C.chart x hx
  have h₂ := native_surface_coordinate_is_its_actual_unique_zero_normal_cover_lift G ν C'.chart x hx'
  obtain ⟨_,_,_,_,hb,_⟩ := h₁
  obtain ⟨_,_,_,_,_,huniq⟩ := h₂
  exact huniq _ (Q.target_subset (Q.change.map_source hxQ)) ((Q.base_agreement _ hxQ).trans hb)

/-- On an actual off-axis cover-overlap, both tangent vectors are the
same original physical tangent. This is the chain rule in the actual
native chart, not the derivative of its nonsmooth normal cover at zero. -/
theorem actual_native_cover_overlap_has_the_same_original_physical_tangent
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    {E : FramedSU2Bundle.{u} d G} {ν : ℕ} {omega : ℝ}
    (C C' : ASDAdjoint.OrbifoldChart E ν omega)
    (Q : ASDAdjoint.OrbifoldTransition E C C') :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (z : ASDAdjoint.OffAxisSource ν C.chart), z.val ∈ Q.change.source →
    ∃ (w : ASDAdjoint.OffAxisSource ν C'.chart)
      (_h : ASDAdjoint.coverPoint ν C'.chart w = ASDAdjoint.coverPoint ν C.chart z),
      w.val = Q.change z.val ∧
      ∀ v : Model 4,
        (ASDAdjoint.coverTangent ν C'.chart w (fderiv ℝ Q.change z.val v) : Model 4) =
          (ASDAdjoint.coverTangent ν C.chart z v : Model 4) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z hz
  let k : Model 4 → Model 4 := Q.change
  let f := ASDGeometry.uniformizingMap G ν C.chart
  let g := ASDGeometry.uniformizingMap G ν C'.chart
  let p := ASDAdjoint.coverPoint ν C.chart
  let q := ASDAdjoint.coverPoint ν C'.chart
  let I := 𝓘(ℝ, Model 4)
  have hEq : g ∘ k =ᶠ[𝓝 z.val] f := by
    filter_upwards [Q.change.open_source.mem_nhds hz] with x hx
    exact Q.base_agreement x hx
  let w : ASDAdjoint.OffAxisSource ν C'.chart :=
    ⟨k z.val,Q.target_subset (Q.change.map_source hz),
      (Q.base_agreement z.val hz).symm ▸ z.property.2⟩
  have hBase : q w = p z := Subtype.ext (Q.base_agreement z.val hz)
  refine ⟨w,hBase,rfl,?_⟩
  intro v
  have hg : MDifferentiableAt I (𝓡 4) g (k z.val) :=
    (ASDGeometry.uniformizingMap_contMDiffAt G ν C'.chart w.property.1
      ((actual_off_axis_source_iff C'.chart w.val).mp w.property).2).mdifferentiableAt (by simp)
  have hkS : ContDiffAt ℝ ∞ k z.val := Q.smooth.contDiffAt (Q.change.open_source.mem_nhds hz)
  have hDer : mfderiv I (𝓡 4) f z.val v =
      mfderiv I (𝓡 4) g (k z.val) (mfderiv I I k z.val v) := by
    calc
      _ = mfderiv I (𝓡 4) (g ∘ k) z.val v :=
        DFunLike.congr_fun (show mfderiv I (𝓡 4) f z.val = mfderiv I (𝓡 4) (g ∘ k) z.val from hEq.mfderiv_eq.symm) v
      _ = _ := mfderiv_comp_apply z.val hg (hkS.contMDiffAt.mdifferentiableAt (by simp)) v
  change ASDGeometry.uniformizingDerivative G ν C.chart z.val v =
    ASDGeometry.uniformizingDerivative G ν C'.chart w.val (mfderiv I I k z.val v) at hDer
  rw [mfderiv_eq_fderiv] at hDer
  have hModel : (ASDGeometry.uniformizingDerivative G ν C.chart z.val v : Model 4) =
      (ASDGeometry.uniformizingDerivative G ν C'.chart w.val (fderiv ℝ k z.val v) : Model 4) := hDer
  unfold ASDAdjoint.coverTangent
  have hInv (x y : ASDGeometry.Complement G) (h : x = y) (t : Model 4) :
      (ASDGeometry.inclusionDerivativeInverse G x t : Model 4) =
        (ASDGeometry.inclusionDerivativeInverse G y t : Model 4) := by
    cases h
    rfl
  change (ASDGeometry.inclusionDerivativeInverse G (q w)
    (ASDGeometry.uniformizingDerivative G ν C'.chart w.val (fderiv ℝ k z.val v)) : Model 4) =
    (ASDGeometry.inclusionDerivativeInverse G (p z)
      (ASDGeometry.uniformizingDerivative G ν C.chart z.val v) : Model 4)
  rw [←hModel]
  exact hInv _ _ hBase _

/-- Same tangent identity for the true surface chart coordinates at zero
normal, where the quotient angle itself is not differentiated. -/
theorem actual_axis_chart_overlap_drives_the_two_original_surface_tangents
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    {E : FramedSU2Bundle.{u} d G} {ν : ℕ} {omega : ℝ}
    (C C' : ASDAdjoint.OrbifoldChart E ν omega)
    (Q : ASDAdjoint.OrbifoldTransition E C C') :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (p : Completion.Surface d)
      (hp : Completion.surfaceMap d p ∈ C.chart.chart.target)
      (hp' : Completion.surfaceMap d p ∈ C'.chart.chart.target),
      let coord := C.chart.chart.symm ∘ Completion.surfaceMap d
      let coord' := C'.chart.chart.symm ∘ Completion.surfaceMap d
      coord p ∈ Q.change.source →
      ∀ v : TangentSpace (𝓡 2) p,
        (mfderiv (𝓡 2) 𝓘(ℝ,Model 4) coord' p v : Model 4) =
          fderiv ℝ Q.change (coord p) (mfderiv (𝓡 2) 𝓘(ℝ,Model 4) coord p v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro p hp hp' coord coord' hpQ v
  let I := 𝓘(ℝ,Model 4)
  have hh := actual_native_surface_coordinate_changes_by_the_real_cover_overlap G C C' Q p hp hp' hpQ
  have hCoord := (native_surface_coordinate_is_its_actual_unique_zero_normal_cover_lift G ν C.chart p hp).1
  have hk : ContDiffAt ℝ ∞ Q.change (coord p) := Q.smooth.contDiffAt (Q.change.open_source.mem_nhds hpQ)
  have hh' := mfderiv_comp_apply p (hk.contMDiffAt.mdifferentiableAt (by simp))
    (hCoord.mdifferentiableAt (by simp)) v
  rw [hh.mfderiv_eq] at hh'
  change mfderiv (𝓡 2) I coord' p v = (mfderiv I I Q.change (coord p))
    (mfderiv (𝓡 2) I coord p v) at hh'
  rw [mfderiv_eq_fderiv] at hh'
  exact hh'


/-- True continuous real-bilinear first-row restriction through both actual
surface chart tangents, before any proper source area or orientation. -/
def originalAxisPullbackFirstCoverTensor
    {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (L : E4 → MA2) (p : Completion.Surface d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 2) p) ℂ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let coord := C.chart.symm ∘ Completion.surfaceMap d
  let dρ : TangentSpace (𝓡 2) p →L[ℝ] E4 := mfderiv (𝓡 2) 𝓘(ℝ,E4) coord p
  exact nativeAxisFirstRead.compContinuousMultilinearMap
    ((L (coord p)).toContinuousMultilinearMap.compContinuousLinearMap (fun _ => dρ))

private theorem originalAxisPullbackFirstCoverTensor_apply
    {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (L : E4 → MA2) (p : Completion.Surface d) :
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
      originalAxisPullbackFirstCoverTensor G C L p v =
        nativeAxisFirstRead (L (C.chart.symm (Completion.surfaceMap d p))
          (fun i => mfderiv (𝓡 2) 𝓘(ℝ,E4) (C.chart.symm ∘ Completion.surfaceMap d) p (v i))) := by
  intro v
  rfl

private theorem physical_projected_trace_transport_same_base_all_slots
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (F : ASDClosedGraph.TwoForm S.bundle)
    (q r : ASDGeometry.Complement S.completion) (eq : q = r)
    (hq : q.val ∈ S.normalReduction.neighborhood)
    (hr : r.val ∈ S.normalReduction.neighborhood) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (v w : Fin 2 → E4), v = w →
      actualOriginalOrderedPhysicalProjectionTrace S q hq (F q v) =
        actualOriginalOrderedPhysicalProjectionTrace S r hr (F r w) := by
  intro v w hv
  subst r
  rw [hv]

/-- On the actual overlap, compare a single physical endomorphism after the
true tangent change and the true ordered reduction, first away from the axis.
Its local density and smooth cover lifts extend the equality to the axis. -/
theorem the_two_original_atlas_axis_reads_of_one_native_curvature_agree_on_their_real_overlap
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hS : S.GeometryConditions)
    (F : ASDClosedGraph.TwoForm S.bundle) (s t : Completion.Surface d)
    (L R : E4 → MA2) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let C := S.atlas.charts s
    let D := S.atlas.charts t
    ContDiffOn ℝ ∞ L (ASDGeometry.uniformizingSource G ν C.chart) →
    ContDiffOn ℝ ∞ R (ASDGeometry.uniformizingSource G ν D.chart) →
    (∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin 2 → E4),
      L z.val v = C.fiberIsometry z (F (ASDAdjoint.coverPoint ν C.chart z)
        (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
    (∀ (z : ASDAdjoint.OffAxisSource ν D.chart) (v : Fin 2 → E4),
      R z.val v = D.fiberIsometry z (F (ASDAdjoint.coverPoint ν D.chart z)
        (fun i => ASDAdjoint.coverTangent ν D.chart z (v i)))) →
    ∀ p : Completion.Surface d,
      Completion.surfaceMap d p ∈ C.chart.chart.target →
      Completion.surfaceMap d p ∈ D.chart.chart.target →
      originalAxisPullbackFirstCoverTensor G C.chart L p =
        originalAxisPullbackFirstCoverTensor G D.chart R p := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let C := S.atlas.charts s
  let D := S.atlas.charts t
  dsimp only
  intro hL hR hLread hRread p hp hp'
  let coord := C.chart.chart.symm ∘ Completion.surfaceMap d
  let coord' := D.chart.chart.symm ∘ Completion.surfaceMap d
  let x := coord p
  let y := coord' p
  obtain ⟨hxSm,hxU,_,_,hxBase,_⟩ :=
    native_surface_coordinate_is_its_actual_unique_zero_normal_cover_lift G ν C.chart p hp
  obtain ⟨hySm,hyU,_,_,hyBase,_⟩ :=
    native_surface_coordinate_is_its_actual_unique_zero_normal_cover_lift G ν D.chart p hp'
  obtain ⟨Q,hxQ,hQy⟩ := S.atlas.overlap s t x y hxU hyU (hxBase.trans hyBase.symm)
  apply ContinuousMultilinearMap.ext
  intro v
  let w (i : Fin 2) : E4 := mfderiv (𝓡 2) 𝓘(ℝ,E4) coord p (v i)
  let w' (i : Fin 2) : E4 := mfderiv (𝓡 2) 𝓘(ℝ,E4) coord' p (v i)
  let V (z : E4) (i : Fin 2) : E4 := (fderiv ℝ Q.change z) (w i)
  let FL (z : E4) := nativeAxisFirstRead (L z w)
  let FR (z : E4) := nativeAxisFirstRead (R (Q.change z) (V z))
  have hTangent : w' = V x := by
    funext i
    exact actual_axis_chart_overlap_drives_the_two_original_surface_tangents G C D Q p hp hp' hxQ (v i)
  have hFLC : ContinuousAt FL x := by
    have hLA := (hL.contDiffAt (C.uniformizing_open.mem_nhds hxU)).continuousAt
    have hval : ContinuousAt (fun z => L z w) x :=
      (continuous_eval :
        Continuous (fun z : MA2 × (Fin 2 → E4) => z.1 z.2)).continuousAt.comp
          (hLA.prodMk continuousAt_const)
    exact nativeAxisFirstRead.continuous.continuousAt.comp hval
  have hFR : ContinuousAt FR x := by
    have hQ : ContinuousAt Q.change x :=
      (Q.smooth.contDiffAt (Q.change.open_source.mem_nhds hxQ)).continuousAt
    have hh : ContinuousAt R (Q.change x) := by
      rw [hQy]
      exact (hR.contDiffAt (D.uniformizing_open.mem_nhds hyU)).continuousAt
    have hRQ : ContinuousAt (fun z => R (Q.change z)) x := hh.comp hQ
    have hD := (Q.smooth.continuousOn_fderiv_of_isOpen Q.change.open_source
      (by simp)).continuousAt (Q.change.open_source.mem_nhds hxQ)
    have hV : ContinuousAt V x := by
      apply continuousAt_pi.2
      intro i
      exact hD.clm_apply continuousAt_const
    have hval : ContinuousAt (fun z => R (Q.change z) (V z)) x :=
      (continuous_eval :
        Continuous (fun z : MA2 × (Fin 2 → E4) => z.1 z.2)).continuousAt.comp
          (hRQ.prodMk hV)
    exact nativeAxisFirstRead.continuous.continuousAt.comp hval
  have hCoverCont : ContinuousAt (ASDGeometry.uniformizingMap G ν C.chart) x := by
    have hDom : ASDGeometry.normalUniformizingCoordinates ν x ∈ C.chart.chart.source := hxU
    exact (C.chart.chart.continuousOn.continuousAt
      (C.chart.chart.open_source.mem_nhds hDom)).comp
        (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousAt
  have hNear : ∀ᶠ z in 𝓝 x, z ∈ Q.change.source ∧
      ASDGeometry.uniformizingMap G ν C.chart z ∈ S.normalReduction.neighborhood := by
    have hm : ASDGeometry.uniformizingMap G ν C.chart x ∈ S.normalReduction.neighborhood :=
      hxBase.symm ▸ S.normalReduction.contains_surface (mem_range_self p)
    have hQNear : ∀ᶠ z in 𝓝 x, z ∈ Q.change.source :=
      Q.change.open_source.mem_nhds hxQ
    have hRNear : ∀ᶠ z in 𝓝 x,
        ASDGeometry.uniformizingMap G ν C.chart z ∈ S.normalReduction.neighborhood :=
      hCoverCont.eventually (S.normalReduction.neighborhood.isOpen.mem_nhds hm)
    exact hQNear.and hRNear
  have hClose : ∃ᶠ z in 𝓝 x, z ∈ ASDAdjoint.OffAxisSource ν C.chart :=
    mem_closure_iff_frequently.mp (actual_off_axis_source_dense_in_uniformizing_source C.chart hxU)
  have hPhysical (z : ASDAdjoint.OffAxisSource ν C.chart)
      (hz : z.val ∈ Q.change.source)
      (hq : (ASDAdjoint.coverPoint ν C.chart z).val ∈ S.normalReduction.neighborhood) :
      FL z.val = FR z.val := by
    obtain ⟨z',he,hZ,hTan⟩ :=
      actual_native_cover_overlap_has_the_same_original_physical_tangent G C D Q z hz
    have hq' : (ASDAdjoint.coverPoint ν D.chart z').val ∈ S.normalReduction.neighborhood := he.symm ▸ hq
    have hw₀ : FL z.val = nativeAxisFirstRead (L z.val w) := rfl
    have hw₁ : FR z.val = nativeAxisFirstRead (R z'.val (V z.val)) := by rw [hZ]
    rw [hw₀,hw₁,hLread z w,hRread z' (V z.val)]
    rw [actual_native_uniformizer_frame_first_read_is_intrinsic_projected_trace S hS s z hq,
      actual_native_uniformizer_frame_first_read_is_intrinsic_projected_trace S hS t z' hq']
    apply physical_projected_trace_transport_same_base_all_slots S F _ _ he.symm hq hq'
    funext i
    exact (hTan (w i)).symm
  have hEq : FL x = FR x := by
    by_contra hn
    apply hClose
    filter_upwards [hNear,(hFLC.ne_iff_eventually_ne hFR).mp hn] with z hz hN ho
    exact hN (hPhysical ⟨z,ho⟩ hz.1 hz.2)
  rw [originalAxisPullbackFirstCoverTensor_apply,originalAxisPullbackFirstCoverTensor_apply]
  change FL x = nativeAxisFirstRead (R y w')
  rw [hTangent, ←hQy]
  exact hEq

/-- Independent whole statement frozen before the preformal bounded geometry
stage. Do not count the definition as a proof. -/
def ExpectedWholeB2845OriginalSmoothCorePairAxisTrace : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega) (hν : 0 < ν) (hS : S.GeometryConditions),
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    let Core := ASDClosedGraph.ConnectionCore E J S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order
    ∀ (a b : Core) (A B : ASDConfiguration.SmoothSU2Connection E)
      (FA FB : ASDClosedGraph.TwoForm E),
      A.val.val = ASDClosedGraph.coreConnection E J S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order (fun _ => 1) a →
      B.val.val = ASDClosedGraph.coreConnection E J S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order (fun _ => 1) b →
      ASDClosedGraph.CurvatureRepresents E A.val.val FA →
      ASDClosedGraph.CurvatureRepresents E B.val.val FB →
      ∃ ΩA ΩB : SurfaceCurvature G,
        AxisCurvatureRelation S FA ΩA ∧ AxisCurvatureRelation S FB ΩB ∧
        (∀ (p : Completion.Surface d) (v : Fin 2 → TangentSpace (𝓡 2) p),
          (ΩA p v).re = 0 ∧ (ΩB p v).re = 0) ∧
        (∀ p : PuncturedSource d,
          let v := fun i : Fin 2 => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
            (ASDCharacteristicNumbers.sourceBasis p i)
          let ar := properSourceReferenceArea d p (ASDCharacteristicNumbers.sourceBasis p)
          ((Complex.I * (ΩA (Completion.surfaceCore d p) v -
             ΩB (Completion.surfaceCore d p) v)).re / (2 * Real.pi)) / ar =
            - (monopoleDensity G ΩA p - monopoleDensity G ΩB p) / 2) ∧
        (∀ ΩA' ΩB' : SurfaceCurvature G,
          AxisCurvatureRelation S FA ΩA' → AxisCurvatureRelation S FB ΩB' →
          ΩA' = ΩA ∧ ΩB' = ΩB)

private def nativeCoverAlternateForget : MA2 →L[ℝ]
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E4) Ad :=
  ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ

/-- Construct the Endpoint (not just a matrix coefficient) from the existing
exact native cover family and its established same-point same-tangent gluing.
There is no new existence, smoothness or chart-coherence assumption here for
an arbitrary weak curvature: the caller supplies the already proved L family
of one original smooth core. -/
private theorem actual_full_core_cover_family_has_its_native_endpoint_axis_curvature
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hS : S.GeometryConditions)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (L : Completion.Surface d → E4 → MA2) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (∀ s, ContDiffOn ℝ ∞ (L s) (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart)) →
    (∀ (s : Completion.Surface d) (z : ASDAdjoint.OffAxisSource ν (S.atlas.charts s).chart)
      (w : Fin 2 → E4),
      L s z.val w = (S.atlas.charts s).fiberIsometry z
        (F (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
          (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (w i)))) →
    ∃ Ω : SurfaceCurvature G,
      AxisCurvatureRelation S F Ω ∧
      ∀ (p : Completion.Surface d) (v : Fin 2 → TangentSpace (𝓡 2) p),
        (Ω p v).re = 0 := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro hSmo hRead
  let Ω : SurfaceCurvature G := fun p =>
    originalAxisPullbackFirstCoverTensor G (S.atlas.charts p).chart (L p) p
  refine ⟨Ω,?_,?_⟩
  · intro s
    let C := S.atlas.charts s
    let f := fun z : E4 => (L s z).toContinuousMultilinearMap
    have hf : ContinuousOn f (ASDGeometry.uniformizingSource G ν C.chart) := by
      change ContinuousOn (fun z => nativeCoverAlternateForget (L s z)) _
      exact nativeCoverAlternateForget.continuous.comp_continuousOn (hSmo s).continuousOn
    refine ⟨f,hf,hRead s,?_⟩
    intro p hp
    refine ⟨(native_surface_coordinate_is_its_actual_unique_zero_normal_cover_lift G ν C.chart p hp).1,?_⟩
    intro v
    have hz := the_two_original_atlas_axis_reads_of_one_native_curvature_agree_on_their_real_overlap
      S hS F s p (L s) (L p) (hSmo s) (hSmo p) (hRead s) (hRead p) p hp (S.atlas.covers_surface p)
    have he := congrArg (fun θ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 2) p) ℂ => θ v) hz
    rw [originalAxisPullbackFirstCoverTensor_apply] at he
    exact he
  · intro p v
    change (originalAxisPullbackFirstCoverTensor G (S.atlas.charts p).chart (L p) p v).re = 0
    rw [originalAxisPullbackFirstCoverTensor_apply]
    exact native_axis_first_read_is_imaginary _

theorem the_same_original_smooth_core_pair_supplies_both_its_native_endpoint_axis_curvatures :
    ExpectedWholeB2845OriginalSmoothCorePairAxisTrace.{u} := by
  classical
  intro K d ν omega S hν hS
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  dsimp only
  intro a b A B FA FB hA hB hFA hFB
  have hPair := fun s => the_original_smooth_core_pair_reads_both_its_actual_full_cover_curvatures
    S hS a b A B FA FB hA hB hFA hFB s
  choose LA LB hLA hLB hRA hRB using hPair
  obtain ⟨ΩA, hΩA, hImagA⟩ := actual_full_core_cover_family_has_its_native_endpoint_axis_curvature
    S hS FA LA hLA hRA
  obtain ⟨ΩB, hΩB, hImagB⟩ := actual_full_core_cover_family_has_its_native_endpoint_axis_curvature
    S hS FB LB hLB hRB
  refine ⟨ΩA,ΩB,hΩA,hΩB,fun p v => ⟨hImagA p v,hImagB p v⟩,
    same_actual_source_basis_orders_the_native_relative_first_chern_density G ΩA ΩB,?_⟩
  intro ΩA' ΩB' hΩA' hΩB'
  exact ⟨
    the_same_weak_curvature_determines_its_actual_axis_read S hν hS FA FA
      (Eventually.of_forall fun _ => rfl) ΩA' ΩA hΩA' hΩA,
    the_same_weak_curvature_determines_its_actual_axis_read S hν hS FB FB
      (Eventually.of_forall fun _ => rfl) ΩB' ΩB hΩB' hΩB⟩

end KnotHolonomy.ProofExecution20261113.OriginalNativeCorePairSuppliesItsActualCompletedAxisCurvature
