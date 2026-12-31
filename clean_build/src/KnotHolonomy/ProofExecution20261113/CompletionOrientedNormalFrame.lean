import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrameCore
import KnotHolonomy.ProofExecution20261113.CompletionInducedNormalArea

/- Original B165 native transition wrapper; actual B164 wrapper required. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter Bundle Manifold Module Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
namespace KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame
attribute [local instance] Classical.propDecidable
attribute [local instance] CompletionNormalQuotientLocalRegularity.ambientFiberBundle
run_cmd do let e ← IO.getStderr; e.putStrLn "B165_NATIVE:BEGIN:NOT_PASS"; e.flush

private def normalSmoothBundle :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ContMDiffVectorBundle ∞ (Model 2)
    (CompletionNormalQuotientTransport.CompletedNormalFiber d) (𝓡 2) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  constructor
  intro e e' he he'
  obtain ⟨a, rfl⟩ := (show e ∈ Set.range
    (CompletionNormalQuotientTrivialization.quotientTrivialization d) from
      MemTrivializationAtlas.out (e := e))
  obtain ⟨b, rfl⟩ := (show e' ∈ Set.range
    (CompletionNormalQuotientTrivialization.quotientTrivialization d) from
      MemTrivializationAtlas.out (e := e'))
  exact CompletionNormalVectorBundle.actualCoordChange_smoothOn d a b

private theorem model2_inner_components (u v : Model 2) :
    inner ℝ u v = v 0 * u 0 + v 1 * u 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

private theorem matrix2_orthogonal_of_columns (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ i j : Fin 2, M 0 i * M 0 j + M 1 i * M 1 j = if i = j then 1 else 0) :
    M.transpose * M = 1 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_two] using h i j

private theorem rotation2_of_orthogonal_det (M : Matrix (Fin 2) (Fin 2) ℝ)
    (ho : M.transpose * M = 1) (hd : M.det = 1) :
    M = !![M 0 0, -(M 1 0); M 1 0, M 0 0] ∧
      (M 0 0)^2 + (M 1 0)^2 = 1 := by
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) ho
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) ho
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) ho
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
  simp only [Matrix.det_fin_two] at hd
  have hd0 := congrArg (fun x : ℝ => M 1 1 * x) h00
  have hd1 := congrArg (fun x : ℝ => M 0 0 * x) hd
  have hd2 := congrArg (fun x : ℝ => M 1 0 * x) h01
  have hb0 := congrArg (fun x : ℝ => M 0 1 * x) hd
  have hb1 := congrArg (fun x : ℝ => M 1 0 * x) h11
  have hb2 := congrArg (fun x : ℝ => M 1 1 * x) h01
  have hdiag : M 1 1 = M 0 0 := by nlinarith [hd0, hd1, hd2]
  have hoff : M 0 1 = -(M 1 0) := by nlinarith [hb0, hb1, hb2]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hdiag, hoff]
  · nlinarith [h00]

private theorem nativeFrame_smoothOn_chart :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  letI := G.surfaceT2; letI := G.surfaceSecondCountable;
  letI := CompletionNormalFiberBundle.normalFiberBundle d;
  letI := CompletionNormalVectorBundle.normalVectorBundle d;
  ∀ (a : Completion.Surface d) (side : Bool) (i : Fin 2),
    ContMDiffOn Completion.surfaceEndModel ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
      (fun p => Bundle.TotalSpace.mk' (Model 2) (CompletionNativeEndNormalMetric.endSurface d side p)
        (CompletionNativeEndNormalMetric.endNormalFrame d side p (EuclideanSpace.basisFun (Fin 2) ℝ i)))
      ((CompletionNativeEndNormalMetric.endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := normalSmoothBundle d
  dsimp only
  intro a side i
  let e := CompletionNormalQuotientTrivialization.quotientTrivialization d a
  letI := CompletionNormalFiberBundle.quotientTrivialization_memAtlas d a
  have hsrc : MapsTo (fun p => Bundle.TotalSpace.mk' (Model 2)
      (CompletionNativeEndNormalMetric.endSurface d side p)
      (CompletionNativeEndNormalMetric.endNormalFrame d side p (EuclideanSpace.basisFun (Fin 2) ℝ i)))
      ((CompletionNativeEndNormalMetric.endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) e.source := by
    intro p hp
    apply e.mem_source.mpr
    simpa [e, CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using hp
  apply (e.contMDiffOn_iff hsrc).mpr
  constructor
  · exact (CompletionNativeEndNormalMetric.endSurface_smooth d side).contMDiffOn
  · have hl := (CompletionNativeEndNormalMetric.chartEndLift_smoothOn d side a).clm_apply
      (contMDiffOn_const (c := EuclideanSpace.basisFun (Fin 2) ℝ i))
    apply hl.congr
    intro p hp
    rw [show e (Bundle.TotalSpace.mk' (Model 2)
      (CompletionNativeEndNormalMetric.endSurface d side p)
      (CompletionNativeEndNormalMetric.endNormalFrame d side p (EuclideanSpace.basisFun (Fin 2) ℝ i))) =
      (CompletionNativeEndNormalMetric.endSurface d side p,
        CompletionNormalQuotientLocalFactory.localFiberEquiv d a
          (CompletionNativeEndNormalMetric.endSurface d side p) hp
          (CompletionNativeEndNormalMetric.endNormalFrame d side p (EuclideanSpace.basisFun (Fin 2) ℝ i))) from
      CompletionNormalQuotientTrivialization.quotientTrivialization_fiber d a _ hp _]
    rw [CompletionNativeEndNormalMetric.chartEndLift_actual d side a p hp]
    rfl

private theorem nativeTransition_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a : Completion.Surface d) (side : Bool) (i j : Fin 2),
    ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ,ℝ) ∞
      (fun p => nativeTransition d a side p i j)
      ((CompletionNativeEndNormalMetric.endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := normalSmoothBundle d
  dsimp only
  intro a side i j p hp
  have hf := ((orientedNormalFrame_spec d a).1 j).comp
    (CompletionNativeEndNormalMetric.endSurface_smooth d side).contMDiffOn (fun _ h => h)
  have hm := (CompletionRelativeNormalMetric.relativeInnerCLM_smooth d).comp_contMDiffOn
    ((CompletionNativeEndNormalMetric.endSurface_smooth d side).contMDiffOn
      (s := (CompletionNativeEndNormalMetric.endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a))
  have h : ContMDiffWithinAt Completion.surfaceEndModel ((𝓡 2).prod 𝓘(ℝ,ℝ)) ∞
      (fun q => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial (Completion.Surface d) ℝ)
        (CompletionNativeEndNormalMetric.endSurface d side q)
        (CompletionRelativeNormalMetric.relativeInnerCLM d (CompletionNativeEndNormalMetric.endSurface d side q)
          (CompletionNativeEndNormalMetric.endNormalFrame d side q (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (orientedNormalFrame d a j (CompletionNativeEndNormalMetric.endSurface d side q))))
      ((CompletionNativeEndNormalMetric.endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) p := by
    apply ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := Model 2) (F₂ := Model 2)
    · exact hm p hp
    · exact nativeFrame_smoothOn_chart d a side i p hp
    · exact hf p hp
  simp only [contMDiffWithinAt_totalSpace] at h
  simpa [nativeTransition] using h.2

private theorem nativeTransition_coordinate :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a : Completion.Surface d) (side : Bool) (p : Circle × Completion.PositiveTime) (i j : Fin 2),
    nativeTransition d a side p i j =
      (CompletionNativeEndNormalMetric.endNormalFrame d side p).symm
        (orientedNormalFrame d a j (CompletionNativeEndNormalMetric.endSurface d side p)) i := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a side p i j
  simp [nativeTransition, CompletionRelativeNormalMetric.relativeInnerCLM_apply,
    CompletionRelativeNormalMetric.relativeInner_end, CompletionNativeEndNormalMetric.endFiberInner,
    innerSL_apply_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

private theorem nativeTransition_reconstruct :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a : Completion.Surface d) (side : Bool) (p : Circle × Completion.PositiveTime) (j : Fin 2),
    orientedNormalFrame d a j (CompletionNativeEndNormalMetric.endSurface d side p) =
      ∑ i : Fin 2, nativeTransition d a side p i j •
        CompletionNativeEndNormalMetric.endNormalFrame d side p (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a side p j
  let e := CompletionNativeEndNormalMetric.endNormalFrame d side p
  let q := orientedNormalFrame d a j (CompletionNativeEndNormalMetric.endSurface d side p)
  calc
    q = e (e.symm q) := (e.apply_symm_apply q).symm
    _ = ∑ i : Fin 2, nativeTransition d a side p i j • e (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
      rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (e.symm q)]
      simp [map_sum, map_smul, EuclideanSpace.basisFun_repr, nativeTransition_coordinate, e, q]

attribute [local irreducible] nativeTransition

private theorem nativeTransition_columns :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a : Completion.Surface d) (side : Bool) (p : Circle × Completion.PositiveTime),
    CompletionNativeEndNormalMetric.endSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    ∀ i j : Fin 2, nativeTransition d a side p 0 i * nativeTransition d a side p 0 j +
      nativeTransition d a side p 1 i * nativeTransition d a side p 1 j = if i = j then 1 else 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a side p hp
  intro i j
  have h := ((orientedNormalFrame_spec d a).2.2
    (CompletionNativeEndNormalMetric.endSurface d side p) hp).2.1 i j
  rw [CompletionRelativeNormalMetric.relativeInnerCLM_apply,
    CompletionRelativeNormalMetric.relativeInner_end,
    CompletionNativeEndNormalMetric.endFiberInner] at h
  dsimp only at h
  rw [model2_inner_components] at h
  simpa only [← nativeTransition_coordinate, mul_comm] using h

private theorem nativeTransition_orthogonal :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a : Completion.Surface d) (side : Bool) (p : Circle × Completion.PositiveTime),
    CompletionNativeEndNormalMetric.endSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    (nativeTransition d a side p).transpose * nativeTransition d a side p = 1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a side p hp
  exact matrix2_orthogonal_of_columns _ (nativeTransition_columns d a side p hp)

private theorem nativeTransition_det :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (a : Completion.Surface d) (side : Bool) (p : Circle × Completion.PositiveTime),
    CompletionNativeEndNormalMetric.endSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
    (nativeTransition d a side p).det = 1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a side p hp
  let s := CompletionNativeEndNormalMetric.endSurface d side p
  let N := fun i : Fin 2 => CompletionNativeEndNormalMetric.endNormalFrame d side p
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let M := nativeTransition d a side p
  have h0 : CompletionInducedNormalArea.normalArea d s (N 0) (N 0) = 0 := by
    have h := CompletionInducedNormalArea.normalArea_alternating d s (N 0) (N 0)
    linarith
  have h1 : CompletionInducedNormalArea.normalArea d s (N 1) (N 1) = 0 := by
    have h := CompletionInducedNormalArea.normalArea_alternating d s (N 1) (N 1)
    linarith
  have hs := CompletionInducedNormalArea.normalArea_alternating d s (N 1) (N 0)
  have he : CompletionInducedNormalArea.normalArea d s (orientedNormalFrame d a 0 s)
      (orientedNormalFrame d a 1 s) = M.det * CompletionInducedNormalArea.normalArea d s (N 0) (N 1) := by
    rw [nativeTransition_reconstruct d a side p 0, nativeTransition_reconstruct d a side p 1]
    simp only [Fin.sum_univ_two]
    change CompletionInducedNormalArea.normalArea d s
      (M 0 0 • N 0 + M 1 0 • N 1) (M 0 1 • N 0 + M 1 1 • N 1) =
        M.det * CompletionInducedNormalArea.normalArea d s (N 0) (N 1)
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Matrix.det_fin_two, h0, h1, hs]
    ring
  have hn : 0 < CompletionInducedNormalArea.normalArea d s (N 0) (N 1) :=
    CompletionInducedNormalArea.normalArea_native_positive d side p
  have hf := ((orientedNormalFrame_spec d a).2.2 s hp).2.2.1
  have hpos : 0 < M.det := by
    by_contra hz
    have hz' : M.det ≤ 0 := le_of_not_gt hz
    have := mul_nonpos_of_nonpos_of_nonneg hz' (le_of_lt hn)
    linarith
  have hmat := nativeTransition_orthogonal d a side p hp
  have hsq : M.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hmat
    simpa [M, Matrix.det_mul, Matrix.det_transpose, pow_two] using h
  nlinarith

theorem nativeTransition_spec :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (a : Completion.Surface d) (side : Bool),
 (∀ i j : Fin 2, ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ,ℝ) ∞
   (fun p => nativeTransition d a side p i j)
   ((CompletionNativeEndNormalMetric.endSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a)) ∧
 (∀ p : Circle × Completion.PositiveTime,
  CompletionNativeEndNormalMetric.endSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
  let s := CompletionNativeEndNormalMetric.endSurface d side p;
  let M := nativeTransition d a side p;
  M.transpose * M = 1 ∧ M.det = 1 ∧
  (∀ j : Fin 2, orientedNormalFrame d a j s = ∑ i : Fin 2,
    M i j • CompletionNativeEndNormalMetric.endNormalFrame d side p (EuclideanSpace.basisFun (Fin 2) ℝ i)) ∧
  M = !![M 0 0, -(M 1 0); M 1 0, M 0 0] ∧ (M 0 0)^2 + (M 1 0)^2 = 1) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro a side
  refine ⟨nativeTransition_smooth d a side, ?_⟩
  intro p hp
  have ho := nativeTransition_orthogonal d a side p hp
  have hd := nativeTransition_det d a side p hp
  have hr := rotation2_of_orthogonal_det (nativeTransition d a side p) ho hd
  exact ⟨ho, hd, nativeTransition_reconstruct d a side p, hr.1, hr.2⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B165_NATIVE:SOURCE_EOF:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame
