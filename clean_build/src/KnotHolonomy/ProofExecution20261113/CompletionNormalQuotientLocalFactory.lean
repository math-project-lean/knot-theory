import KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientTopology
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Bundle Manifold Module Topology Filter
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
namespace KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientLocalFactory
attribute [local instance] Classical.propDecidable

run_cmd do let e ← IO.getStderr; e.putStrLn "B129:BEGIN:NOT_PASS"; e.flush

def localBaseSet :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  Set (Completion.Surface d) :=
  fun {K} d a =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).domChart.source

theorem localBaseSet_isOpen :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  IsOpen (localBaseSet d a) := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).domChart.open_source

theorem localBaseSet_self :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  a ∈ localBaseSet d a := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).mem_domChart_source

def transverseLinear :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (Model 4) →L[ℝ] (Model 2) :=
  fun {K} d a =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (ContinuousLinearMap.snd ℝ (Model 2) (Model 2)).comp
    (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).equiv.symm.toContinuousLinearMap

def localDefiningMap :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  Completion.Ambient d → Model 2 :=
  fun {K} d a =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  transverseLinear d a ∘ (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).codChart.extend (𝓡 4)

theorem localDefiningMap_smoothOn :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 2) ∞ (localDefiningMap d a)
    (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).codChart.source := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (transverseLinear d a).contDiff.contMDiff.comp_contMDiffOn
    ((CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).codChart.contMDiffOn_extend
      (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).codChart_mem_maximalAtlas)

theorem localDefiningMap_zero :
  ∀ {K : Representative} (d : ImmersedDisk K) (a p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ hp : p ∈ localBaseSet d a, localDefiningMap d a (Completion.surfaceMap d p) = 0 := by
  intro K d a p
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro hp
  let h := CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a
  have hp' : p ∈ (h.domChart.extend (𝓡 2)).source := by
    simpa [h, localBaseSet] using hp
  have hw := h.writtenInCharts ((h.domChart.extend (𝓡 2)).map_source hp')
  have he : (h.codChart.extend (𝓡 4)) (Completion.surfaceMap d p) =
      h.equiv ((h.domChart.extend (𝓡 2)) p, 0) := by
    simpa only [Function.comp_apply, (h.domChart.extend (𝓡 2)).left_inv hp'] using hw
  change (ContinuousLinearMap.snd ℝ (Model 2) (Model 2))
    (h.equiv.symm ((h.codChart.extend (𝓡 4)) (Completion.surfaceMap d p))) = 0
  rw [he]
  simp

def localProjection :
  ∀ {K : Representative} (d : ImmersedDisk K) (a p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (TangentSpace (𝓡 4) (Completion.surfaceMap d p)) →L[ℝ] (Model 2) :=
  fun {K} d a p =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  mvfderiv (𝓡 4) (localDefiningMap d a) (Completion.surfaceMap d p)

theorem codChart_mdifferentiable :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).codChart.MDifferentiable (𝓡 4) (𝓡 4) := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  constructor
  · exact (contMDiffOn_of_mem_maximalAtlas
      (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).codChart_mem_maximalAtlas).mdifferentiableOn (by simp)
  · exact (contMDiffOn_symm_of_mem_maximalAtlas
      (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).codChart_mem_maximalAtlas).mdifferentiableOn (by simp)

def ambientChartTangent :
  ∀ {K : Representative} (d : ImmersedDisk K) (a p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ hp : p ∈ localBaseSet d a, (TangentSpace (𝓡 4) (Completion.surfaceMap d p)) ≃L[ℝ] (Model 4) :=
  fun {K} d a p =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  fun hp =>
  ((codChart_mdifferentiable d a).mfderiv
      ((CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).source_subset_preimage_source hp)).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ)
      ((CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).codChart (Completion.surfaceMap d p)))

theorem ambientChartTangent_map :
  ∀ {K : Representative} (d : ImmersedDisk K) (a p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ hp : p ∈ localBaseSet d a,
    (ambientChartTangent d a p hp).toContinuousLinearMap =
      mvfderiv (𝓡 4) ((CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).codChart.extend (𝓡 4))
        (Completion.surfaceMap d p) := by
  intro K d a p
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro hp
  ext v
  simp [ambientChartTangent, mvfderiv, OpenPartialHomeomorph.MDifferentiable.mfderiv] <;> rfl

theorem localProjection_formula :
  ∀ {K : Representative} (d : ImmersedDisk K) (a p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ hp : p ∈ localBaseSet d a,
    localProjection d a p =
      (transverseLinear d a).comp (ambientChartTangent d a p hp).toContinuousLinearMap := by
  intro K d a p
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro hp
  let h := CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a
  have hx : Completion.surfaceMap d p ∈ h.codChart.source :=
    h.source_subset_preimage_source hp
  have hf := (h.codChart.contMDiffAt_extend h.codChart_mem_maximalAtlas hx).mdifferentiableAt (by simp)
  have hg := ((transverseLinear d a).contDiff (n := ∞)).contMDiff.mdifferentiableAt (x := (h.codChart.extend (𝓡 4)) (Completion.surfaceMap d p)) (by simp)
  rw [ambientChartTangent_map d a p hp]
  have hc := mvfderiv_comp (Completion.surfaceMap d p) hg hf
  simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hc
  apply ContinuousLinearMap.ext
  intro v
  convert congrArg (fun (T : TangentSpace (𝓡 4) (Completion.surfaceMap d p) →L[ℝ] Model 2) => T v) hc using 1 <;> rfl

theorem localProjection_tangent_zero :
  ∀ {K : Representative} (d : ImmersedDisk K) (a p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (hp : p ∈ localBaseSet d a) (v : TangentSpace (𝓡 2) p),
    localProjection d a p
      (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p v) = 0 := by
  intro K d a p
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro hp v
  let h := CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a
  have hx : Completion.surfaceMap d p ∈ h.codChart.source :=
    h.source_subset_preimage_source hp
  have hg := ((localDefiningMap_smoothOn d a).contMDiffAt
    (h.codChart.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hf := G.surfaceEmbedding.contMDiff.mdifferentiableAt (x := p) (by simp)
  have he : localDefiningMap d a ∘ Completion.surfaceMap d =ᶠ[𝓝 p]
      (fun _ : Completion.Surface d => (0 : Model 2)) := by
    filter_upwards [(localBaseSet_isOpen d a).mem_nhds hp] with q hq
    exact localDefiningMap_zero d a q hq
  have hd := he.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, Model 2))
  have hz : mvfderiv (𝓡 2) (localDefiningMap d a ∘ Completion.surfaceMap d) p = 0 := by
    simp [mvfderiv, hd]
  have hc := mvfderiv_comp_apply p hg hf v
  rw [hz] at hc
  simpa [localProjection] using hc.symm

run_cmd do let e ← IO.getStderr; e.putStrLn "B129:PROJECTION:NOT_PASS"; e.flush

def localLift :
  ∀ {K : Representative} (d : ImmersedDisk K) (a p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (Model 2) →L[ℝ] (TangentSpace (𝓡 4) (Completion.surfaceMap d p)) :=
  fun {K} d a p =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  if hp : p ∈ localBaseSet d a then
    (ambientChartTangent d a p hp).symm.toContinuousLinearMap.comp
      ((CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).equiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ (Model 2) (Model 2)))
  else 0

theorem localProjection_lift :
  ∀ {K : Representative} (d : ImmersedDisk K) (a p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (hp : p ∈ localBaseSet d a) (z : Model 2),
    localProjection d a p (localLift d a p z) = z := by
  intro K d a p
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro hp z
  rw [localProjection_formula d a p hp]
  simp [localLift, hp, transverseLinear]

theorem localProjection_surjective :
  ∀ {K : Representative} (d : ImmersedDisk K) (a p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ hp : p ∈ localBaseSet d a, Function.Surjective (localProjection d a p) := by
  intro K d a p
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro hp z
  exact ⟨localLift d a p z, localProjection_lift d a p hp z⟩

theorem localProjection_kernel :
  ∀ {K : Representative} (d : ImmersedDisk K) (a p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ hp : p ∈ localBaseSet d a,
    (localProjection d a p).ker = CompletionNormalQuotientTransport.completedTangentImage d p := by
  intro K d a p
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro hp
  let f := (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p).toLinearMap
  let P := (localProjection d a p).toLinearMap
  have hle : LinearMap.range f ≤ LinearMap.ker P := by
    rintro _ ⟨v, rfl⟩
    exact localProjection_tangent_zero d a p hp v
  have h2 : Module.finrank ℝ (Model 2) = 2 := by
    simpa [Model] using (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  have h4 : Module.finrank ℝ (Model 4) = 4 := by
    simpa [Model] using (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  have hrange : Module.finrank ℝ (LinearMap.range f) = 2 := by
    rw [LinearMap.finrank_range_of_inj (G.surfaceEmbedding.isImmersion.mfderiv_injective (by simp) p)]
    exact h2
  have hPsurj : Function.Surjective P := localProjection_surjective d a p hp
  have hPrange : LinearMap.range P = ⊤ := LinearMap.range_eq_top.mpr hPsurj
  have hPdim : Module.finrank ℝ (LinearMap.range P) = 2 := by
    rw [hPrange, finrank_top]
    exact h2
  have hker : Module.finrank ℝ (LinearMap.ker P) = 2 := by
    have hd := LinearMap.finrank_range_add_finrank_ker P
    rw [hPdim] at hd
    change 2 + Module.finrank ℝ (LinearMap.ker P) = Module.finrank ℝ (Model 4) at hd
    omega
  have heq : LinearMap.range f = LinearMap.ker P :=
    Submodule.eq_of_le_of_finrank_eq hle (hrange.trans hker.symm)
  exact heq.symm

run_cmd do let e ← IO.getStderr; e.putStrLn "B129:KERNEL:NOT_PASS"; e.flush

def localFiberEquiv :
  ∀ {K : Representative} (d : ImmersedDisk K) (a p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ hp : p ∈ localBaseSet d a,
    CompletionNormalQuotientTransport.CompletedNormalFiber d p ≃L[ℝ] (Model 2) :=
  fun {K} d a p =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  fun (hp : p ∈ localBaseSet d a) =>
  letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d p : Set (TangentSpace (𝓡 4) (Completion.surfaceMap d p))) :=
    (CompletionNormalQuotientTransport.completedTangentImage d p).closed_of_finiteDimensional;
  ((Submodule.quotEquivOfEq (CompletionNormalQuotientTransport.completedTangentImage d p) (localProjection d a p).ker
      (localProjection_kernel d a p hp).symm).trans
    ((localProjection d a p).toLinearMap.quotKerEquivOfSurjective
      (localProjection_surjective d a p hp))).toContinuousLinearEquiv

theorem localFiberEquiv_full_value :
  @localFiberEquiv = (fun (K : Representative) (d : ImmersedDisk K)
    (a p : Completion.Surface d) =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  fun (hp : p ∈ localBaseSet d a) =>
  letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d p : Set (TangentSpace (𝓡 4) (Completion.surfaceMap d p))) :=
    (CompletionNormalQuotientTransport.completedTangentImage d p).closed_of_finiteDimensional;
  ((Submodule.quotEquivOfEq (CompletionNormalQuotientTransport.completedTangentImage d p) (localProjection d a p).ker
      (localProjection_kernel d a p hp).symm).trans
    ((localProjection d a p).toLinearMap.quotKerEquivOfSurjective
      (localProjection_surjective d a p hp))).toContinuousLinearEquiv) := by
  rfl

theorem localFiberEquiv_mkQ :
  ∀ {K : Representative} (d : ImmersedDisk K) (a p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (hp : p ∈ localBaseSet d a) (v : TangentSpace (𝓡 4) (Completion.surfaceMap d p)),
    localFiberEquiv d a p hp ((CompletionNormalQuotientTransport.completedTangentImage d p).mkQ v) = localProjection d a p v := by
  intro K d a p
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro hp v
  rfl

theorem localFiberEquiv_inverse_projection :
  ∀ {K : Representative} (d : ImmersedDisk K) (a p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (hp : p ∈ localBaseSet d a) (v : TangentSpace (𝓡 4) (Completion.surfaceMap d p)),
    (localFiberEquiv d a p hp).symm (localProjection d a p v) =
      (CompletionNormalQuotientTransport.completedTangentImage d p).mkQ v := by
  intro K d a p
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro hp v
  rw [← localFiberEquiv_mkQ d a p hp v]
  exact (localFiberEquiv d a p hp).symm_apply_apply _

def localProjectionTotal :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  CompletionNormalQuotientTopology.AmbientTotal d → Completion.Surface d × Model 2 :=
  fun {K} d a =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  fun v => (v.proj, localProjection d a v.proj v.snd)

def localLiftTotal :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  (Completion.Surface d × Model 2) → CompletionNormalQuotientTopology.AmbientTotal d :=
  fun {K} d a =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  fun x => ⟨x.1, localLift d a x.1 x.2⟩

theorem localLiftTotal_quotient :
  ∀ {K : Representative} (d : ImmersedDisk K) (a p : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (hp : p ∈ localBaseSet d a) (z : Model 2),
    CompletionNormalQuotientTopology.normalQuotientMap d
      (localLiftTotal d a (p,z)) =
      (⟨p,(localFiberEquiv d a p hp).symm z⟩ :
        CompletionNormalQuotientTopology.NormalTotal d) := by
  intro K d a p
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro hp z
  change (⟨p, (CompletionNormalQuotientTransport.completedTangentImage d p).mkQ
    (localLift d a p z)⟩ : CompletionNormalQuotientTopology.NormalTotal d) =
      ⟨p, (localFiberEquiv d a p hp).symm z⟩
  congr 1
  apply (localFiberEquiv d a p hp).injective
  rw [localFiberEquiv_mkQ, localProjection_lift d a p hp z]
  exact ((localFiberEquiv d a p hp).apply_symm_apply z).symm

theorem localLift_full_value :
  @localLift = (fun (K : Representative) (d : ImmersedDisk K)
    (a p : Completion.Surface d) =>
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  if hp : p ∈ localBaseSet d a then
    (ambientChartTangent d a p hp).symm.toContinuousLinearMap.comp
      ((CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).equiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ (Model 2) (Model 2)))
  else 0) := by
  rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B129:SOURCE_EOF:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientLocalFactory

-- Preserve the same classical decision procedure for appended whole-contract checks.
attribute [local instance] Classical.propDecidable
