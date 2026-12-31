import KnotHolonomy.ProofExecution20261113.AdjointHigherJetReadout
import Mathlib.Topology.MetricSpace.Completion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold Module MeasureTheory
open scoped BigOperators Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
namespace KnotHolonomy.ProofExecution20261113.AdjointNativeGraph
universe u
run_cmd do let err ← IO.getStderr; err.putStrLn "B36_BOUNDARY:BEGIN:NOT_PASS"; err.flush

private theorem lp_distance_of_point_norm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    {f g F G : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (h : ∀ x, ‖f x - g x‖ = ‖F x - G x‖) :
    ‖hf.toLp f - hg.toLp g‖ = ‖hF.toLp F - hG.toLp G‖ := by
  rw [← MemLp.toLp_sub hf hg, ← MemLp.toLp_sub hF hG,
    MeasureTheory.Lp.norm_toLp, MeasureTheory.Lp.norm_toLp]
  congr 1
  exact eLpNorm_congr_norm_ae (hf.sub hg).aestronglyMeasurable
    (hF.sub hG).aestronglyMeasurable (Filter.Eventually.of_forall h)

private theorem completion_range {α β : Type*} [PseudoMetricSpace α] [MetricSpace β]
    [CompleteSpace β] (f : α → β) (hf : Isometry f) :
    Set.range (UniformSpace.Completion.extension f) = closure (Set.range f) := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, rfl⟩
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_closure.preimage hf.completion_extension.continuous
    | ih a =>
      rw [UniformSpace.Completion.extension_coe hf.uniformContinuous]
      exact subset_closure (Set.mem_range_self a)
  · apply closure_minimal
    · rintro y ⟨a, rfl⟩
      exact ⟨(a : UniformSpace.Completion α), UniformSpace.Completion.extension_coe hf.uniformContinuous a⟩
    · exact hf.completion_extension.isClosedEmbedding.isClosed_range

private def completionEquiv {α β : Type*} [PseudoMetricSpace α] [MetricSpace β]
    [CompleteSpace β] (f : α → β) (hf : Isometry f) :
    UniformSpace.Completion α ≃ᵢ ↥(closure (Set.range f)) := by
  let F : UniformSpace.Completion α → ↥(closure (Set.range f)) :=
    fun x => ⟨UniformSpace.Completion.extension f x,
      (completion_range f hf) ▸ Set.mem_range_self x⟩
  have hF : Isometry F := by
    intro x y
    exact hf.completion_extension x y
  have hs : Function.Surjective F := by
    intro y
    have hy : y.val ∈ Set.range (UniformSpace.Completion.extension f) :=
      (completion_range f hf).symm ▸ y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  exact { toEquiv := Equiv.ofBijective F ⟨hF.injective, hs⟩, isometry_toFun := hF }

run_cmd do let err ← IO.getStderr; err.putStrLn "B36_BOUNDARY:COMPLETION_HELPERS:NOT_PASS"; err.flush

def nativeCoreMap :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (bF : OrthonormalBasis (Fin ASDDomains.coefficientDimension) ℝ ASDAdjoint.AdjointModel), ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k → ASDDomains.JetSpace μ degree k := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k bF
  exact fun a => WithLp.toLp 2 (fun j =>
    (AdjointHigherJetReadout.orbifoldCore_jetReadout_memLp E J atlas g μ Aref Dref degree k ASDDomains.coefficientDimension bF a j).toLp
      (AdjointHigherJetReadout.jetReadout E J g Aref Dref bF a.val.val a.val.property.1 j.val))

theorem nativeCoreMap_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (bF : OrthonormalBasis (Fin ASDDomains.coefficientDimension) ℝ ASDAdjoint.AdjointModel), nativeCoreMap E J atlas g μ Aref Dref degree k bF = fun a : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k => WithLp.toLp 2 (fun j : Fin (k + 1) => (AdjointHigherJetReadout.orbifoldCore_jetReadout_memLp E J atlas g μ Aref Dref degree k ASDDomains.coefficientDimension bF a j).toLp (AdjointHigherJetReadout.jetReadout E J g Aref Dref bF a.val.val a.val.property.1 j.val)) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k bF
  rfl

private theorem core_component_dist :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (bF : OrthonormalBasis (Fin ASDDomains.coefficientDimension) ℝ ASDAdjoint.AdjointModel), ∀ (j : Fin (k + 1)) (a b : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k),
    dist ((nativeCoreMap E J atlas g μ Aref Dref degree k bF a) j) ((nativeCoreMap E J atlas g μ Aref Dref degree k bF b) j) =
      dist ((ASDDomains.jetMap E J atlas g μ Aref Dref degree k a) j) ((ASDDomains.jetMap E J atlas g μ Aref Dref degree k b) j) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k bF
  intro j a b
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(AdjointHigherJetReadout.orbifoldCore_jetReadout_memLp E J atlas g μ Aref Dref degree k ASDDomains.coefficientDimension bF a j).toLp
      (AdjointHigherJetReadout.jetReadout E J g Aref Dref bF a.val.val a.val.property.1 j.val) -
    (AdjointHigherJetReadout.orbifoldCore_jetReadout_memLp E J atlas g μ Aref Dref degree k ASDDomains.coefficientDimension bF b j).toLp
      (AdjointHigherJetReadout.jetReadout E J g Aref Dref bF b.val.val b.val.property.1 j.val)‖ = _
  apply lp_distance_of_point_norm _ _ (a.val.property.2 j) (b.val.property.2 j)
  intro q
  simpa only [dist_eq_norm] using AdjointHigherJetReadout.jetReadout_dist_oldWeightedJet
    E J g Aref Dref bF ASDDomains.coefficientBasis a.val.val a.val.property.1
    b.val.val b.val.property.1 j.val q

theorem nativeCoreMap_isometry :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (bF : OrthonormalBasis (Fin ASDDomains.coefficientDimension) ℝ ASDAdjoint.AdjointModel), Isometry (nativeCoreMap E J atlas g μ Aref Dref degree k bF) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k bF
  apply Isometry.of_dist_eq
  intro a b
  change dist (nativeCoreMap E J atlas g μ Aref Dref degree k bF a) (nativeCoreMap E J atlas g μ Aref Dref degree k bF b) = dist (ASDDomains.jetMap E J atlas g μ Aref Dref degree k a) (ASDDomains.jetMap E J atlas g μ Aref Dref degree k b)
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [PiLp.sub_apply]
  have h := core_component_dist E J atlas g μ Aref Dref degree k bF j a b
  rw [dist_eq_norm, dist_eq_norm] at h
  rw [h]

run_cmd do let err ← IO.getStderr; err.putStrLn "B36_BOUNDARY:CORE_ISOMETRY:NOT_PASS"; err.flush

def nativeCompletionMap :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (bF : OrthonormalBasis (Fin ASDDomains.coefficientDimension) ℝ ASDAdjoint.AdjointModel), ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k → ASDDomains.JetSpace μ degree k := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k bF
  exact UniformSpace.Completion.extension (nativeCoreMap E J atlas g μ Aref Dref degree k bF)

theorem nativeCompletionMap_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (bF : OrthonormalBasis (Fin ASDDomains.coefficientDimension) ℝ ASDAdjoint.AdjointModel), nativeCompletionMap E J atlas g μ Aref Dref degree k bF = UniformSpace.Completion.extension (nativeCoreMap E J atlas g μ Aref Dref degree k bF) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k bF
  rfl

theorem nativeCompletionMap_coe :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (bF : OrthonormalBasis (Fin ASDDomains.coefficientDimension) ℝ ASDAdjoint.AdjointModel), ∀ (a : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k), nativeCompletionMap E J atlas g μ Aref Dref degree k bF (a : ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k) = nativeCoreMap E J atlas g μ Aref Dref degree k bF a := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k bF
  intro a
  exact UniformSpace.Completion.extension_coe (nativeCoreMap_isometry E J atlas g μ Aref Dref degree k bF).uniformContinuous a

theorem nativeCompletionMap_isometry :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (bF : OrthonormalBasis (Fin ASDDomains.coefficientDimension) ℝ ASDAdjoint.AdjointModel), Isometry (nativeCompletionMap E J atlas g μ Aref Dref degree k bF) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k bF
  exact (nativeCoreMap_isometry E J atlas g μ Aref Dref degree k bF).completion_extension

theorem nativeCompletionMap_range :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (bF : OrthonormalBasis (Fin ASDDomains.coefficientDimension) ℝ ASDAdjoint.AdjointModel), Set.range (nativeCompletionMap E J atlas g μ Aref Dref degree k bF) = closure (Set.range (nativeCoreMap E J atlas g μ Aref Dref degree k bF)) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k bF
  exact completion_range (nativeCoreMap E J atlas g μ Aref Dref degree k bF) (nativeCoreMap_isometry E J atlas g μ Aref Dref degree k bF)

run_cmd do let err ← IO.getStderr; err.putStrLn "B36_BOUNDARY:COMPLETION_RANGE:NOT_PASS"; err.flush

def nativeJetSet :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (bF : OrthonormalBasis (Fin ASDDomains.coefficientDimension) ℝ ASDAdjoint.AdjointModel), Set (ASDDomains.JetSpace μ degree k) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k bF
  exact closure (Set.range (nativeCoreMap E J atlas g μ Aref Dref degree k bF))

def oldCompletionEquiv :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ), ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k ≃ᵢ ASDDomains.Sobolev E J atlas g μ Aref Dref degree k := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k
  apply completionEquiv (ASDDomains.jetMap E J atlas g μ Aref Dref degree k)
  apply Isometry.of_dist_eq
  intro a b
  rfl

def nativeCompletionEquiv :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (bF : OrthonormalBasis (Fin ASDDomains.coefficientDimension) ℝ ASDAdjoint.AdjointModel), ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k ≃ᵢ ↥(nativeJetSet E J atlas g μ Aref Dref degree k bF) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k bF
  exact completionEquiv (nativeCoreMap E J atlas g μ Aref Dref degree k bF) (nativeCoreMap_isometry E J atlas g μ Aref Dref degree k bF)

def nativeGraphEquiv :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (bF : OrthonormalBasis (Fin ASDDomains.coefficientDimension) ℝ ASDAdjoint.AdjointModel), ASDDomains.Sobolev E J atlas g μ Aref Dref degree k ≃ᵢ ↥(nativeJetSet E J atlas g μ Aref Dref degree k bF) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k bF
  exact (oldCompletionEquiv E J atlas g μ Aref Dref degree k).symm.trans (nativeCompletionEquiv E J atlas g μ Aref Dref degree k bF)

run_cmd do let err ← IO.getStderr; err.putStrLn "B36_BOUNDARY:EQUIV_CONSTRUCTION:NOT_PASS"; err.flush

theorem nativeGraphEquiv_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (bF : OrthonormalBasis (Fin ASDDomains.coefficientDimension) ℝ ASDAdjoint.AdjointModel), ⇑(nativeGraphEquiv E J atlas g μ Aref Dref degree k bF) = fun x => nativeCompletionEquiv E J atlas g μ Aref Dref degree k bF ((oldCompletionEquiv E J atlas g μ Aref Dref degree k).symm x) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k bF
  rfl

theorem nativeGraphEquiv_ofCore :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (bF : OrthonormalBasis (Fin ASDDomains.coefficientDimension) ℝ ASDAdjoint.AdjointModel), ∀ (a : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k), nativeGraphEquiv E J atlas g μ Aref Dref degree k bF (ASDDomains.ofCore E J atlas g μ Aref Dref degree k a) = (⟨nativeCoreMap E J atlas g μ Aref Dref degree k bF a, by exact subset_closure (Set.mem_range_self a)⟩ : ↥(nativeJetSet E J atlas g μ Aref Dref degree k bF)) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k bF
  intro a
  have h : oldCompletionEquiv E J atlas g μ Aref Dref degree k (a : ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k) = ASDDomains.ofCore E J atlas g μ Aref Dref degree k a := by
    apply Subtype.ext
    exact UniformSpace.Completion.extension_coe (show Isometry (ASDDomains.jetMap E J atlas g μ Aref Dref degree k) from Isometry.of_dist_eq (fun _ _ => rfl)).uniformContinuous a
  change nativeCompletionEquiv E J atlas g μ Aref Dref degree k bF ((oldCompletionEquiv E J atlas g μ Aref Dref degree k).symm (ASDDomains.ofCore E J atlas g μ Aref Dref degree k a)) = _
  rw [← h, IsometryEquiv.symm_apply_apply]
  apply Subtype.ext
  exact nativeCompletionMap_coe E J atlas g μ Aref Dref degree k bF a

theorem nativeGraphEquiv_component_dist :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (bF : OrthonormalBasis (Fin ASDDomains.coefficientDimension) ℝ ASDAdjoint.AdjointModel), ∀ (j : Fin (k + 1)) (x y : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k), dist (((nativeGraphEquiv E J atlas g μ Aref Dref degree k bF x).val) j) (((nativeGraphEquiv E J atlas g μ Aref Dref degree k bF y).val) j) = dist (x.val j) (y.val j) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k bF
  intro j x y
  let e := oldCompletionEquiv E J atlas g μ Aref Dref degree k
  let f := nativeCompletionEquiv E J atlas g μ Aref Dref degree k bF
  have h : ∀ a b : ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k,
      dist ((f a).val j) ((f b).val j) = dist ((e a).val j) ((e b).val j) := by
    intro a b
    induction a, b using UniformSpace.Completion.induction_on₂ with
    | hp =>
      apply isClosed_eq <;> fun_prop
    | ih a b =>
      change dist ((nativeCompletionMap E J atlas g μ Aref Dref degree k bF (a : ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k)) j)
        ((nativeCompletionMap E J atlas g μ Aref Dref degree k bF (b : ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k)) j) = _
      rw [nativeCompletionMap_coe, nativeCompletionMap_coe]
      change dist ((nativeCoreMap E J atlas g μ Aref Dref degree k bF a) j) ((nativeCoreMap E J atlas g μ Aref Dref degree k bF b) j) =
        dist ((UniformSpace.Completion.extension (ASDDomains.jetMap E J atlas g μ Aref Dref degree k) (a : ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k)) j)
          ((UniformSpace.Completion.extension (ASDDomains.jetMap E J atlas g μ Aref Dref degree k) (b : ASDDomains.SobolevCompletion E J atlas g μ Aref Dref degree k)) j)
      rw [UniformSpace.Completion.extension_coe (show Isometry (ASDDomains.jetMap E J atlas g μ Aref Dref degree k) from Isometry.of_dist_eq (fun _ _ => rfl)).uniformContinuous,
        UniformSpace.Completion.extension_coe (show Isometry (ASDDomains.jetMap E J atlas g μ Aref Dref degree k) from Isometry.of_dist_eq (fun _ _ => rfl)).uniformContinuous]
      exact core_component_dist E J atlas g μ Aref Dref degree k bF j a b
  simpa [nativeGraphEquiv, e, f] using h (e.symm x) (e.symm y)

run_cmd do let err ← IO.getStderr; err.putStrLn "B36_BOUNDARY:COMPONENT_DISTANCE:NOT_PASS"; err.flush

run_cmd do let err ← IO.getStderr; err.putStrLn "B36_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.AdjointNativeGraph
