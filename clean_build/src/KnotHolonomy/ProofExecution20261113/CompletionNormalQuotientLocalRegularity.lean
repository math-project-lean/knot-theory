import KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientLocalFactory
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Pullback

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
namespace KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientLocalRegularity
attribute [local instance] Classical.propDecidable

run_cmd do let e ← IO.getStderr; e.putStrLn "B131:BEGIN:NOT_PASS"; e.flush

-- Specialize the existing canonical pullback FiberBundle instance to the actual
-- smooth base map; the coerced map alone does not determine its bundled type.
local instance ambientFiberBundle {K : Representative} (d : ImmersedDisk K) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    FiberBundle (Model 4) (CompletionNormalQuotientTopology.AmbientFiber d) :=
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  FiberBundle.pullback (CompletionNormalQuotientTopology.normalBaseMap d)


theorem ambientPullbackLift_smooth :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ContMDiff ((𝓡 2).prod 𝓘(ℝ, Model 4)) ((𝓡 4).prod 𝓘(ℝ, Model 4)) ∞
    (Bundle.Pullback.lift (CompletionNormalQuotientTopology.normalBaseMap d) : CompletionNormalQuotientTopology.AmbientTotal d → TangentBundle (𝓡 4) (Completion.Ambient d)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro v
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨(CompletionNormalQuotientTopology.normalBaseMap d).contMDiff.contMDiffAt.comp v
    (Bundle.contMDiffAt_proj (CompletionNormalQuotientTopology.AmbientFiber d)), ?_⟩
  have hid : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, Model 4)) ((𝓡 2).prod 𝓘(ℝ, Model 4)) ∞
      (id : CompletionNormalQuotientTopology.AmbientTotal d → CompletionNormalQuotientTopology.AmbientTotal d) v := contMDiffAt_id
  exact (Bundle.contMDiffAt_totalSpace.mp hid).2

theorem ambientTangentValue_smoothOn :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (f : Completion.Ambient d → Model 2) (V : Set (Completion.Ambient d)),
    IsOpen V → ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 2) ∞ f V →
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, Model 4)) 𝓘(ℝ, Model 2) ∞
      (fun v : TangentBundle (𝓡 4) (Completion.Ambient d) => mvfderiv (𝓡 4) f v.proj v.snd)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) (Completion.Ambient d) → Completion.Ambient d) ⁻¹' V) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro f V hV hf
  have ht := hf.contMDiffOn_tangentMapWithin (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞) hV.uniqueMDiffOn
  have hv := contMDiff_snd_tangentBundle_modelSpace (Model 2) 𝓘(ℝ, Model 2) (n := ∞)
  apply (hv.comp_contMDiffOn ht).congr
  intro v hvV
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f v.proj))
    (mfderiv (𝓡 4) 𝓘(ℝ, Model 2) f v.proj v.snd) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f v.proj))
        (mfderivWithin (𝓡 4) 𝓘(ℝ, Model 2) f V v.proj v.snd)
  rw [mfderivWithin_of_mem_nhds (hV.mem_nhds hvV)]

theorem localProjectionTotal_smoothOn :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, Model 4)) ((𝓡 2).prod 𝓘(ℝ, Model 2)) ∞
    (CompletionNormalQuotientLocalFactory.localProjectionTotal d a)
    ((Bundle.TotalSpace.proj : CompletionNormalQuotientTopology.AmbientTotal d → Completion.Surface d) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  have hv := ambientTangentValue_smoothOn d
    (CompletionNormalQuotientLocalFactory.localDefiningMap d a)
    (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).codChart.source
    (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).codChart.open_source
    (CompletionNormalQuotientLocalFactory.localDefiningMap_smoothOn d a)
  have hc := hv.comp (ambientPullbackLift_smooth d).contMDiffOn
    (show MapsTo (Bundle.Pullback.lift (CompletionNormalQuotientTopology.normalBaseMap d))
      (Bundle.TotalSpace.proj ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a)
      (Bundle.TotalSpace.proj ⁻¹' (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).codChart.source) from
        fun _ hp => (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).source_subset_preimage_source hp)
  exact (Bundle.contMDiffOn_proj (CompletionNormalQuotientTopology.AmbientFiber d)).prodMk hc

theorem localProjectionTotal_continuousOn :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ContinuousOn (CompletionNormalQuotientLocalFactory.localProjectionTotal d a)
    ((Bundle.TotalSpace.proj : CompletionNormalQuotientTopology.AmbientTotal d → Completion.Surface d) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  exact (localProjectionTotal_smoothOn d a).continuousOn

theorem codChart_inverseTangent_smoothOn :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, Model 4)) ((𝓡 4).prod 𝓘(ℝ, Model 4)) ∞
    (tangentMap (𝓡 4) (𝓡 4) (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).codChart.symm)
    ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) (Model 4) → Model 4) ⁻¹'
      (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).codChart.target) := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  let e := (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).codChart
  have he : ContMDiffOn (𝓡 4) (𝓡 4) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas
      (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).codChart_mem_maximalAtlas
  have ht := he.contMDiffOn_tangentMapWithin (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
    e.open_target.uniqueMDiffOn
  apply ht.congr
  intro v hv
  change (⟨e.symm v.proj, mfderiv (𝓡 4) (𝓡 4) e.symm v.proj v.snd⟩ :
    TangentBundle (𝓡 4) (Completion.Ambient d)) =
      ⟨e.symm v.proj, mfderivWithin (𝓡 4) (𝓡 4) e.symm e.target v.proj v.snd⟩
  rw [mfderivWithin_of_mem_nhds (e.open_target.mem_nhds hv)]

run_cmd do let e ← IO.getStderr; e.putStrLn "B131:PROJECTION:NOT_PASS"; e.flush

theorem localLift_tangent_square :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ∀ (x : Completion.Surface d × Model 2) (hx : x.1 ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a),
    Bundle.Pullback.lift (CompletionNormalQuotientTopology.normalBaseMap d) (CompletionNormalQuotientLocalFactory.localLiftTotal d a x) =
      tangentMap (𝓡 4) (𝓡 4) (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).codChart.symm
        ((tangentBundleModelSpaceDiffeomorph (𝓡 4) (⊤ : ℕ∞)).symm
          ((CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).codChart (Completion.surfaceMap d x.1),
            (CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a).equiv (0,x.2))) := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro x hx
  let h := CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a
  have hfp : Completion.surfaceMap d x.1 ∈ h.codChart.source := h.source_subset_preimage_source hx
  have hb : h.codChart.symm (h.codChart (Completion.surfaceMap d x.1)) = Completion.surfaceMap d x.1 :=
    h.codChart.left_inv hfp
  unfold CompletionNormalQuotientLocalFactory.localLiftTotal CompletionNormalQuotientLocalFactory.localLift
  rw [dite_eq_left hx]
  have hcast : ∀ (q r : Completion.Ambient d) (hqr : q = r) (v : TangentSpace (𝓡 4) q),
      (⟨r, tangentSpaceCast (𝓡 4) q r v⟩ : TangentBundle (𝓡 4) (Completion.Ambient d)) = ⟨q, v⟩ := by
    intro q r hqr v
    subst r
    rfl
  exact hcast _ _ hb _

run_cmd do let e ← IO.getStderr; e.putStrLn "B131:TANGENT_SQUARE:NOT_PASS"; e.flush

theorem localLift_ambient_smoothOn :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, Model 2)) ((𝓡 4).prod 𝓘(ℝ, Model 4)) ∞
    (Bundle.Pullback.lift (CompletionNormalQuotientTopology.normalBaseMap d) ∘ CompletionNormalQuotientLocalFactory.localLiftTotal d a)
    (CompletionNormalQuotientLocalFactory.localBaseSet d a ×ˢ (Set.univ : Set (Model 2))) := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  let h := CompletionNormalQuotientTopology.fixedRankTwoImmersionChart d a
  let e := tangentBundleModelSpaceDiffeomorph (𝓡 4) (⊤ : ℕ∞)
  have hchart : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, Model 2)) (𝓡 4) ∞
      (fun x : Completion.Surface d × Model 2 => h.codChart (Completion.surfaceMap d x.1))
      (CompletionNormalQuotientLocalFactory.localBaseSet d a ×ˢ univ) :=
    (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
      ((CompletionNormalQuotientTopology.normalBaseMap d).contMDiff.comp contMDiff_fst).contMDiffOn
      (fun _ hx => h.source_subset_preimage_source hx.1)
  have hnormal : ContMDiff ((𝓡 2).prod 𝓘(ℝ, Model 2)) 𝓘(ℝ, Model 4) ∞
      (fun x : Completion.Surface d × Model 2 => h.equiv (0, x.2)) :=
    h.equiv.toContinuousLinearMap.contMDiff.comp
      ((ContinuousLinearMap.inr ℝ (Model 2) (Model 2)).contMDiff.comp contMDiff_snd)
  have hpair := hchart.prodMk hnormal.contMDiffOn
  rw [chartedSpaceSelf_prod] at hpair
  have hin := e.symm.contMDiff.comp_contMDiffOn hpair
  have hout := (codChart_inverseTangent_smoothOn d a).comp hin
    (show MapsTo
      (fun x : Completion.Surface d × Model 2 => e.symm
        (h.codChart (Completion.surfaceMap d x.1), h.equiv (0, x.2)))
      (CompletionNormalQuotientLocalFactory.localBaseSet d a ×ˢ univ)
      (Bundle.TotalSpace.proj ⁻¹' h.codChart.target) from
        fun _ hx => h.codChart.map_source (h.source_subset_preimage_source hx.1))
  exact hout.congr fun x hx => localLift_tangent_square d a x hx.1

theorem localLiftTotal_smoothOn :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, Model 2)) ((𝓡 2).prod 𝓘(ℝ, Model 4)) ∞
    (CompletionNormalQuotientLocalFactory.localLiftTotal d a)
    (CompletionNormalQuotientLocalFactory.localBaseSet d a ×ˢ (Set.univ : Set (Model 2))) := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  intro x hx
  apply Bundle.contMDiffWithinAt_totalSpace.mpr
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  exact (Bundle.contMDiffWithinAt_totalSpace.mp (localLift_ambient_smoothOn d a x hx)).2

theorem localLiftTotal_continuousOn :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d;
  letI := G.ambientCharts; letI := G.ambientManifold;
  letI := G.surfaceCharts; letI := G.surfaceManifold;
  ContinuousOn (CompletionNormalQuotientLocalFactory.localLiftTotal d a)
    (CompletionNormalQuotientLocalFactory.localBaseSet d a ×ˢ (Set.univ : Set (Model 2))) := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  dsimp only
  exact (localLiftTotal_smoothOn d a).continuousOn

run_cmd do let e ← IO.getStderr; e.putStrLn "B131:SOURCE_EOF:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientLocalRegularity

attribute [local instance] Classical.propDecidable
attribute [local instance] KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientLocalRegularity.ambientFiberBundle
