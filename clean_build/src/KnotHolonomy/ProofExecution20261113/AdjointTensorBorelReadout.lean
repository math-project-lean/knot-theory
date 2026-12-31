import KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout
import KnotHolonomy.ProofExecution20261113.CountableChartCover
import KnotHolonomy.ProofExecution20261113.CountableBorelPatch
import KnotHolonomy.ProofExecution20261113.LiteralJetReadout

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Module MeasureTheory
open scoped BigOperators Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open ASDSectors ASDAdjoint
open KnotHolonomy.ProofExecution20261113.TensorHSReadout
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
open KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout
run_cmd do let err ← IO.getStderr; err.putStrLn "B29_BOUNDARY:BEGIN:NOT_PASS"; err.flush

namespace KnotHolonomy.ProofExecution20261113.AdjointTensorBorelReadout
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

def U : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle
    ℕ → Set (ASDGeometry.Complement G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  exact CountableChartCover.patches (H := Model 4) (F := AdjointModel) (V := Fiber E)

theorem patches_full_value : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle
    U E J = CountableChartCover.patches (H := Model 4) (F := AdjointModel) (V := Fiber E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  rfl

theorem cover : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle
    ∀ q, ∃ i, q ∈ U E J i := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro q
  exact CountableChartCover.patches_cover q

def localMap : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ}, ASDGeometry.Metric G → OrthonormalBasis (Fin r) ℝ AdjointModel →
      ℕ → CovariantSobolev.Tensor (n := 4) (V := Fiber E) p →ₗ[ℝ]
        (ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r p g bF i
  exact {
    toFun := fun T q => match CountableChartCover.centers (H := Model 4) (F := AdjointModel) (V := Fiber E) i with
      | none => 0
      | some a => localReadout E J g a bF T (extChartAt (𝓡 4) a q)
    map_add' := by
      intro T S
      funext q
      cases hc : CountableChartCover.centers (H := Model 4) (F := AdjointModel) (V := Fiber E) i with
      | none => simp
      | some a => exact congrFun ((localReadout E J g a bF).map_add T S) _
    map_smul' := by
      intro c T
      funext q
      cases hc : CountableChartCover.centers (H := Model 4) (F := AdjointModel) (V := Fiber E) i with
      | none => simp
      | some a => exact congrFun ((localReadout E J g a bF).map_smul c T) _ }

theorem localMap_full_value : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (bF : OrthonormalBasis (Fin r) ℝ AdjointModel),
    (fun i T q => localMap E J (p := p) g bF i T q) =
      fun i T q => match CountableChartCover.centers (H := Model 4) (F := AdjointModel) (V := Fiber E) i with
      | none => 0
      | some a => localReadout E J g a bF T (extChartAt (𝓡 4) a q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r p g bF
  rfl

def globalReadout : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ}, ASDGeometry.Metric G → OrthonormalBasis (Fin r) ℝ AdjointModel →
      CovariantSobolev.Tensor (n := 4) (V := Fiber E) p →ₗ[ℝ]
        (ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r p g bF
  exact CountableBorelPatch.linearPatch (U E J) (cover E J) (localMap E J g bF)

theorem globalReadout_full_value : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (bF : OrthonormalBasis (Fin r) ℝ AdjointModel),
    globalReadout E J (p := p) g bF =
      CountableBorelPatch.linearPatch (U E J) (cover E J) (localMap E J g bF) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r p g bF
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B29_BOUNDARY:DATA:NOT_PASS"; err.flush

private theorem localMap_measurable : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (bF : OrthonormalBasis (Fin r) ℝ AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := Fiber E) p),
    CovariantSobolev.SmoothTensor AdjointModel T → ∀ i,
    CountableBorelPatch.LocalMeasurable (U E J i) (localMap E J g bF i T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro r p g bF T hT i
  classical
  cases hc : CountableChartCover.centers (H := Model 4) (F := AdjointModel) (V := Fiber E) i with
  | none =>
    simp [CountableBorelPatch.LocalMeasurable, localMap, hc]
  | some a =>
    have hs : U E J i ⊆ (extChartAt (𝓡 4) a).source := by
      intro q hq
      obtain ⟨b, hb, hsource, _⟩ := CountableChartCover.patches_membership i q hq
      rw [hc] at hb
      cases hb
      simpa only [extChartAt_source] using hsource
    have hdom (q : U E J i) : extChartAt (𝓡 4) a q.1 ∈ chartDomain E J a := by
      obtain ⟨b, hb, hsource, hbase⟩ := CountableChartCover.patches_membership i q.1 q.2
      rw [hc] at hb
      cases hb
      have hsource' : q.1 ∈ (extChartAt (𝓡 4) a).source := by
        simpa only [extChartAt_source] using hsource
      exact ⟨(extChartAt (𝓡 4) a).map_source hsource', by
        simpa only [Set.mem_preimage, (extChartAt (𝓡 4) a).left_inv hsource'] using hbase⟩
    have hcont : Continuous (fun q : U E J i =>
        (⟨extChartAt (𝓡 4) a q.1, hdom q⟩ : chartDomain E J a)) := by
      apply Continuous.subtype_mk
      exact ((continuousOn_extChartAt a).mono hs).domRestrict
    have hm := (localReadout_restrict_stronglyMeasurable E J g a bF T hT).measurable
    simpa [CountableBorelPatch.LocalMeasurable, localMap, hc, Function.comp_def] using
      hm.comp hcont.measurable

theorem globalReadout_stronglyMeasurable : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (bF : OrthonormalBasis (Fin r) ℝ AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := Fiber E) p),
    CovariantSobolev.SmoothTensor AdjointModel T → StronglyMeasurable (globalReadout E J g bF T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro r p g bF T hT
  change StronglyMeasurable (CountableBorelPatch.patch (U E J) (cover E J)
    (fun i => localMap E J g bF i T))
  apply CountableBorelPatch.patch_stronglyMeasurable
  · intro i
    exact CountableChartCover.patches_measurable i
  · intro i
    exact localMap_measurable E J g bF T hT i

theorem globalReadout_norm_oldCFC : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r s p : ℕ} (g : ASDGeometry.Metric G) (bF : OrthonormalBasis (Fin r) ℝ AdjointModel)
      (b : Module.Basis (Fin s) ℝ AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := Fiber E) p) (q : ASDGeometry.Complement G),
    ‖globalReadout E J g bF T q‖ =
      ‖originalTensorReadout (V := Fiber E) AdjointModel g q b (T q)‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r s p g bF b T q
  let i := CountableBorelPatch.firstIndex (U E J) (cover E J) q
  have hcell : q ∈ CountableBorelPatch.cell (U E J) i :=
    CountableBorelPatch.firstIndex_mem (U E J) (cover E J) q
  have hp : q ∈ U E J i := CountableBorelPatch.cell_subset (U E J) i hcell
  obtain ⟨a, ha, hs, hb⟩ := CountableChartCover.patches_membership i q hp
  have hs' : q ∈ (extChartAt (𝓡 4) a).source := by
    simpa only [extChartAt_source] using hs
  have hz : extChartAt (𝓡 4) a q ∈ chartDomain E J a := by
    exact ⟨(extChartAt (𝓡 4) a).map_source hs', by
      simpa only [Set.mem_preimage, (extChartAt (𝓡 4) a).left_inv hs'] using hb⟩
  change ‖CountableBorelPatch.patch (U E J) (cover E J)
    (fun i => localMap E J g bF i T) q‖ = _
  rw [CountableBorelPatch.patch_on_cell (U E J) (cover E J) _ i q hcell]
  simp only [localMap, ha, LinearMap.coe_mk, AddHom.coe_mk]
  rw [localReadout_norm_oldCFC E J g a bF b T _ hz, (extChartAt (𝓡 4) a).left_inv hs']

theorem globalReadout_memLp_of_old : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r s p : ℕ} (g : ASDGeometry.Metric G) (μ : Measure (ASDGeometry.Complement G))
      (bF : OrthonormalBasis (Fin r) ℝ AdjointModel) (b : Module.Basis (Fin s) ℝ AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := Fiber E) p),
    CovariantSobolev.SmoothTensor AdjointModel T →
    MemLp (fun q => originalTensorReadout (V := Fiber E) AdjointModel g q b (T q)) 2 μ →
    MemLp (globalReadout E J g bF T) 2 μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro r s p g μ bF b T hT hold
  apply hold.congr_norm (globalReadout_stronglyMeasurable E J g bF T hT).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun q => (globalReadout_norm_oldCFC E J g bF b T q).symm

run_cmd do let err ← IO.getStderr; err.putStrLn "B29_BOUNDARY:PATCH:NOT_PASS"; err.flush
theorem orbifoldCore_globalReadout_memLp : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (degree k r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ AdjointModel)
      (v : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k),
    MemLp (globalReadout E J g bF v.val.val) 2 μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ν omega atlas g μ Aref Dref degree k r bF v
  apply globalReadout_memLp_of_old E J g μ bF ASDDomains.coefficientBasis v.val.val v.val.property.1
  have hweighted : CovariantSobolev.weightedJet AdjointModel g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) v.val.val 0 =
      fun q => originalTensorReadout (V := Fiber E) AdjointModel g q
        ASDDomains.coefficientBasis (v.val.val q) := by
    funext q
    have hjet : CovariantSobolev.jetAt AdjointModel g Dref.val v.val.val 0 q =
        fun x => v.val.val q x := by
      funext x
      simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
        FiberBundle.extend_apply_self]
    rw [LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      AdjointModel g Dref.val ASDDomains.coefficientBasis (fun _ => 1)
      v.val.val 0 q (v.val.val q) hjet]
    simp only [one_smul, originalTensorReadout_full_value]
    set_option pp.all true in trace_state
    rfl
  rw [← hweighted]
  exact v.val.property.2 (0 : Fin (k + 1))

run_cmd do let err ← IO.getStderr; err.putStrLn "B29_BOUNDARY:CORE:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.AdjointTensorBorelReadout
run_cmd do let err ← IO.getStderr; err.putStrLn "B29_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush





