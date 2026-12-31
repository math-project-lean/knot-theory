import KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout
import KnotHolonomy.ProofExecution20261113.EndHigherJetReadout
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Module MeasureTheory TopologicalSpace
open scoped BigOperators Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open ASDSectors ASDAdjoint
open KnotHolonomy.ProofExecution20261113.TensorHSReadout
run_cmd do let e ← IO.getStderr; e.putStrLn "B101:BEGIN:NOT_PASS"; e.flush
namespace KnotHolonomy.ProofExecution20261113.EndTensorBorelInverse
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E)

private def extendAt : letI := G.ambientCharts; letI := G.ambientManifold
    ∀ {p : ℕ} (q : ASDGeometry.Complement G),
    ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q)
      (ASDWeightedGauge.EndFiber E q) →ₗ[ℝ]
      CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro p q
  classical
  exact {
    toFun := fun t x => if h : x = q then h.symm ▸ t else 0
    map_add' := by
      intro t s
      funext x
      by_cases h : x = q
      · subst x; simp
      · simp [h, smul_zero]
    map_smul' := by
      intro c t
      funext x
      by_cases h : x = q
      · subst x; simp
      · change (if h' : x = q then h'.symm ▸ (c • t) else 0) =
          c • (if h' : x = q then h'.symm ▸ t else 0)
        rw [dif_neg h, dif_neg h]
        ext v
        simp only [zero_apply, smul_apply, smul_zero] }

private theorem extendAt_self : letI := G.ambientCharts; letI := G.ambientManifold
    ∀ {p : ℕ} (q : ASDGeometry.Complement G)
      (t : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q)
        (ASDWeightedGauge.EndFiber E q)), extendAt E q t q = t := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro p q t
  simp [extendAt]

def pointReadout : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (q : ASDGeometry.Complement G),
      ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q)
        (ASDWeightedGauge.EndFiber E q) →ₗ[ℝ] EuclideanSpace ℝ (Index 4 r p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF q
  exact (LinearMap.proj q).comp ((EndTensorBorelReadout.globalReadout E H g bF).comp (extendAt E q))

theorem pointReadout_full_value : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (q : ASDGeometry.Complement G),
      ⇑(pointReadout E H (p := p) g bF q) =
      fun t => EndTensorBorelReadout.globalReadout E H g bF (extendAt E q t) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF q
  rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B101:FORWARD_DATA:NOT_PASS"; e.flush

theorem pointReadout_norm_sq : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (q : ASDGeometry.Complement G)
      (t : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q)
        (ASDWeightedGauge.EndFiber E q)),
      ‖pointReadout E H g bF q t‖ ^ 2 =
      ‖CFCMetricReadout.originalTensorReadout (V := ASDWeightedGauge.EndFiber E)
        ASDWeightedGauge.EndModel g q b t‖ ^ 2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF s b q t
  rw [pointReadout_full_value]
  rw [EndTensorBorelReadout.globalReadout_norm_oldCFC E H g bF b (extendAt E q t) q]
  rw [extendAt_self]


theorem global_pointReadout : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (q : ASDGeometry.Complement G),
      EndTensorBorelReadout.globalReadout E H g bF T q = pointReadout E H g bF q (T q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF T q
  let S := extendAt E q (T q)
  have hS : S q = T q := extendAt_self E q (T q)
  have hn := EndTensorBorelReadout.globalReadout_norm_oldCFC E H g bF bF.toBasis (T - S) q
  have hz : EndTensorBorelReadout.globalReadout E H g bF (T - S) q = 0 := by
    apply norm_eq_zero.mp
    rw [hn]
    simp [hS]
  have hd := congrFun ((EndTensorBorelReadout.globalReadout E H g bF).map_sub T S) q
  simp only [Pi.sub_apply] at hd
  rw [hd, sub_eq_zero] at hz
  simpa only [pointReadout_full_value] using hz
run_cmd do let e ← IO.getStderr; e.putStrLn "B101:FORWARD_NORM:NOT_PASS"; e.flush


private def selectedCenter : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle
    ASDGeometry.Complement G → ASDGeometry.Complement G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  intro q
  let i := CountableBorelPatch.firstIndex (EndTensorBorelReadout.U E H) (EndTensorBorelReadout.cover E H) q
  have hp : q ∈ EndTensorBorelReadout.U E H i :=
    CountableBorelPatch.cell_subset _ _ (CountableBorelPatch.firstIndex_mem _ _ q)
  exact Classical.choose (CountableChartCover.patches_membership i q hp)

private theorem selectedCenter_spec : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle
    ∀ q : ASDGeometry.Complement G,
      CountableChartCover.centers (H := Model 4) (F := ASDWeightedGauge.EndModel)
        (V := ASDWeightedGauge.EndFiber E)
        (CountableBorelPatch.firstIndex (EndTensorBorelReadout.U E H) (EndTensorBorelReadout.cover E H) q) =
          some (selectedCenter E H q) ∧
      q ∈ (chartAt (Model 4) (selectedCenter E H q)).source ∧
      q ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E)
        (selectedCenter E H q)).baseSet := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  intro q
  let i := CountableBorelPatch.firstIndex (EndTensorBorelReadout.U E H) (EndTensorBorelReadout.cover E H) q
  have hp : q ∈ EndTensorBorelReadout.U E H i :=
    CountableBorelPatch.cell_subset _ _ (CountableBorelPatch.firstIndex_mem _ _ q)
  simpa only [selectedCenter] using (Classical.choose_spec (CountableChartCover.patches_membership i q hp))

private def selectedBasis : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle
    ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G),
      Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  intro g q
  let a := selectedCenter E H q
  have hs : q ∈ (extChartAt (𝓡 4) a).source := by
    simpa only [extChartAt_source] using (selectedCenter_spec E H q).2.1
  have hz : extChartAt (𝓡 4) a q ∈ (extChartAt (𝓡 4) a).target :=
    (extChartAt (𝓡 4) a).map_source hs
  have hq : (extChartAt (𝓡 4) a).symm (extChartAt (𝓡 4) a q) = q :=
    (extChartAt (𝓡 4) a).left_inv hs
  exact hq ▸ ((ChartSmoothMetricFrame.physicalONB g a (extChartAt (𝓡 4) a q) hz).toBasis.map
    (PhysicalTangentMetric.PhysicalTangent.toNative g _))

def pointInverse : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (q : ASDGeometry.Complement G),
      EuclideanSpace ℝ (Index 4 r p) →ₗ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q)
        (ASDWeightedGauge.EndFiber E q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF q
  classical
  let B := selectedBasis E H g q
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) := B.finiteDimensional_of_finite
  let e : Fin 4 → TangentSpace (𝓡 4) q →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (B.coord i)
  let C := EndTensorBorelReadout.frameIsometry E H (selectedCenter E H q) q (selectedCenter_spec E H q).2.2
  let F : EuclideanSpace ℝ (Index 4 r p) →
      ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q) (ASDWeightedGauge.EndFiber E q) :=
    fun z => ∑ α : Fin p → Fin 4,
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin p) (C.symm (∑ c : Fin r, z (α,c) • bF c))).compContinuousLinearMap (fun j => e (α j))
  refine { toFun := F, map_add' := ?_, map_smul' := ?_ }
  · intro z w
    ext v
    simp [F, Finset.sum_add_distrib, smul_add, add_smul, mul_add]
  · intro a z
    ext v
    simp [F, Finset.smul_sum, smul_smul, mul_comm, mul_left_comm, mul_assoc]


theorem pointInverse_full_value : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (q : ASDGeometry.Complement G),
      let B := selectedBasis E H g q
      letI : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) := B.finiteDimensional_of_finite
      let e : Fin 4 → TangentSpace (𝓡 4) q →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (B.coord i)
      let C := EndTensorBorelReadout.frameIsometry E H (selectedCenter E H q) q (selectedCenter_spec E H q).2.2
      ⇑(pointInverse E H (p := p) g bF q) = fun z =>
        ∑ α : Fin p → Fin 4,
          (ContinuousMultilinearMap.mkPiRing ℝ (Fin p) (C.symm (∑ c : Fin r, z (α,c) • bF c))).compContinuousLinearMap (fun j => e (α j)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF q
  rfl

private theorem basis_transport_apply {X : Type*} (V : X → Type*)
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    {x y : X} (h : x = y) (B : Module.Basis (Fin 4) ℝ (V x)) (j : Fin 4) :
    (h ▸ B) j = h ▸ B j := by
  cases h
  rfl

private theorem tangent_transport_value {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] {x y : M} (h : x = y)
    (v : TangentSpace (𝓡 4) x) : (h ▸ v : TangentSpace (𝓡 4) y) = v := by
  cases h
  rfl

private theorem selectedBasis_apply : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle
    ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) (j : Fin 4),
    let a := selectedCenter E H q
    let hs : q ∈ (extChartAt (𝓡 4) a).source := by
      simpa only [extChartAt_source] using (selectedCenter_spec E H q).2.1
    let hq := (extChartAt (𝓡 4) a).left_inv hs
    selectedBasis E H g q j = hq ▸ ChartSmoothMetricFrame.nativeFrame g a (extChartAt (𝓡 4) a q) j := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  intro g q j
  let a := selectedCenter E H q
  have hs : q ∈ (extChartAt (𝓡 4) a).source := by
    simpa only [extChartAt_source] using (selectedCenter_spec E H q).2.1
  let x := extChartAt (𝓡 4) a q
  have hx : x ∈ (extChartAt (𝓡 4) a).target := (extChartAt (𝓡 4) a).map_source hs
  have hq : (extChartAt (𝓡 4) a).symm x = q := (extChartAt (𝓡 4) a).left_inv hs
  let B := (ChartSmoothMetricFrame.physicalONB g a x hx).toBasis.map
    (PhysicalTangentMetric.PhysicalTangent.toNative g ((extChartAt (𝓡 4) a).symm x))
  have hB : B j = ChartSmoothMetricFrame.nativeFrame g a x j := by
    simp only [B, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis]
    rw [congrFun (ChartSmoothMetricFrame.physicalONB_full_value g a x hx) j]
    exact (PhysicalTangentMetric.PhysicalTangent.toNative g _).apply_symm_apply _
  change (hq ▸ B) j = hq ▸ ChartSmoothMetricFrame.nativeFrame g a x j
  rw [basis_transport_apply, hB]

private theorem extendAt_eval_transport : letI := G.ambientCharts; letI := G.ambientManifold
    ∀ {p : ℕ} (q x : ASDGeometry.Complement G) (h : x = q)
      (t : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q) (ASDWeightedGauge.EndFiber E q))
      (v : Fin p → TangentSpace (𝓡 4) x),
      (h ▸ (extendAt E q t x v)) = t (fun j => h ▸ v j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro p q x h t v
  cases h
  simp only [extendAt_self]

private theorem frameCLM_transport : letI := H.fiberBundle; letI := H.vectorBundle
    ∀ (a x q : ASDGeometry.Complement G) (h : x = q)
      (hq : q ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).baseSet)
      (v : ASDWeightedGauge.EndFiber E x),
      (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).continuousLinearMapAt ℝ x v =
      (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).continuousLinearEquivAt ℝ q hq (h ▸ v) := by
  letI := H.fiberBundle
  letI := H.vectorBundle
  intro a x q h hq v
  cases h
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hq]
  rfl

private theorem pointReadout_apply_basis : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (q : ASDGeometry.Complement G)
      (t : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q)
        (ASDWeightedGauge.EndFiber E q)) (α : Fin p → Fin 4) (c : Fin r),
      pointReadout E H g bF q t (α,c) =
        ⟪EndTensorBorelReadout.frameIsometry E H (selectedCenter E H q) q
          (selectedCenter_spec E H q).2.2 (t (fun j => selectedBasis E H g q (α j))), bF c⟫_ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF q t α c
  let i := CountableBorelPatch.firstIndex (EndTensorBorelReadout.U E H) (EndTensorBorelReadout.cover E H) q
  let a := selectedCenter E H q
  have hcell : q ∈ CountableBorelPatch.cell (EndTensorBorelReadout.U E H) i :=
    CountableBorelPatch.firstIndex_mem _ _ q
  have ha : CountableChartCover.centers (H := Model 4) (F := ASDWeightedGauge.EndModel) (V := ASDWeightedGauge.EndFiber E) i = some a := (selectedCenter_spec E H q).1
  have hs : q ∈ (extChartAt (𝓡 4) a).source := by
    simpa only [extChartAt_source] using (selectedCenter_spec E H q).2.1
  have hq := (extChartAt (𝓡 4) a).left_inv hs
  rw [pointReadout_full_value]
  change (CountableBorelPatch.patch (EndTensorBorelReadout.U E H) (EndTensorBorelReadout.cover E H)
    (fun i => EndTensorBorelReadout.localMap E H g bF i (extendAt E q t)) q) (α,c) = _
  rw [CountableBorelPatch.patch_on_cell _ _ _ i q hcell]
  simp only [EndTensorBorelReadout.localMap, ha, LinearMap.coe_mk, AddHom.coe_mk,
    EndTensorBorelReadout.localReadout_full_value]
  simp only [selectedBasis_apply, tangent_transport_value, EndTensorBorelReadout.frameIsometry_full_value]
  rw [frameCLM_transport E H a _ q hq (selectedCenter_spec E H q).2.2]
  rw [extendAt_eval_transport E q _ hq]
  simp only [tangent_transport_value]
  rfl
private theorem inverse_apply_basis : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (q : ASDGeometry.Complement G) (z : EuclideanSpace ℝ (Index 4 r p))
      (β : Fin p → Fin 4),
      pointInverse E H g bF q z (fun j => selectedBasis E H g q (β j)) =
        (EndTensorBorelReadout.frameIsometry E H (selectedCenter E H q) q
          (selectedCenter_spec E H q).2.2).symm (∑ c : Fin r, z (β,c) • bF c) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF q z β
  classical
  let B := selectedBasis E H g q
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) := B.finiteDimensional_of_finite
  let e : Fin 4 → TangentSpace (𝓡 4) q →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (B.coord i)
  let C := EndTensorBorelReadout.frameIsometry E H (selectedCenter E H q) q (selectedCenter_spec E H q).2.2
  have hcoord (i j : Fin 4) : e i (B j) = if j = i then 1 else 0 := by
    simp [e, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
  rw [pointInverse_full_value]
  change (∑ α : Fin p → Fin 4,
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin p) (C.symm (∑ c : Fin r, z (α,c) • bF c))).compContinuousLinearMap (fun j => e (α j))) (fun j => B (β j)) = _
  simp only [ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, hcoord]
  calc
    _ = (∏ j : Fin p, if β j = β j then (1 : ℝ) else 0) • C.symm (∑ c : Fin r, z (β,c) • bF c) := by
      apply Finset.sum_eq_single β
      · intro α _ hα
        have hn : ∃ j, β j ≠ α j := by
          by_contra h
          apply hα
          funext j
          push_neg at h
          exact (h j).symm
        obtain ⟨j, hj⟩ := hn
        have hz : (∏ j : Fin p, if β j = α j then (1 : ℝ) else 0) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ j)
          simp [hj]
        simp [hz]
      · simp
    _ = _ := by simp [C]

theorem pointReadout_inverse : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (q : ASDGeometry.Complement G) (z : EuclideanSpace ℝ (Index 4 r p)),
      pointReadout E H g bF q (pointInverse E H g bF q z) = z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF q z
  classical
  ext idx
  rcases idx with ⟨α, c⟩
  rw [pointReadout_apply_basis, inverse_apply_basis]
  simp only [LinearIsometryEquiv.apply_symm_apply]
  rw [real_inner_comm]
  simp [inner_sum, inner_smul_right, bF.inner_eq_ite]

theorem pointInverse_readout : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (q : ASDGeometry.Complement G)
      (t : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q)
        (ASDWeightedGauge.EndFiber E q)),
      pointInverse E H g bF q (pointReadout E H g bF q t) = t := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF q t
  classical
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin p => selectedBasis E H g q)
  intro α
  change pointInverse E H g bF q (pointReadout E H g bF q t)
    (fun j => selectedBasis E H g q (α j)) = t (fun j => selectedBasis E H g q (α j))
  rw [inverse_apply_basis]
  let C := EndTensorBorelReadout.frameIsometry E H (selectedCenter E H q) q (selectedCenter_spec E H q).2.2
  change C.symm (∑ c : Fin r, pointReadout E H g bF q t (α,c) • bF c) = _
  simp_rw [pointReadout_apply_basis, real_inner_comm]
  rw [bF.sum_repr']
  exact C.symm_apply_apply _

theorem recover_tensor_full_function : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
      (fun q => pointInverse E H g bF q (EndTensorBorelReadout.globalReadout E H g bF T q)) = T := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF T
  funext q
  rw [global_pointReadout, pointInverse_readout]

theorem recover_array_full_function : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (f : ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p)),
      EndTensorBorelReadout.globalReadout E H g bF (fun q => pointInverse E H g bF q (f q)) = f := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF f
  funext q
  rw [global_pointReadout, pointReadout_inverse]

theorem pointInverse_norm_sq : letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (q : ASDGeometry.Complement G) (z : EuclideanSpace ℝ (Index 4 r p)),
      ‖CFCMetricReadout.originalTensorReadout (V := ASDWeightedGauge.EndFiber E)
        ASDWeightedGauge.EndModel g q b (pointInverse E H g bF q z)‖ ^ 2 = ‖z‖ ^ 2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF s b q z
  rw [← pointReadout_norm_sq E H g bF b q (pointInverse E H g bF q z), pointReadout_inverse]
run_cmd do let e ← IO.getStderr; e.putStrLn "B101:INVERSE_DATA:NOT_PASS"; e.flush

/- Local reconstruction of the private B61 chart-frame transition; no B61 private declaration is imported. -/
/-- Actual transition domain in the b-coordinate model. -/
private def chartOverlap {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (a b : M) : Set (Model 4) :=
  (extChartAt (𝓡 4) b).target ∩
    (extChartAt (𝓡 4) b).symm ⁻¹' (extChartAt (𝓡 4) a).source

private theorem chartOverlap_open {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (a b : M) : IsOpen (chartOverlap a b) := by
  exact (continuousOn_extChartAt_symm (I := 𝓡 4) b).isOpen_inter_preimage
    (isOpen_extChartAt_target b) (isOpen_extChartAt_source a)

/-- The actual coordinate change is smooth on the genuine overlap. -/
private theorem chartTransition_smooth {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M] (a b : M) :
    ContDiffOn ℝ ∞ ((extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm)
      (chartOverlap a b) := by
  have ha : ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ (extChartAt (𝓡 4) a)
      (extChartAt (𝓡 4) a).source := by
    simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := 𝓡 4) (x := a))
  have hb : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ (extChartAt (𝓡 4) b).symm
      (chartOverlap a b) :=
    (contMDiffOn_extChartAt_symm b).mono inter_subset_left
  apply ContMDiffOn.contDiffOn
  exact ha.comp hb (fun z hz => hz.2)


/-- The inverse charts agree after the actual transition on an open neighborhood. -/
private theorem inverseChart_transition_eventually {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] (a b : M) (z : Model 4) (hz : z ∈ chartOverlap a b) :
    (fun w => (extChartAt (𝓡 4) a).symm
      ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm w)))
      =ᶠ[𝓝 z] (extChartAt (𝓡 4) b).symm := by
  filter_upwards [(chartOverlap_open a b).mem_nhds hz] with w hw
  exact (extChartAt (𝓡 4) a).left_inv hw.2

/-- Chain rule at the real coordinate transition, retaining the tangent-space identifications. -/
private theorem inverseChart_transition_deriv {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (a b : M) (z : Model 4) (hz : z ∈ chartOverlap a b)
    (v : TangentSpace 𝓘(ℝ, Model 4) z) :
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) b).symm z) v =
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm
      ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z)))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
          ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z))).symm
        (fderiv ℝ ((extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm) z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z) v))) := by
  let τ : Model 4 → Model 4 := (extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm
  have htarget : τ z ∈ (extChartAt (𝓡 4) a).target :=
    (extChartAt (𝓡 4) a).map_source hz.2
  have ha : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4)
      (extChartAt (𝓡 4) a).symm (τ z) :=
    (mdifferentiableOn_extChartAt_symm (I := 𝓡 4) (x := a) _ htarget).mdifferentiableAt
      ((isOpen_extChartAt_target a).mem_nhds htarget)
  have ht : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) τ z := by
    exact (((chartTransition_smooth a b).differentiableOn (by simp)).differentiableAt
      ((chartOverlap_open a b).mem_nhds hz)).mdifferentiableAt
  have hcomp : mfderiv 𝓘(ℝ, Model 4) (𝓡 4)
      ((extChartAt (𝓡 4) a).symm ∘ τ) z =
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm (τ z)).comp
        (mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) τ z) := mfderiv_comp z ha ht
  have heq := (inverseChart_transition_eventually a b z hz).mfderiv_eq
    (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)
  change mfderiv 𝓘(ℝ, Model 4) (𝓡 4)
      ((extChartAt (𝓡 4) a).symm ∘ τ) z = _ at heq
  rw [hcomp] at heq
  have hv := congrArg (fun L => L v) heq
  simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv] at hv
  simpa [τ, tangentSpaceCast, NormedSpace.fromTangentSpace, tangentSpaceCastModel] using hv.symm


/-- Columns of the actual transition derivative transport the original chart frames. -/
private theorem chartFrame_transition {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (a b : M) (z : Model 4) (hz : z ∈ chartOverlap a b) (i : Fin 4) :
    chartFrame b z i = ∑ k : Fin 4,
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr
        (fderiv ℝ ((extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i)) k) •
      chartFrame a ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z)) k := by
  let τ : Model 4 → Model 4 := (extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let D := fderiv ℝ τ z
  let L := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm (τ z)
  let c := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (τ z)).symm
  have hrep := B.sum_repr (D (B i))
  have hv := congrArg (fun w : Model 4 => L (c w)) hrep
  simp only [map_sum, map_smul] at hv
  have ht := inverseChart_transition_deriv a b z hz
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (B i))
  simpa [chartFrame, τ, B, D, L, c] using ht.trans hv.symm


private def chartTransitionEntry {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] (a b : M) (z : Model 4) (k l : Fin 4) : ℝ :=
  ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.coord k)
    (fderiv ℝ ((extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm) z
      (EuclideanSpace.basisFun (Fin 4) ℝ l))

private theorem chartTransitionEntry_continuous {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (a b : M) (k l : Fin 4) :
    ContinuousOn (fun z => chartTransitionEntry a b z k l) (chartOverlap a b) := by
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hder := (chartTransition_smooth a b).continuousOn_fderiv_of_isOpen
    (chartOverlap_open a b) (by simp)
  have happ := hder.clm_apply (continuousOn_const : ContinuousOn (fun _ : Model 4 => B l) (chartOverlap a b))
  exact (LinearMap.toContinuousLinearMap (B.coord k)).continuous.comp_continuousOn happ

private def metricTransitionEntry {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (a b : M)
    (z : Model 4) (l j : Fin 4) : ℝ :=
  ∑ k : Fin 4, ∑ m : Fin 4,
    chartTransitionEntry a b z k l *
      ChartSmoothMetricFrame.frameCoeff g a ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z)) j m *
      CovariantSobolev.chartMetric g a ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z)) k m

private theorem metricTransitionEntry_continuous {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (a b : M) (l j : Fin 4) :
    ContinuousOn (fun z => metricTransitionEntry g a b z l j) (chartOverlap a b) := by
  let τ := (extChartAt (𝓡 4) a) ∘ (extChartAt (𝓡 4) b).symm
  have hτ : ContinuousOn τ (chartOverlap a b) := (chartTransition_smooth a b).continuousOn
  have hmap : MapsTo τ (chartOverlap a b) (extChartAt (𝓡 4) a).target := by
    intro z hz
    exact (extChartAt (𝓡 4) a).map_source hz.2
  unfold metricTransitionEntry
  apply continuousOn_finsetSum
  intro k hk
  apply continuousOn_finsetSum
  intro m hm
  exact ((chartTransitionEntry_continuous a b k l).mul
    ((ChartSmoothMetricFrame.frameCoeff_entry_smooth g a j m).continuousOn.comp hτ hmap)).mul
    ((ChartMetricCoefficients.chartMetric_smooth g a k m).continuousOn.comp hτ hmap)
private theorem metric_tensor_transport {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] (g : SmoothMetric (n := 4) M)
    {x y : M} (h : x = y) (v w : TangentSpace (𝓡 4) x) :
    g.tensor x v w = g.tensor y (h ▸ v) (h ▸ w) := by
  cases h
  rfl

private theorem metricTransitionEntry_eq_metric {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (a b : M) (z : Model 4)
    (hz : z ∈ chartOverlap a b) (l j : Fin 4) :
    metricTransitionEntry g a b z l j =
      g.tensor ((extChartAt (𝓡 4) b).symm z) (chartFrame b z l)
        (ChartSmoothMetricFrame.nativeFrame g a
          ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z)) j) := by
  classical
  rw [chartFrame_transition a b z hz l]
  have hq := (extChartAt (𝓡 4) a).left_inv hz.2
  have hmetric (k m : Fin 4) :
      CovariantSobolev.chartMetric g a ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z)) k m =
      g.tensor ((extChartAt (𝓡 4) b).symm z)
        (chartFrame a ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z)) k)
        (chartFrame a ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z)) m) := by
    simpa only [CovariantSobolev.chartMetric, tangent_transport_value] using
      (metric_tensor_transport g hq
        (chartFrame a ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z)) k)
        (chartFrame a ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z)) m))
  simp only [metricTransitionEntry, chartTransitionEntry,
    ChartSmoothMetricFrame.nativeFrame, hmetric,
    Module.Basis.coord_apply, map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro m hm
  ring
private theorem nativeFrame_metric_expansion {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (a : M) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) a).target)
    (v : TangentSpace (𝓡 4) ((extChartAt (𝓡 4) a).symm z)) :
    v = ∑ j : Fin 4,
      g.tensor ((extChartAt (𝓡 4) a).symm z) v (ChartSmoothMetricFrame.nativeFrame g a z j) •
        ChartSmoothMetricFrame.nativeFrame g a z j := by
  let q := (extChartAt (𝓡 4) a).symm z
  let e := PhysicalTangentMetric.PhysicalTangent.toNative g q
  let B := ChartSmoothMetricFrame.physicalONB g a z hz
  have h := congrArg e (B.sum_repr' (e.symm v))
  simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply] at h
  have hB (j : Fin 4) : e (B j) = ChartSmoothMetricFrame.nativeFrame g a z j := by
    rw [show B j = ChartSmoothMetricFrame.physicalFrame g a z j from
      congrFun (ChartSmoothMetricFrame.physicalONB_full_value g a z hz) j]
    change (PhysicalTangentMetric.PhysicalTangent.toNative g q)
      ((PhysicalTangentMetric.PhysicalTangent.toNative g q).symm _) = _
    exact (PhysicalTangentMetric.PhysicalTangent.toNative g q).apply_symm_apply _
  have hinner (j : Fin 4) : ⟪B j, e.symm v⟫_ℝ =
      g.tensor q v (ChartSmoothMetricFrame.nativeFrame g a z j) := by
    rw [PhysicalTangentMetric.PhysicalTangent.inner_eq_g]
    change g.tensor q (e (B j)) v = _
    rw [hB, g.symmetric]
  simp_rw [hB, hinner] at h
  exact h.symm
private theorem chartFrame_metric_transition {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (a b : M) (z : Model 4)
    (hz : z ∈ chartOverlap a b) (l : Fin 4) :
    chartFrame b z l = ∑ j : Fin 4, metricTransitionEntry g a b z l j •
      ChartSmoothMetricFrame.nativeFrame g a
        ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z)) j := by
  have hy : (extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z) ∈
      (extChartAt (𝓡 4) a).target := (extChartAt (𝓡 4) a).map_source hz.2
  have hq := (extChartAt (𝓡 4) a).left_inv hz.2
  have h := nativeFrame_metric_expansion g a
    ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z)) hy (chartFrame b z l)
  rw [hq] at h
  simpa only [metricTransitionEntry_eq_metric g a b z hz] using h
private theorem selectedBasis_coord_chartFrame :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle
    ∀ (g : ASDGeometry.Metric G) (a b : ASDGeometry.Complement G)
      (z : Model 4) (hz : z ∈ chartOverlap a b)
      (hc : selectedCenter E H ((extChartAt (𝓡 4) b).symm z) = a)
      (l j : Fin 4),
      (selectedBasis E H g ((extChartAt (𝓡 4) b).symm z)).coord j (chartFrame b z l) =
        metricTransitionEntry g a b z l j := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  intro g a b z hz hc l j
  classical
  let q := (extChartAt (𝓡 4) b).symm z
  let B := selectedBasis E H g q
  have hq : (extChartAt (𝓡 4) a).symm ((extChartAt (𝓡 4) a) q) = q :=
    (extChartAt (𝓡 4) a).left_inv hz.2
  have hB (k : Fin 4) : B k = ChartSmoothMetricFrame.nativeFrame g a ((extChartAt (𝓡 4) a) q) k := by
    have h := selectedBasis_apply E H g q k
    simp only [tangent_transport_value] at h
    rw [hc] at h
    simpa only [B, q] using h
  change B.coord j (chartFrame b z l) = _
  dsimp only [q] at hB
  have hrepr (k : Fin 4) : B.repr
      (ChartSmoothMetricFrame.nativeFrame g a
        ((extChartAt (𝓡 4) a) ((extChartAt (𝓡 4) b).symm z)) k) j =
      if k = j then 1 else 0 := by
    rw [← hB k, Module.Basis.repr_self]
    simp only [Finsupp.single_apply]
  rw [chartFrame_metric_transition g a b z hz l]
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply, hrepr]
  simp
private theorem metricTransitionEntry_bound {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (a b : M) (z : Model 4)
    (hz : z ∈ chartOverlap a b) (l j : Fin 4) :
    |metricTransitionEntry g a b z l j| ≤ 1 + CovariantSobolev.chartMetric g b z l l := by
  let q := (extChartAt (𝓡 4) b).symm z
  let y := (extChartAt (𝓡 4) a) q
  have hy : y ∈ (extChartAt (𝓡 4) a).target := (extChartAt (𝓡 4) a).map_source hz.2
  have hq : (extChartAt (𝓡 4) a).symm y = q := (extChartAt (𝓡 4) a).left_inv hz.2
  let e := PhysicalTangentMetric.PhysicalTangent.toNative g q
  let v := e.symm (chartFrame b z l)
  let w := e.symm (ChartSmoothMetricFrame.nativeFrame g a y j)
  have hw : ‖w‖ = 1 := by
    have hsquare : ‖w‖ ^ 2 = 1 := by
      rw [PhysicalTangentMetric.PhysicalTangent.norm_sq_eq_g g q w]
      change g.tensor q (ChartSmoothMetricFrame.nativeFrame g a y j)
        (ChartSmoothMetricFrame.nativeFrame g a y j) = 1
      have ht := metric_tensor_transport g hq (ChartSmoothMetricFrame.nativeFrame g a y j)
        (ChartSmoothMetricFrame.nativeFrame g a y j)
      simp only [tangent_transport_value] at ht
      rw [← ht]
      simpa using (ChartSmoothMetricFrame.nativeFrame_pair g a y hy j j)
    nlinarith [norm_nonneg w]
  have hcs := abs_real_inner_le_norm v w
  have hsquare : ‖v‖ ^ 2 = CovariantSobolev.chartMetric g b z l l := by
    simpa [v, e, q, CovariantSobolev.chartMetric] using
      PhysicalTangentMetric.PhysicalTangent.norm_sq_eq_g g q v
  rw [metricTransitionEntry_eq_metric g a b z hz] 
  have hinner : ⟪v,w⟫_ℝ = g.tensor q (chartFrame b z l)
      (ChartSmoothMetricFrame.nativeFrame g a y j) := by
    simp [v, w, e, PhysicalTangentMetric.PhysicalTangent.inner_eq_g]
  rw [hinner, hw, mul_one] at hcs
  have hnonneg := sq_nonneg (‖v‖ - (1/2 : ℝ))
  nlinarith

/-- The actual H bundle-frame transition is continuous on its real overlap. -/
private theorem bundle_transition_continuous :
    letI := H.fiberBundle; letI := H.vectorBundle
    ∀ (a b : ASDGeometry.Complement G),
    ContinuousOn (fun q => (Bundle.Trivialization.coordChangeL ℝ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a) (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) b) q : ASDWeightedGauge.EndModel →L[ℝ] ASDWeightedGauge.EndModel))
      ((trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).baseSet ∩
       (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) b).baseSet) := by
  letI := H.fiberBundle
  letI := H.vectorBundle
  intro a b
  exact continuousOn_coordChange ℝ _ _
private theorem bundle_transition_value :
    letI := H.fiberBundle; letI := H.vectorBundle
    ∀ (a b q : ASDGeometry.Complement G)
      (ha : q ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).baseSet)
      (hb : q ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) b).baseSet)
      (v : ASDWeightedGauge.EndModel),
      Bundle.Trivialization.coordChangeL ℝ
        (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a)
        (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) b) q v =
      (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) b).continuousLinearEquivAt ℝ q hb
        ((EndTensorBorelReadout.frameIsometry E H a q ha).symm v) := by
  letI := H.fiberBundle
  letI := H.vectorBundle
  intro a b q ha hb v
  have ht := Bundle.Trivialization.comp_continuousLinearEquivAt_eq_coord_change
    (R := ℝ) (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a)
    (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) b) ⟨ha,hb⟩
  have hv := congrArg (fun L : ASDWeightedGauge.EndModel ≃L[ℝ] ASDWeightedGauge.EndModel => L v) ht
  have hi : (EndTensorBorelReadout.frameIsometry E H a q ha).symm v =
      ((trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).continuousLinearEquivAt ℝ q ha).symm v := by
    apply (EndTensorBorelReadout.frameIsometry E H a q ha).injective
    simp only [LinearIsometryEquiv.apply_symm_apply, EndTensorBorelReadout.frameIsometry_full_value,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [hi]
  simpa only [ContinuousLinearEquiv.trans_apply] using hv.symm
private theorem tensorCoefficient_on_cell :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r s p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (f : ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p))
      (a bchart : ASDGeometry.Complement G) (i : ℕ) (z : Model 4)
      (hz : z ∈ chartOverlap a bchart)
      (hc : CountableChartCover.centers (H := Model 4) (F := ASDWeightedGauge.EndModel)
        (V := ASDWeightedGauge.EndFiber E) i = some a)
      (hcell : (extChartAt (𝓡 4) bchart).symm z ∈ CountableBorelPatch.cell (EndTensorBorelReadout.U E H) i)
      (ha : (extChartAt (𝓡 4) bchart).symm z ∈
        (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).baseSet)
      (hb : (extChartAt (𝓡 4) bchart).symm z ∈
        (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) bchart).baseSet)
      (β : Fin p → Fin 4) (l : Fin s),
      CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b
        (fun q => pointInverse E H g bF q (f q)) bchart β l z =
      (b.coord l) (∑ α : Fin p → Fin 4,
        (∏ j : Fin p, metricTransitionEntry g a bchart z (β j) (α j)) •
        Bundle.Trivialization.coordChangeL ℝ
          (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a)
          (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) bchart)
          ((extChartAt (𝓡 4) bchart).symm z)
          (∑ c : Fin r, f ((extChartAt (𝓡 4) bchart).symm z) (α,c) • bF c)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r s p g bF b f a bchart i z hz hc hcell ha hb β l
  classical
  let q := (extChartAt (𝓡 4) bchart).symm z
  have hi : CountableBorelPatch.firstIndex (EndTensorBorelReadout.U E H)
      (EndTensorBorelReadout.cover E H) q = i := by
    rw [← CountableBorelPatch.firstIndex_fiber _ _ i] at hcell
    exact hcell
  have hcenter : selectedCenter E H q = a := by
    have hh := (selectedCenter_spec E H q).1
    rw [hi, hc] at hh
    exact Option.some.inj hh.symm
  have hcoord (k j : Fin 4) : (selectedBasis E H g q).coord j (chartFrame bchart z k) =
      metricTransitionEntry g a bchart z k j :=
    selectedBasis_coord_chartFrame E H g a bchart z hz hcenter k j
  have htriv (v : ASDWeightedGauge.EndFiber E q) :
      (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) bchart ⟨q,v⟩).2 =
        (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) bchart).continuousLinearEquivAt ℝ q hb v := rfl
  subst a
  rw [CovariantWeakSobolev.tensorCoefficient, pointInverse_full_value]
  simp only [ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, LinearMap.coe_toContinuousLinearMap', ← Module.Basis.coord_apply]
  change (b.coord l) ((trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) bchart ⟨q, _⟩).2) = _
  rw [htriv]
  have hP (v : ASDWeightedGauge.EndModel) :=
    (bundle_transition_value E H (selectedCenter E H q) bchart q ha hb v).symm
  dsimp only [q] at hcoord hP ⊢
  simp only [hcoord, hP, map_sum, map_smul]
private def chartPatchPolynomial :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r s p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (f : ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p))
      (bchart : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s),
      ℕ → Model 4 → ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r s p g bF b f bchart β l i z
  exact match CountableChartCover.centers (H := Model 4) (F := ASDWeightedGauge.EndModel)
      (V := ASDWeightedGauge.EndFiber E) i with
    | none => 0
    | some a => ∑ α : Fin p → Fin 4,
        (∏ j : Fin p, metricTransitionEntry g a bchart z (β j) (α j)) *
        ∑ c : Fin r, (b.coord l) (Bundle.Trivialization.coordChangeL ℝ
          (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a)
          (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) bchart)
          ((extChartAt (𝓡 4) bchart).symm z) (bF c)) *
          f ((extChartAt (𝓡 4) bchart).symm z) (α,c)
private theorem tensorCoefficient_eq_chartPatch_on_cell :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r s p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (f : ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p))
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s) (i : ℕ)
      (z : Model 4) (hz : z ∈ CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a)
      (hcell : (extChartAt (𝓡 4) a).symm z ∈ CountableBorelPatch.cell (EndTensorBorelReadout.U E H) i),
      CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b
        (fun q => pointInverse E H g bF q (f q)) a β l z =
        chartPatchPolynomial E H g bF b f a β l i z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r s p g bF b f a β l i z hz hcell
  classical
  let q := (extChartAt (𝓡 4) a).symm z
  have hp : q ∈ EndTensorBorelReadout.U E H i := CountableBorelPatch.cell_subset _ _ hcell
  obtain ⟨center, hc, hs, hbase⟩ := CountableChartCover.patches_membership i q hp
  have hs' : q ∈ (extChartAt (𝓡 4) center).source := by simpa only [extChartAt_source] using hs
  have hov : z ∈ chartOverlap center a := ⟨hz.1, hs'⟩
  rw [tensorCoefficient_on_cell E H g bF b f center a i z hov hc hcell hbase hz.2 β l]
  simp only [chartPatchPolynomial, hc]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_comm]
private theorem bundle_transition_norm :
    letI := H.fiberBundle; letI := H.vectorBundle
    ∀ (a b q : ASDGeometry.Complement G)
      (ha : q ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).baseSet)
      (hb : q ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) b).baseSet)
      (v : ASDWeightedGauge.EndModel),
      ‖Bundle.Trivialization.coordChangeL ℝ
        (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a)
        (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) b) q v‖ = ‖v‖ := by
  letI := H.fiberBundle
  letI := H.vectorBundle
  intro a b q ha hb v
  rw [bundle_transition_value E H a b q ha hb]
  rw [EndTensorBorelReadout.trivialization_norm E H b q hb]
  exact (EndTensorBorelReadout.frameIsometry E H a q ha).symm.norm_map v

private theorem array_slice_norm_bound {r p : ℕ}
    (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
    (z : EuclideanSpace ℝ (Index 4 r p)) (α : Fin p → Fin 4) :
    ‖∑ c : Fin r, z (α,c) • bF c‖ ≤ (r : ℝ) * ‖z‖ := by
  classical
  calc
    ‖∑ c : Fin r, z (α,c) • bF c‖ ≤ ∑ c : Fin r, ‖z (α,c) • bF c‖ :=
      norm_sum_le _ _
    _ = ∑ c : Fin r, |z (α,c)| := by
      simp only [norm_smul, Real.norm_eq_abs, bF.norm_eq_one, mul_one]
    _ ≤ ∑ _c : Fin r, ‖z‖ := by
      apply Finset.sum_le_sum
      intro c hc
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le z (α,c))
    _ = (r : ℝ) * ‖z‖ := by simp

/-- Finite scalar transition formula on one measurable overlap. This helper
    does not assert that the actual chart transition coefficients are supplied. -/
private theorem measurable_transition_polynomial {X : Type*} [MeasurableSpace X]
    {p r : ℕ} (D : Fin 4 → Fin 4 → X → ℝ)
    (P : Fin r → X → ℝ) (z : (Fin p → Fin 4) → Fin r → X → ℝ)
    (β : Fin p → Fin 4)
    (hD : ∀ i j, Measurable (D i j)) (hP : ∀ c, Measurable (P c))
    (hz : ∀ α c, Measurable (z α c)) :
    Measurable (fun x => ∑ α : Fin p → Fin 4,
      (∏ j : Fin p, D (β j) (α j) x) * ∑ c : Fin r, P c x * z α c x) := by
  classical
  apply Finset.measurable_sum
  intro α hα
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro j hj
    exact hD (β j) (α j)
  · apply Finset.measurable_sum
    intro c hc
    exact (hP c).mul (hz α c)

private theorem chartPatch_local_measurable :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r s p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (f : ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p)) (hf : Measurable f)
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s) (i : ℕ),
      let X := CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a
      let Q : X → ASDGeometry.Complement G := fun z => (extChartAt (𝓡 4) a).symm z.1
      CountableBorelPatch.LocalMeasurable (Q ⁻¹' EndTensorBorelReadout.U E H i)
        (fun z : X => chartPatchPolynomial E H g bF b f a β l i z.1) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro r s p g bF b f hf a β l i
  classical
  let X := CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a
  let Q : X → ASDGeometry.Complement G := fun z => (extChartAt (𝓡 4) a).symm z.1
  let U : Set X := Q ⁻¹' EndTensorBorelReadout.U E H i
  have hQ : Continuous Q := ((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono
    (fun z hz => hz.1)).domRestrict
  cases hc : CountableChartCover.centers (H := Model 4) (F := ASDWeightedGauge.EndModel)
      (V := ASDWeightedGauge.EndFiber E) i with
  | none =>
    change Measurable (fun z : U => chartPatchPolynomial E H g bF b f a β l i z.1.1)
    simpa [chartPatchPolynomial, hc] using (measurable_const : Measurable (fun _ : U => (0 : ℝ)))
  | some center =>
    let Z : U → Model 4 := fun x => x.1.1
    let Q' : U → ASDGeometry.Complement G := fun x => Q x.1
    have hZ : Continuous Z := continuous_subtype_val.comp continuous_subtype_val
    have hQ' : Continuous Q' := hQ.comp continuous_subtype_val
    have hmem (x : U) : Q' x ∈ (chartAt (Model 4) center).source ∧
        Q' x ∈ (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) center).baseSet := by
      obtain ⟨center', hc', hs, hb⟩ := CountableChartCover.patches_membership i (Q' x) x.2
      rw [hc] at hc'
      cases Option.some.inj hc'
      exact ⟨hs,hb⟩
    have hover (x : U) : Z x ∈ chartOverlap center a := by
      refine ⟨x.1.2.1, ?_⟩
      change Q' x ∈ (extChartAt (𝓡 4) center).source
      simpa only [extChartAt_source] using (hmem x).1
    have hbase (x : U) : Q' x ∈
        (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) center).baseSet ∩
        (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a).baseSet :=
      ⟨(hmem x).2, x.1.2.2⟩
    have hD (k j : Fin 4) : Measurable (fun x : U => metricTransitionEntry g center a (Z x) k j) :=
      ((metricTransitionEntry_continuous g center a k j).comp_continuous hZ hover).measurable
    letI : FiniteDimensional ℝ ASDWeightedGauge.EndModel := b.finiteDimensional_of_finite
    have hP (c : Fin r) : Measurable (fun x : U => (b.coord l)
        (Bundle.Trivialization.coordChangeL ℝ
          (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) center)
          (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a) (Q' x) (bF c))) := by
      have ht := (bundle_transition_continuous E H center a).comp_continuous hQ' hbase
      exact ((LinearMap.toContinuousLinearMap (b.coord l)).continuous.comp
        (ht.clm_apply continuous_const)).measurable
    have hz (α : Fin p → Fin 4) (c : Fin r) : Measurable (fun x : U => f (Q' x) (α,c)) :=
      (PiLp.continuous_apply 2 (fun _ : Index 4 r p => ℝ) (α,c)).measurable.comp (hf.comp hQ'.measurable)
    have hp := measurable_transition_polynomial
      (fun (k j : Fin 4) (x : U) => metricTransitionEntry g center a (Z x) k j)
      (fun (c : Fin r) (x : U) => (b.coord l) (Bundle.Trivialization.coordChangeL ℝ
        (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) center)
        (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a) (Q' x) (bF c)))
      (fun (α : Fin p → Fin 4) (c : Fin r) (x : U) => f (Q' x) (α,c)) β hD hP hz
    change Measurable (fun z : U => chartPatchPolynomial E H g bF b f a β l i z.1.1)
    simpa only [chartPatchPolynomial, hc] using hp
/-- Finite summation step for the fixed-chart pointwise majorant. -/
private theorem finite_sum_majorant {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (B : ℝ) (hB : ∀ i, |v i| ≤ B) :
    |∑ i, v i| ≤ (Fintype.card ι : ℝ) * B := by
  classical
  calc
    |∑ i, v i| ≤ ∑ i, |v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, B := Finset.sum_le_sum (fun i _ => hB i)
    _ = (Fintype.card ι : ℝ) * B := by simp
/-- Countable gluing after the actual local restrictions have been proved. -/
private theorem measurable_of_actual_local_patches {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (U : ℕ → Set X)
    (cover : ∀ x, ∃ i, x ∈ U i) (hU : ∀ i, MeasurableSet (U i))
    (f : X → Y) (hf : ∀ i, CountableBorelPatch.LocalMeasurable (U i) f) : Measurable f := by
  have h := CountableBorelPatch.patch_measurable U cover hU (fun _ => f) hf
  simpa only [CountableBorelPatch.patch_value] using h
private theorem chartCoefficient_pointwise_bound :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r s p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (f : ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p))
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s) (z : Model 4),
      letI : FiniteDimensional ℝ ASDWeightedGauge.EndModel := b.finiteDimensional_of_finite
      z ∈ CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
      |CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b
        (fun q => pointInverse E H g bF q (f q)) a β l z| ≤
      ‖(b.coord l).toContinuousLinearMap‖ * (Fintype.card (Fin p → Fin 4) : ℝ) * (r : ℝ) *
        (∏ j : Fin p, (1 + CovariantSobolev.chartMetric g a z (β j) (β j))) *
        ‖f ((extChartAt (𝓡 4) a).symm z)‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r s p g bF b f a β l z hz
  classical
  letI : FiniteDimensional ℝ ASDWeightedGauge.EndModel := b.finiteDimensional_of_finite
  let q := (extChartAt (𝓡 4) a).symm z
  let i := CountableBorelPatch.firstIndex (EndTensorBorelReadout.U E H) (EndTensorBorelReadout.cover E H) q
  have hcell : q ∈ CountableBorelPatch.cell (EndTensorBorelReadout.U E H) i :=
    CountableBorelPatch.firstIndex_mem _ _ q
  have hp : q ∈ EndTensorBorelReadout.U E H i := CountableBorelPatch.cell_subset _ _ hcell
  obtain ⟨center, hc, hs, ha⟩ := CountableChartCover.patches_membership i q hp
  have hs' : q ∈ (extChartAt (𝓡 4) center).source := by simpa only [extChartAt_source] using hs
  have hov : z ∈ chartOverlap center a := ⟨hz.1, hs'⟩
  let M : ℝ := ∏ j : Fin p, (1 + CovariantSobolev.chartMetric g a z (β j) (β j))
  let P := Bundle.Trivialization.coordChangeL ℝ
    (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) center)
    (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) a) q
  let W : (Fin p → Fin 4) → ASDWeightedGauge.EndModel := fun α =>
    ∑ c : Fin r, f q (α,c) • bF c
  have hm (j : Fin p) : 0 ≤ 1 + CovariantSobolev.chartMetric g a z (β j) (β j) :=
    (abs_nonneg (metricTransitionEntry g center a z (β j) 0)).trans
      (metricTransitionEntry_bound g center a z hov (β j) 0)
  have hM : 0 ≤ M := Finset.prod_nonneg (fun j _ => hm j)
  have hprod (α : Fin p → Fin 4) :
      |∏ j : Fin p, metricTransitionEntry g center a z (β j) (α j)| ≤ M := by
    rw [Finset.abs_prod]
    apply Finset.prod_le_prod₀
    · intro j hj
      exact abs_nonneg _
    · intro j hj
      exact metricTransitionEntry_bound g center a z hov (β j) (α j)
  have hterm (α : Fin p → Fin 4) :
      ‖(∏ j : Fin p, metricTransitionEntry g center a z (β j) (α j)) • P (W α)‖ ≤
        M * ((r : ℝ) * ‖f q‖) := by
    rw [norm_smul, Real.norm_eq_abs, bundle_transition_norm E H center a q ha hz.2]
    exact mul_le_mul (hprod α) (array_slice_norm_bound bF (f q) α) (norm_nonneg _) hM
  have hsum : ‖∑ α : Fin p → Fin 4,
      (∏ j : Fin p, metricTransitionEntry g center a z (β j) (α j)) • P (W α)‖ ≤
      (Fintype.card (Fin p → Fin 4) : ℝ) * (M * ((r : ℝ) * ‖f q‖)) := by
    calc
      _ ≤ ∑ α : Fin p → Fin 4, ‖(∏ j : Fin p, metricTransitionEntry g center a z (β j) (α j)) • P (W α)‖ := norm_sum_le _ _
      _ ≤ ∑ _α : Fin p → Fin 4, M * ((r : ℝ) * ‖f q‖) := Finset.sum_le_sum (fun α _ => hterm α)
      _ = _ := by simp
  rw [tensorCoefficient_on_cell E H g bF b f center a i z hov hc hcell ha hz.2 β l]
  change |(b.coord l) (∑ α : Fin p → Fin 4,
      (∏ j : Fin p, metricTransitionEntry g center a z (β j) (α j)) • P (W α))| ≤ _
  have hop := (LinearMap.toContinuousLinearMap (b.coord l)).le_opNorm
    (∑ α : Fin p → Fin 4, (∏ j : Fin p, metricTransitionEntry g center a z (β j) (α j)) • P (W α))
  have h := mul_le_mul_of_nonneg_left hsum (norm_nonneg ((b.coord l).toContinuousLinearMap))
  simp only [LinearMap.coe_toContinuousLinearMap', Real.norm_eq_abs] at hop
  calc
    _ ≤ ‖(b.coord l).toContinuousLinearMap‖ *
        ‖∑ α : Fin p → Fin 4, (∏ j : Fin p, metricTransitionEntry g center a z (β j) (α j)) • P (W α)‖ := hop
    _ ≤ ‖(b.coord l).toContinuousLinearMap‖ *
        ((Fintype.card (Fin p → Fin 4) : ℝ) * (M * ((r : ℝ) * ‖f q‖))) := h
    _ = _ := by simp only [M, q]; ring



-- Proposed chartCoefficient_measurable body, prepared while source is frozen.
theorem chartCoefficient_measurable :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (f : ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p)), Measurable f →
      ∀ (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s),
      Measurable (fun z : CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a =>
        CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b
          (fun q => pointInverse E H g bF q (f q)) a β l z.1) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro r p g bF s b f hf a β l
  classical
  let X := CovariantWeakSobolev.chartDomain (n := 4) ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a
  let Q : X → ASDGeometry.Complement G := fun z => (extChartAt (𝓡 4) a).symm z.1
  let U : ℕ → Set X := fun i => Q ⁻¹' EndTensorBorelReadout.U E H i
  have hQ : Continuous Q := ((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono
    (fun z hz => hz.1)).domRestrict
  have hcover : ∀ z, ∃ i, z ∈ U i := fun z => EndTensorBorelReadout.cover E H (Q z)
  have hU : ∀ i, MeasurableSet (U i) := by
    intro i
    exact hQ.measurable (CountableChartCover.patches_measurable i)
  let P : ℕ → X → ℝ := fun i z => chartPatchPolynomial E H g bF b f a β l i z.1
  have hP : ∀ i, CountableBorelPatch.LocalMeasurable (U i) (P i) := by
    intro i
    exact chartPatch_local_measurable E H g bF b f hf a β l i
  have hp := CountableBorelPatch.patch_measurable U hcover hU P hP
  convert hp using 1
  funext z
  rw [CountableBorelPatch.patch_value]
  let i := CountableBorelPatch.firstIndex U hcover z
  have hzcell : z ∈ CountableBorelPatch.cell U i := CountableBorelPatch.firstIndex_mem U hcover z
  have hqcell : Q z ∈ CountableBorelPatch.cell (EndTensorBorelReadout.U E H) i := by
    simpa only [CountableBorelPatch.mem_cell_iff, U, Set.mem_preimage] using hzcell
  exact tensorCoefficient_eq_chartPatch_on_cell E H g bF b f a β l i z.1 z.2 hqcell

theorem chartCoefficient_compact_bound :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      {s : ℕ} (b : Module.Basis (Fin s) ℝ ASDWeightedGauge.EndModel)
      (f : ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p))
      (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin s) (C : Set (Model 4)),
      IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4)
        ASDWeightedGauge.EndModel (V := ASDWeightedGauge.EndFiber E) a →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ C,
        |CovariantWeakSobolev.tensorCoefficient ASDWeightedGauge.EndModel b
          (fun q => pointInverse E H g bF q (f q)) a β l z| ≤
          c * ‖f ((extChartAt (𝓡 4) a).symm z)‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF s b f a β l C hC hsub
  classical
  letI : FiniteDimensional ℝ ASDWeightedGauge.EndModel := b.finiteDimensional_of_finite
  let M : Model 4 → ℝ := fun z => ‖(b.coord l).toContinuousLinearMap‖ *
    (Fintype.card (Fin p → Fin 4) : ℝ) * (r : ℝ) *
      (∏ j : Fin p, (1 + CovariantSobolev.chartMetric g a z (β j) (β j)))
  have hM : ContinuousOn M C := by
    have hprod : ContinuousOn (fun z : Model 4 => ∏ j : Fin p,
        (1 + CovariantSobolev.chartMetric g a z (β j) (β j))) C := by
      apply continuousOn_finsetProd
      intro j hj
      exact continuousOn_const.add ((ChartMetricCoefficients.chartMetric_smooth g a (β j) (β j)).continuousOn.mono
        (fun z hz => (hsub hz).1))
    exact continuousOn_const.mul hprod
  obtain ⟨B, hB⟩ := hC.bddAbove_image hM
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro z hz
  have hm : M z ≤ max 0 B := (hB ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  calc
    _ ≤ M z * ‖f ((extChartAt (𝓡 4) a).symm z)‖ :=
      chartCoefficient_pointwise_bound E H g bF b f a β l z (hsub hz)
    _ ≤ max 0 B * ‖f ((extChartAt (𝓡 4) a).symm z)‖ :=
      mul_le_mul_of_nonneg_right hm (norm_nonneg _)


run_cmd do let e ← IO.getStderr; e.putStrLn "B101:SOURCE_EOF:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.EndTensorBorelInverse


























