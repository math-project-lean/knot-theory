import KnotHolonomy.ProofExecution20261113.AdjointUnitaryFrame
import KnotHolonomy.ProofExecution20261113.LocalTensorChartReadout
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.FullContracts20261013.ASDDomains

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
open KnotHolonomy.ProofExecution20261113.ChartSmoothMetricFrame
open KnotHolonomy.ProofExecution20261113.ChartMetricCoefficients
open KnotHolonomy.ProofExecution20261113.TensorHSReadout
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
run_cmd do let err ← IO.getStderr; err.putStrLn "B28_BOUNDARY:BEGIN:NOT_PASS"; err.flush
namespace KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

def chartDomain : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle
    ASDGeometry.Complement G → Set (Model 4) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  exact fun a => (extChartAt (𝓡 4) a).target ∩
    (extChartAt (𝓡 4) a).symm ⁻¹' (trivializationAt AdjointModel (Fiber E) a).baseSet

theorem chartDomain_full_value : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle
    chartDomain E J = fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a).target ∩
      (extChartAt (𝓡 4) a).symm ⁻¹' (trivializationAt AdjointModel (Fiber E) a).baseSet := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  rfl

def localReadout : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ}, ASDGeometry.Metric G → ASDGeometry.Complement G →
      OrthonormalBasis (Fin r) ℝ AdjointModel →
      CovariantSobolev.Tensor (n := 4) (V := Fiber E) p →ₗ[ℝ]
        (Model 4 → EuclideanSpace ℝ (Index 4 r p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r p g a bF
  exact {
    toFun := fun T z => WithLp.toLp 2 fun k =>
      ⟪(trivializationAt AdjointModel (Fiber E) a).continuousLinearMapAt ℝ
        ((extChartAt (𝓡 4) a).symm z)
        (T ((extChartAt (𝓡 4) a).symm z) (fun j => nativeFrame g a z (k.1 j))), bF k.2⟫_ℝ
    map_add' := by
      intro T S
      ext z k
      change ⟪(trivializationAt AdjointModel (Fiber E) a).continuousLinearMapAt ℝ
        ((extChartAt (𝓡 4) a).symm z)
        (T ((extChartAt (𝓡 4) a).symm z) (fun j => nativeFrame g a z (k.1 j)) +
         S ((extChartAt (𝓡 4) a).symm z) (fun j => nativeFrame g a z (k.1 j))), bF k.2⟫_ℝ = _
      rw [map_add, inner_add_left]
      rfl
    map_smul' := by
      intro c T
      ext z k
      change ⟪(trivializationAt AdjointModel (Fiber E) a).continuousLinearMapAt ℝ
        ((extChartAt (𝓡 4) a).symm z)
        (c • T ((extChartAt (𝓡 4) a).symm z) (fun j => nativeFrame g a z (k.1 j))), bF k.2⟫_ℝ = _
      rw [map_smul, real_inner_smul_left]
      rfl }

theorem localReadout_full_value : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ AdjointModel),
      ⇑(localReadout E J (p := p) g a bF) = fun T z => WithLp.toLp 2 fun k : Index 4 r p =>
        ⟪(trivializationAt AdjointModel (Fiber E) a).continuousLinearMapAt ℝ
          ((extChartAt (𝓡 4) a).symm z)
          (T ((extChartAt (𝓡 4) a).symm z) (fun j => nativeFrame g a z (k.1 j))), bF k.2⟫_ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r p g a bF
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B28_BOUNDARY:DATA:NOT_PASS"; err.flush

theorem localReadout_smooth : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := Fiber E) p),
    CovariantSobolev.SmoothTensor AdjointModel T →
    ContDiffOn ℝ ∞ (localReadout E J g a bF T) (chartDomain E J a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r p g a bF T hT
  classical
  have hexp (z : Model 4) (alpha : Fin p → Fin 4) :
      T ((extChartAt (𝓡 4) a).symm z) (fun j => nativeFrame g a z (alpha j)) =
        ∑ beta : Fin p → Fin 4, (∏ j, frameCoeff g a z (alpha j) (beta j)) •
          T ((extChartAt (𝓡 4) a).symm z) (fun j => chartFrame a z (beta j)) := by
    let t := T ((extChartAt (𝓡 4) a).symm z)
    change t.toMultilinearMap (fun j => ∑ i, frameCoeff g a z (alpha j) i •
      chartFrame a z i) = _
    rw [t.toMultilinearMap.map_sum]
    apply Finset.sum_congr rfl
    intro beta hb
    exact t.toMultilinearMap.map_smul_univ _ _
  apply (contDiffOn_piLp 2).2
  intro idx
  have hs : ContDiffOn ℝ ∞ (fun z : Model 4 =>
      ∑ beta : Fin p → Fin 4, (∏ j, frameCoeff g a z (idx.1 j) (beta j)) *
        ⟪(trivializationAt AdjointModel (Fiber E) a
          ⟨(extChartAt (𝓡 4) a).symm z,
            T ((extChartAt (𝓡 4) a).symm z)
              (fun j => chartFrame a z (beta j))⟩).2, bF idx.2⟫_ℝ)
      (chartDomain E J a) := by
    apply ContDiffOn.sum
    intro beta hb
    apply ContDiffOn.mul
    · exact (contDiffOn_prod (t := Finset.univ)
        (f := fun j z => frameCoeff g a z (idx.1 j) (beta j))
        (fun j hj => frameCoeff_entry_smooth g a (idx.1 j) (beta j))).mono (fun _ hz => hz.1)
    · exact (hT a beta).inner ℝ contDiffOn_const
  apply hs.congr
  intro z hz
  symm
  change (∑ beta : Fin p → Fin 4, (∏ j, frameCoeff g a z (idx.1 j) (beta j)) *
      ⟪(trivializationAt AdjointModel (Fiber E) a
        ⟨(extChartAt (𝓡 4) a).symm z,
          T ((extChartAt (𝓡 4) a).symm z)
            (fun j => chartFrame a z (beta j))⟩).2, bF idx.2⟫_ℝ) = _
  simp only [localReadout_full_value]
  rw [hexp]
  simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
  apply Finset.sum_congr rfl
  intro beta hb
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ (trivializationAt AdjointModel (Fiber E) a) hz.2]

theorem localReadout_restrict_stronglyMeasurable : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := Fiber E) p),
    CovariantSobolev.SmoothTensor AdjointModel T →
    StronglyMeasurable (fun z : chartDomain E J a => localReadout E J g a bF T z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r p g a bF T hT
  exact (localReadout_smooth E J g a bF T hT).continuousOn.domRestrict.measurable.stronglyMeasurable

theorem localReadout_norm_sq : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := Fiber E) p)
      (z : Model 4), z ∈ chartDomain E J a →
    ‖localReadout E J g a bF T z‖ ^ 2 = ∑ alpha : Fin p → Fin 4,
      ‖T ((extChartAt (𝓡 4) a).symm z) (fun j => nativeFrame g a z (alpha j))‖ ^ 2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r p g a bF T z hz
  classical
  rw [localReadout_full_value, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro alpha ha
  let q := (extChartAt (𝓡 4) a).symm z
  let x := T q (fun j => nativeFrame g a z (alpha j))
  have hp := bF.sum_sq_norm_inner_left
    ((trivializationAt AdjointModel (Fiber E) a).continuousLinearMapAt ℝ q x)
  have hn : ‖(trivializationAt AdjointModel (Fiber E) a).continuousLinearMapAt ℝ q x‖ = ‖x‖ := by
    rw [← Bundle.Trivialization.coe_continuousLinearEquivAt_eq' _ hz.2]
    exact AdjointUnitaryFrame.trivialization_norm E J a q hz.2 x
  simpa only [Real.norm_eq_abs, sq_abs, hn] using hp

theorem localReadout_norm_oldCFC : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r s p : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ AdjointModel) (b : Module.Basis (Fin s) ℝ AdjointModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := Fiber E) p)
      (z : Model 4), z ∈ chartDomain E J a →
    ‖localReadout E J g a bF T z‖ =
      ‖originalTensorReadout (V := Fiber E) AdjointModel g ((extChartAt (𝓡 4) a).symm z) b
        (T ((extChartAt (𝓡 4) a).symm z))‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r s p g a bF b T z hz
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [localReadout_norm_sq E J g a bF T z hz]
  rw [originalTensorReadout_norm_sq AdjointModel g ((extChartAt (𝓡 4) a).symm z) b
    (physicalONB g a z hz.1)]
  simp only [physicalONB_full_value, physicalFrame,
    PhysicalTangent.physicalTensor_apply, PhysicalTangent.toNative_symm_apply]

run_cmd do let err ← IO.getStderr; err.putStrLn "B28_BOUNDARY:NORMS:NOT_PASS"; err.flush

theorem orbifoldCore_localReadout_smooth : letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (degree k r : ℕ) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ AdjointModel)
      (v : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k),
    ContDiffOn ℝ ∞ (localReadout E J g a bF v.val.val) (chartDomain E J a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ν omega atlas g μ Aref Dref degree k r a bF v
  exact localReadout_smooth E J g a bF v.val.val v.val.property.1

run_cmd do let err ← IO.getStderr; err.putStrLn "B28_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout
