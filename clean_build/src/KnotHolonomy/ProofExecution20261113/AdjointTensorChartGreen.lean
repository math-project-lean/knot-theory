import KnotHolonomy.ProofExecution20261113.AdjointTensorLocalOperator
import KnotHolonomy.ProofExecution20261113.AdjointCoordinateDensity
import KnotHolonomy.ProofExecution20261113.FiniteIndexMatrixIBP

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold MeasureTheory
open scoped BigOperators Topology ContDiff Manifold InnerProductSpace ENNReal Classical
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open ASDSectors ASDAdjoint
run_cmd do let e ← IO.getStderr; e.putStrLn "B44:BEGIN:NOT_PASS"; e.flush
namespace KnotHolonomy.ProofExecution20261113.AdjointTensorChartGreen
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

def chartAdjoint (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r : ℕ}, ASDGeometry.Metric G → (A : E.NativeConnection) →
      ASDAdjoint.NativeAdjointConnection E J A → ASDGeometry.Complement G →
      OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel → (p : ℕ) →
      (Model 4 → EuclideanSpace ℝ (TensorHSReadout.Index 4 r (p + 1))) →
      Model 4 → EuclideanSpace ℝ (TensorHSReadout.Index 4 r p) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r g A D a bF p
  exact FiniteIndexMatrixIBP.localAdjoint (AdjointTensorChartReadout.chartDomain E J a)
    (AdjointCoordinateDensity.density G g a)
    (AdjointTensorLocalOperator.principalMatrix G g a r p)
    (AdjointTensorLocalOperator.zeroOrderMatrix E J g A D a bF p)

theorem chartAdjoint_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ), chartAdjoint E J g A D a bF p = (fun (ψ : Model 4 → EuclideanSpace ℝ (TensorHSReadout.Index 4 r (p + 1))) (z : Model 4) => if z ∈ (AdjointTensorChartReadout.chartDomain E J a) then -((AdjointCoordinateDensity.density G g a) z)⁻¹ • (∑ j : Fin 4, fderiv ℝ (fun y => (AdjointCoordinateDensity.density G g a) y • FiniteIndexMatrixIBP.matrixAct ((AdjointTensorLocalOperator.principalMatrix G g a r p) j y).transpose (ψ y)) z (EuclideanSpace.basisFun (Fin 4) ℝ j)) + FiniteIndexMatrixIBP.matrixAct ((AdjointTensorLocalOperator.zeroOrderMatrix E J g A D a bF p) z).transpose (ψ z) else 0) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r g A D a bF p
  rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B44:STEP1:NOT_PASS"; e.flush

theorem tensorOperator_eq_finiteIndexOperator :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ), AdjointTensorLocalOperator.tensorOperator E J g A D a bF p = FiniteIndexMatrixIBP.localOperator (AdjointTensorLocalOperator.principalMatrix G g a r p) (AdjointTensorLocalOperator.zeroOrderMatrix E J g A D a bF p) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r g A D a bF p
  rfl

run_cmd do let e ← IO.getStderr; e.putStrLn "B44:STEP2:NOT_PASS"; e.flush

theorem chartAdjoint_smooth_compact_support :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ), ∀ (ψ : Model 4 → EuclideanSpace ℝ (TensorHSReadout.Index 4 r (p + 1))) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ (AdjointTensorChartReadout.chartDomain E J a)), ContDiff ℝ ∞ (chartAdjoint E J g A D a bF p ψ) ∧ HasCompactSupport (chartAdjoint E J g A D a bF p ψ) ∧ tsupport (chartAdjoint E J g A D a bF p ψ) ⊆ tsupport ψ := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r g A D a bF p ψ hψ hc hs
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  have hU := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hrho : ContDiffOn ℝ ∞ (AdjointCoordinateDensity.density G g a)
      (AdjointTensorChartReadout.chartDomain E J a) :=
    (AdjointCoordinateDensity.density_contDiffOn g a).mono (fun z hz => hz.1)
  have hpos : ∀ z ∈ AdjointTensorChartReadout.chartDomain E J a,
      0 < AdjointCoordinateDensity.density G g a z :=
    fun z hz => AdjointCoordinateDensity.density_pos g a z hz.1
  have h := FiniteIndexMatrixIBP.local_weighted_matrix_ibp
    (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)
    (AdjointTensorLocalOperator.principalMatrix G g a r p)
    (AdjointTensorLocalOperator.zeroOrderMatrix E J g A D a bF p)
    (0 : Model 4 → EuclideanSpace ℝ (TensorHSReadout.Index 4 r p)) ψ
    hU hrho hpos
    (AdjointTensorLocalOperator.principalMatrix_contDiffOn E J g a r p)
    (AdjointTensorLocalOperator.zeroOrderMatrix_contDiffOn E J g A D a bF p)
    contDiffOn_const hψ hc hs
  exact ⟨h.1, h.2.1, h.2.2.1⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B44:STEP3:NOT_PASS"; e.flush

theorem firstTensor_chart_weighted_green :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ), ∀ (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (ψ : Model 4 → EuclideanSpace ℝ (TensorHSReadout.Index 4 r (p + 1))) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ (AdjointTensorChartReadout.chartDomain E J a)), (∫ z, inner ℝ ((AdjointTensorChartReadout.localReadout E J g a bF (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT)) z) (ψ z) ∂(LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a))) = ∫ z, inner ℝ ((AdjointTensorChartReadout.localReadout E J g a bF T) z) (chartAdjoint E J g A D a bF p ψ z) ∂(LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r g A D a bF p T hT ψ hψ hc hs
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  have hU := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hrho : ContDiffOn ℝ ∞ (AdjointCoordinateDensity.density G g a)
      (AdjointTensorChartReadout.chartDomain E J a) :=
    (AdjointCoordinateDensity.density_contDiffOn g a).mono (fun z hz => hz.1)
  have hpos : ∀ z ∈ AdjointTensorChartReadout.chartDomain E J a,
      0 < AdjointCoordinateDensity.density G g a z :=
    fun z hz => AdjointCoordinateDensity.density_pos g a z hz.1
  have h := FiniteIndexMatrixIBP.local_weighted_matrix_ibp
    (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)
    (AdjointTensorLocalOperator.principalMatrix G g a r p)
    (AdjointTensorLocalOperator.zeroOrderMatrix E J g A D a bF p)
    (AdjointTensorChartReadout.localReadout E J g a bF T) ψ
    hU hrho hpos
    (AdjointTensorLocalOperator.principalMatrix_contDiffOn E J g a r p)
    (AdjointTensorLocalOperator.zeroOrderMatrix_contDiffOn E J g A D a bF p)
    (AdjointTensorChartReadout.localReadout_smooth E J g a bF T hT) hψ hc hs
  have hae : ∀ᵐ z ∂(LocalWeightedMatrixIBP.localWeightedVolume
      (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)),
      z ∈ AdjointTensorChartReadout.chartDomain E J a := by
    apply (MeasureTheory.withDensity_absolutelyContinuous _ _).ae_le
    exact ae_restrict_mem hU.measurableSet
  calc
    _ = ∫ z, inner ℝ (FiniteIndexMatrixIBP.localOperator
          (AdjointTensorLocalOperator.principalMatrix G g a r p)
          (AdjointTensorLocalOperator.zeroOrderMatrix E J g A D a bF p)
          (AdjointTensorChartReadout.localReadout E J g a bF T) z) (ψ z)
          ∂(LocalWeightedMatrixIBP.localWeightedVolume
            (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)) := by
      apply integral_congr_ae
      filter_upwards [hae] with z hz
      rw [← tensorOperator_eq_finiteIndexOperator E J g A D a bF p]
      rw [AdjointTensorLocalOperator.tensorOperator_eq_firstTensor_readout E J g A D a bF p T hT z hz]
    _ = _ := h.2.2.2

run_cmd do let e ← IO.getStderr; e.putStrLn "B44:STEP4:NOT_PASS"; e.flush

run_cmd do let e ← IO.getStderr; e.putStrLn "B44:SOURCE_EOF:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.AdjointTensorChartGreen
