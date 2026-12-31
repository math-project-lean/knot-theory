import KnotHolonomy.ProofExecution20261113.ChartSmoothMetricFrame
import KnotHolonomy.ProofExecution20261113.TensorHSReadout
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold Module MeasureTheory
open scoped BigOperators Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.ChartMetricCoefficients
open KnotHolonomy.ProofExecution20261113.ChartSmoothMetricFrame
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open KnotHolonomy.ProofExecution20261113.TensorHSReadout
run_cmd Lean.logInfo "LOCAL_TENSOR_CHART_READOUT:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.LocalTensorChartReadout
universe u v
variable {n r p : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

abbrev NativeField := (q : M) → ContinuousMultilinearMap ℝ
  (fun _ : Fin p => TangentSpace (𝓡 n) q) F

def localReadout (g : SmoothMetric (n := n) M) (a : M)
    (bF : OrthonormalBasis (Fin r) ℝ F) :
    NativeField (n := n) (p := p) (M := M) (F := F) →ₗ[ℝ]
      (Model n → EuclideanSpace ℝ (Index n r p)) where
  toFun T z := WithLp.toLp 2 fun k =>
    ⟪T ((extChartAt (𝓡 n) a).symm z) (fun j => nativeFrame g a z (k.1 j)), bF k.2⟫_ℝ
  map_add' T S := by
    ext z k
    change ⟪T _ (fun j => nativeFrame g a z (k.1 j)) + S _ (fun j => nativeFrame g a z (k.1 j)), bF k.2⟫_ℝ = _
    exact inner_add_left _ _ _
  map_smul' c T := by
    ext z k
    change ⟪c • T _ (fun j => nativeFrame g a z (k.1 j)), bF k.2⟫_ℝ = _
    exact real_inner_smul_left _ _ _

theorem localReadout_full_value (g : SmoothMetric (n := n) M) (a : M)
    (bF : OrthonormalBasis (Fin r) ℝ F) :
    ⇑(localReadout (p := p) g a bF) =
      (fun T z => WithLp.toLp 2 fun k : Index n r p =>
        ⟪T ((extChartAt (𝓡 n) a).symm z) (fun j => nativeFrame g a z (k.1 j)), bF k.2⟫_ℝ) := rfl

theorem localReadout_apply (g : SmoothMetric (n := n) M) (a : M)
    (bF : OrthonormalBasis (Fin r) ℝ F) (T : NativeField (n := n) (p := p) (M := M) (F := F))
    (z : Model n) (k : Index n r p) :
    localReadout g a bF T z k =
      ⟪T ((extChartAt (𝓡 n) a).symm z) (fun j => nativeFrame g a z (k.1 j)), bF k.2⟫_ℝ := rfl

run_cmd Lean.logInfo "LOCAL_TENSOR_CHART_READOUT:DATA_NOT_PASS"

theorem nativeFrame_expansion (g : SmoothMetric (n := n) M) (a : M)
    (T : NativeField (n := n) (p := p) (M := M) (F := F))
    (z : Model n) (alpha : Fin p → Fin n) :
    T ((extChartAt (𝓡 n) a).symm z) (fun j => nativeFrame g a z (alpha j)) =
      ∑ beta : Fin p → Fin n, (∏ j, frameCoeff g a z (alpha j) (beta j)) •
        T ((extChartAt (𝓡 n) a).symm z) (fun j => chartFrame a z (beta j)) := by
  classical
  let t := T ((extChartAt (𝓡 n) a).symm z)
  change t.toMultilinearMap (fun j => ∑ i, frameCoeff g a z (alpha j) i • chartFrame a z i) = _
  rw [t.toMultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro beta hb
  exact t.toMultilinearMap.map_smul_univ _ _

run_cmd Lean.logInfo "LOCAL_TENSOR_CHART_READOUT:EXPANSION_NOT_PASS"

theorem localReadout_smooth (g : SmoothMetric (n := n) M) (a : M)
    (bF : OrthonormalBasis (Fin r) ℝ F) (T : NativeField (n := n) (p := p) (M := M) (F := F))
    (hT : ∀ beta : Fin p → Fin n, ContDiffOn ℝ ∞
      (fun z => T ((extChartAt (𝓡 n) a).symm z) (fun j => chartFrame a z (beta j)))
      (extChartAt (𝓡 n) a).target) :
    ContDiffOn ℝ ∞ (localReadout g a bF T) (extChartAt (𝓡 n) a).target := by
  classical
  apply (contDiffOn_piLp 2).2
  intro k
  simp only [localReadout_apply, nativeFrame_expansion, sum_inner, real_inner_smul_left]
  apply ContDiffOn.sum
  intro beta hb
  apply ContDiffOn.mul
  · simpa using
      (contDiffOn_prod (t := Finset.univ) (f := fun j z => frameCoeff g a z (k.1 j) (beta j))
        (fun j hj => frameCoeff_entry_smooth g a (k.1 j) (beta j)))
  · exact (hT beta).inner ℝ contDiffOn_const

theorem localReadout_restrict_measurable (g : SmoothMetric (n := n) M) (a : M)
    (bF : OrthonormalBasis (Fin r) ℝ F) (T : NativeField (n := n) (p := p) (M := M) (F := F))
    (hT : ∀ beta : Fin p → Fin n, ContDiffOn ℝ ∞
      (fun z => T ((extChartAt (𝓡 n) a).symm z) (fun j => chartFrame a z (beta j)))
      (extChartAt (𝓡 n) a).target) :
    Measurable (fun z : (extChartAt (𝓡 n) a).target => localReadout g a bF T z) := by
  exact (localReadout_smooth g a bF T hT).continuousOn.domRestrict.measurable

theorem localReadout_restrict_stronglyMeasurable (g : SmoothMetric (n := n) M) (a : M)
    (bF : OrthonormalBasis (Fin r) ℝ F) (T : NativeField (n := n) (p := p) (M := M) (F := F))
    (hT : ∀ beta : Fin p → Fin n, ContDiffOn ℝ ∞
      (fun z => T ((extChartAt (𝓡 n) a).symm z) (fun j => chartFrame a z (beta j)))
      (extChartAt (𝓡 n) a).target) :
    StronglyMeasurable (fun z : (extChartAt (𝓡 n) a).target => localReadout g a bF T z) := by
  exact (localReadout_restrict_measurable g a bF T hT).stronglyMeasurable

run_cmd Lean.logInfo "LOCAL_TENSOR_CHART_READOUT:SMOOTH_NOT_PASS"

theorem localReadout_coord (g : SmoothMetric (n := n) M) (a : M)
    (bF : OrthonormalBasis (Fin r) ℝ F) (T : NativeField (n := n) (p := p) (M := M) (F := F))
    (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) a).target) :
    localReadout g a bF T z = coord (physicalONB g a z hz) bF
      (PhysicalTangent.physicalTensor g ((extChartAt (𝓡 n) a).symm z)
        (T ((extChartAt (𝓡 n) a).symm z))) := by
  ext k
  simp only [localReadout_apply, coord_apply, PhysicalTangent.physicalTensor_apply,
    physicalONB_full_value, physicalFrame, PhysicalTangent.toNative_symm_apply]

theorem localReadout_norm_sq (g : SmoothMetric (n := n) M) (a : M)
    (bF : OrthonormalBasis (Fin r) ℝ F) (T : NativeField (n := n) (p := p) (M := M) (F := F))
    (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) a).target) :
    ‖localReadout g a bF T z‖ ^ 2 =
      ∑ alpha : Fin p → Fin n,
        ‖PhysicalTangent.physicalTensor g ((extChartAt (𝓡 n) a).symm z)
          (T ((extChartAt (𝓡 n) a).symm z))
          (fun j => physicalONB g a z hz (alpha j))‖ ^ 2 := by
  rw [localReadout_coord g a bF T z hz]
  exact coord_norm_sq _ _ _

private def localReadout_data_binding (g : SmoothMetric (n := n) M) (a : M)
    (bF : OrthonormalBasis (Fin r) ℝ F) :
    NativeField (n := n) (p := p) (M := M) (F := F) →ₗ[ℝ]
      (Model n → EuclideanSpace ℝ (Index n r p)) := localReadout g a bF

run_cmd Lean.logInfo "LOCAL_TENSOR_CHART_READOUT:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.LocalTensorChartReadout
