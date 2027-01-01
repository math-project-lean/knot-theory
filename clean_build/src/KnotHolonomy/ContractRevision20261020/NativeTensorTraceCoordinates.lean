import KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
import KnotHolonomy.ContractRevision20261020.NativeMetricTraceBasis
import KnotHolonomy.ContractRevision20261020.NativeCovariantTensorChart

/-! Every original tensor trace has the same inverse-Gram formula in a
fixed actual chart. This supplies genuine smoothness and the exact scalar
formula used when differentiating the trace at every rank. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeTensorTraceCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeMetricCoordinates NativeTensorTraceLast

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  (g : SmoothMetric (n := n) M)

theorem nativeTensorTraceLast_in_basis {p : ℕ}
    (T : Tensor (n := n) (V := V) (p+2)) (q : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q))
    (v : Fin p → TangentSpace (𝓡 n) q) :
    nativeTensorTraceLast g T q v =
      ∑ i : Fin n, ∑ j : Fin n, ((actualMetricBilinear g q).toMatrix b)⁻¹ i j •
        T q (Fin.snoc (Fin.snoc v (b i)) (b j)) := by
  let P := b.toMatrix (actualMetricBasis g q)
  have hframe (s : Fin n) : metricFrame g q s = ∑ i : Fin n, P i s • b i := by
    simpa only [P,Module.Basis.toMatrix_apply,actualMetricBasis_apply] using
      (b.sum_repr (metricFrame g q s)).symm
  have hP (i j : Fin n) :
      (∑ s : Fin n, P i s*P j s) = ((actualMetricBilinear g q).toMatrix b)⁻¹ i j := by
    rw [actualMetricBasis_inverseGram]
    rfl
  rw [nativeTensorTraceLast_apply]
  calc
    _ = ∑ s : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (P i s*P j s) • T q (Fin.snoc (Fin.snoc v (b i)) (b j)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hframe,nativeTensor_lastTwo_sum_left]
      apply Finset.sum_congr rfl
      intro i _
      rw [nativeTensor_last_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [nativeTensor_lastTwo_smul_left,nativeTensor_last_smul,smul_smul]
    _ = ∑ i : Fin n, ∑ j : Fin n, (∑ s : Fin n, P i s*P j s) •
        T q (Fin.snoc (Fin.snoc v (b i)) (b j)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    _ = _ := by simp only [hP]

theorem nativeTensorTraceLast_fixedChart {p : ℕ}
    (T : Tensor (n := n) (V := V) (p+2)) (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target)
    (v : Fin p → TangentSpace (𝓡 n) ((extChartAt (𝓡 n) a).symm z)) :
    nativeTensorTraceLast g T ((extChartAt (𝓡 n) a).symm z) v =
      ∑ i : Fin n, ∑ j : Fin n, (chartMetric g a z)⁻¹ i j •
        T ((extChartAt (𝓡 n) a).symm z)
          (Fin.snoc (Fin.snoc v (chartFrame a z i)) (chartFrame a z j)) := by
  simpa only [actualFixedChartTangentBasis_gram,actualFixedChartTangentBasis_apply] using
    nativeTensorTraceLast_in_basis g T ((extChartAt (𝓡 n) a).symm z)
      (actualFixedChartTangentBasis a z hz) v

variable [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

theorem nativeTensorTraceLast_coefficient {p : ℕ}
    (T : Tensor (n := n) (V := V) (p+2)) (a : M) (z : Model n)
    (hz : z ∈ chartDomain (n := n) F (V := V) a)
    (index : Fin p → Fin n) (out : Fin r) :
    tensorCoefficient F b (nativeTensorTraceLast g T) a index out z =
      ∑ i : Fin n, ∑ j : Fin n, (chartMetric g a z)⁻¹ i j *
        tensorCoefficient F b T a (Fin.snoc (Fin.snoc index i) j) out z := by
  let x := (extChartAt (𝓡 n) a).symm z
  let e := trivializationAt F V a
  let L : V x →ₗ[ℝ] ℝ := (b.coord out).comp (e.continuousLinearEquivAt ℝ x hz.2).toLinearMap
  change L (nativeTensorTraceLast g T x (fun k => chartFrame a z (index k))) = _
  rw [nativeTensorTraceLast_fixedChart g T a z hz.1, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  change (chartMetric g a z)⁻¹ i j * L
    (T x (Fin.snoc (Fin.snoc (fun k => chartFrame a z (index k))
      (chartFrame a z i)) (chartFrame a z j))) = _
  congr 1
  change L (T x _) = L (T x (fun k : Fin (p+2) => chartFrame a z
    (Fin.snoc (α := fun _ : Fin (p+2) => Fin n)
      (Fin.snoc (α := fun _ : Fin (p+1) => Fin n) index i) j k)))
  simp only [nativeTrace_snoc_map]

include b in
theorem nativeTensorTraceLast_smooth {p : ℕ}
    (T : Tensor (n := n) (V := V) (p+2)) (hT : SmoothTensor F T) :
    SmoothTensor F (nativeTensorTraceLast g T) := by
  apply (nativeSmoothTensor_iff_scalarCoefficients F b _).mpr
  intro a index out
  have h : ContDiffOn ℝ ∞
      (fun z => ∑ i : Fin n, ∑ j : Fin n, (chartMetric g a z)⁻¹ i j *
        tensorCoefficient F b T a (Fin.snoc (Fin.snoc index i) j) out z)
      (chartDomain (n := n) F (V := V) a) := by
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    exact ((nativeInverseChartMetricCoefficient_contDiffOn g a i j).mono inter_subset_left).mul
      (nativeSmoothTensorCoefficient_contDiffOn F b T hT a (Fin.snoc (Fin.snoc index i) j) out)
  apply h.congr
  intro z hz
  exact nativeTensorTraceLast_coefficient g F b T a z hz index out

end KnotHolonomy.ContractRevision20261020.NativeTensorTraceCoordinates
