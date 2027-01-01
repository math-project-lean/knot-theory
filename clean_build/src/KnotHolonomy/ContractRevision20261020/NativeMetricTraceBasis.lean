import KnotHolonomy.ContractRevision20261020.PositiveWeightTwoTensorContraction
import KnotHolonomy.ContractRevision20261020.NativeAllTensorIntrinsicNorm

/-! The literal original metric trace in every genuine fixed chart. Its
inverse-Gram expression eliminates the preferred frame selector and proves
smoothness of the SAME original rank-zero tensor, with no new premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeMetricTraceBasis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open NativeCovariantCalculus NativeMetricCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

theorem nativeTrace_twoTuple_map {A B : Type*} (f : A → B) (i j : A) :
    (fun k : Fin 2 => f (![i,j] k)) = ![f i,f j] := by
  funext k
  fin_cases k <;> rfl

theorem actualTwoTensor_metricFrame_trace_in_basis
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : SmoothMetric (n := n) M) (q : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 n) q) W) :
    (∑ s : Fin n, T ![metricFrame g q s,metricFrame g q s]) =
      ∑ i : Fin n, ∑ j : Fin n, ((actualMetricBilinear g q).toMatrix b)⁻¹ i j • T ![b i,b j] := by
  let P := b.toMatrix (actualMetricBasis g q)
  have hframe (s : Fin n) : metricFrame g q s = ∑ i : Fin n, P i s • b i := by
    simpa only [P,Module.Basis.toMatrix_apply,actualMetricBasis_apply] using
      (b.sum_repr (metricFrame g q s)).symm
  have hP (i j : Fin n) :
      (∑ s : Fin n, P i s*P j s) = ((actualMetricBilinear g q).toMatrix b)⁻¹ i j := by
    rw [actualMetricBasis_inverseGram]
    rfl
  calc
    _ = ∑ s : Fin n, ∑ i : Fin n, ∑ j : Fin n, (P i s*P j s) • T ![b i,b j] := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hframe]
      simp only [actualTwoTensor_sum_left,actualTwoTensor_sum_right,
        actualTwoTensor_smul_left,actualTwoTensor_smul_right,Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm]
    _ = ∑ i : Fin n, ∑ j : Fin n, (∑ s : Fin n, P i s*P j s) • T ![b i,b j] := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    _ = _ := by simp only [hP]

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M)

theorem actualMetricTraceTensor_fixedChart (T : Tensor (n := n) (V := V) 2)
    (a : M) (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) a).target)
    (v : Fin 0 → TangentSpace (𝓡 n) ((extChartAt (𝓡 n) a).symm z)) :
    actualMetricTraceTensor g T ((extChartAt (𝓡 n) a).symm z) v =
      ∑ i : Fin n, ∑ j : Fin n, (chartMetric g a z)⁻¹ i j •
        T ((extChartAt (𝓡 n) a).symm z) ![chartFrame a z i,chartFrame a z j] := by
  simp only [actualMetricTraceTensor,ContinuousMultilinearMap.constOfIsEmpty_apply,
    actualTwoTensor_trace_eq_metricFrame]
  simpa only [actualFixedChartTangentBasis_gram,actualFixedChartTangentBasis_apply] using
    actualTwoTensor_metricFrame_trace_in_basis g ((extChartAt (𝓡 n) a).symm z)
      (actualFixedChartTangentBasis a z hz) (T ((extChartAt (𝓡 n) a).symm z))

theorem actualMetricTraceTensor_smooth (T : Tensor (n := n) (V := V) 2)
    (hT : SmoothTensor F T) : SmoothTensor F (actualMetricTraceTensor g T) := by
  intro a index
  let U := (extChartAt (𝓡 n) a).target ∩
    (extChartAt (𝓡 n) a).symm ⁻¹' (trivializationAt F V a).baseSet
  let c : Model n → F := fun z => ∑ i : Fin n, ∑ j : Fin n, (chartMetric g a z)⁻¹ i j •
    (trivializationAt F V a ⟨(extChartAt (𝓡 n) a).symm z,
      T ((extChartAt (𝓡 n) a).symm z) ![chartFrame a z i,chartFrame a z j]⟩).2
  have hc : ContDiffOn ℝ ∞ c U := by
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    have hm : ContDiffOn ℝ ∞ (fun z => (chartMetric g a z)⁻¹ i j) U :=
      (nativeInverseChartMetricCoefficient_contDiffOn g a i j).mono (fun _ hz => hz.1)
    have ht : ContDiffOn ℝ ∞ (fun z =>
        (trivializationAt F V a ⟨(extChartAt (𝓡 n) a).symm z,
          T ((extChartAt (𝓡 n) a).symm z) ![chartFrame a z i,chartFrame a z j]⟩).2) U := by
      simpa only [nativeTrace_twoTuple_map] using hT a ![i,j]
    exact hm.smul ht
  apply hc.congr
  intro z hz
  let x := (extChartAt (𝓡 n) a).symm z
  let e := trivializationAt F V a
  let L : V x →L[ℝ] F := e.continuousLinearMapAt ℝ x
  have hL (v : V x) : L v = (e ⟨x,v⟩).2 :=
    e.continuousLinearMapAt_apply_of_mem ℝ hz.2 v
  calc
    _ = L (actualMetricTraceTensor g T x (fun j => chartFrame a z (index j))) :=
      (hL _).symm
    _ = L (∑ i : Fin n, ∑ j : Fin n, (chartMetric g a z)⁻¹ i j •
        T x ![chartFrame a z i,chartFrame a z j]) :=
      congrArg L (actualMetricTraceTensor_fixedChart g T a z hz.1 _)
    _ = ∑ i : Fin n, ∑ j : Fin n, (chartMetric g a z)⁻¹ i j •
        L (T x ![chartFrame a z i,chartFrame a z j]) := by
      simp only [map_sum,map_smul,RingHom.id_apply]
    _ = _ := by simp only [hL,c,x,e]

end KnotHolonomy.ContractRevision20261020.NativeMetricTraceBasis
