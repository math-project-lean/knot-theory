import KnotHolonomy.ContractRevision20261029.ActualNormalTransposeCovariantPairing

/-! Frame-free pairing of the same physical tensors in the actual normal
basis. The original inverse Gram matrix acts once in each ordered slot.
No new representative, chosen smooth orthonormal frame, derivative, or
integrability hypothesis is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicPairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeNormalCoverTangentBasis
open NativeProductEndTangentBasis NativeProductEndSmoothOneForm NativeEndParameterGeometry NativeEndTranslation
open NativeCanonicalNormalTensor NativeNormalCoverMetricGram
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualSupportedEndSuspension ActualNormalTransposeCovariantPairing

section General
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Specialize the existing arbitrary-basis formula to a proved Gram-one
basis; the metric pairing is unchanged. -/
theorem actualMetricTensorPairing_orthonormalBasis
    (g : SmoothMetric (n := n) M) (q : M) {p : ℕ}
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q))
    (hb : (actualMetricBilinear g q).toMatrix b = 1)
    (T U : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) W) :
    (∑ index : Fin p → Fin n,
      inner ℝ (T (fun j => metricFrame g q (index j)))
        (U (fun j => metricFrame g q (index j)))) =
      ∑ index : Fin p → Fin n, inner ℝ (T (fun j => b (index j))) (U (fun j => b (index j))) := by
  classical
  have h := actualMetricFrame_tensor_pairing_in_basis g q b T U
  rw [hb,inv_one] at h
  have hd (i k : Fin p → Fin n) : (∏ j : Fin p, (1 : Matrix (Fin n) (Fin n) ℝ) (i j) (k j)) =
      if i = k then (1 : ℝ) else 0 := by
    by_cases hik : i = k
    · subst k
      simp
    · rw [if_neg hik]
      obtain ⟨j,hj⟩ : ∃ j, i j ≠ k j := by
        by_contra hnot
        apply hik
        funext j
        exact not_ne_iff.mp (not_exists.mp hnot j)
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Matrix.one_apply,hj])
  simp_rw [hd] at h
  simpa only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using h
end General

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

include hS in
theorem actualEndFrame_tensor_pairing_in_basis {p : ℕ}
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ actualPhysicalTailSet S side)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q))
    (T U : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q) (Fiber S.bundle q)) :
    (∑ index : Fin p → Fin 4,
      inner ℝ (T (fun j => actualParallelEndFrame S.completion nu z0 side anchor (index j) q))
        (U (fun j => actualParallelEndFrame S.completion nu z0 side anchor (index j) q))) =
      ∑ i : Fin p → Fin 4, ∑ k : Fin p → Fin 4,
        (∏ j : Fin p, ((actualMetricBilinear S.metricData.metric q).toMatrix b)⁻¹ (i j) (k j)) *
          inner ℝ (T (fun j => b (i j))) (U (fun j => b (k j))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  obtain ⟨r,ht,rfl⟩ := hq
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (r.1.val,r.2)).mpr r.1.property
  let eb := actualProductEndTangentBasis S.completion nu z0 side (r.1.val,r.2) hp
    S.metricData hS.metric ht
  have hGram : (actualMetricBilinear S.metricData.metric (nativeProductEndPoint S.completion side r)).toMatrix eb = 1 := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    change S.metricData.metric.tensor _ (eb i) (eb j) = _
    simp only [eb,actualProductEndTangentBasis_apply,Matrix.one_apply]
    exact actualProductEndFrame_metric S.completion nu z0 side (r.1.val,r.2) hp S.metricData hS.metric ht i j
  have hE := actualMetricTensorPairing_orthonormalBasis S.metricData.metric
    (nativeProductEndPoint S.completion side r) eb hGram T U
  have hB := actualMetricFrame_tensor_pairing_in_basis S.metricData.metric
    (nativeProductEndPoint S.completion side r) b T U
  rw [hE] at hB
  have he (i : Fin 4) : eb i = actualParallelEndFrame S.completion nu z0 side anchor i
      (nativeProductEndPoint S.completion side r) := by
    dsimp only [eb]
    erw [actualProductEndTangentBasis_apply,actualParallelEndFrame_atPoint]
  refine Eq.trans ?_ hB
  apply Finset.sum_congr rfl
  intro index _
  exact congrArg₂ (inner ℝ)
    (congrArg T (funext (fun j => (he (index j)).symm)))
    (congrArg U (funext (fun j => (he (index j)).symm)))

include hS in
theorem actualEndFrame_tensor_pairing_normal {p : ℕ}
    (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (T U : CovariantTensor S.bundle p) :
    let q := coverPoint nu (S.atlas.charts s).chart z
    let H := (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z.val)⁻¹
    (∑ index : Fin p → Fin 4,
      inner ℝ (T q (fun j => actualParallelEndFrame S.completion nu z0 side anchor (index j) q))
        (U q (fun j => actualParallelEndFrame S.completion nu z0 side anchor (index j) q))) =
      ∑ i : Fin p → Fin 4, ∑ k : Fin p → Fin 4, (∏ j : Fin p, H (i j) (k j)) *
        inner ℝ (nativeNormalTensorPullback S s T z.val (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (i j)))
          (nativeNormalTensorPullback S s U z.val (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (k j))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  dsimp only
  rw [actualEndFrame_tensor_pairing_in_basis S hS z0 side anchor _ hztail
    (actualAtlasCoverTangentBasis S hS s z),actualAtlasCoverTangentBasis_gram]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [nativeNormalTensorPullback_offAxis,nativeNormalTensorPullback_offAxis,
    LinearIsometryEquiv.inner_map_map]
  rfl

#print axioms actualMetricTensorPairing_orthonormalBasis
#print axioms actualEndFrame_tensor_pairing_in_basis
#print axioms actualEndFrame_tensor_pairing_normal
end KnotHolonomy.ContractRevision20261029.ActualNormalIntrinsicPairing
end
