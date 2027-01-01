import KnotHolonomy.ContractRevision20261020.NativeTensorTraceCoordinates
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverTangentBasis
import KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
import KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorDeck

/-! The literal physical metric trace has a genuine smooth full-cover
lift, including the axis. Its coefficients use the inverse Gram matrix
of the same original covering metric, and agreement is proved using
the same original covering differential and fiber isometry. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorTrace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open NativeTensorTraceLast NativeTensorTraceCoordinates NativeNormalCoverTangentBasis
open NativeNormalCoverMetricGram NativeModelTensorCoefficients NativeOrbifoldTensorDeck
open NativeMetricCoordinates

private theorem nativeModelTensorEvaluation_contDiffOn {n p m : ℕ}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Model m → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) W)
    (U : Set (Model m)) (hf : ContDiffOn ℝ ∞ f U) (v : Fin p → Model n) :
    ContDiffOn ℝ ∞ (fun z => f z v) U :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => Model n) W v).contDiff.comp_contDiffOn hf

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def actualCoverTensorTraceLast {p : ℕ} (s : Completion.Surface d)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin (p+2) => Model 4) AdjointModel)
    (z : Model 4) : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel :=
  actualModelTensorFromCoefficients fun index =>
    ∑ i : Fin 4, ∑ j : Fin 4,
      (actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z)⁻¹ i j •
      f z (Fin.snoc (Fin.snoc (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (index l))
        (EuclideanSpace.basisFun (Fin 4) ℝ i)) (EuclideanSpace.basisFun (Fin 4) ℝ j))

theorem actualCoverTensorTraceLast_basis {p : ℕ} (s : Completion.Surface d)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin (p+2) => Model 4) AdjointModel)
    (z : Model 4) (index : Fin p → Fin 4) :
    actualCoverTensorTraceLast S s f z (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (index l)) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) z)⁻¹ i j •
        f z (Fin.snoc (Fin.snoc (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (index l))
          (EuclideanSpace.basisFun (Fin 4) ℝ i)) (EuclideanSpace.basisFun (Fin 4) ℝ j)) :=
  actualModelTensorFromCoefficients_basis _ index

include hS in
theorem actualCoverTensorTraceLast_contDiffOn {p : ℕ} (s : Completion.Surface d)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin (p+2) => Model 4) AdjointModel)
    (hf : ContDiffOn ℝ ∞ f
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)) :
    ContDiffOn ℝ ∞ (actualCoverTensorTraceLast S s f)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  apply actualModelTensorFromCoefficients_contDiffOn
  intro index
  apply ContDiffOn.sum
  intro i hi
  apply ContDiffOn.sum
  intro j hj
  exact (actualCoverInverseMetric_coefficient_contDiff nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s) i j).contDiffOn.smul
    (nativeModelTensorEvaluation_contDiffOn f _ hf
      (Fin.snoc (Fin.snoc (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (index l))
        (EuclideanSpace.basisFun (Fin 4) ℝ i)) (EuclideanSpace.basisFun (Fin 4) ℝ j)))

include hS in
theorem actualCoverTensorTraceLast_eq {p : ℕ} (s : Completion.Surface d)
    (T : CovariantTensor S.bundle (p+2))
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin (p+2) => Model 4) AdjointModel)
    (heq : ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin (p+2) → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
        (T (coverPoint nu (S.atlas.charts s).chart z)
          (fun l => coverTangent nu (S.atlas.charts s).chart z (v l)))) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin p → Model 4),
      actualCoverTensorTraceLast S s f z.val v = (S.atlas.charts s).fiberIsometry z
        (nativeTensorTraceLast S.metricData.metric T (coverPoint nu (S.atlas.charts s).chart z)
          (fun l => coverTangent nu (S.atlas.charts s).chart z (v l))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro z v
  let q := coverPoint nu (S.atlas.charts s).chart z
  let I := (S.atlas.charts s).fiberIsometry z
  let P : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel :=
    I.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
      ((nativeTensorTraceLast S.metricData.metric T q).compContinuousLinearMap
        (fun _ => coverTangent nu (S.atlas.charts s).chart z))
  have hmaps : actualCoverTensorTraceLast S s f z.val = P := by
    apply actualModelTensor_ext_basis
    intro index
    change actualCoverTensorTraceLast S s f z.val
        (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (index l)) =
      I (nativeTensorTraceLast S.metricData.metric T q
        (fun l => coverTangent nu (S.atlas.charts s).chart z
          (EuclideanSpace.basisFun (Fin 4) ℝ (index l))))
    rw [actualCoverTensorTraceLast_basis,
      nativeTensorTraceLast_in_basis S.metricData.metric T q
        (actualAtlasCoverTangentBasis S hS s z),actualAtlasCoverTangentBasis_gram,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_smul]
    congr 1
    have h := heq z (Fin.snoc (Fin.snoc
      (fun l => EuclideanSpace.basisFun (Fin 4) ℝ (index l))
        (EuclideanSpace.basisFun (Fin 4) ℝ i)) (EuclideanSpace.basisFun (Fin 4) ℝ j))
    simpa only [nativeTrace_snoc_map,actualAtlasCoverTangentBasis_apply,q,I] using h
  exact congrArg (fun A => A v) hmaps

include hS in
theorem originalOrbifoldTensor_trace_inChart (s : Completion.Surface d) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∀ (p : ℕ) (T : CovariantTensor S.bundle (p+2)),
      OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) (p+2) T →
      OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p
        (nativeTensorTraceLast S.metricData.metric T) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro p T hT
  obtain ⟨f,hf,heq,hdeck⟩ := hT
  exact actualOrbifoldSmoothTensorInChart_of_smooth_pullback S.bundle (S.atlas.charts s)
    (nativeTensorTraceLast S.metricData.metric T) (actualCoverTensorTraceLast S s f)
    (actualCoverTensorTraceLast_contDiffOn S hS s f hf)
    (actualCoverTensorTraceLast_eq S hS s T f heq)

#print axioms actualCoverTensorTraceLast_eq
#print axioms originalOrbifoldTensor_trace_inChart

end KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorTrace
