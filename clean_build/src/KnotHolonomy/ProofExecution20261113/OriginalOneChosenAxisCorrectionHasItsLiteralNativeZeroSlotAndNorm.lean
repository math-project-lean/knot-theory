import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothComplementTensorReachesTheActualZeroOrderClosure
import KnotHolonomy.ProofExecution20261113.OriginalSignedEndFrameMeasuresTheActualSixScalarCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 178000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open OriginalASDSelectedSourceUsesItsActualFrames
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open OriginalOneSmoothComplementTensorReachesTheActualZeroOrderClosure
open OriginalASDRegularSourcePRO002ActualMetricFrameNorm
open private native_basis_values from
  KnotHolonomy.ProofExecution20261113.OriginalSignedEndFrameMeasuresTheActualSixScalarCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalOneChosenAxisCorrectionHasItsLiteralNativeZeroSlotAndNorm

universe u

private theorem frame_gram
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M] (g : SmoothMetric (n := 4) M) (q : M) (i k : Fin 4) :
    g.tensor q (CovariantSobolev.metricFrame g q i)
      (CovariantSobolev.metricFrame g q k) = if i = k then 1 else 0 := by
  let b := CFCMetricReadout.originalMetricONB g q
  rw [← native_basis_values g q i, ← native_basis_values g q k]
  exact (PhysicalTangentMetric.PhysicalTangent.inner_eq_g g q (b i) (b k)).symm.trans
    ((orthonormal_iff_ite.mp b.orthonormal) i k)

private theorem rank_one_sum {V W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (t : (Fin 1 → V) → W) (e : Fin 4 → V) (w : W)
    (v : EuclideanSpace ℝ (Fin 4)) (d : ℝ)
    (hw : ‖w‖ = d) (ht : ∀ i, t ![e i] = v i • w) :
    (∑ a : Fin 1 → Fin 4, ‖t (fun i => e (a i))‖ ^ 2) = d ^ 2 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4))
  intro a
  have he : (fun i : Fin 1 => e (a i)) =
      ![e ((Equiv.funUnique (Fin 1) (Fin 4)) a)] := by
    funext i
    fin_cases i
    rfl
  rw [he, ht, norm_smul, hw, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]

theorem one_chosen_axis_correction_has_its_literal_native_zero_slot_and_norm :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    S.GeometryConditions → ActualSourceFrameReads S → 0 < ν →
    ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      let F := fun q : P => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)
      let e := fun q : P => CovariantSobolev.metricFrame g q
      ∀ (j : ASDAdjoint.CovariantTensor E 0)
        (y : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) (d : ℝ),
        (∀ᵐ q ∂μ, ‖j q 0‖ = d) →
        (∀ᵐ q ∂μ, ∀ i, T q ![e q i] = y q i • j q 0) →
        (∀ᵐ q ∂μ, ‖F q‖ ^ 2 = d ^ 2 * ‖y q‖ ^ 2) ∧
        MemLp F 2 μ ∧
        ∃ x : ASDDomains.Sobolev E J S.atlas g μ A D 1 0,
          (fun q => x.val 0 q) =ᵐ[μ] F := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel _
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g A D hGeom hFrame hν T hT F e j y d hj hTj
  obtain ⟨hmeas, hclosure⟩ :=
    one_smooth_complement_tensor_reaches_the_actual_zero_order_closure S hGeom hFrame hν T hT
  have hsq : ∀ᵐ q ∂μ, ‖F q‖ ^ 2 = d ^ 2 * ‖y q‖ ^ 2 := by
    filter_upwards [hj, hTj] with q hnorm heval
    have hread := OriginalASDRegularSourcePRO002ActualSmoothMetricFrameNorm.original_smooth_tensor_readout_norm_is_the_same_actual_frame_sum
      (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q
      ASDDomains.coefficientBasis (e q) (frame_gram g q) (T q)
    exact hread.trans (rank_one_sum (fun v => T q v) (e q) (j q 0) (y q) d hnorm heval)
  have hmem : MemLp F 2 μ := by
    apply (Lp.memLp y).of_le_mul (c := |d|) hmeas
    filter_upwards [hsq] with q hq
    apply le_of_sq_le_sq _ (mul_nonneg (abs_nonneg d) (norm_nonneg _))
    rw [hq, mul_pow, sq_abs]
  exact ⟨hsq, hmem, hclosure hmem⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    S.GeometryConditions → ActualSourceFrameReads S → 0 < ν →
    ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      let F := fun q : P => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)
      let e := fun q : P => CovariantSobolev.metricFrame g q
      ∀ (j : ASDAdjoint.CovariantTensor E 0)
        (y : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) (d : ℝ),
        (∀ᵐ q ∂μ, ‖j q 0‖ = d) →
        (∀ᵐ q ∂μ, ∀ i, T q ![e q i] = y q i • j q 0) →
        (∀ᵐ q ∂μ, ‖F q‖ ^ 2 = d ^ 2 * ‖y q‖ ^ 2) ∧
        MemLp F 2 μ ∧
        ∃ x : ASDDomains.Sobolev E J S.atlas g μ A D 1 0,
          (fun q => x.val 0 q) =ᵐ[μ] F := one_chosen_axis_correction_has_its_literal_native_zero_slot_and_norm.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneChosenAxisCorrectionHasItsLiteralNativeZeroSlotAndNorm
