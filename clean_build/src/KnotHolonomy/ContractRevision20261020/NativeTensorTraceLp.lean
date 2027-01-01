import KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! The actual metric contraction has a fixed finite coefficient formula
in the original moving metric frame. Consequently its coefficient vector
is measurable whenever the original vector is measurable. The Lp bound
therefore controls the literal original eLpNorm, including measurability. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeTensorTraceLp
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeMetricCoordinates NativeTensorTraceLast

/-- The same last-two-slot contraction in metric coefficient coordinates. -/
def nativeTraceCoefficient (n r p : ℕ)
    (c : EuclideanSpace ℝ ((Fin (p+2) → Fin n) × Fin r)) :
    EuclideanSpace ℝ ((Fin p → Fin n) × Fin r) :=
  WithLp.toLp 2 fun index =>
    ∑ i : Fin n, c (Fin.snoc (Fin.snoc index.1 i) i,index.2)

theorem nativeTraceCoefficient_continuous (n r p : ℕ) :
    Continuous (nativeTraceCoefficient n r p) := by
  unfold nativeTraceCoefficient
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro index
  apply continuous_finset_sum
  intro i hi
  fun_prop

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := n) M)

theorem nativeWeightedTensor_trace_coefficient {p : ℕ}
    (T : Tensor (n := n) (V := V) (p+2)) (weight : M → ℝ) (q : M) :
    weightedTensor F g basis weight (nativeTensorTraceLast g T) q =
      nativeTraceCoefficient n r p (weightedTensor F g basis weight T q) := by
  apply PiLp.ext
  rintro ⟨index,out⟩
  simp only [weightedTensor,nativeTraceCoefficient,PiLp.toLp_apply]
  simp_rw [← actualMetricFiberEquiv_apply F basis]
  rw [nativeTensorTraceLast_apply,map_sum,Finset.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [nativeTrace_snoc_map]

variable [MeasurableSpace M] (mu : Measure M)

theorem nativeWeightedTensor_trace_aestronglyMeasurable {p : ℕ}
    (T : Tensor (n := n) (V := V) (p+2)) (weight : M → ℝ)
    (hT : AEStronglyMeasurable (weightedTensor F g basis weight T) mu) :
    AEStronglyMeasurable (weightedTensor F g basis weight (nativeTensorTraceLast g T)) mu := by
  have heq : weightedTensor F g basis weight (nativeTensorTraceLast g T) =
      nativeTraceCoefficient n r p ∘ weightedTensor F g basis weight T := by
    funext q
    exact nativeWeightedTensor_trace_coefficient F basis g T weight q
  rw [heq]
  exact (nativeTraceCoefficient_continuous n r p).comp_aestronglyMeasurable hT

end KnotHolonomy.ContractRevision20261020.NativeTensorTraceLp

namespace KnotHolonomy.ContractRevision20261020.NativeTensorTraceLp
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeTensorTraceLast

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := 4) M)

theorem nativeWeightedTensor_trace_norm_bound {p : ℕ}
    (T : Tensor (n := 4) (V := V) (p+2)) (q : M) :
    ‖weightedTensor F g basis (fun _ => 1) (nativeTensorTraceLast g T) q‖ ≤
      2 * ‖weightedTensor F g basis (fun _ => 1) T q‖ := by
  have h := nativeTensorTraceLast_norm_sq_bound g F basis T q
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  norm_num only [Nat.cast_ofNat] at h
  nlinarith

variable [MeasurableSpace M] (mu : Measure M)

/-- No measurability premise is added: if the source coefficient vector
is not measurable, its original eLpNorm is infinite. If it is measurable,
the fixed coefficient contraction proves measurability of the output. -/
theorem nativeWeightedTensor_trace_eLpNorm_bound {p : ℕ}
    (T : Tensor (n := 4) (V := V) (p+2)) (s : ℝ≥0∞) :
    eLpNorm (weightedTensor F g basis (fun _ => 1) (nativeTensorTraceLast g T)) s mu ≤
      2 * eLpNorm (weightedTensor F g basis (fun _ => 1) T) s mu := by
  by_cases hT : AEStronglyMeasurable (weightedTensor F g basis (fun _ => 1) T) mu
  · have htrace := nativeWeightedTensor_trace_aestronglyMeasurable F basis g mu T (fun _ => 1) hT
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul htrace
      (Eventually.of_forall (nativeWeightedTensor_trace_norm_bound F basis g T)) s
    simpa only [ENNReal.ofReal_ofNat] using h
  · rw [eLpNorm_of_not_aestronglyMeasurable hT]
    simp

#print axioms nativeWeightedTensor_trace_coefficient
#print axioms nativeWeightedTensor_trace_eLpNorm_bound

end KnotHolonomy.ContractRevision20261020.NativeTensorTraceLp
