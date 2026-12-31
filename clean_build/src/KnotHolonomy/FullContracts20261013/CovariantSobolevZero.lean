import KnotHolonomy.FullContracts20261013.CovariantSobolev

/-! The actual zero tensor belongs to the smooth finite-norm core for every
measure and every prescribed weight. No nonemptiness or zero jet is assumed. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold Matrix MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
variable (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

@[simp] theorem covariantStep_zero (s : ℕ) :
    covariantStep F g A s (0 : TensorOnFields (n := n) (V := V) s) = 0 := by
  funext X q
  simp [covariantStep, CovariantDerivative.zero]

@[simp] theorem iteratedCovariantJet_zero (p k : ℕ) :
    iteratedCovariantJet F g A (0 : Tensor (n := n) (V := V) p) k = 0 := by
  induction k with
  | zero => funext X q; simp [iteratedCovariantJet]
  | succ k ih => simp only [iteratedCovariantJet, ih, covariantStep_zero]

@[simp] theorem jetAt_zero (p k : ℕ) (q : M)
    (v : Fin (tensorRank p k) → TangentSpace (𝓡 n) q) :
    jetAt F g A (0 : Tensor (n := n) (V := V) p) k q v = 0 := by
  simp [jetAt]

variable {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

@[simp] theorem metricFiberCoefficient_zero (q : M) (i : Fin r) :
    metricFiberCoefficient F (V := V) b q 0 i = 0 := by
  simp [metricFiberCoefficient]

@[simp] theorem weightedJet_zero (weight : M → ℝ) (p k : ℕ) :
    weightedJet F g A b weight (0 : Tensor (n := n) (V := V) p) k = 0 := by
  funext q
  apply WithLp.ofLp_injective 2
  funext index
  simp [weightedJet]

@[simp] theorem SmoothTensor_zero (p : ℕ) :
    SmoothTensor F (0 : Tensor (n := n) (V := V) p) := by
  intro q index
  apply (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Model n => (0 : F)) _).congr
  intro z hz
  simp only [Pi.zero_apply, zero_apply]
  simpa only [Bundle.zeroSection] using
    congrArg (fun t : M × F => t.2) ((trivializationAt F V q).zeroSection ℝ hz.2)

variable [MeasurableSpace M] (μ : Measure M) (weight : M → ℝ) (p k : ℕ)

/-- The canonical zero smooth tensor, with all actual jet L2 norms finite. -/
def zeroCore : SmoothFiniteNormCore F g A b μ weight p k :=
  ⟨0, SmoothTensor_zero F p, fun j => by
    rw [weightedJet_zero]
    exact MemLp.zero⟩

@[simp] theorem zeroCore_val :
    (zeroCore F g A b μ weight p k).val = 0 := rfl

@[simp] theorem jetLpMap_zero :
    jetLpMap F g A b μ weight p k (zeroCore F g A b μ weight p k) = 0 := by
  apply WithLp.ofLp_injective 2
  funext j
  simp [jetLpMap, zeroCore, weightedJet_zero]

end KnotHolonomy.FullContracts20261013.CovariantSobolev