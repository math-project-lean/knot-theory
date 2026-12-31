import KnotHolonomy.ProofExecution20261113.CFCMetricReadout

noncomputable section
open Bundle Manifold InnerProductSpace
open scoped Manifold Topology ContDiff BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "LITERAL_JET_READOUT:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.LiteralJetReadout
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
universe u v w
variable {n r p : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [hm : IsManifold (𝓡 n) ∞ M]
variable (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type w} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [hcont : ContMDiffVectorBundle ∞ F V (𝓡 n)]
include hm hcont
variable (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
  (b : Module.Basis (Fin r) ℝ F) (weight : M → ℝ)
  (a : Tensor (n := n) (V := V) p) (k : ℕ) (q : M)

theorem weightedJet_eq_smul_originalTensorReadout
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank p k) => TangentSpace (𝓡 n) q) (V q))
    (h : jetAt F g A a k q = fun v => T v) :
    weightedJet F g A b weight a k q =
      weight q • originalTensorReadout (V := V) (p := tensorRank p k) F g q b T := by
  classical
  rw [originalTensorReadout_full_value]
  ext index
  simp only [weightedJet, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  rw [h]

theorem weightedJet_norm_sq_of_jetAt
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank p k) => TangentSpace (𝓡 n) q) (V q))
    (h : jetAt F g A a k q = fun v => T v)
    (bE : OrthonormalBasis (Fin n) ℝ (PhysicalTangent g q)) :
    ‖weightedJet F g A b weight a k q‖ ^ 2 =
      weight q ^ 2 * ∑ alpha : Fin (tensorRank p k) → Fin n,
        ‖physicalTensor g q T (fun j => bE (alpha j))‖ ^ 2 := by
  rw [weightedJet_eq_smul_originalTensorReadout F g A b weight a k q T h,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    originalTensorReadout_norm_sq F g q b bE T]

theorem weightedJet_zero_norm_sq
    (bE : OrthonormalBasis (Fin n) ℝ (PhysicalTangent g q)) :
    ‖weightedJet F g A b weight a 0 q‖ ^ 2 =
      weight q ^ 2 * ∑ alpha : Fin (tensorRank p 0) → Fin n,
        ‖physicalTensor g q (a q) (fun j => bE (alpha j))‖ ^ 2 := by
  apply weightedJet_norm_sq_of_jetAt F g A b weight a 0 q (a q) ?_ bE
  funext v
  simp only [jetAt, iteratedCovariantJet, FiberBundle.extend_apply_self]
  congr 1

run_cmd Lean.logInfo "LITERAL_JET_READOUT:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.LiteralJetReadout

