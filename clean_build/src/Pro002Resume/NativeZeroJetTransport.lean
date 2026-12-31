import Pro002Resume.NativeTensorTransport

noncomputable section
open Set Function Bundle
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open Pro002Resume.SignChartTangent (sign sign_mul_self)
open Pro002Resume.SignChartReselection
open Pro002Resume.NativeMetricTransport
open Pro002Resume.NativeTensorTransport
open scoped Manifold ContDiff Topology BigOperators Matrix MatrixOrder
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Pro002Resume.NativeZeroJetTransport

variable {n p r : ℕ} {M : Type*} [TopologicalSpace M]
  [cOld : ChartedSpace (Model n) M] [hOld : IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

theorem weightedJet_zero_eq_weighted_originalTensorReadout
    (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
    (basis : Module.Basis (Fin r) ℝ F) (weight : M → ℝ)
    (T : CovariantSobolev.Tensor (n := n) (V := V) p) (q : M) :
    CovariantSobolev.weightedJet F g A basis weight T 0 q =
      weight q • CFCMetricReadout.originalTensorReadout F g q basis (T q) := by
  ext index
  simp only [CovariantSobolev.weightedJet, CFCMetricReadout.originalTensorReadout,
    CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
    FiberBundle.extend_apply_self, PiLp.toLp_apply]
  rfl

/-- Exact zero weightedJet under physical tensor transport. Connections on
both sides are arbitrary because the zero jet does not use them; this does
not construct the transported native connection for positive-order jets. -/
theorem weightedJet_zero_sign_transport
    (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
    (s : M → Bool) (basis : Module.Basis (Fin r) ℝ F) (weight : M → ℝ)
    (T : CovariantSobolev.Tensor (n := n) (V := V) p) (q : M) :
    let old := CovariantSobolev.weightedJet F g A basis weight T 0 q
    let gNew := signTransportMetric g s
    let Tnew := signedTensor s T
    letI := signChartedSpace (E := Model n) s
    letI := @signChartedSpace_isManifold (Model n) M _ _ _ cOld hOld s
    ∀ Anew : CovariantDerivative (𝓡 n) F V,
      CovariantSobolev.weightedJet F gNew Anew basis weight Tnew 0 q =
        (sign (s q)) ^ p • old := by
  dsimp only
  have hZeroOld := weightedJet_zero_eq_weighted_originalTensorReadout F g A basis weight T q
  have hRead := originalTensorReadout_sign_transport F g s T basis q
  let gNew := signTransportMetric g s
  let Tnew := signedTensor s T
  letI := signChartedSpace (E := Model n) s
  letI := @signChartedSpace_isManifold (Model n) M _ _ _ cOld hOld s
  intro Anew
  have hNew := weightedJet_zero_eq_weighted_originalTensorReadout F gNew Anew basis weight Tnew q
  rw [hNew, hZeroOld, hRead]
  exact smul_comm (weight q) ((sign (s q)) ^ p) _

end Pro002Resume.NativeZeroJetTransport
