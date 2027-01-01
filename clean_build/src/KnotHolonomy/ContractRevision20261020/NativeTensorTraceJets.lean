import KnotHolonomy.ContractRevision20261020.NativeTensorTraceLp
import KnotHolonomy.ContractRevision20261020.NativeTensorTraceDerivative
import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreDerivative

/-! The exact original covariant jets of metric trace have uniform Lp
control in every order. The derivative-commutation identity concerns the
same tensor, and the rank shift transports its full coefficient function. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeTensorTraceJets
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeTensorTraceLast NativeTensorTraceCoordinates
open NativeTensorTraceDerivative NativeTensorTraceLp NativeOriginalCoreDerivative

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := 4) M) (A : CovariantDerivative (𝓡 4) F V)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  [MeasurableSpace M] (mu : Measure M)

include hA in
theorem nativeWeightedJet_trace_eLpNorm_bound {p : ℕ}
    (T : Tensor (n := 4) (V := V) (p+2)) (hT : SmoothTensor F T)
    (j : ℕ) (s : ℝ≥0∞) :
    eLpNorm (weightedJet F g A basis (fun _ => 1) (nativeTensorTraceLast g T) j) s mu ≤
      2 * eLpNorm (weightedJet F g A basis (fun _ => 1) T j) s mu := by
  induction j generalizing p with
  | zero =>
      have hzero (q : ℕ) (U : Tensor (n := 4) (V := V) q) :
          weightedJet F g A basis (fun _ => 1) U 0 =
            weightedTensor F g basis (fun _ => 1) U := by
        funext x
        apply PiLp.ext
        rintro ⟨index,out⟩
        simp only [weightedJet,weightedTensor,PiLp.toLp_apply,jetAt,iteratedCovariantJet,
          FiberBundle.extend_apply_self]
      rw [hzero,hzero]
      exact nativeWeightedTensor_trace_eLpNorm_bound F basis g mu T s
  | succ j ih =>
      have htrace := nativeTensorTraceLast_smooth g F basis T hT
      have hderivative := nativeCovariantTensor_smooth F basis g A hA T hT
      rw [← nativeWeightedJet_nativeCovariantTensor_eLpNorm F basis g A hA mu
        (nativeTensorTraceLast g T) htrace (fun _ => 1) j s]
      rw [nativeCovariantTensor_trace F basis g A T hT]
      calc
        _ ≤ 2 * eLpNorm (weightedJet F g A basis (fun _ => 1)
            (nativeCovariantTensor F g A T hT) j) s mu :=
          ih (nativeCovariantTensor F g A T hT) hderivative
        _ = _ := by
          rw [nativeWeightedJet_nativeCovariantTensor_eLpNorm F basis g A hA mu T hT]

#print axioms nativeWeightedJet_trace_eLpNorm_bound

end KnotHolonomy.ContractRevision20261020.NativeTensorTraceJets
