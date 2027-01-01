import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03CoreIBP
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03SlotLimit
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal ContDiff BigOperators
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeWeakJetFaithfulness
open NativeEuclideanL2 NativeCompactMultipliers

theorem weakSchwartzSlot_tensor_readback (d r n : ℕ) (a : Fin n → Fin d)
    (f : SchwartzMap (NativeE d) (NativeE r)) (x : NativeE d) :
    weakSchwartzSlot d r n a f x = iteratedFDeriv ℝ n f x (reverseBasisTuple d n a) := by
  induction n generalizing x with
  | zero => simp only [weakSchwartzSlot, iteratedFDeriv_zero_apply]
  | succ n ih =>
    have he : (weakSchwartzSlot d r n (Fin.init a) f : NativeE d → NativeE r) =
        (fun y => iteratedFDeriv ℝ n f y (reverseBasisTuple d n (Fin.init a))) := funext (ih _)
    change (LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin d) ℝ (a (Fin.last n)))
      (weakSchwartzSlot d r n (Fin.init a) f) : SchwartzMap (NativeE d) (NativeE r)) x = _
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, he]
    have hf : ContDiff ℝ ∞ (fun y => f y) := by fun_prop
    have h := fderiv_reverseJetCoefficient d r n f hf (Fin.init a) (a (Fin.last n)) x
    rw [Fin.snoc_init_self] at h
    exact h

def tensorWeakBlockLinear (d r n : ℕ) (a : Fin n → Fin d) :
    TensorCoefficientHilbert d r n →ₗ[ℝ] NativeE r where
  toFun c := WithLp.toLp 2 (fun j => c ((fun i => a i.rev),j))
  map_add' _ _ := by ext j; rfl
  map_smul' _ _ := by ext j; rfl

def tensorWeakBlockCLM (d r n : ℕ) (a : Fin n → Fin d) :
    TensorCoefficientHilbert d r n →L[ℝ] NativeE r :=
  LinearMap.toContinuousLinearMap (tensorWeakBlockLinear d r n a)

theorem tensorWeakBlock_coefficients (d r n : ℕ) (a : Fin n → Fin d)
    (T : NativeOrdered d n (NativeE r)) :
    tensorWeakBlockCLM d r n a (tensorCoefficientCLM d r n T) = T (reverseBasisTuple d n a) := by
  ext j
  rfl

def graphJetCoreCLM (d r m : ℕ) : SchwartzGraphCore d r m →L[ℝ] MatrixJetTarget d r m :=
  ((schwartzJetLinear d r m).comp (schwartzReadout d r m)).mkContinuous 1 (by
    intro f
    change ‖schwartzJetLinear d r m (schwartzReadout d r m f)‖ ≤ 1 * ‖f‖
    rw [schwartzGraphCore_norm, one_mul])

def completedGraphJets (d r m : ℕ) : SchwartzGraphCompletion d r m →L[ℝ] MatrixJetTarget d r m :=
  (graphJetCoreCLM d r m).fromCompletion

theorem completedGraphJets_coe (d r m : ℕ) (f : SchwartzGraphCore d r m) :
    completedGraphJets d r m (f : SchwartzGraphCompletion d r m) =
      schwartzJetLinear d r m (schwartzReadout d r m f) := by
  rw [completedGraphJets, ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

theorem completedGraphJets_norm (d r m : ℕ) (u : SchwartzGraphCompletion d r m) :
    ‖completedGraphJets d r m u‖ = ‖u‖ := by
  refine UniformSpace.Completion.induction_on u ?_ ?_
  · exact isClosed_eq (completedGraphJets d r m).continuous.norm continuous_norm
  · intro f
    rw [completedGraphJets_coe, UniformSpace.Completion.norm_coe, schwartzGraphCore_norm]

theorem completedGraphJets_injective (d r m : ℕ) : Function.Injective (completedGraphJets d r m) := by
  intro u v h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← completedGraphJets_norm, map_sub, h, sub_self, norm_zero]

/-- Actual finite coefficient projection with explicit weak-order reversal,
lifted by compLpL and applied to the SAME completed graph embedding. -/
def completedWeakSlot (d r m : ℕ) (a : JetIndex d m) :
    SchwartzGraphCompletion d r m →L[ℝ] ChartL2 d r :=
  ((tensorWeakBlockCLM d r a.1.val a.2).compLpL 2 volume).comp
    ((ContinuousLinearMap.proj a.1).comp (completedGraphJets d r m))

theorem completedWeakSlot_core (d r m : ℕ) (f : SchwartzGraphCore d r m) (a : JetIndex d m) :
    completedWeakSlot d r m a (f : SchwartzGraphCompletion d r m) =
      (graphCoreWeakJet d r m f).slot a := by
  let f0 := schwartzReadout d r m f
  change (tensorWeakBlockCLM d r a.1.val a.2).compLpL 2 volume
    (completedGraphJets d r m (f : SchwartzGraphCompletion d r m) a.1) =
      (weakSchwartzSlot d r a.1.val a.2 f0).toLp 2 volume
  rw [completedGraphJets_coe]
  apply Lp.ext
  filter_upwards [(tensorWeakBlockCLM d r a.1.val a.2).coeFn_compLpL
    (schwartzJetLinear d r m f0 a.1),
    (schwartzCoefficient_memLp d r a.1.val f0).coeFn_toLp,
    (weakSchwartzSlot d r a.1.val a.2 f0).coeFn_toLp 2 volume] with x hx hy hz
  rw [hx, hz]
  change tensorWeakBlockCLM d r a.1.val a.2 ((schwartzJetLinear d r m f0 a.1) x) = _
  change tensorWeakBlockCLM d r a.1.val a.2
    (((schwartzCoefficient_memLp d r a.1.val f0).toLp _) x) = _
  rw [hy]
  exact (tensorWeakBlock_coefficients d r a.1.val a.2 _).trans
    (weakSchwartzSlot_tensor_readback d r a.1.val a.2 f0 x).symm

end NativeWeakJetFaithfulness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.weakSchwartzSlot_tensor_readback
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.completedGraphJets_norm
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.completedWeakSlot_core
