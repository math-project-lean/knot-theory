import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07LiteralTensor
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeInvariantSmoothing
universe v

theorem fixedLinear_iteratedFDeriv (d : ℕ) (W : Type v)
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : NativeE d →L[ℝ] NativeE d)
    (f : NativeE d → W) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : NativeE d) :
    iteratedFDeriv ℝ n (fun y => f (L y)) x =
      (iteratedFDeriv ℝ n f (L x)).compContinuousLinearMap (fun _ : Fin n => L) := by
  induction n generalizing x with
  | zero =>
    apply DFunLike.ext
    intro v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_zero_apply]
  | succ n ih =>
    let T : NativeOrdered d n W →L[ℝ] NativeOrdered d n W :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin n => L)
    have heq : iteratedFDeriv ℝ n (fun y => f (L y)) =
        (fun y => T (iteratedFDeriv ℝ n f (L y))) := by
      funext y
      exact ih y
    have hd : HasFDerivAt (fun y => T (iteratedFDeriv ℝ n f (L y)))
        (T.comp ((fderiv ℝ (iteratedFDeriv ℝ n f) (L x)).comp L)) x :=
      T.hasFDerivAt.comp x
        (((ContDiff.differentiable_iteratedFDeriv (n := ∞) (m := n) (by exact_mod_cast (ENat.coe_lt_top n)) hf) (L x)).hasFDerivAt.comp x L.hasFDerivAt)
    apply DFunLike.ext
    intro v
    rw [iteratedFDeriv_succ_apply_left,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_succ_apply_left]
    rw [heq,hd.fderiv]
    rfl

/-- Literal chain rule for every requested finite order on the original cone
map. The actual same forward derivative is placed in each ordered slot. -/
theorem literalDeck_iteratedFDeriv (W : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ν : ℕ) (k : ℤ) (f : NativeE 4 → W) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : NativeE 4) :
    iteratedFDeriv ℝ n (fun y => f (KnotHolonomy.FullContracts20261013.ASDAdjoint.deckCoordinates ν k y)) x =
      literalTensorFiber W n ν k
        (iteratedFDeriv ℝ n f (KnotHolonomy.FullContracts20261013.ASDAdjoint.deckCoordinates ν k x)) :=
  fixedLinear_iteratedFDeriv 4 W
    (literalDeckEquiv ν k).toContinuousLinearEquiv.toContinuousLinearMap f hf n x

end NativeInvariantSmoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.fixedLinear_iteratedFDeriv
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.literalDeck_iteratedFDeriv
