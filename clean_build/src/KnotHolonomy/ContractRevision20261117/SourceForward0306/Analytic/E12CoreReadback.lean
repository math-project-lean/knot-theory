import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E12TensorNorms
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeCompactMultipliers
open NativeEuclideanL2 NativeFiniteFourier NativeIntegerFourierJets NativeInvariantSmoothing

/-- Exact slot order: the newest real line derivative and stock D^(n+1)
both place the newest direction first. No symmetry is assumed here. -/
theorem realOrderedSchwartzDerivative_tensor (d r n : ℕ) (a : Fin n → Fin d)
    (f : SchwartzMap (NativeE d) (NativeE r)) (x : NativeE d) :
    realOrderedSchwartzDerivative d r (coordinateDirections d n a) f x =
      iteratedFDeriv ℝ n (fun y => f y) x
        (fun j => EuclideanSpace.basisFun (Fin d) ℝ (a j)) := by
  induction n generalizing x with
  | zero => simp [coordinateDirections, realOrderedSchwartzDerivative]
  | succ n ih =>
    rw [coordinateDirections_succ, realOrderedSchwartzDerivative,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have he : (fun y => realOrderedSchwartzDerivative d r
        (coordinateDirections d n (fun j => a j.succ)) f y) =
        (fun y => iteratedFDeriv ℝ n (fun z => f z) y
          (fun j => EuclideanSpace.basisFun (Fin d) ℝ (a j.succ))) := by
      funext y
      exact ih (fun j => a j.succ) y
    have hf : ContDiff ℝ ∞ (fun y => f y) := by fun_prop
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n (fun y => f y)) x :=
      (ContDiff.differentiable_iteratedFDeriv (n := ∞) (m := n)
        (by exact_mod_cast (ENat.coe_lt_top n)) hf) x
    change fderiv ℝ (fun y => realOrderedSchwartzDerivative d r
      (coordinateDirections d n (fun j => a j.succ)) f y) x
        (EuclideanSpace.basisFun (Fin d) ℝ (a 0)) = _
    rw [he, NativeFiniteJets.fderiv_orderedEvaluation _ x _ hd,
      iteratedFDeriv_succ_apply_left]
    rfl

theorem realSchwartz_norm_toLp_sq (d r : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    ‖f.toLp 2 volume‖^2 = ∫ x, ‖f x‖^2 := by
  have he : ‖f.toLp 2 volume‖ = Real.sqrt (∫ x, ‖f x‖^2) := by
    rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num)]
    norm_num [Real.sqrt_eq_rpow]
  rw [he, Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg ‖f x‖))]

theorem realSchwartz_tensorEnergy_eq (d r n : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) (x : NativeE d) :
    tensorCoordinateEnergy d r n (iteratedFDeriv ℝ n (fun y => f y) x) =
      ∑ a : Fin n → Fin d,
        ‖realOrderedSchwartzDerivative d r (coordinateDirections d n a) f x‖^2 := by
  unfold tensorCoordinateEnergy
  simp_rw [realOrderedSchwartzDerivative_tensor]

theorem realSchwartz_tensorEnergy_integrable (d r n : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    Integrable (fun x => tensorCoordinateEnergy d r n
      (iteratedFDeriv ℝ n (fun y => f y) x)) volume := by
  have he : (fun x => tensorCoordinateEnergy d r n
      (iteratedFDeriv ℝ n (fun y => f y) x)) =
      (fun x => ∑ a : Fin n → Fin d,
        ‖realOrderedSchwartzDerivative d r (coordinateDirections d n a) f x‖^2) := by
    funext x
    exact realSchwartz_tensorEnergy_eq d r n f x
  rw [he]
  exact integrable_finset_sum _ (fun a ha =>
    ((realOrderedSchwartzDerivative d r (coordinateDirections d n a) f).memLp 2 volume).integrable_norm_pow (by norm_num))

theorem realCoreJetNormSq_tensorIntegral (d r m : ℕ)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    realCoreJetNormSq d r m f =
      ∑ n ∈ Finset.range (m + 1), ∫ x, tensorCoordinateEnergy d r n
        (iteratedFDeriv ℝ n (fun y => f y) x) := by
  unfold realCoreJetNormSq
  apply Finset.sum_congr rfl
  intro n hn
  simp_rw [realSchwartz_norm_toLp_sq, realSchwartz_tensorEnergy_eq]
  symm
  apply integral_finset_sum
  intro a ha
  exact ((realOrderedSchwartzDerivative d r (coordinateDirections d n a) f).memLp 2 volume).integrable_norm_pow (by norm_num)

end NativeCompactMultipliers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.realOrderedSchwartzDerivative_tensor
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.realSchwartz_tensorEnergy_integrable
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.realCoreJetNormSq_tensorIntegral
