import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E10Polynomial
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeIntegerFourierJets
open NativeEuclideanL2 NativeFiniteFourier

theorem fourierJetConstant_norm_sq :
    ‖(2 * (Real.pi : ℂ) * Complex.I)‖^2 = fourierJetScale := by
  simp [norm_mul, fourierJetScale, mul_pow, Real.norm_eq_abs]

theorem orderedFourierMultiplier_cons_norm_sq (d r : ℕ)
    (v : NativeE d) (vs : List (NativeE d))
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r)) (ξ : NativeE d) :
    ‖orderedFourierMultiplier d r (v :: vs) f ξ‖^2 =
      fourierJetScale * (inner ℝ ξ v)^2 *
        ‖orderedFourierMultiplier d r vs f ξ‖^2 := by
  simp only [orderedFourierMultiplier]
  change ‖(2 * (Real.pi : ℂ) * Complex.I) •
    ((SchwartzMap.smulLeftCLM (ComplexCoefficient r) (fun x => inner ℝ x v))
      (orderedFourierMultiplier d r vs f) ξ)‖^2 = _
  rw [congrFun (SchwartzMap.smulLeftCLM_apply (by fun_prop)
    (orderedFourierMultiplier d r vs f)) ξ]
  rw [norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, sq_abs, fourierJetConstant_norm_sq]
  ring

theorem coordinateDirections_succ (d n : ℕ) (a : Fin (n + 1) → Fin d) :
    coordinateDirections d (n + 1) a =
      EuclideanSpace.basisFun (Fin d) ℝ (a 0) ::
        coordinateDirections d n (fun j => a j.succ) := by
  simp only [coordinateDirections, List.ofFn_succ]

theorem coordinateMultiplier_norm_sq (d r n : ℕ) (a : Fin n → Fin d)
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r)) (ξ : NativeE d) :
    ‖orderedFourierMultiplier d r (coordinateDirections d n a) f ξ‖^2 =
      (∏ j : Fin n, fourierJetScale * (ξ (a j))^2) * ‖f ξ‖^2 := by
  induction n with
  | zero => simp [coordinateDirections, orderedFourierMultiplier]
  | succ n ih =>
    rw [coordinateDirections_succ, orderedFourierMultiplier_cons_norm_sq,
      EuclideanSpace.inner_basisFun_real, ih, Fin.prod_univ_succ]
    ring

theorem coordinateSymbol_sum (d n : ℕ) (ξ : NativeE d) :
    (∑ a : Fin n → Fin d, ∏ j : Fin n, fourierJetScale * (ξ (a j))^2) =
      (fourierJetScale * ‖ξ‖^2)^n := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (j : Fin d) => fourierJetScale * (ξ j)^2)]
  have he : (∑ j : Fin d, fourierJetScale * (ξ j)^2) =
      fourierJetScale * ‖ξ‖^2 := by
    rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp [Real.norm_eq_abs]
  simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem coordinateMultiplier_sum_norm_sq (d r n : ℕ)
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r)) (ξ : NativeE d) :
    (∑ a : Fin n → Fin d,
      ‖orderedFourierMultiplier d r (coordinateDirections d n a) f ξ‖^2) =
      (fourierJetScale * ‖ξ‖^2)^n * ‖f ξ‖^2 := by
  simp_rw [coordinateMultiplier_norm_sq]
  rw [← Finset.sum_mul, coordinateSymbol_sum]

theorem allCoordinateMultiplier_sum_norm_sq (d r m : ℕ)
    (f : SchwartzMap (NativeE d) (ComplexCoefficient r)) (ξ : NativeE d) :
    (∑ n ∈ Finset.range (m + 1), ∑ a : Fin n → Fin d,
      ‖orderedFourierMultiplier d r (coordinateDirections d n a) f ξ‖^2) =
      coordinateJetWeight d m ξ * ‖f ξ‖^2 := by
  simp_rw [coordinateMultiplier_sum_norm_sq]
  rw [← Finset.sum_mul, ← jetPolynomial_sum]
  rfl

end NativeIntegerFourierJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeIntegerFourierJets.coordinateMultiplier_norm_sq
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeIntegerFourierJets.coordinateSymbol_sum
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeIntegerFourierJets.allCoordinateMultiplier_sum_norm_sq
