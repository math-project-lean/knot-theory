import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian

noncomputable section
open Set Topology Filter Function MeasureTheory Manifold Bundle Matrix KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.Dots.Development.FlatCorrespondence KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.FullContracts20261013.FloerPerturbations KnotHolonomy.FullContracts20261013.CobordismPerturbations KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation KnotHolonomy.ProofExecution20261113.B2825ActualDiskDirectionMassPhysicalL2 KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
open scoped Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise ENNReal NNReal _root_.Topology ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.B2828NativeSU2SelfTraceControlsPhysicalEntryNorm

theorem the_su2_entrywise_norm_square_is_bounded_by_its_native_half_negative_trace :
  ∀ (U : Matrix2), U ∈ su2 →
    ‖U‖^2 ≤ -(1/2:ℝ) * (Matrix.trace (U * U)).re := by
  intro U hU
  have hSU : Uᴴ = -U ∧ Matrix.trace U = 0 := hU
  have hstar (i j : Fin 2) : U j i = -conj (U i j) := by
    have hv := congrArg (fun X : Matrix2 => X j i) hSU.1
    change conj (U i j) = -(U j i) at hv
    exact (neg_neg (U j i)).symm.trans (congrArg Neg.neg hv.symm)
  have hterm (i j : Fin 2) :
      (U i j * U j i).re = -‖U i j‖^2 := by
    rw [hstar i j, mul_neg, Complex.mul_conj', Complex.neg_re]
    norm_cast
  have htr : (Matrix.trace (U * U)).re = - ∑ i : Fin 2, ∑ j : Fin 2, ‖U i j‖^2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, hterm,
      Finset.sum_neg_distrib]
  have hdiag : U 1 1 = -U 0 0 := by
    have hd : U 0 0 + U 1 1 = 0 := by
      simpa only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] using hSU.2
    calc
      U 1 1 = (U 0 0 + U 1 1) - U 0 0 := by ring
      _ = -U 0 0 := by rw [hd,zero_sub]
  have hdiagN : ‖U 1 1‖ = ‖U 0 0‖ := by rw [hdiag,norm_neg]
  have hoffN : ‖U 1 0‖ = ‖U 0 1‖ := by rw [hstar 0 1,norm_neg,Complex.norm_conj]
  let S := ‖U 0 0‖^2 + ‖U 0 1‖^2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hr : -(1/2:ℝ) * (Matrix.trace (U * U)).re = S := by
    rw [htr]
    simp only [Fin.sum_univ_two, hdiagN, hoffN, S]
    ring
  rw [hr]
  have h00 : ‖U 0 0‖ ≤ Real.sqrt S :=
    Real.le_sqrt_of_sq_le (show ‖U 0 0‖^2 ≤ S from le_add_of_nonneg_right (sq_nonneg ‖U 0 1‖))
  have h01 : ‖U 0 1‖ ≤ Real.sqrt S :=
    Real.le_sqrt_of_sq_le (show ‖U 0 1‖^2 ≤ S from le_add_of_nonneg_left (sq_nonneg ‖U 0 0‖))
  have hNorm : ‖U‖ ≤ Real.sqrt S := by
    apply (Matrix.norm_le_iff (Real.sqrt_nonneg _)).2
    intro i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact hoffN.le.trans h01
    · exact hdiagN.le.trans h00
  exact (pow_le_pow_left₀ (norm_nonneg U) hNorm 2).trans_eq (Real.sq_sqrt hS)

theorem the_actual_physical_self_trace_pairing_dominates_its_same_native_test_square :
  ∀ (K : Representative) (ν : ℕ) (W : SmoothConnection K) (p : Complement K),
    testNormSquare ν W p ≤ tracePairingDensity ν W W p := by
  intro K ν W p
  unfold testNormSquare tracePairingDensity
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    the_su2_entrywise_norm_square_is_bounded_by_its_native_half_negative_trace _ (W.2.1 p (patchedConeFrame K (ν:ℝ) 1 p i))

theorem the_same_original_physical_test_L2_square_is_its_native_integral :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν:ℝ) → ∀ (W : SmoothConnection K),
    HasCompactSupport (testNormSquare ν W) →
    (actualPhysicalTestL2 ν W)^2 =
      ∫ p, testNormSquare ν W p ∂patchedConeMeasure K (ν:ℝ) := by
  intro K ν hν W hW
  let μ := patchedConeMeasure K (ν:ℝ)
  let a := physicalOriginalTestMagnitude ν W
  have ha : MemLp a 2 μ := physical_testMagnitude_memLp ν hν W hW
  have hn (p : Complement K) : 0 ≤ a p := Real.sqrt_nonneg _
  have hPow : eLpNorm a 2 μ ^ (2:ℝ) = ∫⁻ p, ‖a p‖ₑ ^ (2:ℝ) ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) ha.aestronglyMeasurable,
      ← ENNReal.rpow_mul]
    norm_num
  have hi : (∫ p, (a p)^2 ∂μ) = (∫⁻ p, ‖a p‖ₑ ^ (2:ℝ) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun p => sq_nonneg (a p))
      (ha.aestronglyMeasurable.pow 2)]
    congr 1
    apply lintegral_congr
    intro p
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
    simp only [pow_two,Real.enorm_eq_ofReal (hn p),ENNReal.ofReal_mul (hn p)]
  have hs : (fun p => (a p)^2) = testNormSquare ν W := by
    funext p
    dsimp only [a,physicalOriginalTestMagnitude]
    apply Real.sq_sqrt
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hSq := hi
  rw [← hPow,← ENNReal.toReal_rpow,Real.rpow_two,hs] at hSq
  exact hSq.symm

end KnotHolonomy.ProofExecution20261113.B2828NativeSU2SelfTraceControlsPhysicalEntryNorm
