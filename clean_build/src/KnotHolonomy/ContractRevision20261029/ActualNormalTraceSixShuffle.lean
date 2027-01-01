import KnotHolonomy.ContractRevision20261029.ActualNormalResidueAlgebra

set_option maxHeartbeats 8000000

/-!
Exact mixed and quadratic normal-model traces in the ORIGINAL six-shuffle
order. The original i(2P-Id) remains the actual fiber endomorphism, with its
already proved trace normalization. Noncommuting curvature slots are allowed;
the only interchange used is the proved cyclicity of the actual complex trace.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Manifold ContDiff BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261029.ActualNormalResidueAlgebra

namespace KnotHolonomy.ContractRevision20261029.ActualNormalTraceSixShuffle
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) (R : ASDReference.NormalReduction E)

local instance actualAmbientFinite (q : Completion.Ambient d) :
    FiniteDimensional ℂ (E.AmbientFiber q) :=
  FiniteDimensional.of_injective
    (ASDCharacteristicNumbers.ambientFiberCoordinates E q).toLinearMap
    (ASDCharacteristicNumbers.ambientFiberCoordinates E q).injective

private theorem real_trace_comp_real_smul (q : R.neighborhood)
    (T U : E.AmbientFiber q.val →ₗ[ℂ] E.AmbientFiber q.val) (a : ℝ) :
    (LinearMap.trace ℂ (E.AmbientFiber q.val) (T.comp ((a : ℂ) • U))).re =
      a * (LinearMap.trace ℂ (E.AmbientFiber q.val) (T.comp U)).re := by
  simp only [LinearMap.comp_smul, map_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Exact two-slot physical normal correction, with both mixed traces and
its negative quadratic coefficient proved from the actual residue. -/
theorem real_trace_normal_shift (q : R.neighborhood)
    (T U : E.AmbientFiber q.val →ₗ[ℂ] E.AmbientFiber q.val)
    (hT : LinearMap.trace ℂ (E.AmbientFiber q.val) T = 0)
    (hU : LinearMap.trace ℂ (E.AmbientFiber q.val) U = 0) (a b : ℝ) :
    (LinearMap.trace ℂ (E.AmbientFiber q.val)
      ((T + (a : ℂ) • (residueEnd E R q).toLinearMap).comp
        (U + (b : ℂ) • (residueEnd E R q).toLinearMap))).re =
      (LinearMap.trace ℂ (E.AmbientFiber q.val) (T.comp U)).re -
        2 * b * (LinearMap.trace ℂ (E.AmbientFiber q.val)
          (T.comp (R.projection q).toLinearMap)).im -
        2 * a * (LinearMap.trace ℂ (E.AmbientFiber q.val)
          (U.comp (R.projection q).toLinearMap)).im - 2 * a * b := by
  have hmixed := real_trace_comp_real_smul E R q T (residueEnd E R q).toLinearMap b
  have hmixed' : (LinearMap.trace ℂ (E.AmbientFiber q.val)
      (((a : ℂ) • (residueEnd E R q).toLinearMap).comp U)).re =
      a * (LinearMap.trace ℂ (E.AmbientFiber q.val)
        (U.comp (residueEnd E R q).toLinearMap)).re := by
    rw [LinearMap.trace_comp_comm']
    exact real_trace_comp_real_smul E R q U (residueEnd E R q).toLinearMap a
  simp only [LinearMap.add_comp, LinearMap.comp_add, map_add, Complex.add_re]
  rw [hmixed, hmixed', real_trace_comp_residue E R q T hT,
    real_trace_comp_residue E R q U hU, real_trace_scaled_residues E R q a b]
  ring

private theorem complementaryPair_involutive :
    Function.Involutive ASDGeometry.complementaryPair := by
  intro i
  fin_cases i <;> rfl

/-- The exact six-shuffle correction before scalar normalization. The fixed
original 31 convention and complementary-pair order are used literally. -/
theorem real_trace_six_normal_shift (q : R.neighborhood)
    (T : Fin 6 → E.AmbientFiber q.val →ₗ[ℂ] E.AmbientFiber q.val)
    (hT : ∀ i, LinearMap.trace ℂ (E.AmbientFiber q.val) (T i) = 0)
    (a : Fin 6 → ℝ) :
    (∑ i : Fin 6, LinearMap.trace ℂ (E.AmbientFiber q.val)
      ((T i + (a i : ℂ) • (residueEnd E R q).toLinearMap).comp
        (T (ASDGeometry.complementaryPair i) +
          (a (ASDGeometry.complementaryPair i) : ℂ) • (residueEnd E R q).toLinearMap))).re =
      (∑ i : Fin 6, LinearMap.trace ℂ (E.AmbientFiber q.val)
        ((T i).comp (T (ASDGeometry.complementaryPair i)))).re -
      4 * (∑ i : Fin 6, a i * (LinearMap.trace ℂ (E.AmbientFiber q.val)
        ((T (ASDGeometry.complementaryPair i)).comp (R.projection q).toLinearMap)).im) -
      2 * (∑ i : Fin 6, a i * a (ASDGeometry.complementaryPair i)) := by
  have hswap :
      (∑ i : Fin 6, a (ASDGeometry.complementaryPair i) *
        (LinearMap.trace ℂ (E.AmbientFiber q.val) ((T i).comp (R.projection q).toLinearMap)).im) =
      ∑ i : Fin 6, a i * (LinearMap.trace ℂ (E.AmbientFiber q.val)
        ((T (ASDGeometry.complementaryPair i)).comp (R.projection q).toLinearMap)).im := by
    apply Finset.sum_bij (fun i _ => ASDGeometry.complementaryPair i)
    · intro i hi; exact Finset.mem_univ _
    · intro i hi j hj hij; exact complementaryPair_involutive.injective hij
    · intro j hj
      exact ⟨ASDGeometry.complementaryPair j, Finset.mem_univ _, complementaryPair_involutive j⟩
    · intro i hi
      rw [complementaryPair_involutive i]
  rw [Complex.re_sum, Complex.re_sum]
  simp_rw [real_trace_normal_shift E R q _ _ (hT _) (hT _) _ _]
  simp only [Finset.sum_sub_distrib, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hswap]
  ring

/-- A common real normal coefficient is retained through the exact original
six-shuffle. This separates the proved coefficient from later integration. -/
theorem real_trace_six_scaled_normal_shift (q : R.neighborhood)
    (T : Fin 6 → E.AmbientFiber q.val →ₗ[ℂ] E.AmbientFiber q.val)
    (hT : ∀ i, LinearMap.trace ℂ (E.AmbientFiber q.val) (T i) = 0)
    (c : ℝ) (a : Fin 6 → ℝ) :
    (∑ i : Fin 6, LinearMap.trace ℂ (E.AmbientFiber q.val)
      ((T i + ((c * a i : ℝ) : ℂ) • (residueEnd E R q).toLinearMap).comp
        (T (ASDGeometry.complementaryPair i) +
          ((c * a (ASDGeometry.complementaryPair i) : ℝ) : ℂ) •
            (residueEnd E R q).toLinearMap))).re =
      (∑ i : Fin 6, LinearMap.trace ℂ (E.AmbientFiber q.val)
        ((T i).comp (T (ASDGeometry.complementaryPair i)))).re -
      4 * c * (∑ i : Fin 6, a i * (LinearMap.trace ℂ (E.AmbientFiber q.val)
        ((T (ASDGeometry.complementaryPair i)).comp (R.projection q).toLinearMap)).im) -
      2 * c^2 * (∑ i : Fin 6, a i * a (ASDGeometry.complementaryPair i)) := by
  rw [real_trace_six_normal_shift E R q T hT (fun i => c * a i)]
  have hlinear :
      (∑ i : Fin 6, c * a i * (LinearMap.trace ℂ (E.AmbientFiber q.val)
        ((T (ASDGeometry.complementaryPair i)).comp (R.projection q).toLinearMap)).im) =
      c * ∑ i : Fin 6, a i * (LinearMap.trace ℂ (E.AmbientFiber q.val)
        ((T (ASDGeometry.complementaryPair i)).comp (R.projection q).toLinearMap)).im := by
    simp only [mul_assoc, Finset.mul_sum]
  have hquad : (∑ i : Fin 6, c * a i * (c * a (ASDGeometry.complementaryPair i))) =
      c^2 * ∑ i : Fin 6, a i * a (ASDGeometry.complementaryPair i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hlinear, hquad]
  ring

#print axioms real_trace_normal_shift
#print axioms real_trace_six_normal_shift
#print axioms real_trace_six_scaled_normal_shift
end KnotHolonomy.ContractRevision20261029.ActualNormalTraceSixShuffle
end
