import ApproximatePath

/-! Residual control suffices to compare short-time operators. The bound
on the differentiated kernel is used once, under a scalar pairing.
There is no unfolding into an infinite series of error kernels. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 410000
set_option maxRecDepth 6144
set_option linter.unusedSectionVars false
open Filter Topology
open scoped RealInnerProductSpace BigOperators InnerProductSpace
namespace Knot036.ShortIndex
open ContinuousLinearMap

variable {ι κ H K M : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

open Set
namespace GreenPair
variable {A : Approximation H} {B : Approximation K} (P : GreenPair A B)

theorem comparison (e : HilbertBasis ι ℝ H) (f : HilbertBasis κ ℝ K)
    {t M L : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hA : ∀ s ∈ Ioc 0 t, HSBound e (A.R s) (M*s))
    (hB : ∀ s ∈ Ioc 0 t, HSBound f (B.R s) (M*s))
    (hX : ∀ s ∈ Ioc 0 t, ‖P.X s‖ ≤ L / Real.sqrt s)
    (hY : ∀ s ∈ Ioc 0 t, ‖P.Y s‖ ≤ L / Real.sqrt s) :
    HSBound e (P.X t - adjoint (P.Y t)) (4 * (L*M*t) * Real.sqrt t) := by
  rw [← P.endpoints ht]
  refine hs_endpoint e t (L*M*t) ht (by positivity) (P.through t)
    (P.leftError t) (P.rightError t) (P.through_continuous ht)
    (P.through_derivative t) ?_ ?_
  · intro s hs
    have hs' : s ∈ Ioc 0 t := ⟨hs.1,hs.2.le⟩
    have hr : t-s ∈ Ioc 0 t := ⟨sub_pos.mpr hs.2,sub_le_self _ hs.1.le⟩
    refine ((hA s hs').comp_left (adjoint (P.Y (t-s)))).mono ?_
    rw [LinearIsometryEquiv.norm_map]
    refine (mul_le_mul (hY _ hr) (mul_le_mul_of_nonneg_left hs.2.le hM)
      (mul_nonneg hM hs.1.le) (by positivity)).trans_eq ?_
    ring
  · intro s hs
    have hs' : s ∈ Ioc 0 t := ⟨hs.1,hs.2.le⟩
    have hr : t-s ∈ Ioc 0 t := ⟨sub_pos.mpr hs.2,sub_le_self _ hs.1.le⟩
    refine (((hB (t-s) hr).adjoint_bound f).comp_right f e (P.X s)).mono ?_
    refine (mul_le_mul (hX _ hs') (mul_le_mul_of_nonneg_left hr.2 hM)
      (mul_nonneg hM hr.1.le) (by positivity)).trans_eq ?_
    ring

theorem bounded_comparison (e : HilbertBasis ι ℝ H) (f : HilbertBasis κ ℝ K)
    {t M L : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hA : ∀ s ∈ Ioc 0 t, HSBound e (A.R s) (M*s))
    (hB : ∀ s ∈ Ioc 0 t, HSBound f (B.R s) (M*s))
    (hX : ∀ s ∈ Ioc 0 t, ‖P.X s‖ ≤ L)
    (hY : ∀ s ∈ Ioc 0 t, ‖P.Y s‖ ≤ L) :
    HSBound e (P.X t - adjoint (P.Y t)) (2 * (L*M*t) * t) := by
  rw [← P.endpoints ht]
  refine hs_constant_endpoint e t (L*M*t) ht (by positivity) (P.through t)
    (P.leftError t) (P.rightError t) (P.through_continuous ht)
    (P.through_derivative t) ?_ ?_
  · intro s hs
    have hs' : s ∈ Ioc 0 t := ⟨hs.1,hs.2.le⟩
    have hr : t-s ∈ Ioc 0 t := ⟨sub_pos.mpr hs.2,sub_le_self _ hs.1.le⟩
    refine ((hA s hs').comp_left (adjoint (P.Y (t-s)))).mono ?_
    rw [LinearIsometryEquiv.norm_map,mul_assoc L M]
    exact mul_le_mul (hY _ hr) (mul_le_mul_of_nonneg_left hs.2.le hM) (mul_nonneg hM hs.1.le) hL
  · intro s hs
    have hs' : s ∈ Ioc 0 t := ⟨hs.1,hs.2.le⟩
    have hr : t-s ∈ Ioc 0 t := ⟨sub_pos.mpr hs.2,sub_le_self _ hs.1.le⟩
    refine (((hB (t-s) hr).adjoint_bound f).comp_right f e (P.X s)).mono ?_
    rw [mul_assoc L M]
    exact mul_le_mul (hX _ hs') (mul_le_mul_of_nonneg_left hr.2 hM) (mul_nonneg hM hr.1.le) hL

end GreenPair

namespace Approximation
variable (A : Approximation H)

def SymmetricSquare : Prop :=
  ∀ s : ℝ, 0 < s → ∀ r : ℝ, 0 < r → ∀ x y,
    ⟪A.L s x, A.U r y⟫_ℝ = ⟪A.U s x,A.L r y⟫_ℝ

def transposePair (hA : A.SymmetricSquare) : GreenPair A A where
  X := A.U
  Y := A.U
  continuous_X s h x := (A.derivative s h x).continuousAt
  continuous_Y s h x := (A.derivative s h x).continuousAt
  green _ _ _ _ _ _ := rfl
  second := hA

theorem transpose_bound (e : HilbertBasis ι ℝ H) (hsym : A.SymmetricSquare)
    {t M L : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hR : ∀ s ∈ Ioc 0 t, HSBound e (A.R s) (M*s))
    (hU : ∀ s ∈ Ioc 0 t, ‖A.U s‖ ≤ L) :
    HSBound e (A.U t - adjoint (A.U t)) (2*(L*M*t)*t) :=
  (A.transposePair hsym).bounded_comparison e e ht hM hL hR hR hU hU

end Approximation
#print axioms GreenPair.comparison
#print axioms Approximation.transpose_bound
end Knot036.ShortIndex
end
