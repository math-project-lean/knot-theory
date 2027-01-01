import ScaleBounds
import HSOperator

/-! Index of D from approximate kernels. Only the Hilbert–Schmidt
masses of the original two families enter the conclusion. The transpose
need not have a separately checked initial value. -/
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
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {I : Type*} {l : Filter I} {t : I → ℝ} {T M : ℝ}

def mass (e : HilbertBasis ι ℝ H) (L : H →L[ℝ] K) : ℝ :=
  ∑' i, ‖L (e i)‖ ^ 2

namespace Bounds
variable {A : Approximation H} {e : HilbertBasis ι ℝ H} (hA : Bounds A e T M)
include hA

theorem adjoint_strong (ht : ∀ i, t i ∈ Ioc 0 T) (hlim : Tendsto t l (𝓝 0)) (x : H) :
    Tendsto (fun i => adjoint (A.U (t i)) x) l (𝓝 x) := by
  have hs : Tendsto (fun i => (A.U (t i) - adjoint (A.U (t i))) x) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hr : Tendsto (fun i => 2*(M*M*t i)*t i*‖x‖) l (𝓝 0) := by
      simpa only [mul_zero,zero_mul] using
        (((hlim.const_mul (M*M)).const_mul 2).mul hlim).mul_const ‖x‖
    refine squeeze_zero (fun i => norm_nonneg _) ?_ hr
    intro i
    exact ((A.U (t i) - adjoint (A.U (t i))).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hA.skew (ht i)).opNorm (norm_nonneg _))
  simpa only [sub_apply, sub_sub_cancel, sub_zero] using (hA.strong ht hlim x).sub hs

theorem adjoint_square (ht : ∀ i, t i ∈ Ioc 0 T) (hlim : Tendsto t l (𝓝 0)) (x : H) :
    Tendsto (fun i => adjoint (A.U (t i)) (adjoint (A.U (t i)) x)) l (𝓝 x) :=
  square_convergence (fun i => adjoint (A.U (t i)))
    (fun i => (LinearIsometryEquiv.norm_map _ _).trans_le (hA.norm _ (ht i)))
    (hA.adjoint_strong ht hlim) x

theorem square_error_limit (ht : ∀ i, t i ∈ Ioc 0 T) (hlim : Tendsto t l (𝓝 0)) :
    Tendsto (fun i => tr e ((A.U (t i)).comp (A.U (t i))) - mass e (A.U (t i))) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hr := hlim.const_mul (2*M^3)
  rw [mul_zero] at hr
  refine squeeze_zero (fun i => norm_nonneg _) ?_ hr
  intro i
  rw [Real.norm_eq_abs]
  have hp := (ht i).1
  exact ((hA.size _ (ht i)).square_error (hA.skew (ht i))).trans_eq (by field_simp)

end Bounds

theorem approximate_index
    (J : W →L[ℝ] H) (hJ : Function.Injective J)
    (D : W →L[ℝ] K) (hD : D.IsFredholm)
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis κ ℝ K)
    {A : Approximation H} {B : Approximation K} (P : GreenPair A B)
    (hA : Bounds A e T M) (hB : Bounds B f T M) (hP : CrossBounds P e T M)
    (A₀ : ℝ → H →L[ℝ] W)
    (hU : ∀ s ∈ Ioc 0 T, J.comp (A₀ s) = A.U s)
    (hX : ∀ s ∈ Ioc 0 T, D.comp (A₀ s) = P.X s)
    (hdual : ∀ s ∈ Ioc 0 T, ∀ w y, ⟪D w, B.U s y⟫_ℝ = ⟪J w, P.Y s y⟫_ℝ)
    (ht : ∀ i, t i ∈ Ioc 0 T) (hlim : Tendsto t l (𝓝 0)) :
    Tendsto (fun i => mass e (A.U (t i)) - mass f (B.U (t i))) l (𝓝 (D.index : ℝ)) := by
  let C := fun i => P.X (t i) - adjoint (P.Y (t i))
  have he (i : I) (w : W) : D (A₀ (t i) (J w)) =
      adjoint (B.U (t i)) (D w) + C i (J w) := by
    have hE : adjoint (B.U (t i)) (D w) = adjoint (P.Y (t i)) (J w) := by
      apply ext_inner_right ℝ
      intro y
      rw [adjoint_inner_left, adjoint_inner_left]
      exact hdual _ (ht i) w y
    change (D.comp (A₀ (t i))) (J w) = _
    rw [hX _ (ht i),hE]
    unfold C
    rw [sub_apply,add_sub_cancel]
  have hs (i : I) : J.comp (A₀ (t i)) = A.U (t i) := hU _ (ht i)
  have hi := short_time_index J hJ D hD e f (fun i => A₀ (t i))
    (fun i => adjoint (B.U (t i))) C (fun i => M / t i) (fun i => M / t i)
    (fun i => 4 * (M*M*t i) * Real.sqrt (t i))
    (by intro i; rw [hs]; exact hA.size _ (ht i))
    (fun i => (hB.size _ (ht i)).adjoint_bound f)
    (by intro i; rw [hX _ (ht i)]; exact hP.finite _ (ht i))
    (fun i => P.small_cross e f hA hB hP (ht i))
    he (rate_limit M ht hlim)
    (by
      intro x
      refine (hA.square ht hlim x).congr' (Eventually.of_forall fun i => ?_)
      change A.U (t i) (A.U (t i) x) =
        (J.comp (A₀ (t i))) ((J.comp (A₀ (t i))) x)
      rw [hs])
    (hB.adjoint_square ht hlim)
  have h := (hi.sub (hA.square_error_limit ht hlim)).add (hB.square_error_limit ht hlim)
  rw [sub_zero, add_zero] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  simp only [hs,trace_adjoint_sq]
  ring

#print axioms Bounds.adjoint_strong
#print axioms Bounds.square_error_limit
#print axioms approximate_index
end Knot036.ShortIndex
end
