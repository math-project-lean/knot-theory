import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04VariationalIntegral
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
/-- Abstract perturbation estimate used only on chart trajectories; J solves
the true variational equation. Neither parameter differentiability nor a priori
Lipschitz dependence of the solution is an input. -/
theorem two_gronwall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (A : E → E →L[ℝ] E) (S : Set E) (M L T : ℝ) (hm : 0 < M)
    (hl : 0 ≤ L) (hT : 0 ≤ T) (hbound : ∀ x ∈ S, ∀ y ∈ S, ‖A x‖ ≤ M ∧
      ‖f y-f x‖ ≤ M*‖y-x‖ ∧ ‖f y-f x-A x (y-x)‖ ≤ L*‖y-x‖^2)
    (X Y : ℝ → E) (J : ℝ → E →L[ℝ] E) (z h : E) (hx0 : X 0 = z)
    (hy0 : Y 0 = z+h) (hj0 : J 0 = ContinuousLinearMap.id ℝ E)
    (HX : ∀ t ∈ Icc 0 T, HasDerivAt X (f (X t)) t ∧ X t ∈ S)
    (HY : ∀ t ∈ Icc 0 T, HasDerivAt Y (f (Y t)) t ∧ Y t ∈ S)
    (HJ : ∀ t ∈ Icc 0 T, HasDerivAt J ((A (X t)).comp (J t)) t) :
    ∀ t ∈ Icc 0 T, ‖Y t-X t-J t h‖ ≤
      (L * (Real.exp (M*T))^2 / M * (Real.exp (M*T)-1)) * ‖h‖^2 := by
  let D := fun t => Y t-X t
  let dD := fun t => f (Y t)-f (X t)
  have HD (t) (ht : t ∈ Icc 0 T) : HasDerivAt D (dD t) t := (HY t ht).1.sub (HX t ht).1
  have d0 : D 0 = h := by dsimp [D]; rw [hx0,hy0]; abel
  have apr (t) (ht : t ∈ Icc 0 T) : ‖D t‖ ≤ ‖h‖*Real.exp (M*T) := by
    have h1 := norm_le_gronwallBound_of_norm_deriv_right_le
      (fun x hx => (HD x hx).continuousAt.continuousWithinAt)
      (fun x (hx : x ∈ Ico 0 T) => (HD x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
      (show ‖D 0‖ ≤ ‖h‖ by rw [d0])
      (ε := 0) (K := M)
      (fun x hx => by
        have hxc : x ∈ Icc 0 T := ⟨hx.1,hx.2.le⟩
        simpa only [add_zero] using (hbound _ (HX _ hxc).2 _ (HY _ hxc).2).2.1) t ht
    rw [gronwallBound_of_K_ne_0 hm.ne'] at h1
    exact (by simpa using h1 : ‖D t‖ ≤ ‖h‖*Real.exp (M*t)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hm.le)) (norm_nonneg _))
  let R := fun t => D t-J t h
  let dR := fun t => dD t-A (X t) (J t h)
  have dR' (t) (ht : t ∈ Icc 0 T) : HasDerivAt R (dR t) t := by
    have hj : HasDerivAt (fun s => J s h) (A (X t) (J t h)) t := by
      simpa using (HJ t ht).clm_apply (hasDerivAt_const t h)
    exact (HD t ht).sub hj
  have R0 : R 0 = 0 := by simp [R,d0,hj0]
  let C := L * (‖h‖ * Real.exp (M*T))^2
  have C0 : 0 ≤ C := mul_nonneg hl (sq_nonneg _)
  have bnd (t) (ht : t ∈ Icc 0 T) : ‖dR t‖ ≤ M * ‖R t‖ + C := by
    have H := hbound _ (HX _ ht).2 _ (HY _ ht).2
    have iden : dR t = A (X t) (R t) + (dD t-A (X t) (D t)) := by
      dsimp [dR,R]; rw [map_sub]; abel
    rw [iden]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((A (X t)).le_opNorm _).trans (mul_le_mul_of_nonneg_right H.1 (norm_nonneg _))
    · exact H.2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (apr t ht) 2) hl)
  intro t ht
  have B := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun x hx => (dR' x hx).continuousAt.continuousWithinAt)
    (fun x (hx : x ∈ Ico 0 T) => (dR' x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
    (show ‖R 0‖ ≤ 0 by simp [R0])
    (fun x hx => bnd x ⟨hx.1,hx.2.le⟩) t ht
  rw [gronwallBound_of_K_ne_0 hm.ne'] at B
  calc
    _ ≤ C/M*(Real.exp (M*t)-1) := by simpa only [zero_mul,zero_add,sub_zero] using B
    _ ≤ C/M*(Real.exp (M*T)-1) := mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hm.le)) _) (div_nonneg C0 hm.le)
    _ = _ := by dsimp [C]; ring
#print axioms two_gronwall
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
