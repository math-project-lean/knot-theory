import FrameIndex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Countable

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 620000

open Filter Topology Set ContinuousLinearMap
open scoped RealInnerProductSpace InnerProductSpace

namespace Knot036.ShortIndex

variable {ι H Z : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

theorem frame_countable (e : HilbertBasis ι ℝ H) (j : H →ₗᵢ[ℝ] Z)
    (V : ℝ → Z →L[ℝ] H) {T M : ℝ} (hT : 0 < T)
    (hs : ∀ t ∈ Ioc 0 T, HSBound e (adjoint (V t)) (M / t))
    (hw : ∀ z x, Tendsto (fun t => ⟪V t z, x⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪z, j x⟫_ℝ)) :
    Countable ι := by
  let a (n : ℕ) : ℝ := T / ((n + 1 : ℕ) : ℝ)
  have ha (n : ℕ) : a n ∈ Ioc 0 T := by
    have hone : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hp := zero_lt_one.trans_le hone
    have hmul : T ≤ T * ((n + 1 : ℕ) : ℝ) := by
      simpa only [Function.comp_def,mul_one] using mul_le_mul_of_nonneg_left hone hT.le
    exact ⟨div_pos hT hp, (div_le_iff₀ hp).mpr hmul⟩
  have haLimit : Tendsto a atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨(tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1),
      Eventually.of_forall (fun n => (ha n).1)⟩
  let A (n : ℕ) : Set ι := Function.support (fun i => ‖adjoint (V (a n)) (e i)‖ ^ 2)
  have hA (n : ℕ) : (A n).Countable := (hs (a n) (ha n)).2.1.countable_support
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion hA).mono
  intro i _
  by_contra hi
  have hZero (n : ℕ) : ⟪V (a n) (j (e i)), e i⟫_ℝ = 0 := by
    have hnot : i ∉ A n := fun hn => hi (Set.mem_iUnion.mpr ⟨n, hn⟩)
    have hsq : ‖adjoint (V (a n)) (e i)‖ ^ 2 = 0 := not_ne_iff.mp hnot
    have hcol : adjoint (V (a n)) (e i) = 0 := by
      by_contra hn
      exact (ne_of_gt (pow_pos (norm_pos_iff.mpr hn) 2)) hsq
    rw [← adjoint_inner_right, hcol, inner_zero_right]
  have hSelf : ⟪j (e i), j (e i)⟫_ℝ = 1 := by
    rw [j.inner_map_map, real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one i, one_pow]
  have hOne : Tendsto (fun n => ⟪V (a n) (j (e i)), e i⟫_ℝ) atTop (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def,Function.comp_apply, hSelf] using (hw (j (e i)) (e i)).comp haLimit
  have hConst : Tendsto (fun n => ⟪V (a n) (j (e i)), e i⟫_ℝ) atTop (𝓝 (0 : ℝ)) := by
    rw [show (fun n => ⟪V (a n) (j (e i)), e i⟫_ℝ) = (fun _ => 0) from funext hZero]
    exact tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique hConst hOne)

#print axioms frame_countable

end Knot036.ShortIndex
end
