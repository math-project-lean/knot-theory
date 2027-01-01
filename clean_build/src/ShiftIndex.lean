import HSPair
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Topology.Sequences

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1100000

open Set Function Filter Topology
open scoped Topology RealInnerProductSpace InnerProductSpace

namespace Knot036.Excision

private theorem invariant_eq_bot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Submodule ℝ H) [FiniteDimensional ℝ P]
    (U : H ≃ₗᵢ[ℝ] H) (hU : ∀ x ∈ P, U x ∈ P)
    (hWeak : ∀ x y : H, Tendsto (fun n : ℕ => ⟪((⇑U)^[n]) x,y⟫_ℝ) atTop (𝓝 0)) :
    P = ⊥ := by
  apply (Submodule.eq_bot_iff P).mpr
  intro x hx
  have hMem (n : ℕ) : ((⇑U)^[n]) x ∈ P := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hU _ ih
  let u (n : ℕ) : P := ⟨((⇑U)^[n]) x,hMem n⟩
  have hNorm (n : ℕ) : ‖u n‖ = ‖x‖ := by
    change ‖((⇑U)^[n]) x‖ = ‖x‖
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', U.norm_map, ih]
  have hBall (n : ℕ) : u n ∈ Metric.closedBall (0 : P) ‖x‖ := by
    simp only [Metric.mem_closedBall, dist_zero_right, hNorm, le_refl]
  letI : ProperSpace P := FiniteDimensional.proper ℝ P
  obtain ⟨z,_,φ,hφ,hLim⟩ := (isCompact_closedBall (0 : P) ‖x‖).tendsto_subseq hBall
  have hAmbient : Tendsto (fun n => (u (φ n) : H)) atTop (𝓝 (z : H)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hLim
  have hInner : Tendsto (fun n => ⟪(u (φ n) : H),(z : H)⟫_ℝ)
      atTop (𝓝 ⟪(z : H),(z : H)⟫_ℝ) :=
    hAmbient.inner tendsto_const_nhds
  have hZeroInner : Tendsto (fun n => ⟪(u (φ n) : H),(z : H)⟫_ℝ) atTop (𝓝 0) :=
    (hWeak x (z : H)).comp hφ.tendsto_atTop
  have hSq : ‖(z : H)‖ ^ 2 = 0 :=
    (real_inner_self_eq_norm_sq (z : H)).symm.trans (tendsto_nhds_unique hInner hZeroInner)
  have hZero : ‖z‖ = 0 := by
    change ‖(z : H)‖ = 0
    by_contra hz
    exact (mul_ne_zero hz hz) (by simpa only [pow_two] using hSq)
  have hNormLim : Tendsto (fun _ : ℕ => ‖x‖) atTop (𝓝 ‖z‖) := by
    simpa only [Function.comp_apply, hNorm] using hLim.norm
  exact norm_eq_zero.mp ((tendsto_nhds_unique tendsto_const_nhds hNormLim).trans hZero)

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem shift_bijective (D : X →L[ℝ] Y) (h : D.IsFredholm)
    (U : X ≃ₗᵢ[ℝ] X) (V : Y ≃ₗᵢ[ℝ] Y)
    (hd : ∀ x, D (U x) = V (D x))
    (hu : ∀ x y, Tendsto (fun n : ℕ => ⟪((⇑U)^[n]) x,y⟫_ℝ) atTop (𝓝 0))
    (hv : ∀ x y, Tendsto (fun n : ℕ => ⟪((⇑V)^[n]) x,y⟫_ℝ) atTop (𝓝 0)) :
    Function.Bijective D ∧ D.toLinearMap.index = 0 := by
  letI : FiniteDimensional ℝ D.ker := h.finite_ker
  have hKer : D.ker = ⊥ := invariant_eq_bot D.ker U (by
    intro x hx
    change D (U x) = 0
    rw [hd, show D x = 0 from hx, map_zero]) hu
  let R := D.range
  letI : CompleteSpace R := h.isClosed_range.completeSpace_coe
  letI : FiniteDimensional ℝ (Y ⧸ R) := h.finite_coker
  let E := R.quotientEquivOfIsCompl Rᗮ R.isCompl_orthogonal
  letI : FiniteDimensional ℝ Rᗮ :=
    FiniteDimensional.of_injective E.symm.toLinearMap E.symm.injective
  have hBack (y : Y) (hy : y ∈ R) : V.symm y ∈ R := by
    obtain ⟨x,hx⟩ := hy
    refine ⟨U.symm x, V.injective ?_⟩
    calc
      V (D (U.symm x)) = D (U (U.symm x)) := (hd (U.symm x)).symm
      _ = D x := congrArg D (U.apply_symm_apply x)
      _ = y := hx
      _ = V (V.symm y) := (V.apply_symm_apply y).symm
  have hPerp : Rᗮ = ⊥ := invariant_eq_bot Rᗮ V (by
    intro y hy
    apply (R.mem_orthogonal (V y)).mpr
    intro r hr
    calc
      ⟪r,V y⟫_ℝ = ⟪V (V.symm r),V y⟫_ℝ := by rw [V.apply_symm_apply]
      _ = ⟪V.symm r,y⟫_ℝ := V.inner_map_map _ _
      _ = 0 := (R.mem_orthogonal y).mp hy _ (hBack r hr)) hv
  have hRange : R = ⊤ := by
    simpa only [hPerp, sup_bot_eq] using R.isCompl_orthogonal.sup_eq_top
  have hBij : Function.Bijective D :=
    ⟨LinearMap.ker_eq_bot.mp hKer, LinearMap.range_eq_top.mp hRange⟩
  exact ⟨hBij,LinearMap.index_of_bijective hBij⟩

#print axioms shift_bijective

end Knot036.Excision
end
