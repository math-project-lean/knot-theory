import FormFace036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open Set
open MeasureTheory
open scoped ContDiff
open Knot036.Chart

private theorem prism_hi {E : Type*} [NormedAddCommGroup E] (g : ℝ → E) (hg : Continuous g) :
    IntegrableOn g (Set.Icc (0:ℝ) 1) := hg.integrableOn_Icc

private theorem move_alt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E →ₗ[ℝ] F) (hf : Continuous f) (g : ℝ → E) (hg : Continuous g) :
    f (∫ t in Icc (0 : ℝ) 1, g t) = ∫ t in Icc (0 : ℝ) 1, f (g t) :=
  ((show E →L[ℝ] F from ⟨f,hf⟩).integral_comp_comm (prism_hi g hg)).symm

theorem prism_integral {k : ℕ} (a : Plane × ℝ → PE k)
    (ha : ContDiff ℝ ∞ a) (x : Plane) :
    extDeriv (fun y => ∫ t in Set.Icc (0 : ℝ) 1, a (y, t)) x =
      ∫ t in Set.Icc (0 : ℝ) 1, extDeriv (fun y : Plane => a (y, t)) x := by
  let inl := ContinuousLinearMap.inl ℝ Plane ℝ
  let d (t : ℝ) : Plane →L[ℝ] PE k := fderiv ℝ a (x, t) ∘SL inl
  let alt := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ Plane ℂ
  have ha₁ : ContDiff ℝ 1 (Function.uncurry (Function.curry a)) := by
    change ContDiff ℝ 1 a
    exact ha.of_le (by simp)
  have hIntegral :
      fderiv ℝ (fun y => ∫ t in Icc (0 : ℝ) 1, a (y, t)) x =
        ∫ t in Icc (0 : ℝ) 1, d t :=
    (hasFDerivAt_integral_Icc_of_contDiff (Function.curry a) ha₁ x).fderiv
  have hSlice (t : ℝ) : fderiv ℝ (fun y : Plane => a (y, t)) x = d t := by
    have hLine : HasFDerivAt (fun y : Plane => (y, t)) inl x := by
      convert (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x) using 1 <;>
        ext y <;> rfl
    exact ((ha.differentiable (by simp) (x, t)).hasFDerivAt.comp x hLine).fderiv
  have hD : Continuous (fderiv ℝ a) := ha.continuous_fderiv (by simp)
  have hTime : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
  let pre := (ContinuousLinearMap.compL ℝ Plane (Plane × ℝ) (PE k)).flip inl
  have hd : Continuous d := pre.continuous.comp (hD.comp hTime)

  change alt (fderiv ℝ (fun y => ∫ t in Icc (0 : ℝ) 1, a (y, t)) x) =
    ∫ t in Icc (0 : ℝ) 1, alt (fderiv ℝ (fun y : Plane => a (y, t)) x)
  rw [hIntegral]
  calc
    _ = ∫ t in Icc (0 : ℝ) 1, alt (d t) := move_alt alt.toLinearMap alt.continuous d hd
    _ = _ := setIntegral_congr_fun measurableSet_Icc (fun t _ => congrArg alt (hSlice t).symm)

#print axioms prism_integral

end Knot036.Tail
end
