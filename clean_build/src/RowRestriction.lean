import FrameEmbedding
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 900000
set_option maxRecDepth 7600

open MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace Knot036.Chart

variable {X E H V : Type*} [MeasurableSpace X]
  [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem row_restriction (μ : Measure X) (u : E →ₗ[ℝ] H) (f : E → X → V)
    (hd : DenseRange u)
    (ha : ∀ s t : E, ∀ c : ℝ, ∀ z, f (s + c • t) z = f s z + c • f t z)
    (hm : ∀ s, AEStronglyMeasurable (f s) μ)
    (hi : ∀ s, Integrable (fun z => ‖f s z‖ ^ 2) μ)
    (hb : ∀ s, (∫ z, ‖f s z‖ ^ 2 ∂μ) ≤ ‖u s‖ ^ 2) :
    ∃ R : H →L[ℝ] Lp V 2 μ, ‖R‖ ≤ 1 ∧
      (∀ s, (R (u s) : X → V) =ᵐ[μ] f s) ∧
      (∀ s (w : Lp V 2 μ), inner ℝ (u s) (R.adjoint w) =
        ∫ z, inner ℝ (f s z) (w z) ∂μ) := by
  have hLp (s : E) : MemLp (f s) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (hm s)).mpr (hi s)
  let G (s : E) : Lp V 2 μ := (hLp s).toLp (f s)
  have hG (s : E) : (G s : X → V) =ᵐ[μ] f s := (hLp s).coeFn_toLp
  have hZero (z : X) : f 0 z = 0 := by
    have h : f 0 z = f 0 z + f 0 z := by
      simpa only [one_smul, zero_add] using ha 0 0 1 z
    exact (add_left_cancel ((add_zero (f 0 z)).trans h)).symm
  let a : E →ₗ[ℝ] Lp V 2 μ := {
    toFun := G
    map_add' := by
      intro s t
      apply Lp.ext
      filter_upwards [hG (s + t), hG s, hG t, Lp.coeFn_add (G s) (G t)] with z hst hs ht he
      change (G (s + t)) z = (G s + G t) z
      rw [hst, he]
      simpa only [Pi.add_apply, hs, ht, one_smul] using ha s t 1 z
    map_smul' := by
      intro c t
      change G (c • t) = c • G t
      apply Lp.ext
      filter_upwards [hG (c • t), hG t, Lp.coeFn_smul c (G t)] with z hct ht he
      rw [hct, he]
      simpa only [Pi.smul_apply, ht, zero_add, hZero] using ha 0 t c z }
  have hNorm (s : E) : ‖a s‖ ≤ (1 : ℝ) * ‖u s‖ := by
    have hIntegral : ‖G s‖ ^ 2 = ∫ z, ‖f s z‖ ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq (G s), L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hG s] with z h
      rw [h, real_inner_self_eq_norm_sq]
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact hIntegral.trans_le (hb s)
  let R := a.extendOfNorm u
  have hOnCore (s : E) : R (u s) = a s :=
    LinearMap.extendOfNorm_eq (f := a) (e := u) hd ⟨1, hNorm⟩ s
  have hRep (s : E) : (R (u s) : X → V) =ᵐ[μ] f s := by
    rw [hOnCore s]
    exact hG s
  refine ⟨R, LinearMap.opNorm_extendOfNorm_le (f := a) (e := u) hd zero_le_one hNorm, hRep, ?_⟩
  intro s w
  calc
    _ = inner ℝ (R (u s)) w := ContinuousLinearMap.adjoint_inner_right R (u s) w
    _ = ∫ z, inner ℝ ((R (u s)) z) (w z) ∂μ := L2.inner_def (R (u s)) w
    _ = _ := integral_congr_ae ((hRep s).mono fun z hz => congrArg (fun y => inner ℝ y (w z)) hz)

#print axioms row_restriction

end Knot036.Chart
end
