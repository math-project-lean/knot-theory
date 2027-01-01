import KnotHolonomy.ContractRevision20261020.NativeLocalL2Limits
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! Actual compact test integrals of products converge under local L²
convergence of both SAME scalar functions. These are the precise products
appearing in the original fixed-chart Bianchi equation. The compact test,
the original Euclidean measure, and both limit functions remain fixed. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

section ScalarProducts
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Both factors vary in the genuine L² inner product. -/
theorem nativeL2Pairing_tendsto_both {ι : Type*} {l : Filter ι}
    (f g : ι → α → ℝ) (f₀ g₀ : α → ℝ)
    (hf : ∀ N, MemLp (f N) 2 μ) (hg : ∀ N, MemLp (g N) 2 μ)
    (hf₀ : MemLp f₀ 2 μ) (hg₀ : MemLp g₀ 2 μ)
    (hconvF : Tendsto (fun N => eLpNorm (f N-f₀) 2 μ) l (𝓝 0))
    (hconvG : Tendsto (fun N => eLpNorm (g N-g₀) 2 μ) l (𝓝 0)) :
    Tendsto (fun N => ∫ x, f N x * g N x ∂μ) l (𝓝 (∫ x, f₀ x * g₀ x ∂μ)) := by
  have hF := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f₀ hf₀).mpr hconvF
  have hG := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg g₀ hg₀).mpr hconvG
  have hpair := hF.inner (𝕜 := ℝ) hG
  simpa only [nativeL2Pairing_toLp_eq] using hpair

theorem nativeL2_boundedMultiplier_memLp
    (f test : α → ℝ) (hf : MemLp f 2 μ)
    (htest : AEStronglyMeasurable test μ)
    (B : ℝ) (hbound : ∀ᵐ x ∂μ, ‖test x‖ ≤ B) :
    MemLp (fun x => f x * test x) 2 μ := by
  apply hf.of_le_mul (c := B) (hf.aestronglyMeasurable.mul htest)
  filter_upwards [hbound] with x hx
  simp only [Pi.mul_apply, norm_mul]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hx (norm_nonneg (f x))

/-- The same fixed bounded test multiplier preserves actual L² limits. -/
theorem nativeL2_boundedMultiplier_tendsto {ι : Type*} {l : Filter ι}
    (f : ι → α → ℝ) (f₀ test : α → ℝ)
    (hf : ∀ N, MemLp (f N) 2 μ) (hf₀ : MemLp f₀ 2 μ)
    (htest : AEStronglyMeasurable test μ)
    (B : ℝ) (hbound : ∀ᵐ x ∂μ, ‖test x‖ ≤ B)
    (hconv : Tendsto (fun N => eLpNorm (f N-f₀) 2 μ) l (𝓝 0)) :
    Tendsto (fun N => eLpNorm
      ((fun x => f N x * test x)-(fun x => f₀ x * test x)) 2 μ) l (𝓝 0) := by
  have hupper : Tendsto (fun N => ENNReal.ofReal B * eLpNorm (f N-f₀) 2 μ) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hconv
      (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => bot_le)
  intro N
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (((hf N).aestronglyMeasurable.mul htest).sub (hf₀.aestronglyMeasurable.mul htest))
  filter_upwards [hbound] with x hx
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [← sub_mul, norm_mul]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hx (norm_nonneg (f N x-f₀ x))

end ScalarProducts

variable {n : ℕ}

/-- The product of two original locally L² coefficients has an integrable
pairing with an actual continuous compactly supported test. -/
theorem nativeLocalL2_product_test_integrable
    (U : Set (Model n)) (f g : Model n → ℝ)
    (hf : LocallyL2 U f) (hg : LocallyL2 U g)
    (C : Set (Model n)) (hC : IsCompact C) (hCU : C ⊆ U)
    (test : Model n → ℝ) (htest : ContinuousOn test C)
    (hsupport : ∀ x, x ∉ C → test x = 0) :
    Integrable (fun x => (f x*g x)*test x) := by
  have hfg : IntegrableOn (fun x => f x*g x) C volume := by
    change Integrable (f * g) (volume.restrict C)
    exact (hf C hC hCU).integrable_mul (hg C hC hCU)
  apply (hfg.mul_continuousOn htest hC).integrable_of_forall_notMem_eq_zero
  intro x hx
  rw [hsupport x hx, mul_zero]

/-- Actual compact nonlinear test integrals pass to the SAME two local
L² limits. In particular this applies to every finite coordinate product
of the original a and original F in distributional Bianchi. -/
theorem nativeLocalL2_product_test_tendsto {ι : Type*} {l : Filter ι}
    (U : Set (Model n)) (f g : ι → Model n → ℝ) (f₀ g₀ : Model n → ℝ)
    (hf : ∀ N, LocallyL2 U (f N)) (hg : ∀ N, LocallyL2 U (g N))
    (hf₀ : LocallyL2 U f₀) (hg₀ : LocallyL2 U g₀)
    (hconvF : ∀ C : Set (Model n), IsCompact C → C ⊆ U →
      Tendsto (fun N => eLpNorm (f N-f₀) 2 (volume.restrict C)) l (𝓝 0))
    (hconvG : ∀ C : Set (Model n), IsCompact C → C ⊆ U →
      Tendsto (fun N => eLpNorm (g N-g₀) 2 (volume.restrict C)) l (𝓝 0))
    (C : Set (Model n)) (hC : IsCompact C) (hCU : C ⊆ U)
    (test : Model n → ℝ) (htest : ContinuousOn test C)
    (hsupport : ∀ x, x ∉ C → test x = 0) :
    Tendsto (fun N => ∫ x, (f N x*g N x)*test x) l
      (𝓝 (∫ x, (f₀ x*g₀ x)*test x)) := by
  obtain ⟨B,hB⟩ := hC.exists_bound_of_continuousOn htest
  have htmeas : AEStronglyMeasurable test (volume.restrict C) :=
    htest.aestronglyMeasurable hC.measurableSet
  have htbound : ∀ᵐ x ∂volume.restrict C, ‖test x‖ ≤ B := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
    exact hB x hx
  have hgtest (N : ι) : MemLp (fun x => g N x*test x) 2 (volume.restrict C) :=
    nativeL2_boundedMultiplier_memLp (g N) test (hg N C hC hCU) htmeas B htbound
  have hg₀test : MemLp (fun x => g₀ x*test x) 2 (volume.restrict C) :=
    nativeL2_boundedMultiplier_memLp g₀ test (hg₀ C hC hCU) htmeas B htbound
  have hgtestconv := nativeL2_boundedMultiplier_tendsto
    g g₀ test (fun N => hg N C hC hCU) (hg₀ C hC hCU) htmeas B htbound (hconvG C hC hCU)
  have hpair := nativeL2Pairing_tendsto_both (μ := volume.restrict C)
    f (fun N x => g N x*test x) f₀ (fun x => g₀ x*test x)
    (fun N => hf N C hC hCU) hgtest (hf₀ C hC hCU) hg₀test (hconvF C hC hCU) hgtestconv
  have heq (a b : Model n → ℝ) :
      (∫ x in C, a x*(b x*test x)) = ∫ x, (a x*b x)*test x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hsupport x hx, mul_zero, mul_zero])]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by ring)
  simpa only [heq] using hpair

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
