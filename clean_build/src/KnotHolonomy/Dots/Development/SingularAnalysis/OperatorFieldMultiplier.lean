import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Genuine essentially bounded operator-field multiplication on Hilbert L2

The coefficient is an actual measurable field of bounded operators, with its
actual a.e. bound supplied explicitly. This supports both the proved Fourier
symbol fields and bounded simple-function connection coefficients. The adjoint
formula is proved from the actual L2 integral pairing.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open MeasureTheory

namespace KnotHolonomy.Dots.Development.SingularAnalysis.OperatorFieldMultiplier

variable {E F 𝕜 : Type*} [MeasurableSpace E] [RCLike 𝕜]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  (μ : Measure E) (g : E → (F →L[𝕜] F)) (hg : AEStronglyMeasurable g μ)
  (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖g x‖ ≤ C)

include hg hC in
/-- Membership follows from the actual pointwise operator bound, not a postulated L2 output. -/
theorem apply_memLp (u : Lp F 2 μ) : MemLp (fun x => g x (u x)) 2 μ := by
  have hs : AEStronglyMeasurable (fun x => g x (u x)) μ :=
    (ContinuousLinearMap.id 𝕜 (F →L[𝕜] F)).continuous₂.comp_aestronglyMeasurable₂ hg
      (Lp.aestronglyMeasurable u)
  apply MemLp.of_le_mul (Lp.memLp u) hs
  filter_upwards [hC] with x hx
  exact ((g x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

def applyLp (u : Lp F 2 μ) : Lp F 2 μ :=
  (apply_memLp μ g hg C hC u).toLp (fun x => g x (u x))

theorem applyLp_ae (u : Lp F 2 μ) : applyLp μ g hg C hC u =ᵐ[μ] (fun x => g x (u x)) :=
  (apply_memLp μ g hg C hC u).coeFn_toLp

theorem norm_applyLp_le (u : Lp F 2 μ) : ‖applyLp μ g hg C hC u‖ ≤ C * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [applyLp_ae μ g hg C hC u, hC] with x hu hx
  rw [hu]
  exact ((g x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- The literal measurable pointwise action, bundled only after its L2 bound is proved. -/
def clm : Lp F 2 μ →L[𝕜] Lp F 2 μ :=
  LinearMap.mkContinuous {
    toFun := applyLp μ g hg C hC
    map_add' u v := by
      apply Lp.ext
      filter_upwards [applyLp_ae μ g hg C hC (u + v), applyLp_ae μ g hg C hC u,
        applyLp_ae μ g hg C hC v, Lp.coeFn_add u v,
        Lp.coeFn_add (applyLp μ g hg C hC u) (applyLp μ g hg C hC v)] with x hs hu hv hp hq
      rw [hs, hp, hq]
      simp only [Pi.add_apply, hu, hv, map_add]
    map_smul' c u := by
      change applyLp μ g hg C hC (c • u) = c • applyLp μ g hg C hC u
      apply Lp.ext
      filter_upwards [applyLp_ae μ g hg C hC (c • u), applyLp_ae μ g hg C hC u,
        Lp.coeFn_smul c u, Lp.coeFn_smul c (applyLp μ g hg C hC u)] with x hs hu hp hq
      rw [hs, hp, hq]
      simp only [Pi.smul_apply, hu, map_smul] }
    C (norm_applyLp_le μ g hg C hC)

theorem clm_ae (u : Lp F 2 μ) : clm μ g hg C hC u =ᵐ[μ] (fun x => g x (u x)) :=
  applyLp_ae μ g hg C hC u

theorem norm_clm_le (hC0 : 0 ≤ C) : ‖clm μ g hg C hC‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC0 _

include hg in
theorem adjointField_measurable : AEStronglyMeasurable (fun x => (g x).adjoint) μ :=
  ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hg

include hC in
theorem adjointField_bound : ∀ᵐ x ∂μ, ‖(g x).adjoint‖ ≤ C := by
  filter_upwards [hC] with x hx
  rwa [ContinuousLinearMap.adjoint.norm_map]

/-- Actual L2 Hilbert adjoint equals the multiplier by the pointwise Hilbert adjoints. -/
theorem clm_adjoint :
    (clm μ g hg C hC).adjoint = clm μ (fun x => (g x).adjoint)
      (adjointField_measurable μ g hg) C (adjointField_bound μ g C hC) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left 𝕜
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [clm_ae μ g hg C hC v,
    clm_ae μ (fun x => (g x).adjoint) (adjointField_measurable μ g hg) C
      (adjointField_bound μ g C hC) u] with x hv hu
  rw [hv, hu]
  exact (ContinuousLinearMap.adjoint_inner_right (g x) (v x) (u x)).symm

end KnotHolonomy.Dots.Development.SingularAnalysis.OperatorFieldMultiplier
