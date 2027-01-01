import KnotHolonomy.ContractRevision20261020.NativeTensorScalarEnergy
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform estimates for the literal regularized norm pass to the
SAME physical intrinsic norm as the positive regularization vanishes.
The common Fatou argument applies to normal charts and cylindrical
slabs, and requires only the actual scalar norm's measurability. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeRegularizedNormLimit
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeCovariantCalculus

theorem actualRegularizedScalarNorm_tendsto (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => Real.sqrt ((1 / ((n : ℝ)+1))^2 + r^2) - 1 / ((n : ℝ)+1))
      atTop (𝓝 r) := by
  have hc : Continuous (fun epsilon : ℝ => Real.sqrt (epsilon^2+r^2)-epsilon) :=
    (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)).sub continuous_id
  have ht : Tendsto (fun epsilon : ℝ => Real.sqrt (epsilon^2+r^2)-epsilon) (𝓝 0) (𝓝 r) := by
    simpa [Real.sqrt_sq_eq_abs,abs_of_nonneg hr] using hc.tendsto 0
  exact ht.comp tendsto_one_div_add_atTop_nhds_zero_nat

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem actualRegularizedScalarNorm_eLpNorm_le_of_uniform
    (N : X → ℝ) (hN : AEStronglyMeasurable N μ) (hNn : ∀ x, 0 ≤ N x)
    (p C : ℝ≥0∞)
    (hbound : ∀ epsilon : ℝ, 0 < epsilon →
      eLpNorm (fun x => Real.sqrt (epsilon^2+(N x)^2)-epsilon) p μ ≤ C) :
    eLpNorm N p μ ≤ C := by
  let f : ℕ → X → ℝ := fun n x =>
    Real.sqrt ((1 / ((n : ℝ)+1))^2+(N x)^2)-1 / ((n : ℝ)+1)
  have hf : ∀ n, AEStronglyMeasurable (f n) μ := by
    intro n
    have hc : Continuous (fun r : ℝ => Real.sqrt ((1 / ((n : ℝ)+1))^2+r^2)-1 / ((n : ℝ)+1)) :=
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).sub continuous_const
    exact hc.comp_aestronglyMeasurable hN
  apply Lp.eLpNorm_le_of_ae_tendsto (u := (atTop : Filter ℕ)) (f := f)
    (Eventually.of_forall (fun n => hbound (1 / ((n : ℝ)+1)) (by positivity))) hf hN
  exact Eventually.of_forall (fun x => actualRegularizedScalarNorm_tendsto (N x) (hNn x))

/-- Integral-power form used by the original patch energy inequalities.
The same finite bound works before and after the regularization limit. -/
theorem actualRegularizedScalarNorm_lintegral_pow_le_of_uniform
    (N : X → ℝ) (hN : AEStronglyMeasurable N μ) (hNn : ∀ x, 0 ≤ N x)
    (k : ℕ) (C : ℝ≥0∞)
    (hbound : ∀ epsilon : ℝ, 0 < epsilon →
      (∫⁻ x, ‖Real.sqrt (epsilon^2+(N x)^2)-epsilon‖ₑ^k ∂μ) ≤ C) :
    (∫⁻ x, ‖N x‖ₑ^k ∂μ) ≤ C := by
  let f : ℕ → X → ℝ≥0∞ := fun n x =>
    ‖Real.sqrt ((1 / ((n : ℝ)+1))^2+(N x)^2)-1 / ((n : ℝ)+1)‖ₑ^k
  have hf : ∀ n, AEMeasurable (f n) μ := by
    intro n
    have hc : Continuous (fun r : ℝ => Real.sqrt ((1 / ((n : ℝ)+1))^2+r^2)-1 / ((n : ℝ)+1)) :=
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).sub continuous_const
    exact (hc.comp_aestronglyMeasurable hN).aemeasurable.enorm.pow_const k
  have hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (‖N x‖ₑ^k)) := by
    intro x
    exact ((ENNReal.continuous_pow k).tendsto (‖N x‖ₑ)).comp
      (actualRegularizedScalarNorm_tendsto (N x) (hNn x)).enorm
  calc
    _ = ∫⁻ x, atTop.liminf (fun n => f n x) ∂μ :=
      lintegral_congr_ae (Eventually.of_forall (fun x => (hlim x).liminf_eq.symm))
    _ ≤ atTop.liminf (fun n => ∫⁻ x, f n x ∂μ) := lintegral_liminf_le' hf
    _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall
      (fun n => hbound (1 / ((n : ℝ)+1)) (by positivity)))

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) {r : ℕ}
  (basis : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- Scalar intrinsic norm continuity follows from the actual all-rank
energy formula, without measurability of the preferred vector selector. -/
theorem actualAdjointTensorNorm_continuous {p : ℕ} :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor E p), SmoothTensor ASDAdjoint.AdjointModel T →
    Continuous (fun q => ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T q‖) := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro T hT
  have h := Real.continuous_sqrt.comp
    (nativeAdjointTensorEnergy_contMDiff E J g basis T hT).continuous
  convert h using 1
  funext q
  simp only [Function.comp_apply,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem actualTensorRegularizedNorm_eLpNorm_limit {p : ℕ}
    (μ : ASDGeometry.VolumeMeasure G) (q C : ℝ≥0∞) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor E p), SmoothTensor ASDAdjoint.AdjointModel T →
      (∀ epsilon : ℝ, 0 < epsilon →
        eLpNorm (nativeTensorRegularizedNorm E J g basis epsilon T) q μ ≤ C) →
      eLpNorm (fun x => ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T x‖) q μ ≤ C := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro T hT hbound
  exact actualRegularizedScalarNorm_eLpNorm_le_of_uniform μ _
    (actualAdjointTensorNorm_continuous E J g basis T hT).aestronglyMeasurable
    (fun _ => norm_nonneg _) q C hbound

theorem actualTensorRegularizedNorm_lintegral_pow_limit {p : ℕ}
    (μ : ASDGeometry.VolumeMeasure G) (k : ℕ) (C : ℝ≥0∞) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor E p), SmoothTensor ASDAdjoint.AdjointModel T →
      (∀ epsilon : ℝ, 0 < epsilon →
        (∫⁻ x, ‖nativeTensorRegularizedNorm E J g basis epsilon T x‖ₑ^k ∂μ) ≤ C) →
      (∫⁻ x, ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T x‖ₑ^k ∂μ) ≤ C := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro T hT hbound
  have h := actualRegularizedScalarNorm_lintegral_pow_le_of_uniform μ _
    (actualAdjointTensorNorm_continuous E J g basis T hT).aestronglyMeasurable
    (fun _ => norm_nonneg _) k C hbound
  simpa only [enorm_norm] using h

#print axioms actualRegularizedScalarNorm_tendsto
#print axioms actualRegularizedScalarNorm_lintegral_pow_le_of_uniform
#print axioms actualTensorRegularizedNorm_eLpNorm_limit
#print axioms actualTensorRegularizedNorm_lintegral_pow_limit

end KnotHolonomy.ContractRevision20261020.NativeRegularizedNormLimit
