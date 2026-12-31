import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CliffordRecovery
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCliffordRecovery

open private modelRows from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

noncomputable section
open Set Function MeasureTheory ContinuousLinearMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CliffordRecovery
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCliffordRecovery
open scoped Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCliffordProducts

/-- Measurability of the actual scalar and self-dual cutoff rows supplies every
bilinear product with the same native covector and source zero row. No
measurability hypothesis is added on the covector or orientation. -/
theorem the_same_native_cutoff_rows_supply_all_their_bilinear_products
    {P Z : Type*} [MeasurableSpace P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (μ : Measure P) (sign : P → ℝ) (ξ : P → Fin 4 → ℝ)
    (b : P → NativeValue 1) (y : P → NativeRows)
    (hb : AEStronglyMeasurable b μ) (hy : AEStronglyMeasurable y μ)
    (hRows : y =ᵐ[μ] fun p => modelRows (sign p) (ξ p) (b p))
    (T : EuclideanSpace ℝ (Fin 4) →L[ℝ] NativeValue 1 →L[ℝ] Z) :
    AEStronglyMeasurable (fun p => T (WithLp.toLp 2 (ξ p)) (b p)) μ := by
  apply the_same_measurable_reconstruction_supplies_all_bilinear_products μ
    nativeDirectionRecovery (fun p => WithLp.toLp 2 (ξ p)) b y hb hy ?_ T
  filter_upwards [hRows] with p hp
  rw [hp]
  exact the_same_native_cutoff_rows_recover_their_direction_without_orientation_measurability
    (sign p) (ξ p) (b p)

/-- The exact covector tensor source-row coefficient, with the derivative
slot first, in the original full ordered rank-two coordinate space. -/
def nativeFirstJetProduct : EuclideanSpace ℝ (Fin 4) →L[ℝ]
    NativeValue 1 →L[ℝ] NativeValue 2 :=
  (LinearMap.mk₂ ℝ
    (fun ξ b => (WithLp.toLp 2 fun idx =>
      ξ.ofLp (idx.1 (0 : Fin 2)) * b.ofLp (![idx.1 (1 : Fin 2)],idx.2) : NativeValue 2))
    (by
      intro ξ η b
      apply PiLp.ext
      intro idx
      simp only [PiLp.toLp_apply, WithLp.ofLp_add, Pi.add_apply, PiLp.add_apply, add_mul])
    (by
      intro a ξ b
      apply PiLp.ext
      intro idx
      simp only [PiLp.toLp_apply, WithLp.ofLp_smul, Pi.smul_apply, PiLp.smul_apply,
        smul_eq_mul, mul_assoc])
    (by
      intro ξ b d
      apply PiLp.ext
      intro idx
      simp only [PiLp.toLp_apply, WithLp.ofLp_add, Pi.add_apply, PiLp.add_apply, mul_add])
    (by
      intro a ξ b
      apply PiLp.ext
      intro idx
      simp only [PiLp.toLp_apply, WithLp.ofLp_smul, Pi.smul_apply, PiLp.smul_apply,
        smul_eq_mul, mul_left_comm])).toContinuousBilinearMap

theorem the_same_native_cutoff_rows_supply_the_actual_first_jet_product_measurability
    {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (sign : P → ℝ) (ξ : P → Fin 4 → ℝ)
    (b : P → NativeValue 1) (y : P → NativeRows)
    (hb : AEStronglyMeasurable b μ) (hy : AEStronglyMeasurable y μ)
    (hRows : y =ᵐ[μ] fun p => modelRows (sign p) (ξ p) (b p)) :
    AEStronglyMeasurable (fun p => (WithLp.toLp 2 fun idx =>
      ξ p (idx.1 (0 : Fin 2)) * (b p).ofLp (![idx.1 (1 : Fin 2)],idx.2) : NativeValue 2)) μ := by
  exact the_same_native_cutoff_rows_supply_all_their_bilinear_products μ sign ξ b y
    hb hy hRows nativeFirstJetProduct

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCliffordProducts
