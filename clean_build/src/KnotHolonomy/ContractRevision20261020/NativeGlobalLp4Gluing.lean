import KnotHolonomy.ContractRevision20261020.NativeCountableSobolevGluing
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! The countable actual-patch energy estimate applied to the SAME two
original tensor coefficient functions.  The zeroth and first L2 energies
are not replaced by new functions or by a global energy repeated once per
patch.  Geometric patch estimates and their finite overlap remain explicit
inputs to this integration consumer. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped ENNReal Topology
namespace KnotHolonomy.ContractRevision20261020.NativeGlobalLp4Gluing
open NativeCountableSobolevGluing

variable {X A B : Type*} [MeasurableSpace X]
  [NormedAddCommGroup A] [NormedAddCommGroup B]
  (μ : Measure X)

theorem nativeTwoJetEnergy_lintegral_lt_top
    (a : X → A) (da : X → B) (ha : MemLp a 2 μ) (hda : MemLp da 2 μ) :
    (∫⁻ x, ‖a x‖ₑ^2 + ‖da x‖ₑ^2 ∂μ) < ⊤ := by
  have ha2 : (∫⁻ x, ‖a x‖ₑ^(2 : ℕ) ∂μ) < ⊤ := by
    simpa using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) ha.eLpNorm_lt_top
  have hda2 : (∫⁻ x, ‖da x‖ₑ^(2 : ℕ) ∂μ) < ⊤ := by
    simpa using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hda.eLpNorm_lt_top
  rw [lintegral_add_left' (ha.aestronglyMeasurable.enorm.pow_const 2)]
  exact ENNReal.add_lt_top.mpr ⟨ha2,hda2⟩

theorem nativeMemLp4_of_countable_local_energy
    (a : X → A) (da : X → B) (ha : MemLp a 2 μ) (hda : MemLp da 2 μ)
    (U V : ℕ → Set X) (hU : ∀ n, MeasurableSet (U n))
    (hV : ∀ n, MeasurableSet (V n)) (hcover : ∀ x, ∃ n, x ∈ U n)
    (C M : ℝ≥0∞) (hC : C < ⊤) (hM : M < ⊤)
    (hoverlap : ∀ᵐ x ∂μ, (∑' n, (V n).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤ M)
    (hlocal : ∀ n, (∫⁻ x in U n, ‖a x‖ₑ^4 ∂μ) ≤
      C * (∫⁻ x in V n, ‖a x‖ₑ^2 + ‖da x‖ₑ^2 ∂μ)^2) :
    MemLp a 4 μ := by
  have hfinite : (∫⁻ x, ‖a x‖ₑ^(4 : ℕ) ∂μ) < ⊤ :=
    nativeGlobalIntegral_finite_of_local_quadratic μ U V hU hV hcover
      (fun x => ‖a x‖ₑ^4) (fun x => ‖a x‖ₑ^2 + ‖da x‖ₑ^2)
      (ha.aestronglyMeasurable.enorm.pow_const 4)
      ((ha.aestronglyMeasurable.enorm.pow_const 2).add
        (hda.aestronglyMeasurable.enorm.pow_const 2))
      C M hC hM (nativeTwoJetEnergy_lintegral_lt_top μ a da ha hda) hoverlap hlocal
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (p := (4 : ℝ≥0∞)) (by norm_num) (by norm_num) ha.aestronglyMeasurable).mpr
  simpa using hfinite

end KnotHolonomy.ContractRevision20261020.NativeGlobalLp4Gluing
