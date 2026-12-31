import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakL6MorreyRepresentative
import KnotHolonomy.ProofExecution20261113.FourCoordinateLocalWeakL6Cutoff
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateLocalWeakL6MorreyCutoff

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open Filter
open scoped MeasureTheory
open scoped Topology
open scoped ContDiff
open scoped ENNReal
open scoped NNReal
open scoped Pointwise
open scoped BigOperators
open scoped BoundedContinuousFunction
open scoped InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 750000

run_cmd Lean.logInfo "B433_ACTUAL_LOCAL_CUTOFF_AND_MORREY_READY"

theorem original_local_weak_w16_cutoff_holder_representative :
    let μ : Measure E4 := volume;
      let LocWD := fun (O : Set E4) (i : Fin 4) (u v : E4 → ℝ) =>
        ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          Integrable (fun x : E4 => v x * φ x) μ ∧
          Integrable (fun x : E4 => u x * fderiv ℝ φ x (basis i)) μ ∧
          (∫ x : E4, v x * φ x ∂μ) = -(∫ x : E4, u x * fderiv ℝ φ x (basis i) ∂μ);
      ∀ (O : Set E4), IsOpen O →
      ∀ (χ : E4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
        ∃ Cχ : ℝ, 0 < Cχ ∧
      ∀ (u : E4 → ℝ) (g : Fin 4 → E4 → ℝ),
        MemLp u 6 (μ.restrict O) → (∀ i, MemLp (g i) 6 (μ.restrict O) ∧ LocWD O i u (g i)) →
        let v := fun x : E4 => χ x * u x;
        let h := fun (i : Fin 4) (x : E4) => χ x * g i x + fderiv ℝ χ x (basis i) * u x;
        let M := (eLpNorm u 6 (μ.restrict O)).toReal +
          ∑ i : Fin 4, (eLpNorm (g i) 6 (μ.restrict O)).toReal;
        ∃ w : E4 → ℝ, Continuous w ∧ w =ᵐ[μ] v ∧ Function.support w ⊆ tsupport χ ∧
          (∀ i, MemLp (h i) 6 μ ∧ Function.support (h i) ⊆ tsupport χ ∧ LocWD Set.univ i v (h i)) ∧
          (∀ x : E4, ‖w x‖ ≤ Cχ * M) ∧
          (∀ x y : E4, ‖w x - w y‖ ≤ Cχ * M * (dist x y) ^ (1 / 3 : ℝ)) ∧
          ∀ V : Set E4, MeasurableSet V → (∀ x ∈ V, χ x = 1) → w =ᵐ[μ.restrict V] u := by
  dsimp only
  intro O hO χ hχ hχCompact hχO
  obtain ⟨Ccut, hCcut, hCut⟩ :=
    FourCoordinateLocalWeakL6Cutoff.original_local_w16_real_cutoff_with_exact_derivative
      O hO χ hχ hχCompact hχO
  obtain ⟨Cmor, hCmor, hMorrey⟩ :=
    FourCoordinateWeakL6MorreyRepresentative.original_compact_weak_w16_holder_one_third_representative
  refine ⟨Cmor * Ccut, mul_pos hCmor hCcut, ?_⟩
  intro u g hu hg
  let μ : Measure E4 := volume
  let v := fun x : E4 => χ x * u x
  let h := fun (i : Fin 4) (x : E4) => χ x * g i x + fderiv ℝ χ x (basis i) * u x
  let M := (eLpNorm u 6 (μ.restrict O)).toReal +
    ∑ i : Fin 4, (eLpNorm (g i) 6 (μ.restrict O)).toReal
  let D := ∑ i : Fin 4, (eLpNorm (h i) 6 μ).toReal
  let N := (eLpNorm v 6 μ).toReal + D
  obtain ⟨hv, hvSupport, hh, hNorm⟩ := hCut u g hu hg
  have hTotal : N ≤ Ccut * M := hNorm
  have hDeriv : D ≤ Ccut * M :=
    (le_add_of_nonneg_left (ENNReal.toReal_nonneg : 0 ≤ (eLpNorm v 6 μ).toReal)).trans hTotal
  have hwTests (i : Fin 4) : MemLp (h i) 6 μ ∧ Function.support (h i) ⊆ tsupport χ ∧
      ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x : E4 => h i x * φ x) μ ∧
        Integrable (fun x : E4 => v x * fderiv ℝ φ x (basis i)) μ ∧
        (∫ x : E4, h i x * φ x ∂μ) = -(∫ x : E4, v x * fderiv ℝ φ x (basis i) ∂μ) := by
    obtain ⟨hi, hiSupport, hTest⟩ := hh i
    exact ⟨hi, hiSupport, fun φ hφ hφCompact => hTest φ hφ hφCompact (Set.subset_univ _)⟩
  obtain ⟨w, hwCont, hwCut, hwSupport, hwSup, hwHolder⟩ :=
    hMorrey (tsupport χ) v h hχCompact hv hvSupport hwTests
  refine ⟨w, hwCont, hwCut, hwSupport, hh, ?_, ?_, ?_⟩
  · intro x
    calc
      ‖w x‖ ≤ Cmor * N := hwSup x
      _ ≤ Cmor * (Ccut * M) := mul_le_mul_of_nonneg_left hTotal hCmor.le
      _ = (Cmor * Ccut) * M := (mul_assoc _ _ _).symm
  · intro x y
    have hd : 0 ≤ (dist x y) ^ (1 / 3 : ℝ) := Real.rpow_nonneg dist_nonneg _
    calc
      ‖w x - w y‖ ≤ Cmor * D * (dist x y) ^ (1 / 3 : ℝ) := hwHolder x y
      _ ≤ (Cmor * (Ccut * M)) * (dist x y) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDeriv hCmor.le) hd
      _ = (Cmor * Ccut) * M * (dist x y) ^ (1 / 3 : ℝ) := by rw [mul_assoc Cmor Ccut M]
  · intro V hV hPlateau
    have hwV : w =ᵐ[μ.restrict V] v := ae_restrict_of_ae hwCut
    filter_upwards [hwV, ae_restrict_mem hV] with x hx hxV
    calc
      w x = χ x * u x := hx
      _ = u x := by rw [hPlateau x hxV, one_mul]

end KnotHolonomy.ProofExecution20261113.FourCoordinateLocalWeakL6MorreyCutoff

run_cmd Lean.logInfo "B433_SOURCE_EOF"
