import KnotHolonomy.ProofExecution20261113.FiniteIndexMatrixIBP
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Set Function MeasureTheory Filter
open scoped BigOperators ContDiff ENNReal Classical
run_cmd do let e ← IO.getStderr; e.putStrLn "B47:BEGIN:NOT_PASS"; e.flush
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.LocalWeightedLpTests

universe u v

theorem compact_localWeightedVolume_lt_top {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hU : IsOpen U) (hρ : ContinuousOn ρ U)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKU : K ⊆ U) :
    (LocalWeightedMatrixIBP.localWeightedVolume U ρ) K < (⊤ : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (hρ.mono hKU)
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hbound : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict K,
      ENNReal.ofReal (ρ x) ≤ ENNReal.ofReal C := by
    filter_upwards [ae_restrict_mem hKm] with x hx
    exact ENNReal.ofReal_le_ofReal (hC ⟨x, hx, rfl⟩)
  rw [LocalWeightedMatrixIBP.localWeightedVolume, MeasureTheory.withDensity_apply _ hKm,
    Measure.restrict_restrict_of_subset hKU]
  calc
    (∫⁻ x, ENNReal.ofReal (ρ x) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict K)
        ≤ ∫⁻ _ : EuclideanSpace ℝ (Fin n), ENNReal.ofReal C ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict K :=
      lintegral_mono_ae hbound
    _ = ENNReal.ofReal C * (volume : Measure (EuclideanSpace ℝ (Fin n))) K := by simp
    _ < (⊤ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hK.measure_lt_top)

run_cmd do let e ← IO.getStderr; e.putStrLn "B47:COMPACT:NOT_PASS"; e.flush

theorem compact_test_memLp {ι : Type u} [Fintype ι] {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hU : IsOpen U) (hρ : ContinuousOn ρ U)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    MemLp ψ (2 : ℝ≥0∞) (LocalWeightedMatrixIBP.localWeightedVolume U ρ) := by
  let μ := LocalWeightedMatrixIBP.localWeightedVolume U ρ
  have hfinite : μ (tsupport ψ) < (⊤ : ℝ≥0∞) :=
    compact_localWeightedVolume_lt_top U ρ hU hρ (tsupport ψ) hc hs
  letI : IsFiniteMeasure (μ.restrict (tsupport ψ)) := isFiniteMeasure_restrict.mpr hfinite.ne
  have hm : MeasurableSet (tsupport ψ) := (isClosed_tsupport ψ).measurableSet
  have hlp : MemLp ψ (2 : ℝ≥0∞) (μ.restrict (tsupport ψ)) :=
    hψ.continuous.memLp_of_hasCompactSupport hc
  have hi : (tsupport ψ).indicator ψ = ψ := by
    funext x
    by_cases hx : x ∈ tsupport ψ
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  have := (memLp_indicator_iff_restrict hm).2 hlp
  simpa only [hi] using this

run_cmd do let e ← IO.getStderr; e.putStrLn "B47:TEST:NOT_PASS"; e.flush

theorem localAdjoint_memLp {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → EuclideanSpace ℝ (Fin n) → Matrix κ ι ℝ)
    (B : EuclideanSpace ℝ (Fin n) → Matrix κ ι ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ κ)
    (hU : IsOpen U) (hρ : ContDiffOn ℝ ∞ ρ U) (hpos : ∀ x ∈ U, 0 < ρ x)
    (hA : ∀ j a b, ContDiffOn ℝ ∞ (fun x => A j x a b) U)
    (hB : ∀ a b, ContDiffOn ℝ ∞ (fun x => B x a b) U)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    MemLp (FiniteIndexMatrixIBP.localAdjoint U ρ A B ψ) (2 : ℝ≥0∞)
      (LocalWeightedMatrixIBP.localWeightedVolume U ρ) := by
  have hf : ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) => (0 : EuclideanSpace ℝ ι)) U :=
    contDiffOn_const
  obtain ⟨hd, hdc, hds, _⟩ := FiniteIndexMatrixIBP.local_weighted_matrix_ibp U ρ A B
    (fun _ => (0 : EuclideanSpace ℝ ι)) ψ hU hρ hpos hA hB hf hψ hc hs
  exact compact_test_memLp U ρ hU hρ.continuousOn _ hd hdc (hds.trans hs)

run_cmd do let e ← IO.getStderr; e.putStrLn "B47:ADJOINT:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.LocalWeightedLpTests
run_cmd do let e ← IO.getStderr; e.putStrLn "B47:SOURCE_EOF:NOT_PASS"; e.flush
