import KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Local L² convergence passes the literal scalar test pairings used in the
original covariant weak derivative. These lemmas use the actual Euclidean
chart measure and actual test function, including its fixed compact support. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

section ScalarPairing
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem nativeL2Pairing_toLp_eq (f test : α → ℝ)
    (hf : MemLp f 2 μ) (htest : MemLp test 2 μ) :
    inner ℝ (hf.toLp f) (htest.toLp test) = ∫ x, f x * test x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, htest.coeFn_toLp] with x hfx htx
  simp only [Real.inner_apply, hfx, htx]

/-- The compact test pairing is the genuine continuous L² inner product. -/
theorem nativeL2Pairing_tendsto {ι : Type*} {l : Filter ι}
    (f : ι → α → ℝ) (limit test : α → ℝ)
    (hf : ∀ N, MemLp (f N) 2 μ) (hlimit : MemLp limit 2 μ)
    (htest : MemLp test 2 μ)
    (hconv : Tendsto (fun N => eLpNorm (f N - limit) 2 μ) l (𝓝 0)) :
    Tendsto (fun N => ∫ x, f N x * test x ∂μ) l
      (𝓝 (∫ x, limit x * test x ∂μ)) := by
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf limit hlimit).mpr hconv
  have hpair : Tendsto
      (fun N => inner ℝ ((hf N).toLp (f N)) (htest.toLp test)) l
      (𝓝 (inner ℝ (hlimit.toLp limit) (htest.toLp test))) :=
    hLp.inner tendsto_const_nhds
  simpa only [nativeL2Pairing_toLp_eq] using hpair

end ScalarPairing

variable {n : ℕ}

/-- Continuity only on the actual compact subset is sufficient; no values
outside that subset are used to establish the restricted L² class. -/
theorem nativeContinuousOn_compact_memLp (C : Set (Model n)) (hC : IsCompact C)
    (f : Model n → ℝ) (hf : ContinuousOn f C) :
    MemLp f 2 ((volume : Measure (Model n)).restrict C) := by
  letI : IsFiniteMeasure ((volume : Measure (Model n)).restrict C) :=
    isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hf
  apply MemLp.of_bound (hf.aestronglyMeasurable hC.measurableSet) B
  filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
  exact hB x hx

/-- Every original local L² coefficient has an integrable pairing with a
continuous function supported inside the same actual compact chart subset. -/
theorem nativeLocalL2_testPairing_integrable
    (U : Set (Model n)) (f : Model n → ℝ) (hf : LocallyL2 U f)
    (C : Set (Model n)) (hC : IsCompact C) (hCU : C ⊆ U)
    (test : Model n → ℝ) (htest : ContinuousOn test C)
    (hsupport : ∀ x, x ∉ C → test x = 0) :
    Integrable (fun x => f x * test x) := by
  letI : IsFiniteMeasure ((volume : Measure (Model n)).restrict C) :=
    isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  have hfC : IntegrableOn f C volume :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hf C hC hCU)
  apply (hfC.mul_continuousOn htest hC).integrable_of_forall_notMem_eq_zero
  intro x hx
  rw [hsupport x hx, mul_zero]

/-- Passing a test pairing to the limit requires precisely local L²
convergence on its original compact support. The test may be a native
connection/Christoffel coefficient times the actual smooth compact test. -/
theorem nativeLocalL2_testPairing_tendsto {ι : Type*} {l : Filter ι}
    (U : Set (Model n)) (f : ι → Model n → ℝ) (limit : Model n → ℝ)
    (hf : ∀ N, LocallyL2 U (f N)) (hlimit : LocallyL2 U limit)
    (hconv : ∀ C : Set (Model n), IsCompact C → C ⊆ U →
      Tendsto (fun N => eLpNorm (f N - limit) 2 (volume.restrict C)) l (𝓝 0))
    (C : Set (Model n)) (hC : IsCompact C) (hCU : C ⊆ U)
    (test : Model n → ℝ) (htest : ContinuousOn test C)
    (hsupport : ∀ x, x ∉ C → test x = 0) :
    Tendsto (fun N => ∫ x, f N x * test x) l
      (𝓝 (∫ x, limit x * test x)) := by
  have h := nativeL2Pairing_tendsto (μ := volume.restrict C) f limit test
    (fun N => hf N C hC hCU) (hlimit C hC hCU)
    (nativeContinuousOn_compact_memLp C hC test htest) (hconv C hC hCU)
  have heq (a : Model n → ℝ) :
      (∫ x in C, a x * test x) = ∫ x, a x * test x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hsupport x hx, mul_zero])
  simpa only [heq] using h

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
