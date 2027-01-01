import KnotHolonomy.ContractRevision20261029.L1TailPrimitiveWeak
import Mathlib.MeasureTheory.Function.L2Space

/-! A genuine L2 function with an L1 weak time derivative has the
negative tail integral as its unique half-line representative. The
constant is removed using L2 and the infinite measure of the tail,
not by assuming a boundary value or a vanishing source projection. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal

namespace KnotHolonomy.ContractRevision20261029.HalfLineWeakL2Tail
open WeakDerivativeZeroHalfLine L1TailPrimitiveWeak

private theorem volume_infinite_of_mem_atTop (s : Set ℝ) (hs : s ∈ atTop) : volume s = ⊤ := by
  obtain ⟨b,hb⟩ := mem_atTop_sets.mp hs
  apply top_unique
  calc
    ⊤ = volume (Ici b) := by simp
    _ ≤ volume s := measure_mono hb

/-- Weak L2/L1 input suffices to identify the actual tail representative.
The original half-line boundary is arbitrary and no trace value is an input. -/
theorem weakL2_eq_negativeTail_ae
    (a : ℝ) (e q : ℝ → ℝ) (he : MemLp e 2 volume) (hq : Integrable q)
    (hweak : ∀ phi : ℝ → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ Ioi a → (∫ t, e t * deriv phi t) = -(∫ t, q t * phi t)) :
    ∀ᵐ t, a < t → e t = negativeTailPrimitive q t := by
  let R := negativeTailPrimitive q
  have hR : Continuous R := negativeTailPrimitive_continuous q hq
  have hloc : LocallyIntegrable (fun t => e t-R t) :=
    (he.locallyIntegrable (by norm_num)).sub hR.locallyIntegrable
  have hzero : ∀ phi : ℝ → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ Ioi a → (∫ t, (e t-R t) * deriv phi t) = 0 := by
    intro phi hphi hpc hpt
    have hparts := negativeTailPrimitive_weak_derivative q hq phi hphi hpc
    have hpm : MemLp (deriv phi) 2 volume :=
      (hphi.continuous_deriv (by simp)).memLp_of_hasCompactSupport hpc.deriv
    have hep : Integrable (fun t => e t * deriv phi t) := he.integrable_mul hpm
    simp_rw [sub_mul]
    rw [integral_sub hep hparts.1,hweak phi hphi hpc hpt,hparts.2.2,sub_self]
  obtain ⟨C,hC⟩ := locallyIntegrable_ae_eq_const_of_weak_deriv_zero_Ioi a
    (fun t => e t-R t) hloc hzero
  have hEq : e =ᵐ[volume.restrict (Ioi a)] fun t => C+R t := by
    change ∀ᵐ t ∂volume.restrict (Ioi a), e t = C+R t
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hC] with t ht hta
    have h := ht hta
    linarith
  have hm : MemLp (fun t => C+R t) 2 (volume.restrict (Ioi a)) :=
    (memLp_congr_ae hEq).mp (he.restrict (Ioi a))
  have hsquare : IntegrableOn (fun t => (C+R t)^2) (Ioi a) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have hlim : Tendsto (fun t => (C+R t)^2) atTop (𝓝 (C^2)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.add (negativeTailPrimitive_tendsto_zero q)).pow 2
  have hsqzero : C^2 = 0 :=
    (show IntegrableAtFilter (fun t => (C+R t)^2) atTop from
      ⟨Ioi a,Ioi_mem_atTop a,hsquare⟩).eq_zero_of_tendsto volume_infinite_of_mem_atTop hlim
  have hc : C = 0 := by nlinarith [sq_nonneg C]
  filter_upwards [hC] with t ht hta
  have h := ht hta
  rw [hc] at h
  exact sub_eq_zero.mp h

/-- The explicit tail representative is locally absolutely continuous,
agrees with the weak solution almost everywhere, tends to zero, and has
the actual source-tail norm bound. No exponential rate is asserted. -/
theorem weakL2_has_actual_tail_representative
    (a : ℝ) (e q : ℝ → ℝ) (he : MemLp e 2 volume) (hq : Integrable q)
    (hweak : ∀ phi : ℝ → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ Ioi a → (∫ t, e t * deriv phi t) = -(∫ t, q t * phi t)) :
    (∀ᵐ t, a < t → e t = negativeTailPrimitive q t) ∧
    (∀ b c, AbsolutelyContinuousOnInterval (negativeTailPrimitive q) b c) ∧
    Tendsto (negativeTailPrimitive q) atTop (𝓝 0) ∧
    ∀ t, ‖negativeTailPrimitive q t‖ ≤ ∫ s in Ioi t, ‖q s‖ :=
  ⟨weakL2_eq_negativeTail_ae a e q he hq hweak,
    negativeTailPrimitive_absolutelyContinuous q hq,negativeTailPrimitive_tendsto_zero q,
    negativeTailPrimitive_norm_le q⟩

#print axioms weakL2_eq_negativeTail_ae
#print axioms weakL2_has_actual_tail_representative
end KnotHolonomy.ContractRevision20261029.HalfLineWeakL2Tail
end
