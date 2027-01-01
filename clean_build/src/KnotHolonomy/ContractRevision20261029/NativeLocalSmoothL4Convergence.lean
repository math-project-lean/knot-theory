import KnotHolonomy.ContractRevision20261020.NativeCompactCutoffs
import KnotHolonomy.ContractRevision20261020.NativeLpCauchyLimit

/-!
Local strong L4 convergence follows from the SAME smooth scalar sequence's
local L2 convergence together with local L2 convergence of all its literal
first derivatives. The finite local Sobolev constant is chosen before the
sequence; the limit is the already identified L2 limit. This is a consequence
of the original four-dimensional local estimate, not a new regularity input.
-/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.NativeLocalSmoothL4Convergence
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

theorem continuousOn_compact_memLp {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] (C : Set (Model n)) (hC : IsCompact C)
    (p : ℝ≥0∞) (f : Model n → E) (hf : ContinuousOn f C) :
    MemLp f p (volume.restrict C) := by
  letI : IsFiniteMeasure ((volume : Measure (Model n)).restrict C) :=
    isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hf
  apply MemLp.of_bound (hf.aestronglyMeasurable hC.measurableSet) B
  filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
  exact hB z hz

/-- A local H1 convergence statement on the literal four-dimensional
normal chart. No smoothness of the limiting scalar or derivative is used. -/
theorem local_smooth_L4_tendsto
    (U : Set (Model 4)) (hU : IsOpen U)
    (f : ℕ → Model 4 → ℝ) (g : Model 4 → ℝ)
    (dg : Fin 4 → Model 4 → ℝ)
    (hf : ∀ N, ContDiffOn ℝ ∞ (f N) U)
    (h0 : ∀ C : Set (Model 4), IsCompact C → C ⊆ U →
      Tendsto (fun N => eLpNorm (f N-g) 2 (volume.restrict C)) atTop (𝓝 0))
    (h1 : ∀ i : Fin 4, ∀ C : Set (Model 4), IsCompact C → C ⊆ U →
      Tendsto (fun N => eLpNorm
        ((fun z => fderiv ℝ (f N) z (EuclideanSpace.basisFun (Fin 4) ℝ i))-dg i)
        2 (volume.restrict C)) atTop (𝓝 0))
    (C : Set (Model 4)) (hC : IsCompact C) (hCU : C ⊆ U) :
    Tendsto (fun N => eLpNorm (f N-g) 4 (volume.restrict C)) atTop (𝓝 0) ∧
      MemLp g 4 (volume.restrict C) := by
  obtain ⟨D, hD, hDU, L, hL, hbound⟩ := nativeCompact_local_L4_bound C U hC hU hCU
  let df := fun N i z => fderiv ℝ (f N) z (EuclideanSpace.basisFun (Fin 4) ℝ i)
  let error := fun N => ∑ i : Fin 4,
    (eLpNorm (df N i-dg i) 2 (volume.restrict D) + eLpNorm (f N-g) 2 (volume.restrict D))
  have herror : Tendsto error atTop (𝓝 0) := by
    have hi (i : Fin 4) := (h1 i D hD hDU).add (h0 D hD hDU)
    simpa only [add_zero, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => hi i)
  have hpair (N M : ℕ) : eLpNorm (f N-f M) 4 (volume.restrict C) ≤
      L * (error N+error M) := by
    have h0pair : eLpNorm (f N-f M) 2 (volume.restrict D) ≤
        eLpNorm (f N-g) 2 (volume.restrict D)+eLpNorm (f M-g) 2 (volume.restrict D) := by
      rw [show f N-f M = (f N-g)-(f M-g) by abel]
      exact eLpNorm_sub_le (by norm_num)
    have hd (i : Fin 4) :
        (fun z => fderiv ℝ (f N-f M) z (EuclideanSpace.basisFun (Fin 4) ℝ i))
          =ᵐ[volume.restrict D] df N i-df M i := by
      filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
      have hN := ((hf N).contDiffAt (hU.mem_nhds (hDU hz))).differentiableAt (by simp)
      have hM := ((hf M).contDiffAt (hU.mem_nhds (hDU hz))).differentiableAt (by simp)
      simp only [fderiv_sub hN hM, ContinuousLinearMap.sub_apply, Pi.sub_apply, df]
    have h1pair (i : Fin 4) : eLpNorm (df N i-df M i) 2 (volume.restrict D) ≤
        eLpNorm (df N i-dg i) 2 (volume.restrict D)+
          eLpNorm (df M i-dg i) 2 (volume.restrict D) := by
      rw [show df N i-df M i = (df N i-dg i)-(df M i-dg i) by abel]
      exact eLpNorm_sub_le (by norm_num)
    apply (hbound (f N-f M) ((hf N).sub (hf M))).trans
    apply mul_le_mul_right _ L
    calc
      _ ≤ ∑ i : Fin 4,
          ((eLpNorm (df N i-dg i) 2 (volume.restrict D)+
              eLpNorm (df M i-dg i) 2 (volume.restrict D))+
            (eLpNorm (f N-g) 2 (volume.restrict D)+eLpNorm (f M-g) 2 (volume.restrict D))) := by
        apply Finset.sum_le_sum
        intro i _
        rw [eLpNorm_congr_ae (hd i)]
        exact add_le_add (h1pair i) h0pair
      _ = error N+error M := by
        simp only [error, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ac_rfl
  have hmem (N : ℕ) : MemLp (f N) 4 (volume.restrict C) :=
    continuousOn_compact_memLp C hC 4 (f N) ((hf N).continuousOn.mono hCU)
  have hmeasure : TendstoInMeasure (volume.restrict C) f atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (h0 C hC hCU)
  exact ⟨nativeLp_tendsto_of_uniform_error_control (volume.restrict C) 4 f g
      (fun N => (hmem N).aestronglyMeasurable) hmeasure L hL error herror hpair,
    nativeMemLp_of_uniform_error_control (volume.restrict C) 4 (by norm_num)
      f g hmem hmeasure L hL error herror hpair⟩

#print axioms local_smooth_L4_tendsto
end KnotHolonomy.ContractRevision20261029.NativeLocalSmoothL4Convergence
