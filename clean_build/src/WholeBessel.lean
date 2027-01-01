import WholeColumns
import FrameMass
noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace BigOperators InnerProductSpace

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Knot036.ShortIndex

variable {α ι H K : Type*} [MeasurableSpace α]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]


open ContinuousLinearMap

/- Finite Bessel bounds give summability before the basis has been shown countable. -/
theorem whole_bessel (μ : Measure α) (v : α → H) (hv : MemLp v 2 μ)
    (e : HilbertBasis ι ℝ H) (c : ℝ) (hc : 0 ≤ c)
    (hb : (∫ p, ‖v p‖ ^ 2 ∂μ) ≤ c ^ 2) : HSBound e (adjoint (whole μ v hv)) c := by
  have hi := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hread (i : ι) : ‖adjoint (whole μ v hv) (e i)‖ ^ 2 =
      ∫ p, ⟪v p, e i⟫_ℝ ^ 2 ∂μ := by
    refine columnMap_adjoint_norm_sq (LinearIsometry.id : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ)
      v hv ?_ (e i)
    intro y
    exact ⟨adjoint (whole μ v hv) y,whole_adjoint μ v hv y⟩
  classical
  let q (i : ι) (p : α) : ℝ := ⟪v p, e i⟫_ℝ ^ 2
  have hNonneg (i : ι) (p : α) : 0 ≤ q i p := sq_nonneg _
  have hParseval (p : α) : HasSum (fun i => q i p) (‖v p‖ ^ 2) := coeff_sq e (v p)
  have hPartial (s : Finset ι) (p : α) : (∑ i ∈ s, q i p) ≤ ‖v p‖ ^ 2 := by
    calc
      _ ≤ ∑' i, q i p := (hParseval p).summable.sum_le_tsum s (fun i _ => hNonneg i p)
      _ = _ := (hParseval p).tsum_eq
  have hIntegrable (i : ι) : Integrable (q i) μ := by
    have hc : Continuous (fun z : H => ⟪z, e i⟫_ℝ) := continuous_id.inner continuous_const
    refine hi.mono' ((hc.pow 2).comp_aestronglyMeasurable hv.aestronglyMeasurable) (ae_of_all μ fun p => ?_)
    rw [Real.norm_of_nonneg (hNonneg i p)]
    simpa only [Finset.sum_singleton] using hPartial ({i} : Finset ι) p

  have hsum (s : Finset ι) : ∑ i ∈ s, ‖adjoint (whole μ v hv) (e i)‖ ^ 2 ≤ c ^ 2 := by
    simp_rw [hread]
    change (∑ i ∈ s, ∫ p, q i p ∂μ) ≤ _
    rw [← integral_finsetSum s (fun i _ => hIntegrable i)]
    exact (integral_mono (integrable_finsetSum s (fun i _ => hIntegrable i)) hi (hPartial s)).trans hb
  have ht := summable_of_sum_le (fun i => sq_nonneg ‖adjoint (whole μ v hv) (e i)‖) hsum
  exact ⟨hc,ht,le_of_tendsto' ht.hasSum hsum⟩

theorem column_hs {κ : Type*} (μ : Measure α) (j : H →ₗᵢ[ℝ] Lp ℝ 2 μ)
    (v : α → K) (hv : MemLp v 2 μ)
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis κ ℝ K) :
    ∃ c, HSBound e (columnMap j v hv) c := by
  let a := ∫ p, ‖v p‖ ^ 2 ∂μ
  have h := whole_bessel μ v hv f (Real.sqrt a) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (show 0 ≤ a from integral_nonneg fun _ => sq_nonneg _)).symm.le
  let V := whole μ v hv
  have hp (x : K) : ‖adjoint (columnMap j v hv) x‖ ≤ ‖adjoint V x‖ := by
    have he : columnMap j v hv = V.comp j.toContinuousLinearMap := rfl
    have hy := (adjoint j.toContinuousLinearMap).le_opNorm (adjoint V x)
    rw [he,adjoint_comp,comp_apply]
    refine hy.trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) (opNorm_le_bound _ zero_le_one
      (fun y => by change ‖j y‖ ≤ _; rw [j.norm_map,one_mul]))
  have h₁ (i) := pow_le_pow_left₀ (norm_nonneg _) (hp (f i)) 2
  have hs := Summable.of_nonneg_of_le (fun i => sq_nonneg ‖adjoint (columnMap j v hv) (f i)‖) h₁ h.2.1
  have h₂ : HSBound f (adjoint (columnMap j v hv)) (Real.sqrt a) :=
    ⟨h.1,hs,(hs.tsum_le_tsum h₁ h.2.1).trans h.2.2⟩
  exact ⟨Real.sqrt a,by simpa only [adjoint_adjoint] using h₂.adjoint_bound e⟩

#print axioms whole_bessel
#print axioms column_hs
end Knot036.ShortIndex
end
