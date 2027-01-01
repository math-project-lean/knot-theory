import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09WithinChartExtension
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The extended coordinate form has the same derivative on the chart
and zero derivative outside the chart, *within* the original model. -/
theorem withinExteriorGlue {S U K : Set E} (hUS : U ⊆ S)
    (hUD : UniqueDiffOn ℝ U) (hSD : UniqueDiffOn ℝ S)
    (hU : ∀ x ∈ U, U ∈ 𝓝[S] x) (hK : IsCompact K) (hKU : K ⊆ U)
    (k : ℕ) (a : E → E [⋀^Fin k]→L[ℝ] ℂ) (ha : ContDiffOn ℝ ∞ a U)
    (hz : ∀ x ∈ U, x ∉ K → a x = 0) :
    EqOn (extDerivWithin (U.indicator a) S) (U.indicator (extDerivWithin a U)) S := by
  let A := U.indicator a
  have hA := (withinModel_cut_extend hU hK hKU a ha hz).1
  have he : EqOn A a U := fun _ hu => indicator_of_mem hu a
  have hZ (z : E) (hzK : z ∉ K) : A z = 0 := by
    by_cases hzU : z ∈ U
    · rw [he hzU, hz z hzU hzK]
    · exact indicator_of_notMem hzU a
  intro z hzS
  by_cases hzU : z ∈ U
  · rw [indicator_of_mem hzU]
    have hu := fderivWithin_subset hUS (hUD z hzU)
      ((hA z hzS).differentiableWithinAt (by simp))
    change extDerivWithin A S z = extDerivWithin a U z
    calc
      _ = extDerivWithin A U z := by unfold extDerivWithin; rw [hu]
      _ = _ := extDerivWithin_congr' he hzU
  · rw [indicator_of_notMem hzU]
    have hnot : z ∉ K := fun hzK => hzU (hKU hzK)
    have hn : Kᶜ ∈ 𝓝[S] z := mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hnot)
    have hE : A =ᶠ[𝓝[S] z] fun _ => (0 : E [⋀^Fin k]→L[ℝ] ℂ) := by
      filter_upwards [hn] with y hy using hZ y hy
    have h0 : HasFDerivWithinAt (fun _ : E => (0 : E [⋀^Fin k]→L[ℝ] ℂ)) (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℂ) S z :=
      hasFDerivWithinAt_const _ _ _
    have hF := (h0.congr_of_eventuallyEq hE (hZ z hnot)).fderivWithin (hSD z hzS)
    change extDerivWithin A S z = 0
    unfold extDerivWithin
    rw [hF]
    exact map_zero (alternatizeUncurryFinCLM ℝ E ℂ (n := k))

#print axioms withinExteriorGlue
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
