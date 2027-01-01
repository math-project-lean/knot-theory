import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction
variable {M : Type*} [TopologicalSpace M] {A : NativeAtlasData M}
theorem compact_metric_unit_bound (g : NativeMetricData A) (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hU : K ⊆ A.domain i) : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ v,
      g.tensor i x v v = 1 → ‖v‖ ≤ C := by
  let T : Set (A.Model × A.Model) := K ×ˢ Metric.sphere 0 1
  let E := fun p : A.Model × A.Model => g.tensor i p.1 p.2 p.2
  have hc : ContinuousOn E T := by
    exact (((g.smooth i).continuousOn.comp continuous_fst.continuousOn (fun p hp => hU hp.1)).clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  have hp (p : A.Model × A.Model) (h : p ∈ T) : 0 < E p := by
    apply g.positive i _ (hU h.1)
    have hn : ‖p.2‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using h.2
    intro hz; rw [hz,norm_zero] at hn; norm_num at hn
  have hb : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ T,c ≤ E p := by
    by_cases h : T.Nonempty
    · obtain ⟨p,hp',hm⟩ := (hK.prod (isCompact_sphere (0:A.Model) 1)).exists_isMinOn h hc
      exact ⟨E p,hp p hp',fun _ hq => hm hq⟩
    · exact ⟨1,one_pos,fun p hp => (h ⟨p,hp⟩).elim⟩
  obtain ⟨c,hc,hmin⟩ := hb
  refine ⟨max 1 c⁻¹,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx v hv
  by_cases h : ‖v‖ ≤ 1
  · exact h.trans (le_max_left _ _)
  have hn : 0 < ‖v‖ := by linarith
  have hdir : ‖v‖⁻¹ • v ∈ Metric.sphere (0:A.Model) 1 := by
    simp [Metric.mem_sphere,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),ne_of_gt hn]
  have he := hmin (x,‖v‖⁻¹ • v) ⟨hx,hdir⟩
  change c ≤ g.tensor i x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) at he
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,hv,mul_one] at he
  have hle : c * ‖v‖ ^2 ≤ 1 := by
    calc
      _ ≤ (‖v‖⁻¹ * ‖v‖⁻¹) * ‖v‖^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
      _ = 1 := by field_simp
  apply le_trans _ (le_max_right _ _)
  apply (le_inv_comm₀ hn hc).2
  rw [← one_div]
  apply (le_div_iff₀ hn).2
  nlinarith [mul_nonneg hc.le (show 0 ≤ ‖v‖*(‖v‖-1) by exact mul_nonneg hn.le (sub_nonneg.mpr (le_of_not_ge h)))]
#print axioms compact_metric_unit_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction
