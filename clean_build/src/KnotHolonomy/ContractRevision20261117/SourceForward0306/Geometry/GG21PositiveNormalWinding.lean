import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Tactic
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quantitative nonvanishing from an actual remainder estimate, independent of orientation. -/
theorem linearization_nonzero_of_bound (F : E → E) (A : E ≃L[ℝ] E)
    (v : E) (hv : v ≠ 0) (t : ℝ) (ht : t ∈ Icc 0 1)
    (hrem : ‖F v-A v‖ ≤ (1/(2*(‖A.symm.toContinuousLinearMap‖+1)))*‖v‖) :
    A v+t • (F v-A v) ≠ 0 := by
  intro hz
  have ha : A v = -(t • (F v-A v)) := eq_neg_of_add_eq_zero_left hz
  have hn := A.symm.toContinuousLinearMap.le_opNorm (A v)
  have hinv : A.symm (A v)=v := A.symm_apply_apply v
  change ‖A.symm (A v)‖ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A v‖ at hn
  rw [hinv,ha,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at hn
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hk : 0 ≤ ‖A.symm.toContinuousLinearMap‖ := norm_nonneg _
  have he : 0 < 2*(‖A.symm.toContinuousLinearMap‖+1) := by positivity
  have hr : (2*(‖A.symm.toContinuousLinearMap‖+1))*‖F v-A v‖ ≤ ‖v‖ := by
    have h := (le_div_iff₀ he).mp (show ‖F v-A v‖ ≤ ‖v‖/(2*(‖A.symm.toContinuousLinearMap‖+1)) by
      simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using hrem)
    nlinarith
  have htrem : t*‖F v-A v‖ ≤ ‖F v-A v‖ := by
    simpa using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (F v-A v))
  have hmul := mul_le_mul_of_nonneg_left htrem hk
  nlinarith [norm_nonneg (F v-A v)]


/-- A differentiable germ with invertible actual derivative supplies its own safe radius. -/
theorem exists_nonzero_linearization_ball (F : E → E) (hF0 : F 0=0)
    (A : E ≃L[ℝ] E) (hD : HasFDerivAt F A.toContinuousLinearMap 0) :
    ∃ δ > 0, ∀ v : E, ‖v‖ < δ → v ≠ 0 → ∀ t ∈ Icc (0:ℝ) 1,
      A v+t • (F v-A v) ≠ 0 := by
  have hc : 0 < 1/(2*(‖A.symm.toContinuousLinearMap‖+1)) := by positivity
  have hsmall := hD.isLittleO.bound hc
  have hb : ∀ᶠ v in 𝓝 (0:E),
      ‖F v-A v‖ ≤ (1/(2*(‖A.symm.toContinuousLinearMap‖+1)))*‖v‖ := by
    filter_upwards [hsmall] with v hv
    change ‖F v-F 0-A (v-0)‖ ≤ (1/(2*(‖A.symm.toContinuousLinearMap‖+1)))*‖v-0‖ at hv
    simpa only [hF0,sub_zero] using hv
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hb
  refine ⟨δ,hδ,?_⟩
  intro v hv hv0 t ht
  exact linearization_nonzero_of_bound F A v hv0 t ht (hball (by simpa using hv))

#print axioms linearization_nonzero_of_bound
#print axioms exists_nonzero_linearization_ball
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
