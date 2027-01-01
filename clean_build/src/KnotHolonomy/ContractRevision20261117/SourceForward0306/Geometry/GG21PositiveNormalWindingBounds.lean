import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWindingHomology
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22LocalAxisAvoidance
noncomputable section
open Set Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding

theorem linearStraightening_norm_le (L : ℂ →L[ℝ] ℂ) (t : ℝ) (ht : t∈Icc 0 1) (z : ℂ) :
    ‖linearStraightening L t z‖ ≤ ‖L‖*‖z‖ := by
  have hL := L.le_opNorm z
  have h1 : ‖L 1‖≤‖L‖ := by simpa using L.le_opNorm 1
  have hprod := mul_le_mul_of_nonneg_right h1 (norm_nonneg z)
  calc
    ‖linearStraightening L t z‖ ≤ ‖(1-t) • L z‖ + ‖t • (L 1*z)‖ := norm_add_le _ _
    _ = (1-t)*‖L z‖+t*(‖L 1‖*‖z‖) := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1,norm_mul]
    _ ≤ (1-t)*(‖L‖*‖z‖)+t*(‖L‖*‖z‖) :=
      add_le_add (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hprod ht.1)
    _ = ‖L‖*‖z‖ := by ring

theorem linearization_norm_le (F : ℂ → ℂ) (A : ℂ ≃L[ℝ] ℂ)
    (v : ℂ) (t : ℝ) (ht : t∈Icc 0 1) (he : ‖F v-A v‖≤‖v‖) :
    ‖A v+t • (F v-A v)‖ ≤ (‖A.toContinuousLinearMap‖+1)*‖v‖ := by
  have ha := A.toContinuousLinearMap.le_opNorm v
  have ht1 := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (F v-A v))
  calc
    ‖A v+t • (F v-A v)‖ ≤ ‖A v‖+‖t • (F v-A v)‖ := norm_add_le _ _
    _ = ‖A v‖+t*‖F v-A v‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    _ ≤ ‖A.toContinuousLinearMap‖*‖v‖+‖v‖ := add_le_add ha (by linarith)
    _ = (‖A.toContinuousLinearMap‖+1)*‖v‖ := by ring

theorem exists_safe_bounded_linearization (F : ℂ → ℂ) (hF0 : F 0=0)
    (A : ℂ ≃L[ℝ] ℂ) (hD : HasFDerivAt F A.toContinuousLinearMap 0) :
    ∃ δ>0, ∀ v : ℂ, ‖v‖<δ → v≠0 → ∀ t∈Icc (0:ℝ) 1,
      (A v+t • (F v-A v)≠0) ∧
      ‖A v+t • (F v-A v)‖≤(‖A.toContinuousLinearMap‖+1)*‖v‖ := by
  obtain ⟨δ,hδ,hsafe⟩ := exists_nonzero_linearization_ball F hF0 A hD
  have hb := hD.isLittleO.bound (show (0:ℝ)<1 by norm_num)
  have hh : ∀ᶠ v in 𝓝 (0:ℂ), ‖F v-A v‖≤‖v‖ := by
    filter_upwards [hb] with v hv
    change ‖F v-F 0-A (v-0)‖≤1*‖v-0‖ at hv
    simpa only [hF0,sub_zero,one_mul] using hv
  obtain ⟨ε,hε,hbound⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨min δ ε,lt_min hδ hε,?_⟩
  intro v hv hv0 t ht
  refine ⟨hsafe v (hv.trans_le (min_le_left _ _)) hv0 t ht,?_⟩
  apply linearization_norm_le F A v t ht
  exact hbound (by simpa only [dist_zero_right] using hv.trans_le (min_le_right δ ε))

#print axioms linearStraightening_norm_le
#print axioms exists_safe_bounded_linearization

theorem circleVector_continuous (r : ℝ) : Continuous (circleVector r) := by
  have h : Continuous ((fun _ : Circle => r) • (fun z : Circle => (z:ℂ))) :=
    continuous_const.smul continuous_subtype_val
  have he : ((fun _ : Circle => r) • (fun z : Circle => (z:ℂ)))=circleVector r := by
    funext z
    rfl
  rw [he] at h
  exact h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveNormalWinding
