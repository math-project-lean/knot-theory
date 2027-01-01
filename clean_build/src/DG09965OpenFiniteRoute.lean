import DG09965CompactFiniteNull
import Mathlib.Topology.MetricSpace.ProperSpace
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ENNReal NNReal Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG09965
/-- Open-domain critical image null obtained by compact exhaustion and
the NEW finite Taylor-cover route, not the library critical-image theorem. -/
theorem open_critical_null_finite_route {d:ℕ} (f:Coord d→Coord d) (U:Set (Coord d))
    (hU:IsOpen U) (hf:ContDiffOn ℝ 1 f U) : volume (f '' criticalSet f U)=0 := by
  letI : Fact (IsOpen U) := ⟨hU⟩
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  have hd : Continuous (fun x:U => fderiv ℝ f x.val) :=
    (hf.continuousOn_fderiv_of_isOpen hU (by norm_num)).domRestrict
  have hz : IsClosed {x:U | (fderiv ℝ f x.val).det=0} :=
    isClosed_eq (ContinuousLinearMap.continuous_det.comp hd) continuous_const
  have hs : IsSigmaCompact {x:U | (fderiv ℝ f x.val).det=0} :=
    (isSigmaCompact_univ : IsSigmaCompact (univ:Set U)).of_isClosed_subset hz (subset_univ _)
  have him : Subtype.val '' {x:U | (fderiv ℝ f x.val).det=0} = criticalSet f U := by
    ext x
    simp [criticalSet, and_comm]
  have hs' : IsSigmaCompact (criticalSet f U) := by
    rw [←him]
    exact hs.image continuous_subtype_val
  obtain ⟨K,hK,hcov⟩ := hs'
  have hsub (n:ℕ) : K n ⊆ criticalSet f U := by
    rw [←hcov]
    exact subset_iUnion K n
  have hnull (n:ℕ) : volume (f '' K n)=0 :=
    compact_finite_critical_null f U (K n) hU hf (hK n)
      (fun x hx => (hsub n hx).1) (fun x hx => (hsub n hx).2)
  rw [←hcov, image_iUnion]
  exact measure_iUnion_null hnull
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG09965
