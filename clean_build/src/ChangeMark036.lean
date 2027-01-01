import ZeroPatch036
import ScaledDerivative036
import NormalCover036
import PostedDerivative
import OutgoingWindow
import InversePath036
import TestRegion036
import SubtypeRoots036
import OutsideRule
import RetainedLift
import CapGapOutside
import SourceMatch
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots
noncomputable section
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold unitInterval
namespace Knot036.Two
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open DG01 DG01.RationalCap P040SigmaModel P040DG11 P040DG11.Coefficient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

variable {k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin k)
theorem near_chart {X : Type} [TopologicalSpace X] [T1Space X]
    (e : OpenPartialHomeomorph X E) (p : X) (hp : p ∈ e.source)
    (Z : Set X) (hZ : Z.Finite) (hz : p ∈ Z) :
    ∃ (i : C(E, X)) (r : ℝ), 0 < r ∧ i 0 = p ∧
      (∀ v, i v ∈ Z ↔ v = 0) ∧ (∀ v, i v ∈ e.source) ∧
      (∀ v (s : unitInterval),
        (1 - (s : ℝ)) • e (i v) + (s : ℝ) • e p ∈ e.target) ∧
      (∀ᶠ v in 𝓝 (0 : E), e (i v) = e p + r • v) := by
  have hp' : e p ∈ e.target := e.map_source hp
  have hclosed : IsClosed (Z \ {p}) := (hZ.subset sdiff_subset).isClosed
  have havoids : (Z \ {p})ᶜ ∈ 𝓝 (e.symm (e p)) :=
    hclosed.isOpen_compl.mem_nhds (by rw [e.left_inv hp]; simp)
  have hpre : e.symm ⁻¹' (Z \ {p})ᶜ ∈ 𝓝 (e p) :=
    (e.symm.continuousAt hp').preimage_mem_nhds havoids
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (e.open_target.mem_nhds hp') hpre)
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let f : E → ℝ := fun v => max 1 ‖v‖
  have hf (v : E) : 0 < f v := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hfc : Continuous f := continuous_const.max continuous_norm
  let a : E → E := fun v => (f v)⁻¹ • v
  have ha : Continuous a := (hfc.inv₀ (fun v => (hf v).ne')).smul continuous_id
  have hab (v : E) : ‖a v‖ ≤ 1 := by
    change ‖(f v)⁻¹ • v‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hf v)), ← div_eq_inv_mul]
    exact (div_le_iff₀ (hf v)).mpr (by simpa only [one_mul] using le_max_right (1 : ℝ) ‖v‖)
  have haz (v : E) : a v = 0 ↔ v = 0 := by
    change (f v)⁻¹ • v = 0 ↔ v = 0
    rw [smul_eq_zero, or_iff_right (inv_ne_zero (hf v).ne')]
  let q : E → E := fun v => e p + r • a v
  have hqc : Continuous q := continuous_const.add (ha.const_smul r)
  have hsub (v : E) : q v - e p = r • a v := by
    change e p + r • a v - e p = r • a v
    abel
  have hq (v : E) : q v ∈ Metric.ball (e p) ε := by
    rw [Metric.mem_ball, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    calc
      r * ‖a v‖ ≤ r * 1 := mul_le_mul_of_nonneg_left (hab v) hr.le
      _ < ε := by dsimp [r]; linarith
  have htarget (v : E) : q v ∈ e.target := (hball (hq v)).1
  let i : C(E, X) :=
    ⟨e.symm ∘ q, e.symm.continuousOn.comp_continuous hqc htarget⟩
  have hread (v : E) : e (i v) = q v := e.right_inv (htarget v)
  have hi₀ : i 0 = p := by
    change e.symm (e p + r • a 0) = p
    rw [(haz 0).mpr rfl, smul_zero, add_zero, e.left_inv hp]
  refine ⟨i, r, hr, hi₀, ?_, ?_, ?_, ?_⟩
  · intro v
    constructor
    · intro hv
      have hn : i v ∉ Z \ {p} := (hball (hq v)).2
      have hvp : i v = p := by
        by_contra he
        exact hn ⟨hv, fun hpv => he (Set.mem_singleton_iff.mp hpv)⟩
      have hvq : q v = e p := (hread v).symm.trans (congrArg (fun y => e y) hvp)
      have hs : r • a v = 0 := (hsub v).symm.trans (sub_eq_zero.mpr hvq)
      exact (haz v).mp ((smul_eq_zero.mp hs).resolve_left hr.ne')
    · rintro rfl
      simpa only [hi₀] using hz
  · intro v
    exact e.symm.map_source (htarget v)
  · intro v s
    rw [hread v]
    apply fun _ h => (hball h).1
    exact convex_ball (e p) ε (hq v) (Metric.mem_ball_self hε)
      (sub_nonneg.mpr s.property.2) s.property.1 (sub_add_cancel 1 (s : ℝ))
  · have hnear : ∀ᶠ v in 𝓝 (0 : E), v ∈ Metric.ball (0 : E) 1 :=
      Metric.ball_mem_nhds _ zero_lt_one
    filter_upwards [hnear] with v hv
    have hsmall : ‖v‖ ≤ 1 := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hv)
    simp only [hread, q, a, f, max_eq_left hsmall, inv_one, one_smul]

theorem dilation_chart (r : ℝ) (hr : 0 < r) :
    ∃ L : E ≃L[ℝ] E, (∀ v, L v = r • v) ∧ 0 < L.toLinearMap.det := by
  let A : E →ₗ[ℝ] E := r • LinearMap.id
  have hA : Function.Bijective A := by
    constructor
    · intro u v h
      change r • u = r • v at h
      simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using
        congrArg (fun p : E => r⁻¹ • p) h
    · intro v
      refine ⟨r⁻¹ • v, ?_⟩
      change r • (r⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let L : E ≃L[ℝ] E := (LinearEquiv.ofBijective A hA).toContinuousLinearEquiv
  refine ⟨L, fun _ => rfl, ?_⟩
  change 0 < LinearMap.det (r • (LinearMap.id : E →ₗ[ℝ] E))
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace, Fintype.card_fin]
  exact pow_pos hr k


open DifferentialGeometry.Topology PD05 PD06
theorem change_mark {X : Type} [TopologicalSpace X] [T2Space X]
    (e f : OpenPartialHomeomorph X E) (p : X) (he : p ∈ e.source) (hf : p ∈ f.source)
    (L : E ≃L[ℝ] E) (hL : 0 < L.toLinearMap.det) (hl : ∀ q, f q = L (e q))
    (μ : integralLocalHomology k (0:E)) :
    chartPointClass k e p he μ = chartPointClass k f p hf μ := by
  obtain ⟨i,r,hr,h0,hh,_,_,hg⟩ := near_chart e p he {p} (finite_singleton _) (mem_singleton p)
  obtain ⟨D,hD,hd⟩ := dilation_chart (k:=k) r hr
  have hin : ∀ᶠ v in 𝓝 0, i v ∈ e.source ∧ i v ∈ f.source := by
    refine (i.continuous.continuousAt (x:=0)).eventually (p:=fun q => q ∈ e.source ∧ q ∈ f.source) ?_
    rw [h0]
    exact inter_mem (e.open_source.mem_nhds he) (f.open_source.mem_nhds hf)
  obtain ⟨U,hU,hO,hu⟩ := mem_nhds_iff.mp (hg.and hin)
  have hs : MapsTo i ({0}ᶜ) ({p}ᶜ) := fun v hv hp => hv ((hh v).mp hp)
  have ha (v) (hv : v ∈ U) : e (i v) - e p = D v := by
    rw [(hU hv).1,hD,add_sub_cancel_left]
  have hb (v) (hv : v ∈ U) : f (i v) - f p = (D.trans L) v := by
    rw [hl,hl p,←map_sub,ha v hv]
    rfl
  have hp : 0 < (D.trans L).toLinearMap.det := by
    change 0 < LinearMap.det (L.toLinearMap.comp D.toLinearMap)
    rw [LinearMap.det_comp]
    exact mul_pos hL hd
  exact (positive_parametrization_rational_at k (by simp) e p he i hs U hO hu
    (fun v hv => (hU hv).2.1) D hd ha μ).symm.trans
      (positive_parametrization_rational_at k (by simp) f p hf i hs U hO hu
        (fun v hv => (hU hv).2.2) (D.trans L) hp hb μ)
#print axioms near_chart
#print axioms dilation_chart
#print axioms change_mark
end Knot036.Two
end
