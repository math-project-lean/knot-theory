import KnotHolonomy.ContractRevision20261109.SourceCapRawRibbonDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Extend the sign from the actual positive derivative to the SAME finite
raw offset interval. The already proved whole-surface separation rules out
zeros on the whole interval; no new uniform derivative premise is used. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapRawRibbonSign
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapCoorientation
open SourceActualCurtainNormalRibbon SourceIntrinsicCollarClamp SourceCapInteriorMembrane
open SourceCapRawOffsetRibbon SourceCapRawRibbonDerivative

theorem exists_positive_right_interval (f : ℝ→ℝ) (a : ℝ)
    (hder : HasDerivAt f a 0) (ha : 0<a) (hzero : f 0=0) :
    ∃ ε : ℝ,0<ε ∧ ∀ t∈Ioo 0 ε,0<f t := by
  have hlim:=hder.tendsto_slope_zero_right
  have hevent:∀ᶠ t:ℝ in 𝓝[>] 0,0<f t:=by
    filter_upwards [hlim.eventually (eventually_gt_nhds ha),self_mem_nhdsWithin] with t ht htpos
    have hquot:0<t⁻¹*f t:=by
      simpa only [zero_add,hzero,sub_zero,smul_eq_mul] using ht
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr htpos)).mp hquot
  obtain ⟨ε,hε,hsub⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hevent
  exact ⟨ε,hε,fun t ht=>hsub ht⟩

theorem positive_on_interval_of_derivative_and_nonzero (f : ℝ→ℝ) (a r : ℝ)
    (hr : 0<r) (hder : HasDerivAt f a 0) (ha : 0<a) (hzero : f 0=0)
    (hc : ContinuousOn f (Ioc 0 r)) (hne : ∀ t∈Ioc 0 r,f t≠0) :
    ∀ t∈Ioc 0 r,0<f t := by
  obtain ⟨ε,hε,hpos⟩:=exists_positive_right_interval f a hder ha hzero
  let t0:=min r ε/2
  have ht0:0<t0:=div_pos (lt_min hr hε) (by norm_num)
  have htr:t0≤r:=by
    have h:=min_le_left r ε
    dsimp [t0]
    linarith
  have hte:t0<ε:=by
    have h:=min_le_right r ε
    dsimp [t0]
    linarith
  intro t ht
  exact (isPreconnected_Ioc : IsPreconnected (Ioc (0:ℝ) r)).lt_of_ne hc hne
    ⟨t0,⟨ht0,htr⟩,hpos t0 ⟨ht0,hte⟩⟩ ht

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capRawRibbonNormal_continuousOn (p : CapSurface x) (hp : p∈capClampCore x d) :
    ContinuousOn (capRawRibbonNormal x d p)
      (Icc (-(capRawComparisonRadius x d)) (capRawComparisonRadius x d)) := by
  have hC:ContinuousOn (fun q:CapSurface x × ℝ=>(capRawRibbonParameters x d q).2)
      (capRawRibbonDomain x d):=(capRawRibbonParameters_smooth x d).continuousOn.snd
  exact hC.comp (continuous_const.prodMk continuous_id).continuousOn (fun b hb=>
    capRawComparisonRadius_domain x d p hp b (by
      simpa only [Real.norm_eq_abs,abs_le,Set.mem_Icc] using hb))

theorem capRawRibbonNormal_pos (p : CapSurface x) (hp : p∈capClampCore x d)
    (b : ℝ) (hb : b∈Ioc 0 (capRawComparisonRadius x d)) :
    0<capRawRibbonNormal x d p b := by
  have hi:=capClampCore_interior x d p hp
  apply positive_on_interval_of_derivative_and_nonzero (capRawRibbonNormal x d p)
    ‖capTransverse x d p‖ (capRawComparisonRadius x d)
    (capRawComparisonRadius_pos x d) (capRawRibbonNormal_hasDerivAt x d p hi)
    (norm_pos_iff.mpr (capTransverse_ne_zero x d p)) (capRawRibbonNormal_zero x d p hi)
    ((capRawRibbonNormal_continuousOn x d p hp).mono (by
      intro t ht
      exact ⟨le_trans (neg_nonpos.mpr (capRawComparisonRadius_pos x d).le) ht.1.le,ht.2⟩))
    (fun t ht=>capRawRibbonParameters_normal_ne_zero x d p hp t
      (by simpa only [Real.norm_of_nonneg ht.1.le] using ht.2) ht.1.ne') b hb

theorem capRawRibbonNormal_neg (p : CapSurface x) (hp : p∈capClampCore x d)
    (b : ℝ) (hb : b∈Ico (-(capRawComparisonRadius x d)) 0) :
    capRawRibbonNormal x d p b<0 := by
  have hi:=capClampCore_interior x d p hp
  let g:ℝ→ℝ:=fun t=> -(capRawRibbonNormal x d p (-t))
  have hder:HasDerivAt g ‖capTransverse x d p‖ 0:=by
    have h:HasDerivAt (capRawRibbonNormal x d p) ‖capTransverse x d p‖ (-(0:ℝ)):=by
      simpa only [neg_zero] using capRawRibbonNormal_hasDerivAt x d p hi
    convert (h.comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).neg)).neg using 1 <;> first | rfl | ring
  have hz:g 0=0:=by simp only [g,neg_zero,capRawRibbonNormal_zero x d p hi]
  have hc:ContinuousOn g (Ioc 0 (capRawComparisonRadius x d)):=by
    exact ((capRawRibbonNormal_continuousOn x d p hp).comp continuous_neg.continuousOn
      (fun t ht=>by
        constructor
        · exact neg_le_neg ht.2
        · exact le_trans (neg_nonpos.mpr ht.1.le) (capRawComparisonRadius_pos x d).le)).neg
  have hne:∀ t∈Ioc 0 (capRawComparisonRadius x d),g t≠0:=by
    intro t ht
    apply neg_ne_zero.mpr
    exact capRawRibbonParameters_normal_ne_zero x d p hp (-t)
      (by simpa only [norm_neg,Real.norm_of_nonneg ht.1.le] using ht.2) (neg_ne_zero.mpr ht.1.ne')
  have hpos:=positive_on_interval_of_derivative_and_nonzero g ‖capTransverse x d p‖ _
    (capRawComparisonRadius_pos x d) hder (norm_pos_iff.mpr (capTransverse_ne_zero x d p)) hz hc hne
    (-b) ⟨neg_pos.mpr hb.2,by linarith [hb.1]⟩
  simpa only [g,neg_neg,neg_pos] using hpos

theorem capRawRibbonNormal_sign (p : CapSurface x) (hp : p∈capClampCore x d)
    (b : ℝ) (hb : ‖b‖≤capRawComparisonRadius x d) :
    (0<capRawRibbonNormal x d p b ↔ 0<b) ∧
      (capRawRibbonNormal x d p b<0 ↔ b<0) := by
  have hi:=capClampCore_interior x d p hp
  rcases lt_trichotomy b 0 with h|h|h
  · have hbn : -capRawComparisonRadius x d≤b := by
      have hh:=abs_le.mp (by simpa only [Real.norm_eq_abs] using hb)
      exact hh.1
    have hs:=capRawRibbonNormal_neg x d p hp b ⟨hbn,h⟩
    exact ⟨iff_of_false (not_lt_of_ge hs.le) (not_lt_of_ge h.le),iff_of_true hs h⟩
  · subst b
    rw [capRawRibbonNormal_zero x d p hi]
    exact ⟨Iff.rfl,Iff.rfl⟩
  · have hbp:b≤capRawComparisonRadius x d:=by
      simpa only [Real.norm_of_nonneg h.le] using hb
    have hs:=capRawRibbonNormal_pos x d p hp b ⟨h,hbp⟩
    exact ⟨iff_of_true hs h,iff_of_false (not_lt_of_ge hs.le) (not_lt_of_ge h.le)⟩

#print axioms HasDerivAt.tendsto_slope_zero_right
#print axioms IsPreconnected.lt_of_ne
#print axioms capRawRibbonNormal_sign
end KnotHolonomy.ContractRevision20261109.SourceCapRawRibbonSign
