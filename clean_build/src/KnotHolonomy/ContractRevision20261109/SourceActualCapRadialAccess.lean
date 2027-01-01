import KnotHolonomy.ContractRevision20261109.SourceActualCapSlitContraction

/-!
Actual radial access to the SAME cap. A positive ray has exactly one cap
point, at its original scale. Below that point it lies in the actual slit;
above it actual radial segments avoid the entire cap divisor. No global
path connectedness or unbuilt cyclic covering is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Topology Metric
open scoped Topology unitInterval

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapRadialAccess
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapRadialCurtain SourceActualCapSlitContraction
open SeifertRadialPushIn (ClosedBall4)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capRadialPoint (p : CurtainSurface x) (r : ℝ) : E4 :=
  r • (sourceCapSphereEmbedding x d p : E4)

theorem capRadialPoint_norm (p : CurtainSurface x) (r : ℝ) (hr : 0<r) :
    ‖capRadialPoint x d p r‖=r := SeifertRadialPushIn.norm_smul_sphere r hr _

theorem capRadialPoint_eq_iff (p q : CurtainSurface x) (r s : ℝ) (hr : 0<r) (hs : 0<s) :
    capRadialPoint x d p r=capRadialPoint x d q s ↔ r=s ∧ p=q := by
  constructor
  · intro he
    have hrs : r=s := by
      have h := congrArg norm he
      rwa [capRadialPoint_norm x d p r hr,capRadialPoint_norm x d q s hs] at h
    refine ⟨hrs,?_⟩
    apply (sourceCapSphereEmbedding x d).isEmbedding.injective
    apply Subtype.ext
    have h := congrArg (fun v : E4 => r⁻¹ • v) he
    rw [←hrs] at h
    simpa only [capRadialPoint,smul_smul,inv_mul_cancel₀ hr.ne',one_smul] using h
  · rintro ⟨rfl,rfl⟩
    rfl

theorem capRadialPoint_mem_divisor_iff (p : CurtainSurface x) (r : ℝ) (hr : 0<r) :
    capRadialPoint x d p r∈sourceCapDivisor x d ↔ r=capRadialScale x d p := by
  constructor
  · rintro ⟨q,hq⟩
    rw [(sourceCap x d).formula q] at hq
    have h := (capRadialPoint_eq_iff x d q p (capRadialScale x d q) r
      (capRadialScale_pos x d q) hr).mp hq
    rw [h.2] at h
    exact h.1.symm
  · rintro rfl
    exact ⟨p,((sourceCap x d).formula p)⟩

theorem capRadialPoint_mem_curtain_iff (p : CurtainSurface x) (r : ℝ)
    (hr : 0<r) (hr1 : r≤1) :
    capRadialPoint x d p r∈sourceRadialCurtain x d ↔ capRadialScale x d p≤r := by
  constructor
  · intro h
    obtain ⟨q,s,hls,hs1,he⟩ := (sourceRadialCurtain_mem_iff x d _).mp h
    have h := (capRadialPoint_eq_iff x d q p s r
      ((capRadialScale_pos x d q).trans_le hls) hr).mp he
    simpa only [h.1,h.2] using hls
  · intro h
    exact (sourceRadialCurtain_mem_iff x d _).mpr ⟨p,r,h,hr1,rfl⟩

theorem capRadialPoint_below_mem_slit (p : CurtainSurface x) (r : ℝ)
    (hr : 0<r) (hrl : r<capRadialScale x d p) :
    capRadialPoint x d p r∈sourceCurtainComplementSet x d := by
  have hr1 : r≤1 := hrl.le.trans (capRadialScale_bounds x d p).2
  refine ⟨?_,?_⟩
  · rw [mem_closedBall_zero_iff,capRadialPoint_norm x d p r hr]
    exact hr1
  · rw [capRadialPoint_mem_curtain_iff x d p r hr hr1]
    exact not_le.mpr hrl

theorem capRadialPoint_above_avoids (p : CurtainSurface x) (r : ℝ)
    (hr : capRadialScale x d p<r) :
    capRadialPoint x d p r∉sourceCapDivisor x d := by
  rw [capRadialPoint_mem_divisor_iff x d p r ((capRadialScale_pos x d p).trans hr)]
  exact hr.ne'

def capRadialAbovePoint (p : CurtainSurface x) (r : ℝ)
    (hr : capRadialScale x d p<r) (hr1 : r≤1) : SourceCapComplement x d :=
  ⟨⟨capRadialPoint x d p r,by
    rw [mem_closedBall_zero_iff,capRadialPoint_norm x d p r ((capRadialScale_pos x d p).trans hr)]
    exact hr1⟩,capRadialPoint_above_avoids x d p r hr⟩

def capRadialAboveSegment (p : CurtainSurface x) (r s : ℝ)
    (hr : capRadialScale x d p<r) (hs : capRadialScale x d p<s)
    (hr1 : r≤1) (hs1 : s≤1) :
    Path (capRadialAbovePoint x d p r hr hr1) (capRadialAbovePoint x d p s hs hs1) where
  toFun t := capRadialAbovePoint x d p ((1-t.val)*r+t.val*s)
    (by
      have hm : capRadialScale x d p<min r s := lt_min hr hs
      have hA := mul_nonneg (sub_nonneg.mpr t.property.2)
        (sub_nonneg.mpr (min_le_left r s))
      have hB := mul_nonneg t.property.1 (sub_nonneg.mpr (min_le_right r s))
      nlinarith)
    (by nlinarith [t.property.1,t.property.2])
  continuous_toFun := (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)).smul continuous_const |>.subtype_mk _ |>.subtype_mk _
  source' := by
    apply Subtype.ext
    apply Subtype.ext
    change capRadialPoint x d p ((1-(0:ℝ))*r+0*s)=capRadialPoint x d p r
    simp
  target' := by
    apply Subtype.ext
    apply Subtype.ext
    change capRadialPoint x d p ((1-(1:ℝ))*r+1*s)=capRadialPoint x d p s
    simp

theorem capCurtainOutside_has_above_coordinates (q : SourceCapComplement x d)
    (hq : (q.val:E4)∈sourceRadialCurtain x d) :
    ∃ (p : CurtainSurface x) (r : ℝ) (hr : capRadialScale x d p<r) (hr1 : r≤1),
      capRadialAbovePoint x d p r hr hr1=q := by
  obtain ⟨p,r,hr,hr1,he⟩ := (sourceRadialCurtain_mem_iff x d _).mp hq
  have hrpos := (capRadialScale_pos x d p).trans_le hr
  have hne : r≠capRadialScale x d p := by
    intro h
    apply q.property
    rw [←he]
    exact (capRadialPoint_mem_divisor_iff x d p r hrpos).mpr h
  have hlt := lt_of_le_of_ne hr hne.symm
  refine ⟨p,r,hlt,hr1,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact he

#print axioms capRadialPoint_mem_divisor_iff
#print axioms capRadialPoint_below_mem_slit
#print axioms capRadialAboveSegment
#print axioms capCurtainOutside_has_above_coordinates
end KnotHolonomy.ContractRevision20261109.SourceActualCapRadialAccess
