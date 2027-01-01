import KnotHolonomy.ContractRevision20261109.SourceActualCapRadialAccess

/-!
Actual radial approaches enter every open neighborhood of the whole SAME
cap. Above-cap points approach without crossing the divisor; below-cap
points come from the actual slit. These are actual continuous maps in the
original closed ball, not an assumed collar or connectedness input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Filter Topology Metric
open scoped Topology unitInterval

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapRadialApproach
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapRadialCurtain
open SourceActualCapSlitContraction SourceActualCapRadialAccess
open SeifertRadialPushIn (ClosedBall4)

private theorem positive_time_enters {Y : Type*} [TopologicalSpace Y]
    (f : C(I,Y)) (U : Set Y) (hU : IsOpen U) (h0 : f 0∈U) :
    ∃ t : I, 0<(t:ℝ) ∧ f t∈U := by
  have hN : f ⁻¹' U∈𝓝 (0:I) := (hU.preimage f.continuous).mem_nhds h0
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hN
  have htpos : 0<min (r/2) (1/2:ℝ) := lt_min (half_pos hr) (by norm_num)
  let t : I := ⟨min (r/2) (1/2:ℝ),htpos.le,(min_le_right _ _).trans (by norm_num)⟩
  refine ⟨t,htpos,hrU ?_⟩
  change |(t:ℝ)-0|<r
  rw [sub_zero,abs_of_nonneg htpos.le]
  exact (min_le_left _ _).trans_lt (half_lt_self hr)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capAboveRadius (p : CurtainSurface x) (r : ℝ) (t : I) : ℝ :=
  capRadialScale x d p+t.val*(r-capRadialScale x d p)

theorem capAboveRadius_bounds (p : CurtainSurface x) (r : ℝ)
    (hr : capRadialScale x d p<r) (t : I) :
    0<capAboveRadius x d p r t ∧ capAboveRadius x d p r t≤r := by
  have hnon := mul_nonneg t.property.1 (sub_nonneg.mpr hr.le)
  have hup := mul_le_mul_of_nonneg_right t.property.2 (sub_nonneg.mpr hr.le)
  have hscale := capRadialScale_pos x d p
  dsimp [capAboveRadius]
  constructor <;> nlinarith

theorem capAboveRadius_strict (p : CurtainSurface x) (r : ℝ)
    (hr : capRadialScale x d p<r) (t : I) (ht : 0<(t:ℝ)) :
    capRadialScale x d p<capAboveRadius x d p r t := by
  have h := mul_pos ht (sub_pos.mpr hr)
  dsimp [capAboveRadius]
  linarith

theorem capAboveRadialPoint_memBall (p : CurtainSurface x) (r : ℝ)
    (hr : capRadialScale x d p<r) (hr1 : r≤1) (t : I) :
    capRadialPoint x d p (capAboveRadius x d p r t)∈closedBall (0:E4) 1 := by
  rw [mem_closedBall_zero_iff,capRadialPoint_norm x d p _ (capAboveRadius_bounds x d p r hr t).1]
  exact (capAboveRadius_bounds x d p r hr t).2.trans hr1

def capAboveRadialApproach (p : CurtainSurface x) (r : ℝ)
    (hr : capRadialScale x d p<r) (hr1 : r≤1) : C(I,ClosedBall4) where
  toFun t := ⟨capRadialPoint x d p (capAboveRadius x d p r t),
    capAboveRadialPoint_memBall x d p r hr hr1 t⟩
  continuous_toFun :=
    ((continuous_const.add (continuous_subtype_val.mul continuous_const)).smul continuous_const).subtype_mk _

theorem capAboveRadialApproach_zero (p : CurtainSurface x) (r : ℝ)
    (hr : capRadialScale x d p<r) (hr1 : r≤1) :
    (capAboveRadialApproach x d p r hr hr1 0).val=(sourceCap x d).map p := by
  change capRadialPoint x d p (capRadialScale x d p+0*(r-capRadialScale x d p))=_
  rw [zero_mul,add_zero]
  exact ((sourceCap x d).formula p).symm

theorem capAboveRadialApproach_pos_avoids (p : CurtainSurface x) (r : ℝ)
    (hr : capRadialScale x d p<r) (hr1 : r≤1) (t : I) (ht : 0<(t:ℝ)) :
    (capAboveRadialApproach x d p r hr hr1 t).val∉sourceCapDivisor x d :=
  capRadialPoint_above_avoids x d p _ (capAboveRadius_strict x d p r hr t ht)

theorem capAboveRadial_enters_open (p : CurtainSurface x) (r : ℝ)
    (hr : capRadialScale x d p<r) (hr1 : r≤1) (U : Set ClosedBall4) (hU : IsOpen U)
    (hcap : ∀ y : ClosedBall4, y.val∈sourceCapDivisor x d → y∈U) :
    ∃ (s : ℝ) (hs : capRadialScale x d p<s) (hs1 : s≤1),
      s≤r ∧ (capRadialAbovePoint x d p s hs hs1).val∈U := by
  have h0 : capAboveRadialApproach x d p r hr hr1 0∈U := by
    apply hcap
    rw [capAboveRadialApproach_zero]
    exact ⟨p,rfl⟩
  obtain ⟨t,ht,htU⟩ := positive_time_enters (capAboveRadialApproach x d p r hr hr1) U hU h0
  have hs := capAboveRadius_strict x d p r hr t ht
  have hsr := (capAboveRadius_bounds x d p r hr t).2
  exact ⟨capAboveRadius x d p r t,hs,hsr.trans hr1,hsr,htU⟩

def capBelowRadius (p : CurtainSurface x) (t : I) : ℝ := capRadialScale x d p*(1-t.val/2)

theorem capBelowRadius_bounds (p : CurtainSurface x) (t : I) :
    0<capBelowRadius x d p t ∧ capBelowRadius x d p t≤capRadialScale x d p := by
  have hscale := capRadialScale_pos x d p
  have hpos : 0<1-t.val/2 := by linarith [t.property.2]
  have hup : 1-t.val/2≤1 := by linarith [t.property.1]
  exact ⟨mul_pos hscale hpos,(mul_le_mul_of_nonneg_left hup hscale.le).trans_eq (mul_one _)⟩

theorem capBelowRadius_strict (p : CurtainSurface x) (t : I) (ht : 0<(t:ℝ)) :
    capBelowRadius x d p t<capRadialScale x d p := by
  have h := mul_lt_mul_of_pos_left (show 1-t.val/2<1 by linarith) (capRadialScale_pos x d p)
  simpa only [capBelowRadius,mul_one] using h

theorem capBelowRadialPoint_memBall (p : CurtainSurface x) (t : I) :
    capRadialPoint x d p (capBelowRadius x d p t)∈closedBall (0:E4) 1 := by
  rw [mem_closedBall_zero_iff,capRadialPoint_norm x d p _ (capBelowRadius_bounds x d p t).1]
  exact (capBelowRadius_bounds x d p t).2.trans (capRadialScale_bounds x d p).2

def capBelowRadialApproach (p : CurtainSurface x) : C(I,ClosedBall4) where
  toFun t := ⟨capRadialPoint x d p (capBelowRadius x d p t),
    capBelowRadialPoint_memBall x d p t⟩
  continuous_toFun :=
    ((continuous_const.mul (continuous_const.sub (continuous_subtype_val.div_const 2))).smul
      continuous_const).subtype_mk _

theorem capBelowRadialApproach_zero (p : CurtainSurface x) :
    (capBelowRadialApproach x d p 0).val=(sourceCap x d).map p := by
  change capRadialPoint x d p (capRadialScale x d p*(1-(0:ℝ)/2))=_
  rw [zero_div,sub_zero,mul_one]
  exact ((sourceCap x d).formula p).symm

theorem capBelowRadialApproach_pos_in_slit (p : CurtainSurface x) (t : I) (ht : 0<(t:ℝ)) :
    (capBelowRadialApproach x d p t).val∈sourceCurtainComplementSet x d :=
  capRadialPoint_below_mem_slit x d p _ (capBelowRadius_bounds x d p t).1
    (capBelowRadius_strict x d p t ht)

theorem capBelowRadial_enters_open (p : CurtainSurface x) (U : Set ClosedBall4) (hU : IsOpen U)
    (hcap : ∀ y : ClosedBall4, y.val∈sourceCapDivisor x d → y∈U) :
    ∃ q : SourceCapSlit x d, (sourceCapSlitInclusion x d q).val∈U := by
  have h0 : capBelowRadialApproach x d p 0∈U := by
    apply hcap
    rw [capBelowRadialApproach_zero]
    exact ⟨p,rfl⟩
  obtain ⟨t,ht,htU⟩ := positive_time_enters (capBelowRadialApproach x d p) U hU h0
  exact ⟨⟨(capBelowRadialApproach x d p t).val,capBelowRadialApproach_pos_in_slit x d p t ht⟩,htU⟩

#print axioms capAboveRadial_enters_open
#print axioms capBelowRadialApproach_pos_in_slit
#print axioms capBelowRadial_enters_open
end KnotHolonomy.ContractRevision20261109.SourceActualCapRadialApproach
