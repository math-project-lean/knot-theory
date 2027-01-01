import KnotHolonomy.ContractRevision20261109.SourceCapAffineChartPair
import KnotHolonomy.ContractRevision20261109.SourceVectorCircleConeFamily

/-! Actual positive rescaling of the normalized affine cone to four times
its unnormalized affine cone. The quarter in the original local map then
cancels exactly. Each intermediate vector is on the same positive ray. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Filter Metric
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceAffineConeGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open SourcePuncturedComplexRadial SourceCircleRadialCone SourceVectorCircleConeFamily
open SourceOrientedAffineSphereHomotopy SourceCapAffineChartPair

def affineWeight (s : I) (x : RawSpace) : ℝ :=
  (1-(s:ℝ))*‖affineSphereVector 0 x‖⁻¹+4*(s:ℝ)

theorem affineWeight_pos (s : I) (x : RawSpace) : 0<affineWeight s x := by
  have hn:0<‖affineSphereVector 0 x‖:=norm_pos_iff.mpr (affineSphereVector_ne_zero 0 x)
  by_cases hs:(s:ℝ)=1
  · simp only [affineWeight,hs,sub_self,zero_mul,mul_one,zero_add]
    norm_num
  · have hlt:(s:ℝ)<1:=lt_of_le_of_ne s.property.2 hs
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) (inv_pos.mpr hn))
      (mul_nonneg (by norm_num) s.property.1)

theorem affineWeight_continuous : Continuous (fun q:I × RawSpace=>affineWeight q.1 q.2) := by
  have hV:Continuous (fun q:I × RawSpace=>affineSphereVector 0 q.2):=
    affineSphereVector_joint_continuous.comp
      (f:=fun q:I × RawSpace=>((0:ℝ),q.2)) (continuous_const.prodMk continuous_snd)
  have ht:Continuous (fun q:I × RawSpace=>(q.1:ℝ)):=continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub ht).mul
    (hV.norm.inv₀ (fun q=>norm_ne_zero_iff.mpr (affineSphereVector_ne_zero 0 q.2)))).add
    (continuous_const.mul ht)

def affineVectorBoundary (L : C(Circle,RawSpace)) : C(I × Circle,E4) where
  toFun q:=affineSphereVector 0 (L q.2)
  continuous_toFun:=affineSphereVector_joint_continuous.comp
    (f:=fun q:I × Circle=>((0:ℝ),L q.2))
    (continuous_const.prodMk (L.continuous.comp continuous_snd))

def affineWeightedBoundary (L : C(Circle,RawSpace)) : C(I × Circle,E4) where
  toFun q:=affineWeight q.1 (L q.2)•affineSphereVector 0 (L q.2)
  continuous_toFun:=(affineWeight_continuous.comp
    (f:=fun q:I × Circle=>(q.1,L q.2))
    (continuous_fst.prodMk (L.continuous.comp continuous_snd))).smul
      (affineVectorBoundary L).continuous

def affineRadialCone (L : C(Circle,RawSpace)) : C(ℂ,E4) :=
  (vectorCircleConeFamilyMap (affineVectorBoundary L)).comp
    ⟨fun z=>((0:I),z),continuous_const.prodMk continuous_id⟩

def affineWeightedCone (L : C(Circle,RawSpace)) : C(I × ℂ,E4) :=
  vectorCircleConeFamilyMap (affineWeightedBoundary L)

theorem affineRadialCone_zero (L : C(Circle,RawSpace)) : affineRadialCone L 0=0 :=
  vectorCircleConeFamily_zero _ _

theorem affineRadialCone_nonzero (L : C(Circle,RawSpace)) (z : ℂ) (hz:z≠0) :
    affineRadialCone L z=‖z‖•affineSphereVector 0 (L (puncturedRadial ⟨z,hz⟩)) :=
  vectorCircleConeFamily_nonzero _ _ hz

theorem affineWeightedCone_zero (L : C(Circle,RawSpace)) (s : I) :
    affineWeightedCone L (s,0)=0 := vectorCircleConeFamily_zero _ _

theorem affineWeightedCone_nonzero (L : C(Circle,RawSpace)) (s : I) (z : ℂ) (hz:z≠0) :
    affineWeightedCone L (s,z)=(‖z‖*affineWeight s (L (puncturedRadial ⟨z,hz⟩)))•
      affineSphereVector 0 (L (puncturedRadial ⟨z,hz⟩)) := by
  change vectorCircleConeFamily (affineWeightedBoundary L) (s,z)=_
  rw [vectorCircleConeFamily_nonzero _ _ hz]
  exact smul_smul _ _ _

theorem affineWeightedCone_at_zero (L : C(Circle,RawSpace)) (z : ℂ) :
    affineWeightedCone L (0,z)=circleRadialCone (affineChartCircle L) z := by
  by_cases hz:z=0
  · subst z
    rw [affineWeightedCone_zero,circleRadialCone_zero]
  · rw [affineWeightedCone_nonzero _ _ _ hz,circleRadialCone_nonzero _ _ hz]
    have h0:((0:I):ℝ)=0:=rfl
    change (‖z‖*((1-((0:I):ℝ))*‖affineSphereVector 0 (L _)‖⁻¹+4*((0:I):ℝ)))•
      affineSphereVector 0 (L _)=‖z‖•(‖affineSphereVector 0 (L _)‖⁻¹•affineSphereVector 0 (L _))
    rw [h0,sub_zero,one_mul,mul_zero,add_zero,smul_smul]

theorem affineWeightedCone_at_one (L : C(Circle,RawSpace)) (z : ℂ) :
    affineWeightedCone L (1,z)=(4:ℝ)•affineRadialCone L z := by
  by_cases hz:z=0
  · subst z
    rw [affineWeightedCone_zero,affineRadialCone_zero,smul_zero]
  · rw [affineWeightedCone_nonzero _ _ _ hz,affineRadialCone_nonzero _ _ hz]
    have h1:((1:I):ℝ)=1:=rfl
    simp only [affineWeight,h1,sub_self,zero_mul,mul_one,zero_add,smul_smul]
    congr 1
    exact mul_comm _ _

theorem positiveAffineMultiples_eq (x y : RawSpace) (r s : ℝ) (hr:0<r) (hs:0<s)
    (he:r•affineSphereVector 0 x=s•affineSphereVector 0 y) : x=y := by
  have h0:=congrArg (fun v:E4=>v 0) he
  have hrs:r=s:=by
    simp [affineSphereVector] at h0
    linarith
  have hv:affineSphereVector 0 x=affineSphereVector 0 y:=by
    have h:=congrArg (fun v:E4=>r⁻¹•v) he
    rw [←hrs,smul_smul,smul_smul,inv_mul_cancel₀ hr.ne',one_smul,one_smul] at h
    exact h
  exact affineSphereVector_positive_collinear 0 le_rfl x y 1 zero_lt_one (by simpa using hv)

theorem affineWeightedCones_eq_iff (L K : C(Circle,RawSpace))
    (hdisj:∀c e,L c≠K e) (s:I) (z w:ℂ) :
    affineWeightedCone L (s,z)=affineWeightedCone K (s,w) ↔ z=0 ∧ w=0 := by
  constructor
  · intro he
    have hz:z=0:=by
      by_contra hz
      have hp:0<‖z‖*affineWeight s (L (puncturedRadial ⟨z,hz⟩)):=
        mul_pos (norm_pos_iff.mpr hz) (affineWeight_pos _ _)
      by_cases hw:w=0
      · subst w
        rw [affineWeightedCone_nonzero _ _ _ hz,affineWeightedCone_zero] at he
        exact (smul_ne_zero hp.ne' (affineSphereVector_ne_zero 0 _)) he
      · rw [affineWeightedCone_nonzero _ _ _ hz,affineWeightedCone_nonzero _ _ _ hw] at he
        exact hdisj _ _ (positiveAffineMultiples_eq _ _ _ _ hp
          (mul_pos (norm_pos_iff.mpr hw) (affineWeight_pos _ _)) he)
    refine ⟨hz,?_⟩
    by_contra hw
    rw [hz,affineWeightedCone_zero,affineWeightedCone_nonzero _ _ _ hw] at he
    exact (smul_ne_zero (mul_pos (norm_pos_iff.mpr hw) (affineWeight_pos _ _)).ne'
      (affineSphereVector_ne_zero 0 _)) he.symm
  · rintro ⟨rfl,rfl⟩
    rw [affineWeightedCone_zero,affineWeightedCone_zero]

theorem affineRadialCone_first (L : C(Circle,RawSpace)) (z:ℂ) :
    affineRadialCone L z 0= -‖z‖ := by
  by_cases hz:z=0
  · subst z
    simp [affineRadialCone_zero]
  · rw [affineRadialCone_nonzero _ _ hz]
    simp [affineSphereVector]

#print axioms affineWeightedCones_eq_iff
#print axioms affineWeightedCone_at_one
end KnotHolonomy.ContractRevision20261109.SourceAffineConeGeometry
