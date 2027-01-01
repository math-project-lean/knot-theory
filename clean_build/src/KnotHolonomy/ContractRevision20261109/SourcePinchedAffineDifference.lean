import KnotHolonomy.ContractRevision20261109.SourceAffineConePair

/-! A homotopy of the actual affine B-minus-A map to its circle-end
pinching. The first coordinate stays norm(z)-norm(w); at equality of
these radii the spatial homotopy is multiplication by a strictly positive
number. Hence the punctured pair is preserved without a new premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology CategoryTheory Limits
open scoped unitInterval
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourcePinchedAffineDifference
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open SourcePuncturedComplexRadial SourceCapSmallConePair
open SourceOrientedAffineSphereHomotopy SourceAffineConeGeometry SourceAffineConePair

def affineFirstVector : E4 := WithLp.toLp 2 ![1,0,0,0]

def pinchedAffineDifference (L K : C(Circle,RawSpace)) : C(ℂ × ℂ,E4) where
  toFun z:=(‖z.1‖-‖z.2‖)•affineFirstVector+
    ‖z.1‖•affineRadialCone K z.2-‖z.2‖•affineRadialCone L z.1
  continuous_toFun:=(((continuous_fst.norm.sub continuous_snd.norm).smul continuous_const).add
    (continuous_fst.norm.smul ((affineRadialCone K).continuous.comp continuous_snd))).sub
      (continuous_snd.norm.smul ((affineRadialCone L).continuous.comp continuous_fst))

theorem pinchedAffineDifference_first (L K : C(Circle,RawSpace)) (z:ℂ × ℂ) :
    pinchedAffineDifference L K z 0=‖z.1‖-‖z.2‖ := by
  change (‖z.1‖-‖z.2‖)*(affineFirstVector 0)+
    ‖z.1‖*(affineRadialCone K z.2 0)-‖z.2‖*(affineRadialCone L z.1 0)=_
  rw [affineRadialCone_first,affineRadialCone_first]
  norm_num [affineFirstVector]
  ring

theorem pinchedAffineDifference_eq_radius_smul (L K : C(Circle,RawSpace)) (z:ℂ × ℂ)
    (h:‖z.1‖=‖z.2‖) : pinchedAffineDifference L K z=‖z.1‖•affineConeDifference L K z := by
  change (‖z.1‖-‖z.2‖)•affineFirstVector+
    ‖z.1‖•affineRadialCone K z.2-‖z.2‖•affineRadialCone L z.1=_
  rw [←h,sub_self,zero_smul,zero_add,←smul_sub]
  rfl

def affinePinchFamily (L K : C(Circle,RawSpace)) : C(I × (ℂ × ℂ),E4) where
  toFun q:=(1-(q.1:ℝ))•affineConeDifference L K q.2+(q.1:ℝ)•pinchedAffineDifference L K q.2
  continuous_toFun:=((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    ((affineConeDifference L K).continuous.comp continuous_snd)).add
    ((continuous_subtype_val.comp continuous_fst).smul
      ((pinchedAffineDifference L K).continuous.comp continuous_snd))

theorem affinePinchFamily_first (L K : C(Circle,RawSpace)) (s:I) (z:ℂ × ℂ) :
    affinePinchFamily L K (s,z) 0=‖z.1‖-‖z.2‖ := by
  change (1-(s:ℝ))*(affineConeDifference L K z 0)+(s:ℝ)*(pinchedAffineDifference L K z 0)=_
  rw [affineConeDifference_first,pinchedAffineDifference_first]
  ring

theorem affinePinchFamily_equal_radius (L K : C(Circle,RawSpace)) (s:I) (z:ℂ × ℂ)
    (h:‖z.1‖=‖z.2‖) :
    affinePinchFamily L K (s,z)=((1-(s:ℝ))+(s:ℝ)*‖z.1‖)•affineConeDifference L K z := by
  change (1-(s:ℝ))•affineConeDifference L K z+(s:ℝ)•pinchedAffineDifference L K z=_
  rw [pinchedAffineDifference_eq_radius_smul L K z h,smul_smul,add_smul]

theorem affinePinchFamily_zero_iff (L K : C(Circle,RawSpace))
    (hdisj:∀c e,L c≠K e) (s:I) (z:ℂ × ℂ) : affinePinchFamily L K (s,z)=0 ↔ z=0 := by
  constructor
  · intro he
    have hr:‖z.1‖=‖z.2‖:=by
      have h0:=congrArg (fun v:E4=>v 0) he
      rw [affinePinchFamily_first] at h0
      exact sub_eq_zero.mp h0
    by_cases hz:z.1=0
    · have hw:z.2=0:=norm_eq_zero.mp (by simpa only [hz,norm_zero] using hr.symm)
      exact Prod.ext hz hw
    · have hpos:0<(1-(s:ℝ))+(s:ℝ)*‖z.1‖:=by
        by_cases hs:(s:ℝ)=1
        · simpa only [hs,sub_self,one_mul,zero_add] using norm_pos_iff.mpr hz
        · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne s.property.2 hs))
            (mul_nonneg s.property.1 (norm_nonneg _))
      rw [affinePinchFamily_equal_radius L K s z hr] at he
      have hd:affineConeDifference L K z=0:=(smul_eq_zero.mp he).resolve_left hpos.ne'
      exact (affineConeDifference_zero_iff L K hdisj z).mp hd
  · rintro rfl
    change (1-(s:ℝ))•affineConeDifference L K (0,0)+(s:ℝ)•pinchedAffineDifference L K (0,0)=0
    simp [affineConeDifference,pinchedAffineDifference,affineRadialCone_zero]

theorem affinePinchFamily_zero (L K : C(Circle,RawSpace)) (z:ℂ × ℂ) :
    affinePinchFamily L K (0,z)=affineConeDifference L K z := by
  have h0:((0:I):ℝ)=0:=rfl
  change (1-((0:I):ℝ))•affineConeDifference L K z+((0:I):ℝ)•pinchedAffineDifference L K z=_
  rw [h0,sub_zero,one_smul,zero_smul,add_zero]

theorem affinePinchFamily_one (L K : C(Circle,RawSpace)) (z:ℂ × ℂ) :
    affinePinchFamily L K (1,z)=pinchedAffineDifference L K z := by
  have h1:((1:I):ℝ)=1:=rfl
  change (1-((1:I):ℝ))•affineConeDifference L K z+((1:I):ℝ)•pinchedAffineDifference L K z=_
  rw [h1,sub_self,zero_smul,one_smul,zero_add]

def pinchedAffinePair (L K : C(Circle,RawSpace)) (hdisj:∀c e,L c≠K e) :
    coneProductPuncturedPair ⟶ ambientFourPuncturedPair :=
  TopPair.ofSubsetMap (TopCat.ofHom (pinchedAffineDifference L K)) (by
    intro z hz
    change z≠0 at hz
    change pinchedAffineDifference L K z≠0
    rw [←affinePinchFamily_one]
    exact fun he=>hz ((affinePinchFamily_zero_iff L K hdisj 1 z).mp he))

def affinePinchHomotopy (L K : C(Circle,RawSpace)) :
    (affineConeDifference L K).Homotopy (pinchedAffineDifference L K) where
  toFun:=affinePinchFamily L K
  continuous_toFun:=(affinePinchFamily L K).continuous
  map_zero_left:=affinePinchFamily_zero L K
  map_one_left:=affinePinchFamily_one L K

def affinePinchPairHomotopy (L K : C(Circle,RawSpace)) (hdisj:∀c e,L c≠K e) :
    TopPair.Homotopy (affineConePair L K hdisj) (pinchedAffinePair L K hdisj) :=
  TopPair.ofSubsetHomotopy (affinePinchHomotopy L K) (by
    intro s z hz
    change z≠0 at hz
    change affinePinchFamily L K (s,z)≠0
    exact fun he=>hz ((affinePinchFamily_zero_iff L K hdisj s z).mp he))

theorem pinchedAffineDifference_nonzero (L K : C(Circle,RawSpace)) (z w:ℂ)
    (hz:z≠0) (hw:w≠0) :
    pinchedAffineDifference L K (z,w)=
      (‖z‖-‖w‖)•affineFirstVector+(‖z‖*‖w‖)•
        (affineSphereVector 0 (K (puncturedRadial ⟨w,hw⟩))-
          affineSphereVector 0 (L (puncturedRadial ⟨z,hz⟩))) := by
  change (‖z‖-‖w‖)•affineFirstVector+
    ‖z‖•affineRadialCone K w-‖w‖•affineRadialCone L z=_
  rw [affineRadialCone_nonzero _ _ hw,affineRadialCone_nonzero _ _ hz,
    smul_smul,smul_smul,mul_comm ‖w‖ ‖z‖,smul_sub]
  exact add_sub_assoc _ _ _

#print axioms affinePinchPairHomotopy
#print axioms pinchedAffineDifference_nonzero
end KnotHolonomy.ContractRevision20261109.SourcePinchedAffineDifference
