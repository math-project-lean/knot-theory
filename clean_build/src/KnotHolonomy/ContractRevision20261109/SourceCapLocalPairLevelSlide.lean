import KnotHolonomy.ContractRevision20261109.SourceCircleConeFamily
import KnotHolonomy.ContractRevision20261109.SourceCapFiniteLocalNormal

/-! Slide both actual angular levels by the SAME amount. The gap never
vanishes. The resulting homotopy is a genuine map of punctured pairs, so
it preserves the actual relative degree-four homology map, with either
integer or rational coefficients. No linking value is assigned here. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology CategoryTheory Limits
open scoped unitInterval
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceCapLocalPairLevelSlide
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCurtainNormalRibbon SourceActualCurtainRibbonInjectivity
open SourceCircleRadialCone SourceCircleConeFamily SourceCapSmallConePair

theorem realNorm_affine_le (a b r : ℝ) (ha : ‖a‖≤r) (hb : ‖b‖≤r) (s : I) :
    ‖(1-(s:ℝ))*a+(s:ℝ)*b‖≤r := calc
  _≤‖(1-(s:ℝ))*a‖+‖(s:ℝ)*b‖:=norm_add_le _ _
  _=(1-(s:ℝ))*‖a‖+(s:ℝ)*‖b‖:=by
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr s.property.2),
      Real.norm_of_nonneg s.property.1]
  _≤(1-(s:ℝ))*r+(s:ℝ)*r:=add_le_add
    (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr s.property.2))
    (mul_le_mul_of_nonneg_left hb s.property.1)
  _=r:=by ring

theorem simultaneousSlide_bound (b c r : ℝ) (hb : ‖b‖≤r) (hbc : ‖b-c‖≤r) (s : I) :
    ‖b-(s:ℝ)*c‖≤r := by
  have he:b-(s:ℝ)*c=(1-(s:ℝ))*b+(s:ℝ)*(b-c):=by ring
  rw [he]
  exact realNorm_affine_le b (b-c) r hb hbc s

theorem simultaneousSlide_ne (b c : ℝ) (hbc : b≠c) (s : I) :
    b-(s:ℝ)*c≠c-(s:ℝ)*c := by
  intro he
  exact hbc (by linarith)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capAngularSlidingFamily (b c : ℝ) (L : C(Circle,CapSurface x)) : C(I×Circle,S3) where
  toFun q:=curtainNormalRibbon x d (L q.2,b-(q.1:ℝ)*c)
  continuous_toFun:=(curtainNormalRibbon_smooth x d).continuous.comp
    ((L.continuous.comp continuous_snd).prodMk
      (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))

theorem capAngularSlidingFamily_slice (b c : ℝ) (L : C(Circle,CapSurface x)) (s : I) :
    (capAngularSlidingFamily x d b c L).curry s=capAngularSphereLoop x d (b-(s:ℝ)*c) L := rfl

def capSmallConeSlide (b c : ℝ) (L K : C(Circle,CapSurface x)) : C(I×(ℂ × ℂ),E4) where
  toFun q:=(1/4:ℝ)•(circleConeFamily (capAngularSlidingFamily x d c c K) (q.1,q.2.2)-
    circleConeFamily (capAngularSlidingFamily x d b c L) (q.1,q.2.1))
  continuous_toFun:=by
    have h1:Continuous (fun q:I×(ℂ × ℂ)=>
        circleConeFamily (capAngularSlidingFamily x d b c L) (q.1,q.2.1)):=
      (circleConeFamily_continuous _).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have h2:Continuous (fun q:I×(ℂ × ℂ)=>
        circleConeFamily (capAngularSlidingFamily x d c c K) (q.1,q.2.2)):=
      (circleConeFamily_continuous _).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    exact (continuous_const : Continuous (fun _:I×(ℂ × ℂ)=>(1/4:ℝ))).smul (h2.sub h1)

theorem capSmallConeSlide_value (b c : ℝ) (L K : C(Circle,CapSurface x)) (s : I) (z : ℂ × ℂ) :
    capSmallConeSlide x d b c L K (s,z)=
      capSmallConeDifference x d (b-(s:ℝ)*c) (c-(s:ℝ)*c) L K z := rfl

def capSmallConeLevelHomotopy (b c : ℝ) (L K : C(Circle,CapSurface x)) :
    (capSmallConeDifference x d b c L K).Homotopy
      (capSmallConeDifference x d (b-c) 0 L K) where
  toFun:=capSmallConeSlide x d b c L K
  continuous_toFun:=(capSmallConeSlide x d b c L K).continuous
  map_zero_left:=by
    intro z
    rw [capSmallConeSlide_value]
    change capSmallConeDifference x d (b-(0:ℝ)*c) (c-(0:ℝ)*c) L K z=_
    rw [zero_mul,sub_zero,sub_zero]
  map_one_left:=by
    intro z
    rw [capSmallConeSlide_value]
    change capSmallConeDifference x d (b-(1:ℝ)*c) (c-(1:ℝ)*c) L K z=_
    rw [one_mul,sub_self]

theorem capSmallConeSlide_nonzero (b c : ℝ)
    (hb : ‖b‖≤curtainRibbonWidth x d) (hc : ‖c‖≤curtainRibbonWidth x d)
    (hgap : ‖b-c‖≤curtainRibbonWidth x d) (hbc : b≠c)
    (L K : C(Circle,CapSurface x)) (s : I) (z : ℂ × ℂ) (hz : z≠0) :
    capSmallConeSlide x d b c L K (s,z)≠0 := by
  rw [capSmallConeSlide_value]
  apply mt ((capSmallConeDifference_zero_iff x d _ _
    (simultaneousSlide_bound b c _ hb hgap s)
    (simultaneousSlide_bound c c _ hc (by
      rw [sub_self,norm_zero]
      exact (curtainRibbonWidth_pos x d).le) s)
    (simultaneousSlide_ne b c hbc s) L K z).mp)
  exact hz

def capSmallConeLevelPairHomotopy (b c : ℝ)
    (hb : ‖b‖≤curtainRibbonWidth x d) (hc : ‖c‖≤curtainRibbonWidth x d)
    (hgap : ‖b-c‖≤curtainRibbonWidth x d) (hbc : b≠c)
    (L K : C(Circle,CapSurface x)) :
    TopPair.Homotopy (capSmallConeDifferencePair x d b c hb hc hbc L K)
      (capSmallConeDifferencePair x d (b-c) 0 hgap
        (by simpa only [norm_zero] using (curtainRibbonWidth_pos x d).le)
        (sub_ne_zero.mpr hbc) L K) :=
  TopPair.ofSubsetHomotopy (capSmallConeLevelHomotopy x d b c L K)
    (fun s z hz=>capSmallConeSlide_nonzero x d b c hb hc hgap hbc L K s z hz)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]

theorem capSmallConeLevel_homologyFour (R : C) (b c : ℝ)
    (hb : ‖b‖≤curtainRibbonWidth x d) (hc : ‖c‖≤curtainRibbonWidth x d)
    (hgap : ‖b-c‖≤curtainRibbonWidth x d) (hbc : b≠c)
    (L K : C(Circle,CapSurface x)) :
    TopPair.singularHomologyMap (capSmallConeDifferencePair x d b c hb hc hbc L K) R 4=
      TopPair.singularHomologyMap (capSmallConeDifferencePair x d (b-c) 0 hgap
        (by simpa only [norm_zero] using (curtainRibbonWidth_pos x d).le)
        (sub_ne_zero.mpr hbc) L K) R 4 :=
  (capSmallConeLevelPairHomotopy x d b c hb hc hgap hbc L K).congr_singularHomologyMap R 4

#print axioms TopPair.ofSubsetHomotopy
#print axioms TopPair.Homotopy.congr_singularHomologyMap
#print axioms capSmallConeLevelPairHomotopy
#print axioms capSmallConeLevel_homologyFour
end KnotHolonomy.ContractRevision20261109.SourceCapLocalPairLevelSlide
