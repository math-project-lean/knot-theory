import KnotHolonomy.ContractRevision20261109.SourceCapFiniteLocalSlide

/-! A genuine homotopy of the SAME local punctured pair, moving a single
angular level within one side of the original surface. The actual four-body
caller below supplies all sign/width conditions internally. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology CategoryTheory Limits
open scoped unitInterval
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceCapOneSidedLevelHomotopy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCurtainNormalRibbon SourceActualCurtainRibbonInjectivity
open SourceCircleRadialCone SourceCircleConeFamily SourceCapSmallConePair
open SourceCapLocalPairLevelSlide

def angularLevelBlend (b c : ℝ) (s : I) : ℝ := (1-(s:ℝ))*b+(s:ℝ)*c

theorem angularLevelBlend_bound (b c r : ℝ) (hb : ‖b‖≤r) (hc : ‖c‖≤r) (s : I) :
    ‖angularLevelBlend b c s‖≤r := realNorm_affine_le b c r hb hc s

theorem angularLevelBlend_pos (b c : ℝ) (hb : 0<b) (hc : 0<c) (s : I) :
    0<angularLevelBlend b c s := by
  dsimp [angularLevelBlend]
  by_cases hs : (s:ℝ)=1
  · simpa only [hs,sub_self,zero_mul,one_mul,zero_add] using hc
  · have hlt : (s:ℝ)<1:=lt_of_le_of_ne s.property.2 hs
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) hb)
      (mul_nonneg s.property.1 hc.le)

theorem angularLevelBlend_neg (b c : ℝ) (hb : b<0) (hc : c<0) (s : I) :
    angularLevelBlend b c s<0 := by
  have h:=angularLevelBlend_pos (-b) (-c) (neg_pos.mpr hb) (neg_pos.mpr hc) s
  dsimp [angularLevelBlend] at h ⊢
  nlinarith

theorem angularLevelBlend_ne_zero (b c : ℝ)
    (hside : (0<b ∧ 0<c) ∨ (b<0 ∧ c<0)) (s : I) :
    angularLevelBlend b c s≠0 := by
  rcases hside with h|h
  · exact (angularLevelBlend_pos b c h.1 h.2 s).ne'
  · exact (angularLevelBlend_neg b c h.1 h.2 s).ne

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capAngularLevelFamily (b c : ℝ) (L : C(Circle,CapSurface x)) : C(I×Circle,S3) where
  toFun q:=curtainNormalRibbon x d (L q.2,angularLevelBlend b c q.1)
  continuous_toFun:=(curtainNormalRibbon_smooth x d).continuous.comp
    ((L.continuous.comp continuous_snd).prodMk (by
      dsimp [angularLevelBlend]
      fun_prop))

def capSmallConeOneSideSlide (b c : ℝ) (L K : C(Circle,CapSurface x)) :
    C(I×(ℂ × ℂ),E4) where
  toFun q:=(1/4:ℝ)•(circleRadialCone (capAngularSphereLoop x d 0 K) q.2.2-
    circleConeFamily (capAngularLevelFamily x d b c L) (q.1,q.2.1))
  continuous_toFun:=by
    have h1:Continuous (fun q:I×(ℂ × ℂ)=>
        circleConeFamily (capAngularLevelFamily x d b c L) (q.1,q.2.1)):=
      (circleConeFamily_continuous _).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have h2:Continuous (fun q:I×(ℂ × ℂ)=>
        circleRadialCone (capAngularSphereLoop x d 0 K) q.2.2):=
      (circleRadialCone_continuous _).comp (continuous_snd.comp continuous_snd)
    exact (continuous_const : Continuous (fun _:I×(ℂ × ℂ)=>(1/4:ℝ))).smul (h2.sub h1)

theorem capSmallConeOneSideSlide_value (b c : ℝ) (L K : C(Circle,CapSurface x))
    (s : I) (z : ℂ × ℂ) :
    capSmallConeOneSideSlide x d b c L K (s,z)=
      capSmallConeDifference x d (angularLevelBlend b c s) 0 L K z := rfl

def capSmallConeOneSideHomotopy (b c : ℝ) (L K : C(Circle,CapSurface x)) :
    (capSmallConeDifference x d b 0 L K).Homotopy
      (capSmallConeDifference x d c 0 L K) where
  toFun:=capSmallConeOneSideSlide x d b c L K
  continuous_toFun:=(capSmallConeOneSideSlide x d b c L K).continuous
  map_zero_left:=by
    intro z
    rw [capSmallConeOneSideSlide_value]
    have he : angularLevelBlend b c (0:I)=b:=by simp [angularLevelBlend]
    rw [he]
  map_one_left:=by
    intro z
    rw [capSmallConeOneSideSlide_value]
    have he : angularLevelBlend b c (1:I)=c:=by simp [angularLevelBlend]
    rw [he]

theorem capSmallConeOneSideSlide_nonzero (b c : ℝ)
    (hb : ‖b‖≤curtainRibbonWidth x d) (hc : ‖c‖≤curtainRibbonWidth x d)
    (hside : (0<b ∧ 0<c) ∨ (b<0 ∧ c<0))
    (L K : C(Circle,CapSurface x)) (s : I) (z : ℂ × ℂ) (hz : z≠0) :
    capSmallConeOneSideSlide x d b c L K (s,z)≠0 := by
  rw [capSmallConeOneSideSlide_value]
  apply mt ((capSmallConeDifference_zero_iff x d _ _
    (angularLevelBlend_bound b c _ hb hc s)
    (by simpa only [norm_zero] using (curtainRibbonWidth_pos x d).le)
    (angularLevelBlend_ne_zero b c hside s) L K z).mp)
  exact hz

def capSmallConeOneSidePairHomotopy (b c : ℝ)
    (hb : ‖b‖≤curtainRibbonWidth x d) (hc : ‖c‖≤curtainRibbonWidth x d)
    (hside : (0<b ∧ 0<c) ∨ (b<0 ∧ c<0))
    (L K : C(Circle,CapSurface x)) :
    TopPair.Homotopy (capSmallConeDifferencePair x d b 0 hb
      (by simpa only [norm_zero] using (curtainRibbonWidth_pos x d).le)
      (by rcases hside with h|h;exact h.1.ne';exact h.1.ne) L K)
      (capSmallConeDifferencePair x d c 0 hc
        (by simpa only [norm_zero] using (curtainRibbonWidth_pos x d).le)
        (by rcases hside with h|h;exact h.2.ne';exact h.2.ne) L K) :=
  TopPair.ofSubsetHomotopy (capSmallConeOneSideHomotopy x d b c L K)
    (fun s z hz=>capSmallConeOneSideSlide_nonzero x d b c hb hc hside L K s z hz)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]

theorem capSmallConeOneSide_homologyFour (R : C) (b c : ℝ)
    (hb : ‖b‖≤curtainRibbonWidth x d) (hc : ‖c‖≤curtainRibbonWidth x d)
    (hside : (0<b ∧ 0<c) ∨ (b<0 ∧ c<0))
    (L K : C(Circle,CapSurface x)) :
    TopPair.singularHomologyMap (capSmallConeDifferencePair x d b 0 hb
      (by simpa only [norm_zero] using (curtainRibbonWidth_pos x d).le)
      (by rcases hside with h|h;exact h.1.ne';exact h.1.ne) L K) R 4=
    TopPair.singularHomologyMap (capSmallConeDifferencePair x d c 0 hc
      (by simpa only [norm_zero] using (curtainRibbonWidth_pos x d).le)
      (by rcases hside with h|h;exact h.2.ne';exact h.2.ne) L K) R 4 :=
  (capSmallConeOneSidePairHomotopy x d b c hb hc hside L K).congr_singularHomologyMap R 4

#print axioms capSmallConeOneSidePairHomotopy
#print axioms capSmallConeOneSide_homologyFour
end KnotHolonomy.ContractRevision20261109.SourceCapOneSidedLevelHomotopy
