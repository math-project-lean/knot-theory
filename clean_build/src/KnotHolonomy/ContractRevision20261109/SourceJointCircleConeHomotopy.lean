import KnotHolonomy.ContractRevision20261109.SourceDisjointCircleConeHomotopy

/-! Simultaneous disjoint motion of both actual boundary circles induces
an actual relative normal homotopy. No ambient orientation is reassigned. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology CategoryTheory Limits
open scoped unitInterval
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceJointCircleConeHomotopy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open SourceCircleRadialCone SourceCircleConeFamily SourceCapSmallConePair
open SourceDisjointCircleConeHomotopy

def quarterConeJointFamily (F G : C(I×Circle,S3)) : C(I×(ℂ × ℂ),E4) where
  toFun q:=(1/4:ℝ)•(circleConeFamily G (q.1,q.2.2)-circleConeFamily F (q.1,q.2.1))
  continuous_toFun:=(continuous_const : Continuous (fun _ : I×(ℂ × ℂ)=>(1/4:ℝ))).smul
    (((circleConeFamily_continuous G).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).sub
      ((circleConeFamily_continuous F).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))

theorem quarterConeJointFamily_slice (F G : C(I×Circle,S3)) (s : I) (z : ℂ × ℂ) :
    quarterConeJointFamily F G (s,z)=quarterConeDifference (F.curry s) (G.curry s) z := rfl

def quarterConeJointHomotopy (F G : C(I×Circle,S3)) :
    (quarterConeDifference (F.curry 0) (G.curry 0)).Homotopy
      (quarterConeDifference (F.curry 1) (G.curry 1)) where
  toFun:=quarterConeJointFamily F G
  continuous_toFun:=(quarterConeJointFamily F G).continuous
  map_zero_left _:=rfl
  map_one_left _:=rfl

def quarterConeJointPairHomotopy (F G : C(I×Circle,S3))
    (h : ∀s c e,F (s,c)≠G (s,e)) :
    TopPair.Homotopy (quarterConePair (F.curry 0) (G.curry 0) (h 0))
      (quarterConePair (F.curry 1) (G.curry 1) (h 1)) :=
  TopPair.ofSubsetHomotopy (quarterConeJointHomotopy F G) (by
    intro s z hz
    change z≠0 at hz
    change quarterConeJointFamily F G (s,z)≠0
    rw [quarterConeJointFamily_slice]
    exact fun he=>hz ((quarterConeDifference_zero_iff _ _ (h s) z).mp he))

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]

theorem quarterConeJointPair_homologyFour (R : C) (F G : C(I×Circle,S3))
    (h : ∀s c e,F (s,c)≠G (s,e)) :
    TopPair.singularHomologyMap (quarterConePair (F.curry 0) (G.curry 0) (h 0)) R 4=
      TopPair.singularHomologyMap (quarterConePair (F.curry 1) (G.curry 1) (h 1)) R 4 :=
  (quarterConeJointPairHomotopy F G h).congr_singularHomologyMap R 4

#print axioms quarterConeJointPairHomotopy
end KnotHolonomy.ContractRevision20261109.SourceJointCircleConeHomotopy
