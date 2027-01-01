import KnotHolonomy.ContractRevision20261109.SourceCircleConeFamily
import KnotHolonomy.ContractRevision20261109.SourceCapSmallConePair
import KnotHolonomy.ContractRevision20261109.SourceCapLocalPairLevelSlide

/-! Joint sphere homotopies disjoint from the fixed second circle induce
actual B-minus-A homotopies of the local punctured four-dimensional pair.
The cone centres are included using the proved exact radial norm bound. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology CategoryTheory Limits
open scoped unitInterval
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceDisjointCircleConeHomotopy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open SourceCircleRadialCone SourceCircleConeFamily SourceCapSmallConePair

def quarterConeDifference (f g : C(Circle,S3)) : C(ℂ × ℂ,E4) where
  toFun z:=(1/4:ℝ)•circleConeDifference f g z
  continuous_toFun:=(continuous_const : Continuous (fun _ : ℂ × ℂ=>(1/4:ℝ))).smul
    (circleConeDifference f g).continuous

theorem quarterConeDifference_zero_iff (f g : C(Circle,S3))
    (h : ∀c e,f c≠g e) (z : ℂ × ℂ) : quarterConeDifference f g z=0 ↔ z=0 := by
  change (1/4:ℝ)•circleConeDifference f g z=0 ↔ z=0
  rw [smul_eq_zero]
  simp only [show (1/4:ℝ)≠0 by norm_num,false_or]
  exact circleConeDifference_zero_iff f g h z

def quarterConePair (f g : C(Circle,S3)) (h : ∀c e,f c≠g e) :
    coneProductPuncturedPair ⟶ ambientFourPuncturedPair :=
  TopPair.ofSubsetMap (TopCat.ofHom (quarterConeDifference f g)) (by
    intro z hz
    change z≠0 at hz
    change quarterConeDifference f g z≠0
    exact fun he=>hz ((quarterConeDifference_zero_iff f g h z).mp he))

variable {f₀ f₁ : C(Circle,S3)}

def quarterConeHomotopy (H : f₀.Homotopy f₁) (g : C(Circle,S3)) :
    (quarterConeDifference f₀ g).Homotopy (quarterConeDifference f₁ g) where
  toFun q:=(1/4:ℝ)•(circleRadialCone g q.2.2-
    circleConeFamily H.toContinuousMap (q.1,q.2.1))
  continuous_toFun:=(continuous_const : Continuous (fun _ : I × (ℂ × ℂ)=>(1/4:ℝ))).smul
    (((circleRadialCone_continuous g).comp (continuous_snd.comp continuous_snd)).sub
      ((circleConeFamily_continuous H.toContinuousMap).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))
  map_zero_left:=by
    intro z
    have he:H.toContinuousMap.curry (0:I)=f₀:=by
      apply ContinuousMap.ext
      intro c
      exact H.map_zero_left c
    change (1/4:ℝ)•(circleRadialCone g z.2-
      circleRadialCone (H.toContinuousMap.curry (0:I)) z.1)=_
    rw [he]
    rfl
  map_one_left:=by
    intro z
    have he:H.toContinuousMap.curry (1:I)=f₁:=by
      apply ContinuousMap.ext
      intro c
      exact H.map_one_left c
    change (1/4:ℝ)•(circleRadialCone g z.2-
      circleRadialCone (H.toContinuousMap.curry (1:I)) z.1)=_
    rw [he]
    rfl

theorem quarterConeHomotopy_slice (H : f₀.Homotopy f₁) (g : C(Circle,S3))
    (s : I) (z : ℂ × ℂ) : quarterConeHomotopy H g (s,z)=
      quarterConeDifference (H.toContinuousMap.curry s) g z := rfl

def quarterConePairHomotopy (H : f₀.Homotopy f₁) (g : C(Circle,S3))
    (h : ∀s c e,H (s,c)≠g e) :
    TopPair.Homotopy (quarterConePair f₀ g (by
      intro c e
      exact fun he=>h (0:I) c e ((H.map_zero_left c).trans he)))
      (quarterConePair f₁ g (by
        intro c e
        exact fun he=>h (1:I) c e ((H.map_one_left c).trans he))) :=
  TopPair.ofSubsetHomotopy (quarterConeHomotopy H g) (by
    intro s z hz
    change z≠0 at hz
    change quarterConeHomotopy H g (s,z)≠0
    rw [quarterConeHomotopy_slice]
    exact fun he=>hz ((quarterConeDifference_zero_iff _ g (h s) z).mp he))

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]

theorem quarterConePair_homologyFour (R : C) (H : f₀.Homotopy f₁) (g : C(Circle,S3))
    (h : ∀s c e,H (s,c)≠g e) :
    TopPair.singularHomologyMap (quarterConePair f₀ g (by
      intro c e
      exact fun he=>h (0:I) c e ((H.map_zero_left c).trans he))) R 4=
    TopPair.singularHomologyMap (quarterConePair f₁ g (by
      intro c e
      exact fun he=>h (1:I) c e ((H.map_one_left c).trans he))) R 4 :=
  (quarterConePairHomotopy H g h).congr_singularHomologyMap R 4

#print axioms quarterConePairHomotopy
#print axioms quarterConePair_homologyFour
end KnotHolonomy.ContractRevision20261109.SourceDisjointCircleConeHomotopy
