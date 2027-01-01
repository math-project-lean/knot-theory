import KnotHolonomy.ContractRevision20261109.SourceCapOneSidedLevelHomotopy

/-! The actual four finite local normal maps reduce to the same positive or
negative angular pushoff of the first original loop, with the second loop
on the same original surface. The allowed radius is arbitrary; the actual
caller selects one from x,d. This is a relative H4 equality, not an assigned
linking/intersection number. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology CategoryTheory Limits
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceCapFiniteSignedNormal
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualCapNormalCharts
open SourceActualCurtainRibbonInjectivity SourceCapAngularNormalBox
open SourceCapFiniteRepresentativeLocation SourceCapFiniteLocalNormal
open SourceCapSmallConePair SourceCapLocalPairLevelSlide SourceCapFiniteLocalSlide
open SourceCapOneSidedLevelHomotopy

def capSignedNormalLevel (a : ℝ) (secondPositive : Bool) : ℝ :=
  if secondPositive then -a else a

theorem capSignedNormalLevel_norm (a : ℝ) (ha : 0≤a) (secondPositive : Bool) :
    ‖capSignedNormalLevel a secondPositive‖=a := by
  cases secondPositive <;> simp [capSignedNormalLevel,Real.norm_of_nonneg ha]

theorem capSignedNormalLevel_ne_zero (a : ℝ) (ha : 0<a) (secondPositive : Bool) :
    capSignedNormalLevel a secondPositive≠0 := by
  cases secondPositive <;> simp [capSignedNormalLevel,ha.ne']

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capFiniteLocalGap_same_side (a : ℝ) (ha : 0<a) (positive other : Bool) :
    (0<capFiniteLocalGap x d positive other ∧ 0<capSignedNormalLevel a other) ∨
      (capFiniteLocalGap x d positive other<0 ∧ capSignedNormalLevel a other<0) := by
  have h:=capFiniteLocalGap_sign x d positive other
  cases other with
  | false =>
    exact Or.inl ⟨by simpa only [Bool.false_eq_true,reduceIte] using h,
      by simpa only [capSignedNormalLevel,Bool.false_eq_true,reduceIte] using ha⟩
  | true =>
    exact Or.inr ⟨by simpa only [reduceIte] using h,
      by simpa only [capSignedNormalLevel,reduceIte] using (neg_neg_of_pos ha)⟩

def capSignedAngularNormalPair {p q : CapSurface x} (γ : Path p p) (η : Path q q)
    (a : ℝ) (ha : 0<a) (haW : a≤curtainRibbonWidth x d) (other : Bool) :
    coneProductPuncturedPair ⟶ ambientFourPuncturedPair :=
  capSmallConeDifferencePair x d (capSignedNormalLevel a other) 0
    (by rw [capSignedNormalLevel_norm a ha.le];exact haW)
    (by simpa only [norm_zero] using (curtainRibbonWidth_pos x d).le)
    (capSignedNormalLevel_ne_zero a ha other)
    (capOriginalInteriorCircle x d γ) (capOriginalInteriorCircle x d η)

def capFiniteLocalSignedHomotopy {p q : CapSurface x} (γ : Path p p) (η : Path q q)
    (a : ℝ) (ha : 0<a) (haW : a≤curtainRibbonWidth x d) (positive other : Bool) :
    TopPair.Homotopy (capFiniteLocalCenteredPair x d γ η positive other)
      (capSignedAngularNormalPair x d γ η a ha haW other) :=
  capSmallConeOneSidePairHomotopy x d _ _
    (capFiniteLocalGap_bound x d positive other)
    (by rw [capSignedNormalLevel_norm a ha.le];exact haW)
    (capFiniteLocalGap_same_side x d a ha positive other)
    (capOriginalInteriorCircle x d γ) (capOriginalInteriorCircle x d η)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]

theorem capActualSmallDifference_homologyFour_signed (R : C)
    {p q : CapSurface x} (γ : Path p p) (η : Path q q)
    (a : ℝ) (ha : 0<a) (haW : a≤curtainRibbonWidth x d) (positive other : Bool) :
    TopPair.singularHomologyMap (capActualSmallDifferencePair x d γ η positive other) R 4=
      TopPair.singularHomologyMap (capSignedAngularNormalPair x d γ η a ha haW other) R 4 := by
  calc
    _=TopPair.singularHomologyMap (capFiniteLocalCenteredPair x d γ η positive other) R 4:=
      capActualSmallDifference_homologyFour_centered x d R γ η positive other
    _=_:=(capFiniteLocalSignedHomotopy x d γ η a ha haW positive other).congr_singularHomologyMap R 4

theorem capActualSmallDifference_homologyFour_original_radius (R : C)
    {p q : CapSurface x} (γ : Path p p) (η : Path q q) (positive other : Bool) :
    TopPair.singularHomologyMap (capActualSmallDifferencePair x d γ η positive other) R 4=
      TopPair.singularHomologyMap (capSignedAngularNormalPair x d γ η
        (capIntersectionAmplitude x d) (capIntersectionAmplitude_pos x d)
        ((capIntersectionAmplitude_bound x d).trans (capAngularBoxWidth_ribbon x d)) other) R 4 :=
  capActualSmallDifference_homologyFour_signed x d R γ η _ _ _ positive other

#print axioms capFiniteLocalSignedHomotopy
#print axioms capActualSmallDifference_homologyFour_original_radius
end KnotHolonomy.ContractRevision20261109.SourceCapFiniteSignedNormal
