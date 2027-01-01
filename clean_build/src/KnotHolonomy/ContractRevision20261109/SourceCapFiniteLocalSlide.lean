import KnotHolonomy.ContractRevision20261109.SourceCapLocalPairLevelSlide

/-! All four actual signed body pairs of the original finite representatives
are reduced to a single nonzero angular level against the actual surface.
Every width/nonzero condition is supplied from the same x,d. The displayed
relative homology equality is not yet a Gauss-linking value. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology CategoryTheory Limits
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceCapFiniteLocalSlide
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualCapNormalCharts
open SourceActualCurtainRibbonInjectivity SourceCapAngularNormalBox
open SourceCapFiniteRepresentativeLocation SourceCapFiniteLocalNormal
open SourceCapSmallConePair SourceCapLocalPairLevelSlide

theorem finiteBodyOffset_norm (a : ℝ) (ha : 0≤a) (positive : Bool) :
    ‖capFiniteBodyOffset a positive‖=a := by
  cases positive <;> simp [capFiniteBodyOffset,Real.norm_of_nonneg ha]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capFiniteLocalGap (positive other : Bool) : ℝ :=
  capFiniteBodyOffset (capIntersectionAmplitude x d) positive-
    capFiniteBodyOffset (2*capIntersectionAmplitude x d) other

theorem capFiniteLocalGap_ne_zero (positive other : Bool) :
    capFiniteLocalGap x d positive other≠0 :=
  sub_ne_zero.mpr (capFiniteBodyOffset_ne _ _ (capIntersectionAmplitude_pos x d)
    (capIntersectionDouble_pos x d) (capIntersectionAmplitudes_ne x d) positive other)

theorem capFiniteLocalGap_bound (positive other : Bool) :
    ‖capFiniteLocalGap x d positive other‖≤curtainRibbonWidth x d := by
  have h0:=capAngularBoxWidth_pos x d
  calc
    _≤‖capFiniteBodyOffset (capIntersectionAmplitude x d) positive‖+
        ‖capFiniteBodyOffset (2*capIntersectionAmplitude x d) other‖:=norm_sub_le _ _
    _=3*capIntersectionAmplitude x d:=by
      rw [finiteBodyOffset_norm _ (capIntersectionAmplitude_pos x d).le,
        finiteBodyOffset_norm _ (capIntersectionDouble_pos x d).le]
      ring
    _≤capAngularBoxWidth x d:=by unfold capIntersectionAmplitude;linarith
    _≤curtainRibbonWidth x d:=capAngularBoxWidth_ribbon x d

theorem capFiniteLocalGap_pp : capFiniteLocalGap x d true true= -capIntersectionAmplitude x d := by
  simp only [capFiniteLocalGap,capFiniteBodyOffset,reduceIte]
  ring

theorem capFiniteLocalGap_pn : capFiniteLocalGap x d true false=3*capIntersectionAmplitude x d := by
  simp only [capFiniteLocalGap,capFiniteBodyOffset,Bool.false_eq_true,reduceIte]
  ring

theorem capFiniteLocalGap_np : capFiniteLocalGap x d false true= -(3*capIntersectionAmplitude x d) := by
  simp only [capFiniteLocalGap,capFiniteBodyOffset,Bool.false_eq_true,reduceIte]
  ring

theorem capFiniteLocalGap_nn : capFiniteLocalGap x d false false=capIntersectionAmplitude x d := by
  simp only [capFiniteLocalGap,capFiniteBodyOffset,Bool.false_eq_true,reduceIte]
  ring

theorem capFiniteLocalGap_sign (positive other : Bool) :
    if other then capFiniteLocalGap x d positive other<0 else 0<capFiniteLocalGap x d positive other := by
  have ha:=capIntersectionAmplitude_pos x d
  cases positive <;> cases other <;>
    simp only [Bool.false_eq_true,reduceIte,capFiniteLocalGap_pp,capFiniteLocalGap_pn,capFiniteLocalGap_np,capFiniteLocalGap_nn] <;>
    linarith

def capFiniteLocalCenteredPair {p q : CapSurface x} (γ : Path p p) (η : Path q q)
    (positive other : Bool) : coneProductPuncturedPair ⟶ ambientFourPuncturedPair :=
  capSmallConeDifferencePair x d (capFiniteLocalGap x d positive other) 0
    (capFiniteLocalGap_bound x d positive other)
    (by simpa only [norm_zero] using (curtainRibbonWidth_pos x d).le)
    (capFiniteLocalGap_ne_zero x d positive other)
    (capOriginalInteriorCircle x d γ) (capOriginalInteriorCircle x d η)

def capFiniteLocalCenteringHomotopy {p q : CapSurface x} (γ : Path p p) (η : Path q q)
    (positive other : Bool) :
    TopPair.Homotopy (capActualSmallDifferencePair x d γ η positive other)
      (capFiniteLocalCenteredPair x d γ η positive other) :=
  capSmallConeLevelPairHomotopy x d _ _
    (capFiniteBodyOffset_ribbon x d _ (capIntersectionAmplitude_pos x d)
      (capIntersectionAmplitude_bound x d) positive)
    (capFiniteBodyOffset_ribbon x d _ (capIntersectionDouble_pos x d)
      (capIntersectionDouble_bound x d) other)
    (capFiniteLocalGap_bound x d positive other)
    (capFiniteBodyOffset_ne _ _ (capIntersectionAmplitude_pos x d)
      (capIntersectionDouble_pos x d) (capIntersectionAmplitudes_ne x d) positive other)
    (capOriginalInteriorCircle x d γ) (capOriginalInteriorCircle x d η)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]

theorem capActualSmallDifference_homologyFour_centered (R : C)
    {p q : CapSurface x} (γ : Path p p) (η : Path q q) (positive other : Bool) :
    TopPair.singularHomologyMap (capActualSmallDifferencePair x d γ η positive other) R 4=
      TopPair.singularHomologyMap (capFiniteLocalCenteredPair x d γ η positive other) R 4 :=
  (capFiniteLocalCenteringHomotopy x d γ η positive other).congr_singularHomologyMap R 4

#print axioms capFiniteLocalCenteringHomotopy
#print axioms capActualSmallDifference_homologyFour_centered
end KnotHolonomy.ContractRevision20261109.SourceCapFiniteLocalSlide
