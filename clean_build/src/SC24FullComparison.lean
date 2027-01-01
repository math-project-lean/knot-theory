import SC24FullWedge
import SC24LowerComparison

universe uRaw36

/-! Complete all-degree closed-input wedge/cup homotopies on the original
filled scalar complexes. The finite affine prisms cover all nonzero products
through degree four; the pinned P029 correction gives the actual primitive
above the tangent dimension, including nonzero cup cochains there. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC01 SC20Actual SC22 SC22Deck
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn

def finiteAbsolutePrimitive : (p q : ℕ) → SC01.OmegaF x d n hn p →
    SC01.OmegaF x d n hn q → Cochain (actualSmoothSingular x d n hn) (p+q-1)
  | 0,0,a,b => 0
  | 0,1,a,b => lowerPrismCochain x d n hn .s01 a b
  | 0,2,a,b => lowerPrismCochain x d n hn .s02 a b
  | 0,3,a,b => lowerPrismCochain x d n hn .s03 a b
  | 0,4,a,b => prismCochain x d n hn 0 a b
  | 1,0,a,b => lowerPrismCochain x d n hn .s10 a b
  | 1,1,a,b => lowerPrismCochain x d n hn .s11 a b
  | 1,2,a,b => lowerPrismCochain x d n hn .s12 a b
  | 1,3,a,b => prismCochain x d n hn 1 a b
  | 2,0,a,b => lowerPrismCochain x d n hn .s20 a b
  | 2,1,a,b => lowerPrismCochain x d n hn .s21 a b
  | 2,2,a,b => prismCochain x d n hn 2 a b
  | 3,0,a,b => lowerPrismCochain x d n hn .s30 a b
  | 3,1,a,b => prismCochain x d n hn 3 a b
  | 4,0,a,b => prismCochain x d n hn 4 a b
  | _,_,_,_ => 0

def finiteRelativePrimitive : (p q : ℕ) → SC01.Erel x d n hn p →
    SC01.OmegaF x d n hn q → RelativeCochain (filledSmoothBoundaryPair x d n hn) (p+q-1)
  | 0,0,a,b => 0
  | 0,1,a,b => relativeLowerPrismCochain x d n hn .s01 a b
  | 0,2,a,b => relativeLowerPrismCochain x d n hn .s02 a b
  | 0,3,a,b => relativeLowerPrismCochain x d n hn .s03 a b
  | 0,4,a,b => relativePrismCochain x d n hn 0 a b
  | 1,0,a,b => relativeLowerPrismCochain x d n hn .s10 a b
  | 1,1,a,b => relativeLowerPrismCochain x d n hn .s11 a b
  | 1,2,a,b => relativeLowerPrismCochain x d n hn .s12 a b
  | 1,3,a,b => relativePrismCochain x d n hn 1 a b
  | 2,0,a,b => relativeLowerPrismCochain x d n hn .s20 a b
  | 2,1,a,b => relativeLowerPrismCochain x d n hn .s21 a b
  | 2,2,a,b => relativePrismCochain x d n hn 2 a b
  | 3,0,a,b => relativeLowerPrismCochain x d n hn .s30 a b
  | 3,1,a,b => relativePrismCochain x d n hn 3 a b
  | 4,0,a,b => relativePrismCochain x d n hn 4 a b
  | _,_,_,_ => 0

variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

def fullAbsolutePrimitive (p q : ℕ) (a : OmegaF x d n hn p) (b : OmegaF x d n hn q)
    (ha : dFilled x d n hn p a = 0) (hb : dFilled x d n hn q b = 0) :
    Cochain (actualSmoothSingular x d n hn) (p+q-1) :=
  if h : 4 < p+q then absoluteAboveFourPrimitive x d n hn raw p q h a b ha hb
  else finiteAbsolutePrimitive x d n hn p q a b

def fullRelativePrimitive (p q : ℕ) (a : Erel x d n hn p) (b : OmegaF x d n hn q)
    (ha : dRel x d n hn p a = 0) (hb : dFilled x d n hn q b = 0) :
    RelativeCochain (filledSmoothBoundaryPair x d n hn) (p+q-1) :=
  if h : 4 < p+q then relativeAboveFourPrimitive x d n hn raw p q h a b ha hb
  else finiteRelativePrimitive x d n hn p q a b

theorem full_wedge_cup_coboundary (p q : ℕ) (a : OmegaF x d n hn p) (b : OmegaF x d n hn q)
    (ha : dFilled x d n hn p a = 0) (hb : dFilled x d n hn q b = 0) :
    ((actualSmoothSingular x d n hn).chainComplex rationalCoeff).d (p+q) (p+q-1) ≫
        fullAbsolutePrimitive x d n hn raw p q a b ha hb =
      absoluteIntegration x d n hn (p+q) (filledFullWedge x d n hn p q a b) -
        awCup (actualSmoothSingular x d n hn) p q
          (absoluteIntegration x d n hn p a) (absoluteIntegration x d n hn q b) := by
  unfold fullAbsolutePrimitive
  split_ifs with h
  · exact absoluteAboveFourPrimitive_boundary x d n hn raw p q h a b ha hb _
  · have hp : p ≤ 4 := by omega
    have hq : q ≤ 4 := by omega
    interval_cases p <;> interval_cases q
    all_goals try omega
    · change _ ≫ (0 : Cochain _ 0) = _
      rw [comp_zero]
      exact (sub_eq_zero.mpr (zero_wedge_cup x d n hn a b)).symm
    · exact lower_wedge_cup_coboundary x d n hn .s01 a b ha hb
    · exact lower_wedge_cup_coboundary x d n hn .s02 a b ha hb
    · exact lower_wedge_cup_coboundary x d n hn .s03 a b ha hb
    · exact wedge_cup_coboundary x d n hn 0 a b ha hb
    · exact lower_wedge_cup_coboundary x d n hn .s10 a b ha hb
    · exact lower_wedge_cup_coboundary x d n hn .s11 a b ha hb
    · exact lower_wedge_cup_coboundary x d n hn .s12 a b ha hb
    · exact wedge_cup_coboundary x d n hn 1 a b ha hb
    · exact lower_wedge_cup_coboundary x d n hn .s20 a b ha hb
    · exact lower_wedge_cup_coboundary x d n hn .s21 a b ha hb
    · exact wedge_cup_coboundary x d n hn 2 a b ha hb
    · exact lower_wedge_cup_coboundary x d n hn .s30 a b ha hb
    · exact wedge_cup_coboundary x d n hn 3 a b ha hb
    · exact wedge_cup_coboundary x d n hn 4 a b ha hb

theorem full_relative_wedge_cup_coboundary (p q : ℕ) (a : Erel x d n hn p)
    (b : OmegaF x d n hn q) (ha : dRel x d n hn p a = 0) (hb : dFilled x d n hn q b = 0) :
    ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).d (p+q) (p+q-1) ≫
        fullRelativePrimitive x d n hn raw p q a b ha hb =
      relativeIntegration x d n hn (p+q) (relativeFullWedge x d n hn p q a b) -
        relativeAWCup (filledSmoothBoundaryPair x d n hn) p q
          (relativeIntegration x d n hn p a) (absoluteIntegration x d n hn q b) := by
  have haF : dFilled x d n hn p a.val = 0 := congrArg Subtype.val ha
  unfold fullRelativePrimitive
  split_ifs with h
  · exact relativeAboveFourPrimitive_boundary x d n hn raw p q h a b ha hb _
  · have hp : p ≤ 4 := by omega
    have hq : q ≤ 4 := by omega
    interval_cases p <;> interval_cases q
    all_goals try omega
    · change _ ≫ (0 : RelativeCochain _ 0) = _
      rw [comp_zero]
      exact (sub_eq_zero.mpr (relative_zero_wedge_cup x d n hn a b)).symm
    · exact lower_relative_wedge_cup_coboundary x d n hn .s01 a b haF hb
    · exact lower_relative_wedge_cup_coboundary x d n hn .s02 a b haF hb
    · exact lower_relative_wedge_cup_coboundary x d n hn .s03 a b haF hb
    · exact relative_wedge_cup_coboundary x d n hn 0 a b haF hb
    · exact lower_relative_wedge_cup_coboundary x d n hn .s10 a b haF hb
    · exact lower_relative_wedge_cup_coboundary x d n hn .s11 a b haF hb
    · exact lower_relative_wedge_cup_coboundary x d n hn .s12 a b haF hb
    · exact relative_wedge_cup_coboundary x d n hn 1 a b haF hb
    · exact lower_relative_wedge_cup_coboundary x d n hn .s20 a b haF hb
    · exact lower_relative_wedge_cup_coboundary x d n hn .s21 a b haF hb
    · exact relative_wedge_cup_coboundary x d n hn 2 a b haF hb
    · exact lower_relative_wedge_cup_coboundary x d n hn .s30 a b haF hb
    · exact relative_wedge_cup_coboundary x d n hn 3 a b haF hb
    · exact relative_wedge_cup_coboundary x d n hn 4 a b haF hb

theorem relativeConjugate_closed_native (p : ℕ) (a : Erel x d n hn p)
    (ha : dRel x d n hn p a = 0) :
    dRel x d n hn p (conjugateRelative x d n hn p a) = 0 := by
  apply Subtype.ext
  exact conjugateFilled_closed x d n hn p a.val (congrArg Subtype.val ha)

def fullFirstPrimitive (p q : ℕ) (a : Erel x d n hn p) (b : OmegaF x d n hn q)
    (ha : dRel x d n hn p a = 0) (hb : dFilled x d n hn q b = 0) :
    RelativeCochain (filledSmoothBoundaryPair x d n hn) (p+q-1) :=
  fullRelativePrimitive x d n hn raw p q (conjugateRelative x d n hn p a) b
    (relativeConjugate_closed_native x d n hn p a ha) hb

theorem full_first_wedge_cup_coboundary (p q : ℕ) (a : Erel x d n hn p)
    (b : OmegaF x d n hn q) (ha : dRel x d n hn p a = 0) (hb : dFilled x d n hn q b = 0) :
    ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).d (p+q) (p+q-1) ≫
        fullFirstPrimitive x d n hn raw p q a b ha hb =
      relativeIntegration x d n hn (p+q) (firstFullWedge x d n hn p q a b) -
        firstIntegrationCup x d n hn p q a b := by
  rw [firstIntegrationCup_conjugation]
  exact full_relative_wedge_cup_coboundary x d n hn raw p q
    (conjugateRelative x d n hn p a) b (relativeConjugate_closed_native x d n hn p a ha) hb

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
