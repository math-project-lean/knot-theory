import SC24HighDegreePrimitive
import SC24FiniteCupLeibniz

universe uRaw36

/-! The actual cup homotopies above degree four, on the original absolute
and relative admissible complexes. These include FIRST conjugation. The
primitive is the P029 correction; every above-dimensional native wedge is
zero on the same four-dimensional tangent fibers. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC01 SC20Actual SC22 SC28ComplexPairing
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance : ∀ k, AddCommGroup (OmegaF x d n hn k) := filledGroups x d n hn
local instance : ∀ k, Module ℂ (OmegaF x d n hn k) := filledMods x d n hn
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn

theorem absoluteIntegration_closed (k : ℕ) (a : OmegaF x d n hn k)
    (ha : dFilled x d n hn k a = 0) :
    cochainD (actualSmoothSingular x d n hn) k (absoluteIntegration x d n hn k a) = 0 := by
  rw [absoluteIntegration_stokes, ha, absoluteIntegration_zero]

theorem relativeIntegration_closed (k : ℕ) (a : Erel x d n hn k)
    (ha : dRel x d n hn k a = 0) :
    relativeCochainD (filledSmoothBoundaryPair x d n hn) k
      (relativeIntegration x d n hn k a) = 0 := by
  rw [relativeIntegration_stokes, ha, relativeIntegration_zero]

theorem integralAWCup_closed (p q : ℕ) (a : OmegaF x d n hn p)
    (b : OmegaF x d n hn q) (ha : dFilled x d n hn p a = 0)
    (hb : dFilled x d n hn q b = 0) :
    cochainD (actualSmoothSingular x d n hn) (p+q)
      (awCup (actualSmoothSingular x d n hn) p q
        (absoluteIntegration x d n hn p a) (absoluteIntegration x d n hn q b)) = 0 := by
  by_cases hp : p < 5
  · by_cases hq : q < 5
    · exact finiteCup_closed _ ⟨p,hp⟩ ⟨q,hq⟩ _ _
        (absoluteIntegration_closed x d n hn p a ha)
        (absoluteIntegration_closed x d n hn q b hb)
    · have hb0 : b = 0 := filledForm_high_zero x d n hn q (by omega) b
      rw [hb0, absoluteIntegration_zero, awCup_zero_right]
      exact comp_zero
  · have ha0 : a = 0 := filledForm_high_zero x d n hn p (by omega) a
    rw [ha0, absoluteIntegration_zero, awCup_zero_left]
    exact comp_zero

theorem integralRelativeAWCup_closed (p q : ℕ) (a : Erel x d n hn p)
    (b : OmegaF x d n hn q) (ha : dRel x d n hn p a = 0)
    (hb : dFilled x d n hn q b = 0) :
    relativeCochainD (filledSmoothBoundaryPair x d n hn) (p+q)
      (relativeAWCup (filledSmoothBoundaryPair x d n hn) p q
        (relativeIntegration x d n hn p a) (absoluteIntegration x d n hn q b)) = 0 := by
  by_cases hp : p < 5
  · by_cases hq : q < 5
    · exact finiteRelativeCup_closed _ ⟨p,hp⟩ ⟨q,hq⟩ _ _
        (relativeIntegration_closed x d n hn p a ha)
        (absoluteIntegration_closed x d n hn q b hb)
    · have hb0 : b = 0 := filledForm_high_zero x d n hn q (by omega) b
      rw [hb0, absoluteIntegration_zero, relativeCup_zero_right]
      exact comp_zero
  · have ha0 : a = 0 := Subtype.ext (filledForm_high_zero x d n hn p (by omega) a.val)
    rw [ha0, relativeIntegration_zero, relativeCup_zero_left]
    exact comp_zero

theorem firstIntegrationCup_closed (p q : ℕ) (a : Erel x d n hn p)
    (b : OmegaF x d n hn q) (ha : dRel x d n hn p a = 0)
    (hb : dFilled x d n hn q b = 0) :
    relativeCochainD (filledSmoothBoundaryPair x d n hn) (p+q)
      (firstIntegrationCup x d n hn p q a b) = 0 := by
  by_cases hp : p < 5
  · by_cases hq : q < 5
    · exact finiteFirstCup_closed _ ⟨p,hp⟩ ⟨q,hq⟩ _ _
        (relativeIntegration_closed x d n hn p a ha)
        (absoluteIntegration_closed x d n hn q b hb)
    · have hb0 : b = 0 := filledForm_high_zero x d n hn q (by omega) b
      rw [firstIntegrationCup, firstAWCup, hb0, absoluteIntegration_zero, relativeCup_zero_right]
      exact comp_zero
  · have ha0 : a = 0 := Subtype.ext (filledForm_high_zero x d n hn p (by omega) a.val)
    rw [firstIntegrationCup, firstAWCup, ha0, relativeIntegration_zero,
      conjugateRelative_zero, relativeCup_zero_left]
    exact comp_zero

variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
include raw

theorem absolute_high_any_primitive_exists (k : ℕ) (hk : 4 < k)
    (c : Cochain (actualSmoothSingular x d n hn) k)
    (hc : cochainD (actualSmoothSingular x d n hn) k c = 0) :
    ∃ H : Cochain (actualSmoothSingular x d n hn) (k-1),
      ((actualSmoothSingular x d n hn).chainComplex rationalCoeff).d k (k-1) ≫ H = c := by
  cases k with
  | zero => omega
  | succ k => exact absolute_high_primitive_exists x d n hn raw k hk c hc

theorem relative_high_any_primitive_exists (k : ℕ) (hk : 4 < k)
    (c : RelativeCochain (filledSmoothBoundaryPair x d n hn) k)
    (hc : relativeCochainD (filledSmoothBoundaryPair x d n hn) k c = 0) :
    ∃ H : RelativeCochain (filledSmoothBoundaryPair x d n hn) (k-1),
      ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).d k (k-1) ≫ H = c := by
  cases k with
  | zero => omega
  | succ k => exact relative_high_primitive_exists x d n hn raw k hk c hc

def absoluteAboveFourPrimitive (p q : ℕ) (hpq : 4 < p+q)
    (a : OmegaF x d n hn p) (b : OmegaF x d n hn q)
    (ha : dFilled x d n hn p a = 0) (hb : dFilled x d n hn q b = 0) :
    Cochain (actualSmoothSingular x d n hn) (p+q-1) :=
  - Classical.choose (absolute_high_any_primitive_exists x d n hn raw (p+q) hpq _
    (integralAWCup_closed x d n hn p q a b ha hb))

theorem absoluteAboveFourPrimitive_boundary (p q : ℕ) (hpq : 4 < p+q)
    (a : OmegaF x d n hn p) (b : OmegaF x d n hn q)
    (ha : dFilled x d n hn p a = 0) (hb : dFilled x d n hn q b = 0)
    (wedge : OmegaF x d n hn (p+q)) :
    ((actualSmoothSingular x d n hn).chainComplex rationalCoeff).d (p+q) (p+q-1) ≫
      absoluteAboveFourPrimitive x d n hn raw p q hpq a b ha hb =
      absoluteIntegration x d n hn (p+q) wedge -
        awCup (actualSmoothSingular x d n hn) p q
          (absoluteIntegration x d n hn p a) (absoluteIntegration x d n hn q b) := by
  have hw : wedge = 0 := filledForm_high_zero x d n hn (p+q) hpq wedge
  rw [hw, absoluteIntegration_zero, zero_sub, absoluteAboveFourPrimitive, comp_neg]
  exact congrArg Neg.neg (Classical.choose_spec
    (absolute_high_any_primitive_exists x d n hn raw (p+q) hpq _
      (integralAWCup_closed x d n hn p q a b ha hb)))

def relativeAboveFourPrimitive (p q : ℕ) (hpq : 4 < p+q)
    (a : Erel x d n hn p) (b : OmegaF x d n hn q)
    (ha : dRel x d n hn p a = 0) (hb : dFilled x d n hn q b = 0) :
    RelativeCochain (filledSmoothBoundaryPair x d n hn) (p+q-1) :=
  - Classical.choose (relative_high_any_primitive_exists x d n hn raw (p+q) hpq _
    (integralRelativeAWCup_closed x d n hn p q a b ha hb))

theorem relativeAboveFourPrimitive_boundary (p q : ℕ) (hpq : 4 < p+q)
    (a : Erel x d n hn p) (b : OmegaF x d n hn q)
    (ha : dRel x d n hn p a = 0) (hb : dFilled x d n hn q b = 0)
    (wedge : Erel x d n hn (p+q)) :
    ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).d (p+q) (p+q-1) ≫
      relativeAboveFourPrimitive x d n hn raw p q hpq a b ha hb =
      relativeIntegration x d n hn (p+q) wedge -
        relativeAWCup (filledSmoothBoundaryPair x d n hn) p q
          (relativeIntegration x d n hn p a) (absoluteIntegration x d n hn q b) := by
  have hw : wedge = 0 := Subtype.ext (filledForm_high_zero x d n hn (p+q) hpq wedge.val)
  rw [hw, relativeIntegration_zero, zero_sub, relativeAboveFourPrimitive, comp_neg]
  exact congrArg Neg.neg (Classical.choose_spec
    (relative_high_any_primitive_exists x d n hn raw (p+q) hpq _
      (integralRelativeAWCup_closed x d n hn p q a b ha hb)))

def firstAboveFourPrimitive (p q : ℕ) (hpq : 4 < p+q)
    (a : Erel x d n hn p) (b : OmegaF x d n hn q)
    (ha : dRel x d n hn p a = 0) (hb : dFilled x d n hn q b = 0) :
    RelativeCochain (filledSmoothBoundaryPair x d n hn) (p+q-1) :=
  - Classical.choose (relative_high_any_primitive_exists x d n hn raw (p+q) hpq _
    (firstIntegrationCup_closed x d n hn p q a b ha hb))

theorem firstAboveFourPrimitive_boundary (p q : ℕ) (hpq : 4 < p+q)
    (a : Erel x d n hn p) (b : OmegaF x d n hn q)
    (ha : dRel x d n hn p a = 0) (hb : dFilled x d n hn q b = 0)
    (wedge : Erel x d n hn (p+q)) :
    ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).d (p+q) (p+q-1) ≫
      firstAboveFourPrimitive x d n hn raw p q hpq a b ha hb =
      relativeIntegration x d n hn (p+q) wedge - firstIntegrationCup x d n hn p q a b := by
  have hw : wedge = 0 := Subtype.ext (filledForm_high_zero x d n hn (p+q) hpq wedge.val)
  rw [hw, relativeIntegration_zero, zero_sub, firstAboveFourPrimitive, comp_neg]
  exact congrArg Neg.neg (Classical.choose_spec
    (relative_high_any_primitive_exists x d n hn raw (p+q) hpq _
      (firstIntegrationCup_closed x d n hn p q a b ha hb)))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
