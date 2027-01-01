import P029AD05DualRows

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AD05Dual
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Applications P009Relative P022Homological
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

local notation "U" => P022SelectedOrdered.cover x d n hn raw
local notation "K" => filledSmoothSingular x d n hn
local notation "β" => subsetSingularInclusion (filledBoundary x d n hn)

abbrev absoluteTotal := actualTotalChain K U
abbrev absoluteGlobal := chains K
abbrev relativeTotal := nativeRelativeTotal β K U
abbrev relativeGlobal := filledSmoothRelativeQChains x d n hn

/-- The augmentation of the original signed finite AD05 chain total. -/
def absoluteAugmentation : absoluteTotal x d n hn raw ⟶ absoluteGlobal x d n hn :=
  speciesFullAugmentation K U

/-- The augmentation on the original relative quotient of that same total. -/
def relativeAugmentation : relativeTotal x d n hn raw ⟶ relativeGlobal x d n hn :=
  filledSmoothRelativeAugmentation x d n hn U

theorem absoluteAugmentation_quasiIso : QuasiIso (absoluteAugmentation x d n hn raw) :=
  P022ActualChainComparison.smooth_augmentation x d n hn raw

theorem relativeAugmentation_quasiIso : QuasiIso (relativeAugmentation x d n hn raw) :=
  P022ActualChainComparison.smooth_relative_augmentation x d n hn raw

attribute [local instance] absoluteAugmentation_quasiIso relativeAugmentation_quasiIso

/-- Cochain equivalence from the actual AD05 augmentation and its proved split cone. -/
def absoluteDualEquiv :
    HomotopyEquiv (coefficientDualComplex ℂ complexCoeff (absoluteGlobal x d n hn))
      (coefficientDualComplex ℂ complexCoeff (absoluteTotal x d n hn raw)) :=
  coefficientDualHomotopyEquiv ℂ complexCoeff
    (equivalenceFromSplitCone (absoluteAugmentation x d n hn raw))

@[simp] theorem absoluteDualEquiv_hom :
    (absoluteDualEquiv x d n hn raw).hom =
      coefficientDualMap ℂ complexCoeff (absoluteAugmentation x d n hn raw) := rfl

def absoluteCohomologyIso (q : ℕ) :
    (coefficientDualComplex ℂ complexCoeff (absoluteGlobal x d n hn)).homology q ≅
      (coefficientDualComplex ℂ complexCoeff (absoluteTotal x d n hn raw)).homology q :=
  coefficientCohomologyIsoFromSplitCone ℂ complexCoeff (absoluteAugmentation x d n hn raw) q

@[simp] theorem absoluteCohomologyIso_hom (q : ℕ) :
    (absoluteCohomologyIso x d n hn raw q).hom =
      HomologicalComplex.homologyMap
        (coefficientDualMap ℂ complexCoeff (absoluteAugmentation x d n hn raw)) q := rfl

/-- The inverse representative is a literal cochain on the original global object. -/
def absoluteInverseRepresentative (q : ℕ)
    (a : (absoluteTotal x d n hn raw).X q ⟶ complexCoeff) :
    (absoluteGlobal x d n hn).X q ⟶ complexCoeff :=
  inverseCochainFromSplitCone (absoluteAugmentation x d n hn raw) complexCoeff q a

theorem absoluteInverseRepresentative_closed (q : ℕ)
    (a : (absoluteTotal x d n hn raw).X q ⟶ complexCoeff)
    (ha : (absoluteTotal x d n hn raw).d (q+1) q ≫ a = 0) :
    (absoluteGlobal x d n hn).d (q+1) q ≫
      absoluteInverseRepresentative x d n hn raw q a = 0 :=
  inverseCochainFromSplitCone_closed (absoluteAugmentation x d n hn raw) complexCoeff q a ha

theorem absoluteInverseRepresentative_class (q : ℕ)
    (a : (absoluteTotal x d n hn raw).X q ⟶ complexCoeff)
    (ha : (absoluteTotal x d n hn raw).d (q+1) q ≫ a = 0) :
    (absoluteCohomologyIso x d n hn raw q).inv.hom
      (cochainClass (coefficientDualComplex ℂ complexCoeff (absoluteTotal x d n hn raw)) q a ha) =
    cochainClass (coefficientDualComplex ℂ complexCoeff (absoluteGlobal x d n hn)) q
      (absoluteInverseRepresentative x d n hn raw q a)
      (absoluteInverseRepresentative_closed x d n hn raw q a ha) :=
  coefficientCohomologyIsoFromSplitCone_inverse_class
    (absoluteAugmentation x d n hn raw) complexCoeff ℂ q a ha

/-- A total cocycle lifts to an actual global cocycle modulo the displayed
coboundary supplied by the same split cone; no global comparison is assumed. -/
theorem absolute_cocycle_lift (q : ℕ)
    (r : (absoluteTotal x d n hn raw).X (q+1) ⟶ complexCoeff)
    (hr : (absoluteTotal x d n hn raw).d (q+2) (q+1) ≫ r = 0) :
    ∃ a : (absoluteGlobal x d n hn).X (q+1) ⟶ complexCoeff,
      (absoluteGlobal x d n hn).d (q+2) (q+1) ≫ a = 0 ∧
      ∃ e : (absoluteTotal x d n hn raw).X q ⟶ complexCoeff,
        r - (absoluteAugmentation x d n hn raw).f (q+1) ≫ a =
          (absoluteTotal x d n hn raw).d (q+1) q ≫ e := by
  refine ⟨absoluteInverseRepresentative x d n hn raw (q+1) r,
    absoluteInverseRepresentative_closed x d n hn raw (q+1) r hr, ?_⟩
  exact ⟨(equivalenceFromSplitCone (absoluteAugmentation x d n hn raw)).homotopyHomInvId.symm.hom q (q+1) ≫ r,
    inverseCochainFromSplitCone_coboundary (absoluteAugmentation x d n hn raw) complexCoeff q r hr⟩

theorem absolute_zero_cocycle_lift
    (r : (absoluteTotal x d n hn raw).X 0 ⟶ complexCoeff)
    (hr : (absoluteTotal x d n hn raw).d 1 0 ≫ r = 0) :
    ∃ a : (absoluteGlobal x d n hn).X 0 ⟶ complexCoeff,
      (absoluteGlobal x d n hn).d 1 0 ≫ a = 0 ∧
        r = (absoluteAugmentation x d n hn raw).f 0 ≫ a := by
  exact ⟨absoluteInverseRepresentative x d n hn raw 0 r,
    absoluteInverseRepresentative_closed x d n hn raw 0 r hr,
    inverseCochainFromSplitCone_zero (absoluteAugmentation x d n hn raw) complexCoeff r hr⟩

/-- If a global cocycle becomes exact after this exact augmentation, its
primitive is already a cochain on the original global object. -/
theorem absolute_coboundary_reflect (q : ℕ)
    (b : (absoluteGlobal x d n hn).X (q+1) ⟶ complexCoeff)
    (hb : (absoluteGlobal x d n hn).d (q+2) (q+1) ≫ b = 0)
    (a : (absoluteTotal x d n hn raw).X q ⟶ complexCoeff)
    (ha : (absoluteTotal x d n hn raw).d (q+1) q ≫ a =
      (absoluteAugmentation x d n hn raw).f (q+1) ≫ b) :
    ∃ e : (absoluteGlobal x d n hn).X q ⟶ complexCoeff,
      (absoluteGlobal x d n hn).d (q+1) q ≫ e = b := by
  let f := absoluteAugmentation x d n hn raw
  let g := (HomologicalComplex.shortComplexFunctor' (ModuleCat ℚ)
    (ComplexShape.down ℕ) (q+2) (q+1) q).map f
  haveI : ShortComplex.QuasiIso g :=
    (quasiIsoAt_iff' f (q+2) (q+1) q (by simp) (by simp)).mp inferInstance
  exact dual_short_filling_lift_of_quasiIso g complexCoeff b hb a ha

/-- Exact readback for the other composite, on the original global cocycle. -/
theorem absolute_global_inverse_coboundary (q : ℕ)
    (b : (absoluteGlobal x d n hn).X (q+1) ⟶ complexCoeff)
    (hb : (absoluteGlobal x d n hn).d (q+2) (q+1) ≫ b = 0) :
    b - absoluteInverseRepresentative x d n hn raw (q+1)
      ((absoluteAugmentation x d n hn raw).f (q+1) ≫ b) =
      (absoluteGlobal x d n hn).d (q+1) q ≫
        ((equivalenceFromSplitCone (absoluteAugmentation x d n hn raw)).homotopyInvHomId.symm.hom q (q+1) ≫ b) :=
  pullback_inverseCochainFromSplitCone_coboundary
    (absoluteAugmentation x d n hn raw) complexCoeff q b hb


/-- Cochain equivalence from the actual AD05 augmentation and its proved split cone. -/
def relativeDualEquiv :
    HomotopyEquiv (coefficientDualComplex ℂ complexCoeff (relativeGlobal x d n hn))
      (coefficientDualComplex ℂ complexCoeff (relativeTotal x d n hn raw)) :=
  coefficientDualHomotopyEquiv ℂ complexCoeff
    (equivalenceFromSplitCone (relativeAugmentation x d n hn raw))

@[simp] theorem relativeDualEquiv_hom :
    (relativeDualEquiv x d n hn raw).hom =
      coefficientDualMap ℂ complexCoeff (relativeAugmentation x d n hn raw) := rfl

def relativeCohomologyIso (q : ℕ) :
    (coefficientDualComplex ℂ complexCoeff (relativeGlobal x d n hn)).homology q ≅
      (coefficientDualComplex ℂ complexCoeff (relativeTotal x d n hn raw)).homology q :=
  coefficientCohomologyIsoFromSplitCone ℂ complexCoeff (relativeAugmentation x d n hn raw) q

@[simp] theorem relativeCohomologyIso_hom (q : ℕ) :
    (relativeCohomologyIso x d n hn raw q).hom =
      HomologicalComplex.homologyMap
        (coefficientDualMap ℂ complexCoeff (relativeAugmentation x d n hn raw)) q := rfl

/-- The inverse representative is a literal cochain on the original global object. -/
def relativeInverseRepresentative (q : ℕ)
    (a : (relativeTotal x d n hn raw).X q ⟶ complexCoeff) :
    (relativeGlobal x d n hn).X q ⟶ complexCoeff :=
  inverseCochainFromSplitCone (relativeAugmentation x d n hn raw) complexCoeff q a

theorem relativeInverseRepresentative_closed (q : ℕ)
    (a : (relativeTotal x d n hn raw).X q ⟶ complexCoeff)
    (ha : (relativeTotal x d n hn raw).d (q+1) q ≫ a = 0) :
    (relativeGlobal x d n hn).d (q+1) q ≫
      relativeInverseRepresentative x d n hn raw q a = 0 :=
  inverseCochainFromSplitCone_closed (relativeAugmentation x d n hn raw) complexCoeff q a ha

theorem relativeInverseRepresentative_class (q : ℕ)
    (a : (relativeTotal x d n hn raw).X q ⟶ complexCoeff)
    (ha : (relativeTotal x d n hn raw).d (q+1) q ≫ a = 0) :
    (relativeCohomologyIso x d n hn raw q).inv.hom
      (cochainClass (coefficientDualComplex ℂ complexCoeff (relativeTotal x d n hn raw)) q a ha) =
    cochainClass (coefficientDualComplex ℂ complexCoeff (relativeGlobal x d n hn)) q
      (relativeInverseRepresentative x d n hn raw q a)
      (relativeInverseRepresentative_closed x d n hn raw q a ha) :=
  coefficientCohomologyIsoFromSplitCone_inverse_class
    (relativeAugmentation x d n hn raw) complexCoeff ℂ q a ha

/-- A total cocycle lifts to an actual global cocycle modulo the displayed
coboundary supplied by the same split cone; no global comparison is assumed. -/
theorem relative_cocycle_lift (q : ℕ)
    (r : (relativeTotal x d n hn raw).X (q+1) ⟶ complexCoeff)
    (hr : (relativeTotal x d n hn raw).d (q+2) (q+1) ≫ r = 0) :
    ∃ a : (relativeGlobal x d n hn).X (q+1) ⟶ complexCoeff,
      (relativeGlobal x d n hn).d (q+2) (q+1) ≫ a = 0 ∧
      ∃ e : (relativeTotal x d n hn raw).X q ⟶ complexCoeff,
        r - (relativeAugmentation x d n hn raw).f (q+1) ≫ a =
          (relativeTotal x d n hn raw).d (q+1) q ≫ e := by
  refine ⟨relativeInverseRepresentative x d n hn raw (q+1) r,
    relativeInverseRepresentative_closed x d n hn raw (q+1) r hr, ?_⟩
  exact ⟨(equivalenceFromSplitCone (relativeAugmentation x d n hn raw)).homotopyHomInvId.symm.hom q (q+1) ≫ r,
    inverseCochainFromSplitCone_coboundary (relativeAugmentation x d n hn raw) complexCoeff q r hr⟩

theorem relative_zero_cocycle_lift
    (r : (relativeTotal x d n hn raw).X 0 ⟶ complexCoeff)
    (hr : (relativeTotal x d n hn raw).d 1 0 ≫ r = 0) :
    ∃ a : (relativeGlobal x d n hn).X 0 ⟶ complexCoeff,
      (relativeGlobal x d n hn).d 1 0 ≫ a = 0 ∧
        r = (relativeAugmentation x d n hn raw).f 0 ≫ a := by
  exact ⟨relativeInverseRepresentative x d n hn raw 0 r,
    relativeInverseRepresentative_closed x d n hn raw 0 r hr,
    inverseCochainFromSplitCone_zero (relativeAugmentation x d n hn raw) complexCoeff r hr⟩

/-- If a global cocycle becomes exact after this exact augmentation, its
primitive is already a cochain on the original global object. -/
theorem relative_coboundary_reflect (q : ℕ)
    (b : (relativeGlobal x d n hn).X (q+1) ⟶ complexCoeff)
    (hb : (relativeGlobal x d n hn).d (q+2) (q+1) ≫ b = 0)
    (a : (relativeTotal x d n hn raw).X q ⟶ complexCoeff)
    (ha : (relativeTotal x d n hn raw).d (q+1) q ≫ a =
      (relativeAugmentation x d n hn raw).f (q+1) ≫ b) :
    ∃ e : (relativeGlobal x d n hn).X q ⟶ complexCoeff,
      (relativeGlobal x d n hn).d (q+1) q ≫ e = b := by
  let f := relativeAugmentation x d n hn raw
  let g := (HomologicalComplex.shortComplexFunctor' (ModuleCat ℚ)
    (ComplexShape.down ℕ) (q+2) (q+1) q).map f
  haveI : ShortComplex.QuasiIso g :=
    (quasiIsoAt_iff' f (q+2) (q+1) q (by simp) (by simp)).mp inferInstance
  exact dual_short_filling_lift_of_quasiIso g complexCoeff b hb a ha

/-- Exact readback for the other composite, on the original global cocycle. -/
theorem relative_global_inverse_coboundary (q : ℕ)
    (b : (relativeGlobal x d n hn).X (q+1) ⟶ complexCoeff)
    (hb : (relativeGlobal x d n hn).d (q+2) (q+1) ≫ b = 0) :
    b - relativeInverseRepresentative x d n hn raw (q+1)
      ((relativeAugmentation x d n hn raw).f (q+1) ≫ b) =
      (relativeGlobal x d n hn).d (q+1) q ≫
        ((equivalenceFromSplitCone (relativeAugmentation x d n hn raw)).homotopyInvHomId.symm.hom q (q+1) ≫ b) :=
  pullback_inverseCochainFromSplitCone_coboundary
    (relativeAugmentation x d n hn raw) complexCoeff q b hb

/-- The absolute and relative augmentations consume the same original
quotient map. This is an equality of actual maps before taking cohomology. -/
theorem augmentation_quotient_precompose (q : ℕ)
    (a : (relativeGlobal x d n hn).X q ⟶ complexCoeff) :
    (relativeTotalπ U (boundaryLE β K)).f q ≫
      ((relativeAugmentation x d n hn raw).f q ≫ a) =
    (absoluteAugmentation x d n hn raw).f q ≫
      (((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff).f q ≫ a) := by
  have h := congrArg (fun z => z.f q)
    (P022ActualChainComparison.actual_smooth_quotient x d n hn raw)
  simp only [HomologicalComplex.comp_f] at h
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun z => z ≫ a) h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029AD05Dual

