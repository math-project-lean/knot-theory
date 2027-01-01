import P037OriginalSourceSection

/-! Sections of the genuine original normalized native family. Compatibility
is the defining chart-transition law of a section, using the actual original
coefficient family and the derivative of every genuine smooth native arrow.
No compatibility law for a copied auxiliary field is assumed here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalNativeSections
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
universe u
local instance (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n x.omega) : TopologicalSpace
      (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (β : ℝ)
  (D : Family x d n S hn β)

/-- A full compact-Q presentation, kept separate from the restricted
original-A source input. Every law uses the actual complete native family. -/
abbrev Section := P037OriginalSourceSections.SourceSectionShape
  (Normalized809Index x d n S → E4 → AdjointModel)
  (Normalized809Index x d n S → E4 → E4 →L[ℝ] AdjointModel)
  (Normalized809Index x d n S → E4 → E4 [⋀^Fin 2]→L[ℝ] AdjointModel)
  (fun scalar => ∀ {i j} (A : Arrow x d n S hn β i j) y, y∈A.base.source →
    scalar j (A.base y) = D.E A y (scalar i y))
  (fun one => ∀ {i j} (A : Arrow x d n S hn β i j) y, y∈A.base.source →
    ∀ v, one j (A.base y) (fderiv ℝ A.base y v) = D.E A y (one i y v))
  (fun two => ∀ {i j} (A : Arrow x d n S hn β i j) y, y∈A.base.source →
    ∀ v : Fin 2 → E4, two j (A.base y) (fun k => fderiv ℝ A.base y (v k)) =
      D.E A y (two i y v))

variable {x d n S hn β D} (s : Section x d n S hn β D)

def pullScalar {i j} (A : Arrow x d n S hn β i j) (y : E4) : AdjointModel :=
  (D.E A y).symm (s.scalar j (A.base y))

def pullOne {i j} (A : Arrow x d n S hn β i j) (y : E4) : E4 →L[ℝ] AdjointModel :=
  (D.E A y).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((s.one j (A.base y)).comp (fderiv ℝ A.base y))

def pullTwo {i j} (A : Arrow x d n S hn β i j) (y : E4) :
    E4 [⋀^Fin 2]→L[ℝ] AdjointModel :=
  (D.E A y).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
    ((s.two j (A.base y)).compContinuousLinearMap (fderiv ℝ A.base y))

theorem pullScalar_eq {i j} (A : Arrow x d n S hn β i j) (y : E4)
    (hy : y∈A.base.source) : pullScalar s A y = s.scalar i y := by
  change (D.E A y).symm (s.scalar j (A.base y)) = _
  rw [s.scalar_compatible A y hy,LinearIsometryEquiv.symm_apply_apply]

theorem pullOne_eq {i j} (A : Arrow x d n S hn β i j) (y : E4)
    (hy : y∈A.base.source) : pullOne s A y = s.one i y := by
  apply ContinuousLinearMap.ext
  intro v
  change (D.E A y).symm (s.one j (A.base y) (fderiv ℝ A.base y v)) = _
  rw [s.one_compatible A y hy v,LinearIsometryEquiv.symm_apply_apply]

theorem pullTwo_eq {i j} (A : Arrow x d n S hn β i j) (y : E4)
    (hy : y∈A.base.source) : pullTwo s A y = s.two i y := by
  apply ContinuousAlternatingMap.ext
  intro v
  change (D.E A y).symm (s.two j (A.base y) (fun k => fderiv ℝ A.base y (v k))) = _
  rw [s.two_compatible A y hy v,LinearIsometryEquiv.symm_apply_apply]

structure LiftAtShape (I : Type*) (A : I → Type*) (P : ∀ i, A i → Prop) where
  target : I
  arrow : A target
  mem : P target arrow

/-- A genuine lift at one point, with no regularity of the choice assumed. -/
abbrev LiftAt (i : Normalized809Index x d n S) (y : E4) :=
  LiftAtShape (Normalized809Index x d n S) (fun j => Arrow x d n S hn β i j)
    (fun _ A => y∈A.base.source)

variable (U : Set E4) (i : Normalized809Index x d n S)
  (L : ∀ y : U, LiftAt (x:=x) (d:=d) (n:=n) (S:=S) (hn:=hn) (β:=β) i y.val)

def chosenScalar (y : E4) : AdjointModel := by
  classical
  exact if h : y∈U then pullScalar s (L ⟨y,h⟩).arrow y else 0

def chosenOne (y : E4) : E4 →L[ℝ] AdjointModel := by
  classical
  exact if h : y∈U then pullOne s (L ⟨y,h⟩).arrow y else 0

def chosenTwo (y : E4) : E4 [⋀^Fin 2]→L[ℝ] AdjointModel := by
  classical
  exact if h : y∈U then pullTwo s (L ⟨y,h⟩).arrow y else 0

theorem chosenScalar_eqOn : EqOn (chosenScalar s U i L) (s.scalar i) U := by
  intro y hy
  simp only [chosenScalar,dif_pos hy]
  exact pullScalar_eq s (L ⟨y,hy⟩).arrow y (L ⟨y,hy⟩).mem

theorem chosenOne_eqOn : EqOn (chosenOne s U i L) (s.one i) U := by
  intro y hy
  simp only [chosenOne,dif_pos hy]
  exact pullOne_eq s (L ⟨y,hy⟩).arrow y (L ⟨y,hy⟩).mem

theorem chosenTwo_eqOn : EqOn (chosenTwo s U i L) (s.two i) U := by
  intro y hy
  simp only [chosenTwo,dif_pos hy]
  exact pullTwo_eq s (L ⟨y,hy⟩).arrow y (L ⟨y,hy⟩).mem

/-- Equality on an actual open chart gives equality of germs and all finite
full derivatives, even when the function defining the lift is arbitrary. -/
def jetsOfEqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E4 → F} {U : Set E4} (hU : IsOpen U) (heq : EqOn f g U) :
    P030ExactHodge.OpenTransportJets U f g := by
  refine ⟨heq,?_,?_,?_⟩
  · intro y hy
    filter_upwards [hU.mem_nhds hy] with z hz
    exact heq hz
  · intro y hy m
    exact iteratedFDerivWithin_congr heq hy m
  · intro y hy m
    exact ((iteratedFDerivWithin_of_isOpen (f:=f) m hU hy).symm.trans
      (iteratedFDerivWithin_congr heq hy m)).trans
      (iteratedFDerivWithin_of_isOpen (f:=g) m hU hy)

def chosenScalar_jets (hU : IsOpen U) :
    P030ExactHodge.OpenTransportJets U (chosenScalar s U i L) (s.scalar i) :=
  jetsOfEqOn hU (chosenScalar_eqOn s U i L)

def chosenOne_jets (hU : IsOpen U) :
    P030ExactHodge.OpenTransportJets U (chosenOne s U i L) (s.one i) :=
  jetsOfEqOn hU (chosenOne_eqOn s U i L)

def chosenTwo_jets (hU : IsOpen U) :
    P030ExactHodge.OpenTransportJets U (chosenTwo s U i L) (s.two i) :=
  jetsOfEqOn hU (chosenTwo_eqOn s U i L)

#print axioms pullScalar_eq
#print axioms pullOne_eq
#print axioms pullTwo_eq
#print axioms chosenScalar_jets
#print axioms chosenOne_jets
#print axioms chosenTwo_jets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalNativeSections
