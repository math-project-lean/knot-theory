import P037OriginalSourceLiftIndependence
import P037OriginalNativeSection

/-! Constructed cap fields from actual original SOURCE sections. Pointwise
lift choices may be arbitrary. The resulting field equals every genuine
fixed local lift, and all choices have the same germs and finite full jets. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P037OriginalNativeArrows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
universe u v
local instance (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n x.omega) : TopologicalSpace
      (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {β : ℝ}
  {D : Family x d n S hn β}
  {I : Type v} {index : I → Normalized809Index x d n S}

structure SourceLiftAtShape (I : Type*) (A : I → Type*) (P : ∀ i, A i → Prop) where
  sourceIndex : I
  arrow : A sourceIndex
  mem : P sourceIndex arrow

/-- A point lies in one true lift into an original SOURCE chart. -/
abbrev SourceLiftAt (i : Normalized809Index x d n S) (y : E4) :=
  SourceLiftAtShape I (fun j => Arrow x d n S hn β i (index j))
    (fun _ A => y∈A.base.source)

variable (s : SourceSection x d n S hn β D I index)
  (U : Set E4) (i : Normalized809Index x d n S)
  (L : ∀ y : U, SourceLiftAt (hn:=hn) (β:=β) (index:=index) i y.val)

def copiedScalar (y : E4) : AdjointModel := by
  classical
  exact if h : y∈U then pullScalar s (L ⟨y,h⟩).sourceIndex (L ⟨y,h⟩).arrow y else 0

def copiedOne (y : E4) : E4 →L[ℝ] AdjointModel := by
  classical
  exact if h : y∈U then pullOne s (L ⟨y,h⟩).sourceIndex (L ⟨y,h⟩).arrow y else 0

def copiedTwo (y : E4) : E4 [⋀^Fin 2]→L[ℝ] AdjointModel := by
  classical
  exact if h : y∈U then pullTwo s (L ⟨y,h⟩).sourceIndex (L ⟨y,h⟩).arrow y else 0

variable (j : I) (A : Arrow x d n S hn β i (index j))

theorem copiedScalar_eqOn_fixed : EqOn (copiedScalar s U i L) (pullScalar s j A)
    (U∩A.base.source) := by
  intro y hy
  simp only [copiedScalar,dif_pos hy.1]
  exact scalar_independent s (L ⟨y,hy.1⟩).sourceIndex j (L ⟨y,hy.1⟩).arrow A y
    (L ⟨y,hy.1⟩).mem hy.2

theorem copiedOne_eqOn_fixed : EqOn (copiedOne s U i L) (pullOne s j A)
    (U∩A.base.source) := by
  intro y hy
  simp only [copiedOne,dif_pos hy.1]
  exact one_independent s (L ⟨y,hy.1⟩).sourceIndex j (L ⟨y,hy.1⟩).arrow A y
    (L ⟨y,hy.1⟩).mem hy.2

theorem copiedTwo_eqOn_fixed : EqOn (copiedTwo s U i L) (pullTwo s j A)
    (U∩A.base.source) := by
  intro y hy
  simp only [copiedTwo,dif_pos hy.1]
  exact two_independent s (L ⟨y,hy.1⟩).sourceIndex j (L ⟨y,hy.1⟩).arrow A y
    (L ⟨y,hy.1⟩).mem hy.2

def copiedScalar_fixed_jets (hU : IsOpen U) :
    P030ExactHodge.OpenTransportJets (U∩A.base.source) (copiedScalar s U i L) (pullScalar s j A) :=
  P037OriginalNativeSections.jetsOfEqOn (hU.inter A.base.open_source)
    (copiedScalar_eqOn_fixed s U i L j A)

def copiedOne_fixed_jets (hU : IsOpen U) :
    P030ExactHodge.OpenTransportJets (U∩A.base.source) (copiedOne s U i L) (pullOne s j A) :=
  P037OriginalNativeSections.jetsOfEqOn (hU.inter A.base.open_source)
    (copiedOne_eqOn_fixed s U i L j A)

def copiedTwo_fixed_jets (hU : IsOpen U) :
    P030ExactHodge.OpenTransportJets (U∩A.base.source) (copiedTwo s U i L) (pullTwo s j A) :=
  P037OriginalNativeSections.jetsOfEqOn (hU.inter A.base.open_source)
    (copiedTwo_eqOn_fixed s U i L j A)

variable (L' : ∀ y : U, SourceLiftAt (hn:=hn) (β:=β) (index:=index) i y.val)

theorem copiedScalar_choice_independent : EqOn (copiedScalar s U i L) (copiedScalar s U i L') U := by
  intro y hy
  simp only [copiedScalar,dif_pos hy]
  exact scalar_independent s _ _ (L ⟨y,hy⟩).arrow (L' ⟨y,hy⟩).arrow y
    (L ⟨y,hy⟩).mem (L' ⟨y,hy⟩).mem

theorem copiedOne_choice_independent : EqOn (copiedOne s U i L) (copiedOne s U i L') U := by
  intro y hy
  simp only [copiedOne,dif_pos hy]
  exact one_independent s _ _ (L ⟨y,hy⟩).arrow (L' ⟨y,hy⟩).arrow y
    (L ⟨y,hy⟩).mem (L' ⟨y,hy⟩).mem

theorem copiedTwo_choice_independent : EqOn (copiedTwo s U i L) (copiedTwo s U i L') U := by
  intro y hy
  simp only [copiedTwo,dif_pos hy]
  exact two_independent s _ _ (L ⟨y,hy⟩).arrow (L' ⟨y,hy⟩).arrow y
    (L ⟨y,hy⟩).mem (L' ⟨y,hy⟩).mem

def copiedScalar_choice_jets (hU : IsOpen U) :
    P030ExactHodge.OpenTransportJets U (copiedScalar s U i L) (copiedScalar s U i L') :=
  P037OriginalNativeSections.jetsOfEqOn hU (copiedScalar_choice_independent s U i L L')

def copiedOne_choice_jets (hU : IsOpen U) :
    P030ExactHodge.OpenTransportJets U (copiedOne s U i L) (copiedOne s U i L') :=
  P037OriginalNativeSections.jetsOfEqOn hU (copiedOne_choice_independent s U i L L')

def copiedTwo_choice_jets (hU : IsOpen U) :
    P030ExactHodge.OpenTransportJets U (copiedTwo s U i L) (copiedTwo s U i L') :=
  P037OriginalNativeSections.jetsOfEqOn hU (copiedTwo_choice_independent s U i L L')

#print axioms copiedScalar_fixed_jets
#print axioms copiedOne_fixed_jets
#print axioms copiedTwo_fixed_jets
#print axioms copiedScalar_choice_jets
#print axioms copiedOne_choice_jets
#print axioms copiedTwo_choice_jets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections
