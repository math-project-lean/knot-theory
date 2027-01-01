import P037OriginalSourceCopiedFields

/-! A closed cap-field construction on the actual union of native domains
that admit a lift into an original SOURCE chart. The domain is proved open,
the lift is constructed by choice, and all local readouts are independent
of that choice. Exact-band coverage is supplied by the actual geometry. -/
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
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {β : ℝ}
local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable {D : Family x d n S hn β} {I : Type v}
  (index : I → Normalized809Index x d n S) (i : Normalized809Index x d n S)

def sourceDomain : Set E4 :=
  {y | ∃ (j : I) (A : Arrow x d n S hn β i (index j)), y∈A.base.source}

theorem sourceDomain_open : IsOpen (sourceDomain (hn:=hn) (β:=β) index i) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rcases hy with ⟨j,A,hA⟩
  exact mem_of_superset (A.base.open_source.mem_nhds hA) (fun z hz => ⟨j,A,hz⟩)

def canonicalLift (y : sourceDomain (hn:=hn) (β:=β) index i) :
    SourceLiftAt (hn:=hn) (β:=β) (index:=index) i y.val := by
  let j : I := y.property.choose
  let A : Arrow x d n S hn β i (index j) := y.property.choose_spec.choose
  exact ⟨j,A,y.property.choose_spec.choose_spec⟩

variable {index i} (s : SourceSection x d n S hn β D I index)

def canonicalScalar (i : Normalized809Index x d n S) : E4 → AdjointModel :=
  copiedScalar s (sourceDomain (hn:=hn) (β:=β) index i) i (canonicalLift index i)

def canonicalOne (i : Normalized809Index x d n S) : E4 → E4 →L[ℝ] AdjointModel :=
  copiedOne s (sourceDomain (hn:=hn) (β:=β) index i) i (canonicalLift index i)

def canonicalTwo (i : Normalized809Index x d n S) : E4 → E4 [⋀^Fin 2]→L[ℝ] AdjointModel :=
  copiedTwo s (sourceDomain (hn:=hn) (β:=β) index i) i (canonicalLift index i)

variable (j : I) (A : Arrow x d n S hn β i (index j))

theorem canonicalScalar_eqOn_fixed : EqOn (canonicalScalar s i) (pullScalar s j A) A.base.source := by
  intro y hy
  exact copiedScalar_eqOn_fixed s (sourceDomain (hn:=hn) (β:=β) index i) i
    (canonicalLift index i) j A ⟨⟨j,A,hy⟩,hy⟩

theorem canonicalOne_eqOn_fixed : EqOn (canonicalOne s i) (pullOne s j A) A.base.source := by
  intro y hy
  exact copiedOne_eqOn_fixed s (sourceDomain (hn:=hn) (β:=β) index i) i
    (canonicalLift index i) j A ⟨⟨j,A,hy⟩,hy⟩

theorem canonicalTwo_eqOn_fixed : EqOn (canonicalTwo s i) (pullTwo s j A) A.base.source := by
  intro y hy
  exact copiedTwo_eqOn_fixed s (sourceDomain (hn:=hn) (β:=β) index i) i
    (canonicalLift index i) j A ⟨⟨j,A,hy⟩,hy⟩

def canonicalScalar_fixed_jets :
    P030ExactHodge.OpenTransportJets A.base.source (canonicalScalar s i) (pullScalar s j A) :=
  P037OriginalNativeSections.jetsOfEqOn A.base.open_source (canonicalScalar_eqOn_fixed s j A)

def canonicalOne_fixed_jets :
    P030ExactHodge.OpenTransportJets A.base.source (canonicalOne s i) (pullOne s j A) :=
  P037OriginalNativeSections.jetsOfEqOn A.base.open_source (canonicalOne_eqOn_fixed s j A)

def canonicalTwo_fixed_jets :
    P030ExactHodge.OpenTransportJets A.base.source (canonicalTwo s i) (pullTwo s j A) :=
  P037OriginalNativeSections.jetsOfEqOn A.base.open_source (canonicalTwo_eqOn_fixed s j A)

variable (U : Set E4)
  (L : ∀ y : U, SourceLiftAt (hn:=hn) (β:=β) (index:=index) i y.val)

theorem canonicalScalar_eqOn_choice : EqOn (canonicalScalar s i) (copiedScalar s U i L) U := by
  intro y hy
  simp only [copiedScalar,dif_pos hy]
  exact canonicalScalar_eqOn_fixed s (L ⟨y,hy⟩).sourceIndex (L ⟨y,hy⟩).arrow (L ⟨y,hy⟩).mem

theorem canonicalOne_eqOn_choice : EqOn (canonicalOne s i) (copiedOne s U i L) U := by
  intro y hy
  simp only [copiedOne,dif_pos hy]
  exact canonicalOne_eqOn_fixed s (L ⟨y,hy⟩).sourceIndex (L ⟨y,hy⟩).arrow (L ⟨y,hy⟩).mem

theorem canonicalTwo_eqOn_choice : EqOn (canonicalTwo s i) (copiedTwo s U i L) U := by
  intro y hy
  simp only [copiedTwo,dif_pos hy]
  exact canonicalTwo_eqOn_fixed s (L ⟨y,hy⟩).sourceIndex (L ⟨y,hy⟩).arrow (L ⟨y,hy⟩).mem

def canonicalScalar_choice_jets (hU : IsOpen U) :
    P030ExactHodge.OpenTransportJets U (canonicalScalar s i) (copiedScalar s U i L) :=
  P037OriginalNativeSections.jetsOfEqOn hU (canonicalScalar_eqOn_choice s U L)

def canonicalOne_choice_jets (hU : IsOpen U) :
    P030ExactHodge.OpenTransportJets U (canonicalOne s i) (copiedOne s U i L) :=
  P037OriginalNativeSections.jetsOfEqOn hU (canonicalOne_eqOn_choice s U L)

def canonicalTwo_choice_jets (hU : IsOpen U) :
    P030ExactHodge.OpenTransportJets U (canonicalTwo s i) (copiedTwo s U i L) :=
  P037OriginalNativeSections.jetsOfEqOn hU (canonicalTwo_eqOn_choice s U L)

#print axioms sourceDomain_open
#print axioms canonicalLift
#print axioms canonicalScalar_fixed_jets
#print axioms canonicalOne_fixed_jets
#print axioms canonicalTwo_fixed_jets
#print axioms canonicalScalar_choice_jets
#print axioms canonicalOne_choice_jets
#print axioms canonicalTwo_choice_jets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections
