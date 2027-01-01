import P043RotationCanonicalTargetGlue
import P043RotationFullOrderedSection

/-! Simultaneous scalar, one-form and genuine alternating two-form gluing
through the actual full normalized coefficient family. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
universe u v
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n}
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (A : GG06Data x d n S hn)
  {D : Family x d n S hn A.beta} {I : Type v}
  {index : I→Normalized809Index x d n S}
  (s : SourceSection x d n S hn A.beta D I index)
  (f : ActualTwoCapAttachment x d S.completion→ℝ)

def multipliedFull : SourceSection x d n S hn A.beta D (Normalized809Index x d n S) id where
  scalar := multipliedScalar A f s
  one := multipliedOne A s f
  two := multipliedTwo A f s
  scalar_compatible := fun _ _ G z hz=>multipliedScalar_covariant A f s G z hz
  one_compatible := fun _ _ G z hz v=>multipliedOne_covariant A s f G z hz v
  two_compatible := fun _ _ G z hz v=>multipliedTwo_covariant A f s G z hz v

variable (g : CapFilledCarrier x d n→E4→L[ℝ]E4→L[ℝ]ℝ)
  (D5 : GG05Data x d n S hn g A.beta)
  (hf : ∀i,ContDiffOn ℝ ∞ (f∘(normalized809Family x d n S hn A.beta i).projection)
    (normalized809Family x d n S hn A.beta i).domain)
  (hcover : ∀i z,z∈(normalized809Family x d n S hn A.beta i).domain→
    (normalized809Family x d n S hn A.beta i).projection z∈tsupport f→
    z∈sourceDomain (hn:=hn) (β:=A.beta) index i)

def multipliedScalarData
    (hs : ∀j,ContDiffOn ℝ ∞ (s.scalar j)
      (normalized809Family x d n S hn A.beta (index j)).domain) :
    P043RotationFullOrderedSection.Data D 0 :=
  P043RotationFullOrderedSection.scalar (multipliedFull A s f)
    (multipliedScalar_smooth A g D5 f hf hcover s hs)

def multipliedOneData
    (hs : ∀j,ContDiffOn ℝ ∞ (s.one j)
      (normalized809Family x d n S hn A.beta (index j)).domain) :
    P043RotationFullOrderedSection.Data D 1 :=
  P043RotationFullOrderedSection.one (multipliedFull A s f)
    (multipliedOne_smooth A g D5 s hs f hf hcover)

def multipliedTwoData
    (hs : ∀j,ContDiffOn ℝ ∞ (s.two j)
      (normalized809Family x d n S hn A.beta (index j)).domain) :
    P043RotationFullOrderedSection.Data D 2 :=
  P043RotationFullOrderedSection.two (multipliedFull A s f)
    (multipliedTwo_smooth A g D5 f hf hcover s hs)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCanonicalSection
