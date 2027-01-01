import P043RotationCanonicalSection
import P043RotationRankOneCore
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! Actual full normalized SOURCE fields in their ordered tensor slots.
The scalar, one-form and genuine alternating two-form inclusions retain
their literal values and all original arrow covariance. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationFullOrderedSection
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {β : ℝ}
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def Data (D : Family x d n S hn β) (r : ℕ) :=
  { value : Normalized809Index x d n S→E4→NativeOrdered 4 r AdjointModel //
    (∀i,ContDiffOn ℝ ∞ (value i) (normalized809Family x d n S hn β i).domain) ∧
    ∀ {i j} (A : Arrow x d n S hn β i j) z,z∈A.base.source→
      ∀v : Fin r→E4,value j (A.base z) (fun a=>fderiv ℝ A.base z (v a))=D.E A z (value i z v) }

namespace Data
variable {D : Family x d n S hn β} {r : ℕ}
def value (t : Data D r) := t.val
theorem smooth (t : Data D r) (i : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ (t.value i) (normalized809Family x d n S hn β i).domain := t.property.1 i
theorem covariant (t : Data D r) {i j} (A : Arrow x d n S hn β i j) (z : E4)
    (hz : z∈A.base.source) (v : Fin r→E4) :
    t.value j (A.base z) (fun a=>fderiv ℝ A.base z (v a))=D.E A z (t.value i z v) :=
  t.property.2 A z hz v
end Data

variable {D : Family x d n S hn β}
  (s : SourceSection x d n S hn β D (Normalized809Index x d n S) id)

def scalar
    (hs : ∀i,ContDiffOn ℝ ∞ (s.scalar i) (normalized809Family x d n S hn β i).domain) : Data D 0 :=
  ⟨fun i z=>(continuousMultilinearCurryFin0 ℝ E4 AdjointModel).symm (s.scalar i z),
    (fun i=>(continuousMultilinearCurryFin0 ℝ E4 AdjointModel).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn (hs i)),
    (fun A z hz v=>s.scalar_compatible _ _ A z hz)⟩

def one
    (hs : ∀i,ContDiffOn ℝ ∞ (s.one i) (normalized809Family x d n S hn β i).domain) : Data D 1 :=
  ⟨fun i z=>(continuousMultilinearCurryFin1 ℝ E4 AdjointModel).symm (s.one i z),
    (fun i=>(continuousMultilinearCurryFin1 ℝ E4 AdjointModel).symm.contDiff.comp_contDiffOn (hs i)),by
      intro i j A z hz v
      simpa only [continuousMultilinearCurryFin1_symm_apply] using s.one_compatible _ _ A z hz (v 0)⟩

def two
    (hs : ∀i,ContDiffOn ℝ ∞ (s.two i) (normalized809Family x d n S hn β i).domain) : Data D 2 :=
  ⟨fun i z=>(s.two i z).toContinuousMultilinearMap,
    (fun i=>(ContinuousAlternatingMap.toContinuousMultilinearMapLI
      (𝕜:=ℝ) (E:=E4) (F:=AdjointModel) (ι:=Fin 2)).toContinuousLinearMap.contDiff.comp_contDiffOn (hs i)),
    (fun A z hz v=>s.two_compatible _ _ A z hz v)⟩

theorem scalar_read
    (hs : ∀i,ContDiffOn ℝ ∞ (s.scalar i) (normalized809Family x d n S hn β i).domain)
    (i : Normalized809Index x d n S) (z : E4) (v : Fin 0→E4) :
    (scalar s hs).value i z v=s.scalar i z := rfl

theorem one_read
    (hs : ∀i,ContDiffOn ℝ ∞ (s.one i) (normalized809Family x d n S hn β i).domain)
    (i : Normalized809Index x d n S) (z : E4) (v : Fin 1→E4) :
    (one s hs).value i z v=s.one i z (v 0) :=
  continuousMultilinearCurryFin1_symm_apply _ _

theorem two_read
    (hs : ∀i,ContDiffOn ℝ ∞ (s.two i) (normalized809Family x d n S hn β i).domain)
    (i : Normalized809Index x d n S) (z : E4) (v : Fin 2→E4) :
    (two s hs).value i z v=s.two i z v := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationFullOrderedSection
