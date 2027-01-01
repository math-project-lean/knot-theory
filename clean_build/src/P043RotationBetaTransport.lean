import P043RotationOriginalSourceBase

/-! Equality transport along the already stored same-Q/same-band beta
identity. This changes no chart, point, field value, or coefficient. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
open Set Function
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationBetaTransport
open Geometry.GG02.NormalizedFamily809 GG28Construction P026FullBundle P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open P026FullFamilyGroupoid
universe u v
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {β γ : ℝ}
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (h : β=γ) (D : Family x d n S hn β)
  {I : Type v} {index : I→Normalized809Index x d n S}

def family : Family x d n S hn γ := h ▸ D
def sectionCopy (s : SourceSection x d n S hn β D I index) :
    SourceSection x d n S hn γ (family h D) I index := by
  cases h
  exact s

theorem one_read (s : SourceSection x d n S hn β D I index) (i : I) (z : E4) :
    (sectionCopy h D s).one i z=s.one i z := by cases h; rfl
theorem scalar_read (s : SourceSection x d n S hn β D I index) (i : I) (z : E4) :
    (sectionCopy h D s).scalar i z=s.scalar i z := by cases h; rfl
theorem two_read (s : SourceSection x d n S hn β D I index) (i : I) (z : E4) :
    (sectionCopy h D s).two i z=s.two i z := by cases h; rfl

theorem noncap
    (hD : ∀ {i j : P026NoncapBundle.Index x d n S}
      (G : Arrow x d n S hn β (.inr (.inr i)) (.inr (.inr j))) z,
      D.E G z=G.noncap.transition z)
    {i j : P026NoncapBundle.Index x d n S}
    (G : Arrow x d n S hn γ (.inr (.inr i)) (.inr (.inr j))) (z : E4) :
    (family h D).E G z=G.noncap.transition z := by
  cases h
  exact hD G z

theorem one_smooth (s : SourceSection x d n S hn β D I index)
    (hs : ∀i,ContDiffOn ℝ ∞ (s.one i)
      (normalized809Family x d n S hn β (index i)).domain)
    (i : I) :
    ContDiffOn ℝ ∞ ((sectionCopy h D s).one i)
      (normalized809Family x d n S hn γ (index i)).domain := by
  cases h
  exact hs i

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationBetaTransport
