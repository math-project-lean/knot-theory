import P037SameOriginalWitness

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open Set Function Filter Topology
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037NativeScalarTransfer
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02.NormalizedFamily809

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- Add one original native chart to the SAME finite selection without
changing its width, any old chart, or its actual underlying geometry. -/
def augment (A : GG06Data x d n S hn) (j : Normalized809Index x d n S) :
    GG06Data x d n S hn where
  beta := A.beta
  beta_pos := A.beta_pos
  beta_lt_width := A.beta_lt_width
  finite := {
    size := A.finite.size+1
    size_pos := Nat.succ_pos _
    index := Fin.cases j A.finite.index
    covers := by
      intro p
      obtain ⟨i,z,hz,hp⟩ := A.finite.covers p
      exact ⟨i.succ,z,hz,hp⟩ }

theorem augment_zero (A : GG06Data x d n S hn) (j : Normalized809Index x d n S) :
    (augment x d n S hn A j).chart (0 : Fin (A.finite.size+1)) = normalized809Family x d n S hn A.beta j := rfl

theorem augment_succ (A : GG06Data x d n S hn) (j : Normalized809Index x d n S)
    (i : Fin A.finite.size) :
    (augment x d n S hn A j).chart i.succ=A.chart i := rfl

/-- Smoothness in the retained actual finite GG07 atlas implies smoothness
in every original normalized native chart, including all ramification axes.
The genuine transition is constructed with the original D5; no lift or
desired smoothness is added as an input. -/
theorem smooth_on_every_original_chart
    (A : GG06Data x d n S hn)
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D5 : GG05Data x d n S hn g A.beta)
    (f : ActualTwoCapAttachment x d S.completion → ℝ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f ∘ (A.chart i).projection) (A.chart i).domain)
    (j : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ (f ∘ (normalized809Family x d n S hn A.beta j).projection)
      (normalized809Family x d n S hn A.beta j).domain := by
  let A' := augment x d n S hn A j
  let D := GG07Data.ofRegistered A' g D5
  let J := D.native
  let L : NativeAtlasLaws J := D.laws
  intro z hz
  obtain ⟨i,w,hw,hpw⟩ := A.covers ((normalized809Family x d n S hn A.beta j).projection z)
  have hzJ : z ∈ J.domain (0 : Fin (A.finite.size+1)) := hz
  have hwJ : w ∈ J.domain i.succ := hw
  have hpJ : J.projection (0 : Fin (A.finite.size+1)) z=J.projection i.succ w := hpw.symm
  obtain ⟨a,hsource,htarget,hza,haz⟩ := L.lift_complete (0 : Fin (A.finite.size+1)) i.succ z w hzJ hwJ hpJ
  have htargetSmooth : ContDiffOn ℝ ∞ (f ∘ J.projection (J.targetChart a))
      (J.domain (J.targetChart a)) := by
    rw [htarget]
    exact hf i
  have hcomp : ContDiffOn ℝ ∞
      ((f ∘ J.projection (J.targetChart a)) ∘ J.arrow a) (J.arrowDomain a) :=
    htargetSmooth.comp (J.arrow_smooth a) (fun y hy => J.arrow_mem a y hy)
  have heq : (f ∘ (normalized809Family x d n S hn A.beta j).projection) =ᶠ[𝓝 z]
      ((f ∘ J.projection (J.targetChart a)) ∘ J.arrow a) := by
    filter_upwards [(J.arrowDomain_open a).mem_nhds hza] with y hy
    have h := J.arrow_projection a y hy
    rw [hsource] at h
    exact congrArg f h.symm
  exact ((hcomp.contDiffAt ((J.arrowDomain_open a).mem_nhds hza)).congr_of_eventuallyEq heq).contDiffWithinAt

#print axioms augment
#print axioms smooth_on_every_original_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037NativeScalarTransfer
