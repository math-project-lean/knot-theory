import P037OriginalSourceCanonicalField

/-! Literal readout of the SOURCE-only cap pullback through an actual GG07
selected arrow. The coefficient is the stored original family transition and
the tangent slots are the same actual native derivatives used by GG42. -/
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
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
universe u v
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n}
local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

open KnotHolonomy.ContractRevision20261109.SourceCapBranchedCarrier

/-- The actual original native lift-completeness theorem on two added
normalized charts, using the unchanged original metric and D5. -/
theorem normalized_native_lift
    (A : GG06Data x d n S hn)
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D5 : GG05Data x d n S hn g A.beta)
    (i j : Normalized809Index x d n S) (y z : E4)
    (hy : y∈(normalized809Family x d n S hn A.beta i).domain)
    (hz : z∈(normalized809Family x d n S hn A.beta j).domain)
    (hp : (normalized809Family x d n S hn A.beta i).projection y=
      (normalized809Family x d n S hn A.beta j).projection z) :
    ∃ r : Arrow x d n S hn A.beta i j, y∈r.base.source ∧ r.base y=z := by
  let charts := P037NativeScalarTransfer.augment x d n S hn
    (P037NativeScalarTransfer.augment x d n S hn A j) i
  let D7 := GG07Data.ofRegistered charts g D5
  let i0 : Fin (A.finite.size+1+1) := 0
  let i1 : Fin (A.finite.size+1+1) := (0 : Fin (A.finite.size+1)).succ
  have hy' : y∈D7.native.domain i0 := hy
  have hz' : z∈D7.native.domain i1 := hz
  have hp' : D7.native.projection i0 y=D7.native.projection i1 z := hp
  obtain ⟨a,hs,ht,ha,haz⟩ := D7.laws.lift_complete i0 i1 y z hy' hz' hp'
  let r : Arrow x d n S hn A.beta i j := selectedArrow x d n S hn D7 a i j
    (congrArg D7.charts.finite.index hs) (congrArg D7.charts.finite.index ht)
  exact ⟨r,ha,haz⟩

#print axioms normalized_native_lift

/-- The source domain is reached from genuine original SOURCE chart
incidence. This proves geometric domain membership, independently of any
scalar, form, compatibility or proposed cap-field value. -/
theorem sourceDomain_of_source_point
    (A : GG06Data x d n S hn)
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D5 : GG05Data x d n S hn g A.beta)
    {I : Type v} (index : I → Normalized809Index x d n S)
    (i : Normalized809Index x d n S) (y : E4) (j : I) (z : E4)
    (hy : y∈(normalized809Family x d n S hn A.beta i).domain)
    (hz : z∈(normalized809Family x d n S hn A.beta (index j)).domain)
    (hp : (normalized809Family x d n S hn A.beta i).projection y=
      (normalized809Family x d n S hn A.beta (index j)).projection z) :
    y∈sourceDomain (hn:=hn) (β:=A.beta) index i := by
  obtain ⟨r,hr,_⟩ := normalized_native_lift A g D5 i (index j) y z hy hz hp
  exact ⟨j,r,hr⟩

#print axioms sourceDomain_of_source_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections
