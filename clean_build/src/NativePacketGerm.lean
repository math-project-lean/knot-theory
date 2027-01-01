import P026SelectedFamilyBundle
import P026ActualBundle

/-! Germ locality of the literal original full-family transition.  The proof
uses its all-arrow composition and identity theorems, including on axes. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacketGerm
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0 < n} {β : ℝ}
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  originalNativeFilledAttachmentTopology x d S.completion

/-- The identity arrow on an arbitrary open subset of the actual full chart. -/
def identityOn (i : Normalized809Index x d n S) (U : Set E4) (hU : IsOpen U)
    (hUD : U ⊆ (normalized809Family x d n S hn β i).domain) :
    Arrow x d n S hn β i i where
  base := OpenPartialHomeomorph.ofSet U hU
  smooth := contDiffOn_id
  smooth_inverse := contDiffOn_id
  source := hUD
  target := hUD
  projection := fun _ _ => rfl

theorem family_transition_germ_eq (D : Family x d n S hn β)
    {i j : Normalized809Index x d n S} (A B : Arrow x d n S hn β i j)
    (z : E4) (ha : z ∈ A.base.source) (hb : z ∈ B.base.source)
    (he : (A.base : E4 → E4) =ᶠ[𝓝 z] (B.base : E4 → E4)) :
    D.E A z = D.E B z := by
  have hh : ∀ᶠ y in 𝓝 z, A.base y = B.base y ∧ y ∈ A.base.source :=
    he.and (A.base.open_source.mem_nhds ha)
  obtain ⟨U,hUs,hU,hz⟩ := mem_nhds_iff.mp hh
  let I := identityOn i U hU (fun _ hy => A.source (hUs hy).2)
  have hc : BaseComp x d n S I A B := by
    intro y _hyB hyI _hyA
    exact (hUs hyI).1.symm
  have hid : ∀ y ∈ I.base.source, I.base y = y := fun _ _ => rfl
  have h := D.compose I A B hc z hb hz ha
  rw [D.identity I hid z hz] at h
  exact h.symm

variable (D7 : GG07Data x d n S hn) (D : Family x d n S hn D7.charts.beta)

/-- Native selected-arrow readback of the full-family germ theorem. -/
theorem selected_transition_germ_eq (a b : D7.native.Arrow)
    (hs : D7.native.sourceChart a = D7.native.sourceChart b)
    (ht : D7.native.targetChart a = D7.native.targetChart b)
    (z : E4) (ha : z ∈ D7.native.arrowDomain a) (hb : z ∈ D7.native.arrowDomain b)
    (he : D7.native.arrow a =ᶠ[𝓝 z] D7.native.arrow b) :
    selectedTransition x d n S hn D7 D a z = selectedTransition x d n S hn D7 D b z := by
  let i := D7.charts.finite.index (D7.native.sourceChart b)
  let j := D7.charts.finite.index (D7.native.targetChart b)
  let A := selectedArrow x d n S hn D7 a i j
    (congrArg D7.charts.finite.index hs) (congrArg D7.charts.finite.index ht)
  let B := selectedArrow x d n S hn D7 b i j rfl rfl
  rw [selectedTransition_eq x d n S hn D7 D a i j
    (congrArg D7.charts.finite.index hs) (congrArg D7.charts.finite.index ht),
    selectedTransition_eq x d n S hn D7 D b i j rfl rfl]
  exact family_transition_germ_eq D A B z ha hb he

#print axioms family_transition_germ_eq
#print axioms selected_transition_germ_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacketGerm
