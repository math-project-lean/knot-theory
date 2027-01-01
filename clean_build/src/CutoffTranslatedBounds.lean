import CutoffMultipliers
import MatrixUniformBounds
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeCompactMultipliers
open P038.FourierCompletedMatrix P038.MatrixUniformBounds
namespace P038.Cutoffs
universe u
section Native
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model}

/-- One finite-order budget for all translates of this exact produced native
profile after compact zero extension. Product-end translates are included;
no claim is made that an arbitrary translate remains inside the native chart. -/
def NativeCutoff.FixedProfileUniform (c : NativeCutoff A i K) (r m : ℕ) : Prop :=
  let hM : ContDiff ℝ (m : ℕ∞) (c.scalarMatrix r) := (c.scalarMatrix_smooth r).of_le (by simp)
  ∃ budget : ℝ, 0 ≤ budget ∧ ∀ y : NativeE A.dimension,
    let L := completedCompactMatrix (fun z => c.scalarMatrix r (z-y))
      (hM.comp (contDiff_id.sub contDiff_const))
      (translatedCarrier c.carrier y) (translatedCarrier_compact c.carrier c.compact_carrier y)
      (translated_support (c.scalarMatrix r) c.carrier c.compact_carrier (c.scalarMatrix_support r) y)
    ‖L‖ ≤ budget ∧ ∀ T : P038.NegativeFourierDual.Negative A.dimension r m,
      ‖P038.NegativeMatrixMultiplier.pullback L T‖ ≤ budget * ‖T‖

theorem NativeCutoff.fixed_profile_uniform (c : NativeCutoff A i K) (r m : ℕ) :
    c.FixedProfileUniform r m :=
  translated_positive_and_dual_uniform (c.scalarMatrix r)
    ((c.scalarMatrix_smooth r).of_le (by simp)) c.carrier c.compact_carrier (c.scalarMatrix_support r)
end Native

section Boundary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}

theorem boundary_actual_translate_profile (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool)
    (i : (BoundaryActualAtlas.atlas S hS side).Chart)
    (K : Set BoundaryI01Atlas.E3) (hK : IsCompact K)
    (hKU : K ⊆ (BoundaryActualAtlas.atlas S hS side).domain i) (m : ℕ) :
    let c := boundaryNestedCutoffs S hS side i K hK hKU
    c.inner.FixedProfileUniform 12 m ∧ c.middle.FixedProfileUniform 12 m ∧ c.outer.FixedProfileUniform 12 m := by
  exact ⟨NativeCutoff.fixed_profile_uniform _ 12 m,
    NativeCutoff.fixed_profile_uniform _ 12 m,NativeCutoff.fixed_profile_uniform _ 12 m⟩
end Boundary

section Original4D
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)

theorem original_actual_translate_profile (i : Q.D7.native.Chart)
    (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ Q.D7.native.domain i) (m : ℕ) :
    let c := originalNestedCutoffs x d n S anchor hn Q i K hK hKU
    c.inner.FixedProfileUniform 12 m ∧ c.middle.FixedProfileUniform 12 m ∧ c.outer.FixedProfileUniform 12 m := by
  exact ⟨NativeCutoff.fixed_profile_uniform _ 12 m,
    NativeCutoff.fixed_profile_uniform _ 12 m,NativeCutoff.fixed_profile_uniform _ 12 m⟩
end Original4D
end P038.Cutoffs
