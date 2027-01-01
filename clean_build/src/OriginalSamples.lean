import RetainTargetInverse
import ClosedWeights
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
open Set Function Filter Topology
open scoped ContDiff
namespace Knot036.SelectedOutput
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001


open Geometry.GG02 P037BandFields P037PairedSourceMetric P037Hodge P030ExactHodge
open ASDCharacteristicNumbers ASDNormalConventions P026OriginalContext
open P043RotationFullOrderedSection
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion


open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P043RotationPhysicalCutoff P037PairedNative
local notation "Target" => P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR
local notation "Obs" => observation x d n S hS hAb anchor hn w pos hR
local notation "J" => Normalized809Index x d n S
local notation "ch" => normalized809Family x d n S hn w.Q.D7.charts.beta
local notation "f" => fC x d n S hn anchor w.B
local notation "arg" => P026NoncapBundle.Index x d n S
local notation "atA" => allRetainedIndex x d n S
local notation "dat₀" => scalarData x d n S hS hAb anchor hn w pos hR
local notation "dat₂" => twoData x d n S hS hAb anchor hn w pos hR
variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (a : OriginalCore S 0 R0) (t : SelfDualCore S hS Ra)
local notation "ord₂" => NativeTargetJets.alternatingCoreToOrdered Ra R2
local notation "O" => P043RotationCompactOriginalTarget.core x d n S hS hAb anchor hn w pos hR R0 Ra R2 a t
local notation "formA" => P043RotationCompactOriginalTarget.full x d n S hS hAb anchor hn w pos hR R0 Ra R2 a t
local notation "sm₀" => P043RotationCompactOriginalTarget.scalar_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 a t
local notation "sm₂" => P043RotationCompactOriginalTarget.two_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 a t
local notation "sd" => P043RotationCompactOriginalTarget.two_selfDual x d n S hS hAb anchor hn w pos hR R0 Ra R2 a t
local notation "partA" => P043RotationCompactOriginalTarget.core x d n S hS hAb anchor hn w pos hR R0 Ra R2
local notation "ret" => fromClosed x d n S hS hAb anchor hn w pos hR

def sampleA (j : arg) (z : E4) (v : Fin 2 → E4) : AdjointModel × AdjointModel :=
  (P043RotationNoncap.ordered x d n S R0 a j z Fin.elim0,
    P043RotationNoncap.ordered x d n S R2 ((ord₂) t.val) j z v)

theorem original_sample (j : arg) (z : E4) (hz : z ∈ (ch (.inr (.inr j))).domain) (v : Fin 2 → E4) :
    (Obs) (O) (.inr (.inr j)) z v =
      f ((ch (.inr (.inr j))).projection z) • sampleA x d n S hS R0 Ra R2 a t j z v := by
  have h := observation_of_core x d n S hS hAb anchor hn w pos hR
    (formA) (sm₀) (sm₂) (sd) (.inr (.inr j)) z hz v
  have h₀ := P043RotationCompactOriginalTarget.full_scalar_noncap x d n S hS hAb anchor hn w pos hR R0 Ra R2 a t j z hz
  have h₂ := P043RotationCompactOriginalTarget.full_two_noncap x d n S hS hAb anchor hn w pos hR R0 Ra R2 a t j z hz
  refine h.trans ?_
  apply Prod.ext
  · k036_done congrArg (fun q : NativeOrdered 4 0 AdjointModel => q Fin.elim0) h₀
  · k036_done congrArg (fun q : NativeOrdered 4 2 AdjointModel => q v) h₂

theorem original_off (i : J) (z : E4) (hz : z ∈ (ch i).domain)
    (hf : f ((ch i).projection z) = 0) (v : Fin 2 → E4) :
    (Obs) (O) i z v = 0 := by
  have h := observation_of_core x d n S hS hAb anchor hn w pos hR
    (formA) (sm₀) (sm₂) (sd) i z hz v
  have h₀ := P043RotationCompactOriginalTarget.full_scalar_zero x d n S hS hAb anchor hn w pos hR R0 Ra R2 a t i z hf
  have h₂ := P043RotationCompactOriginalTarget.full_two_zero x d n S hS hAb anchor hn w pos hR R0 Ra R2 a t i z hf
  refine h.trans ?_
  apply Prod.ext
  · k036_done congrArg (fun q : NativeOrdered 4 0 AdjointModel => q Fin.elim0) h₀
  · k036_done congrArg (fun q : NativeOrdered 4 2 AdjointModel => q v) h₂

variable [NeZero n]
theorem retained_sample (b : Target) (j : arg) (z : E4) (hz : z ∈ (ch (.inr (.inr j))).domain)
    (v : Fin 2 → E4) :
    let p := (ret) b R0 Ra R2
    sampleA x d n S hS R0 Ra R2 p.1 p.2 j z v =
      f ((ch (.inr (.inr j))).projection z) • (Obs) b (.inr (.inr j)) z v := by
  have hβ := P043RotationCompactOriginal.same_beta x d n S hn anchor w
  let p := (ret) b R0 Ra R2
  have hy : z ∈ (normalized809Family x d n S hn w.B.D.charts.beta (.inr (.inr j))).domain := by
    exact (congrArg (fun β => z ∈ (normalized809Family x d n S hn β (.inr (.inr j))).domain) hβ).mp hz
  have hp : (normalized809Family x d n S hn w.B.D.charts.beta (.inr (.inr j))).projection z =
      (ch (.inr (.inr j))).projection z :=
    congrArg (fun β => (normalized809Family x d n S hn β (.inr (.inr j))).projection z) hβ.symm
  have h₀ := noncap_read x d n S hS hAb anchor hn w pos hR ((dat₀) b) R0 j z hy Fin.elim0
  have h₂ := noncap_read x d n S hS hAb anchor hn w pos hR ((dat₂) b) R2 j z hy v
  have h₂' := congrArg (fun r : OriginalCore S 2 R2 => P043RotationNoncap.ordered x d n S R2 r j z v)
    (two_fromClosed x d n S hS hAb anchor hn w pos hR b R0 Ra R2)
  apply Prod.ext
  · k036_done h₀.trans (congrArg (fun y => f y • ((dat₀) b).value (.inr (.inr j)) z Fin.elim0) hp)
  · k036_done h₂'.trans (h₂.trans (congrArg (fun y => f y • ((dat₂) b).value (.inr (.inr j)) z v) hp))

theorem original_square (b : Target) (i : J) (z : E4) (hz : z ∈ (ch i).domain) (v : Fin 2 → E4) :
    let p := (ret) b R0 Ra R2
    (Obs) ((partA) p.1 p.2) i z v =
      f ((ch i).projection z) • f ((ch i).projection z) • (Obs) b i z v := by
  let p := (ret) b R0 Ra R2
  refine extend_square x d n S hS hAb anchor hn w pos hR ((partA) p.1 p.2) b (atA) f
    (P043RotationCompactOriginal.support_source x d n S hn anchor w.B w.Q.D7.charts.beta
      (P043RotationCompactOriginal.same_beta x d n S hn anchor w))
    (original_off x d n S hS hAb anchor hn w pos hR R0 Ra R2 p.1 p.2) ?_ i z hz v
  rintro ⟨_,j,rfl⟩ y h u
  have h₁ := original_sample x d n S hS hAb anchor hn w pos hR R0 Ra R2 p.1 p.2 j y h u
  have h₂ := retained_sample x d n S hS hAb anchor hn w pos hR R0 Ra R2 b j y h u
  exact h₁.trans (congrArg (fun q : AdjointModel × AdjointModel => f ((ch (.inr (.inr j))).projection y) • q) h₂)

#print axioms sampleA
#print axioms original_sample
#print axioms original_off
#print axioms retained_sample
#print axioms original_square
end Knot036.SelectedOutput
end
