import K036CapSquareReads
import NeckPieces
import RetainRead
import OrdinaryReverse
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
variable (s : P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "HH" => originalSelectedHodge x d n S hS hAb anchor hn w.Q
local notation "outF" => full x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29 (HH) s


open Geometry.GG02.Reentry983 Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809 GG08Reentry1032
open SourceActualCapAttachment P026Ordinary Manifold
open scoped Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open P043RotationPhysicalCutoff Knot036.Return

variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)

local notation "χ" => fA x d n S hn anchor w.B
local notation "cut" => tsupport (thetaA x d n S hn anchor w.B)
local notation "σ" => scalarData x d n S hS hAb anchor hn w pos hR s
local notation "α₂" => twoData x d n S hS hAb anchor hn w pos hR s
local notation "s₀" => retain x d n S hS hAb anchor hn w pos hR (σ) R0
local notation "s₂" => retain x d n S hS hAb anchor hn w pos hR (α₂) R2
local notation "A₀" => Analytic.A07.targetCore S hS R0 Ra
theorem sd_regular (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (z : E4) (hv : z ∈ (retained809OrdinaryNormalizedChart x d n S w.B.D.charts.beta q a).domain) :
    let p := ordinaryPoint x d S q a z
    ∃ A : TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] Fiber S.bundle p,
      physicalTensor S R2 (s₂) p = A.toContinuousMultilinearMap ∧
      hodgeAt S.completion S.metricData.metric p A = A := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let i := P043RotationOrdinaryDescent.index x d n S q a
  let p := ordinaryPoint x d S q a z
  have hi : z ∈ (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain := by
    rw [w.Q.betaEq.trans (w.beta_eq.trans w.B.same_beta.symm)]
    exact hv
  have hstar := full_sd x d n S hS hAb anchor hn w pos hR s i z hi
  apply sd_of_chart x d n S q a z hv.1 hn hS anchor w hv (physicalTensor S R2 (s₂) p)
    ((outF).two i z) hstar ((χ) p.val)
  intro v
  have h := regular_read x d n S hS hAb anchor hn w pos hR (α₂) R2 q a z hv v
  rw [twoData_read] at h
  k036_done h

theorem sd_retain : physicalSD S R2 (s₂) := by
  intro p
  by_cases hp : p.val ∈ cut
  · obtain ⟨q,a,z,hv,rfl⟩ := covered x d n S anchor hn w p hp
    exact sd_regular x d n S hS hAb anchor hn w pos hR s R2 q a z hv
  · exact zero_sd S.completion S.metricData.metric p _
      (outside x d n S hS hAb anchor hn w pos hR (α₂) R2 p hp)

def fromClosed : A₀ :=
  ⟨(s₀),originalTarget S hS Ra R2 (s₂) (sd_retain x d n S hS hAb anchor hn w pos hR s R2)⟩

theorem scalar_fromClosed :
    (fromClosed x d n S hS hAb anchor hn w pos hR s R0 Ra R2).1 = (s₀) := rfl

theorem two_fromClosed :
    NativeTargetJets.alternatingCoreToOrdered Ra R2
      (fromClosed x d n S hS hAb anchor hn w pos hR s R0 Ra R2).2.val =
    (s₂) := by
  k036_done ordered_project S Ra R2 (s₂) (sd_retain x d n S hS hAb anchor hn w pos hR s R2)

#print axioms sd_regular
#print axioms sd_retain
#print axioms fromClosed
#print axioms scalar_fromClosed
#print axioms two_fromClosed
end Knot036.SelectedOutput
end
