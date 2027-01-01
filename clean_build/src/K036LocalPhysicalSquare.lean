import P053KernelApplication
import K036LocalNoncapSquare

set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
/-! Original helper P043RotationCompactOriginalRoundtrip; exact post-import bytes follow. -/
section SourceAssemblyPart6

/-! The actual original→compact→original term equals fA squared times
the original physical tensor. Full native source readings include axes;
the global physical reading follows through true ordinary parameters. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginalRoundtrip
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P037PairedNative P037OriginalSourceSections
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance physicalSquare1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
local notation "fA" => P043RotationPhysicalCutoff.fA x d n S hn anchor w.B
local notation "proj" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).projection
local notation "dom" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain
variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)
local notation "forward" s => P043RotationCompactOriginal.core x d n S hn anchor w hS hAb pos hR R1 s
local notation "backward" s => P043RotationCompactToOriginal.core x d n S hS hAb anchor hn w pos hR s R1
local notation "data" s => P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR s

set_option maxHeartbeats 6000000 in
theorem physical_square (s : OriginalCore S 1 R1) (p : Complement S.completion) (v : Fin 1→E4) :
    physicalTensor S R1 (backward (forward s)) p v=fA p.val^2 • physicalTensor S R1 s p v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  by_cases hf : fA p.val=0
  · let hCore := congrFun (P043RotationCompactToOriginal.core_physical
      x d n S hS hAb anchor hn w pos hR (forward s) R1) p
    let hZero := P043RotationTensorWeighted.tensor_zero x d n S hn w.B.D.charts _
      (P043RotationCompactToOriginal.transportedData x d n S hS hAb anchor hn w pos hR (forward s))
      (P043RotationPhysicalCutoff.fA x d n S hn anchor w.B) p hf
    let hLeft := (DFunLike.congr_fun (hCore.trans hZero) v).trans
      (ContinuousMultilinearMap.zero_apply v)
    let A := physicalTensor S R1 s p v
    let hRight := congrArg (fun r : ℝ => r ^ 2 • A) hf
    let hRightZero := congrArg (fun r : ℝ => r • A) (zero_pow (by decide : 2 ≠ 0))
    p053_kernel_application (hLeft.trans (hRight.trans
      (hRightZero.trans (zero_smul ℝ A))).symm) []
  · have hs : p.val∈tsupport (P043RotationPhysicalCutoff.thetaA x d n S hn anchor w.B) := by
      by_contra hh
      have ht := image_eq_zero_of_notMem_tsupport hh
      apply hf
      change P043RotationPhysicalCutoff.entryF
        (P043RotationPhysicalCutoff.thetaA x d n S hn anchor w.B p.val)=0
      rw [ht,P043RotationPhysicalCutoff.entryF_zero]
    have hpB := P043RotationTensorInverseFactory.support_region x d n S hn anchor w.B p hs
    have hpQ : p.val∈SourceTruncatedCollarGluing.cutOpen S.completion (1+w.Q.D7.charts.beta) := by
      rw [P043RotationCompactOriginal.same_beta x d n S hn anchor w]
      exact hpB.2
    obtain ⟨q,a,z,hz,he⟩ := P043OrdinaryPhysicalCoverage.regular_coverage
      x d n S w.Q.D7.charts.beta p hpB.1 hpQ
    let L := P043RotationOrdinaryParameter.tangent x d n S q a w.Q.D7.charts.beta z hz
    let j : P026NoncapBundle.Index x d n S := .inr ⟨q,a⟩
    let input : Fin 1→E4 := fun k => L.symm (v k)
    let point := ordinaryPoint x d S q a z
    let E := actualOriginalFrame S.bundle point
    let slots : Fin 1→E4 := fun k =>
      mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z (input k)
    let c := f ((proj (.inr (.inr j))) z)
    have hc := noncap_square x d n S hS hAb anchor hn w pos hR R1 s j z hz input
    have hBack := P043RotationOrdinary.ordered_slots x d n S R1 (backward (forward s)) q a z input
    have hForward := P043RotationOrdinary.ordered_slots x d n S R1 s q a z input
    have hSlots : slots=v := by
      funext k
      exact (P043RotationOrdinaryParameter.tangent_value x d n S q a w.Q.D7.charts.beta z hz
        (L.symm (v k))).symm.trans (L.apply_symm_apply (v k))
    have hAtBack := congrArg
      (fun u : Fin 1→E4 => E.symm (physicalTensor S R1 (backward (forward s)) point u)) hSlots
    have hAtForward := congrArg
      (fun u : Fin 1→E4 => E.symm (physicalTensor S R1 s point u)) hSlots
    obtain ⟨q0,hq0,hproj⟩ := P043OrdinaryPhysicalCoverage.point_projection
      x d n S w.Q.D7.charts.beta q a z hz
    have hScalar : c=fA point.val :=
      (congrArg f hproj).trans
        ((P043RotationPhysicalCutoff.original_f_read x d n S hn anchor w.B q0).symm.trans
          (congrArg fA hq0))
    have hRight := congrArg₂ (fun r : ℝ => fun a : AdjointModel => r^2 • a)
      hScalar (hForward.trans hAtForward)
    have hFrameSmul := map_smul E.symm (fA point.val^2) (physicalTensor S R1 s point v)
    have hEq : physicalTensor S R1 (backward (forward s)) point v =
        fA point.val^2 • physicalTensor S R1 s point v :=
      E.symm.injective (hAtBack.symm.trans
        (hBack.symm.trans (hc.trans (hRight.trans hFrameSmul.symm))))
    have hPoint : point = p := he
    exact Eq.mp (congrArg (fun t : Complement S.completion =>
      physicalTensor S R1 (backward (forward s)) t v =
        fA t.val^2 • physicalTensor S R1 s t v) hPoint) hEq


#print axioms noncap_square
#print axioms physical_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginalRoundtrip

end
end SourceAssemblyPart6

