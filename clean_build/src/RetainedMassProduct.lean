import WeightedMass
import K036CapSquareReads
import PhysicalQuadrant
import RetainedMass

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 12288

open Set Function Topology MeasureTheory
open scoped ContDiff
namespace Knot036.Neck

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001 SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalPhysicalFiniteCore
open P036OriginalTargetDensity P043OriginalProductOrders P043RotationPhysicalCutoff

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

universe u
section Original
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (anchor : Circle) (hn : 0 < n) (w : P037SameWitness.Paired x d n S hn anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion


theorem retained_f_measurable :
    Measurable (fA x d n S hn anchor w.B) := by
  letI : MeasurableSpace (retainedOriginalOpen x d S.completion w.B.gamma) := borel _
  letI : BorelSpace (retainedOriginalOpen x d S.completion w.B.gamma) := ⟨rfl⟩
  let inc := retainedOriginalInclusion x d S.completion w.B.gamma
  let intoOriginal := retainedOriginalAmbientPoint x d S.completion w.B.gamma
  let fClosed := fC x d n S hn anchor w.B
  let fOriginal := fA x d n S hn anchor w.B
  have hClosed : Continuous fClosed := by
    apply P043NativeScalarJets.continuous_of_native_lifts w.B.D.native
    intro i
    have hLift := compact_f_smooth x d n S hn anchor w.B (w.B.D.charts.finite.index i)
    k036_done hLift.continuousOn
  have hInc := (retainedOriginalInclusion_isOpenEmbedding x d S.completion w.B.gamma).measurableEmbedding
  have hEmb := (retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion w.B.gamma).measurableEmbedding
  have hExtension : Measurable (Function.extend intoOriginal (fClosed ∘ inc) fun _ => (0 : ℝ)) :=
    hEmb.measurable_extend (hClosed.measurable.comp hInc.measurable) measurable_const
  have hEq : fOriginal = Function.extend intoOriginal (fClosed ∘ inc) (fun _ => 0) := by
    funext p
    by_cases hp : p ∈ range intoOriginal
    · obtain ⟨q, rfl⟩ := hp
      have hRead := original_f_read x d n S hn anchor w.B q.val
      have hExt := hEmb.injective.extend_apply (fClosed ∘ inc) (fun _ => (0 : ℝ)) q
      k036_done hRead.trans hExt.symm
    · have hOutside : p ∉ tsupport (thetaA x d n S hn anchor w.B) := by
        intro h
        have hpiece := P043RotationTensorInverseFactory.support_originalPiece x d n S hn anchor w.B h
        have hheight := P043RotationTensorInverseFactory.support_height x d n S hn anchor w.B p h
        apply hp
        refine ⟨⟨⟨p, hpiece⟩, ?_⟩, rfl⟩
        change KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime d.disk p <
          2 + w.B.gamma
        have hg : 0 < w.B.gamma := w.B.gamma_pos
        linarith only [hheight, hg]
      have hθ := image_eq_zero_of_notMem_tsupport hOutside
      have hZero : fOriginal p = 0 := by
        change entryF (thetaA x d n S hn anchor w.B p) = 0
        rw [hθ, entryF_zero]
      exact hZero.trans (Function.extend_apply' (fClosed ∘ inc) (fun _ => (0 : ℝ)) p hp).symm
  change Measurable fOriginal
  rw [hEq]
  exact hExtension


def retainedMass (a : OriginalCore S 1 R1) : ℝ :=
  ∫ p, fA x d n S hn anchor w.B p * P043OriginalEnergyReadback.energy S hS R1 0 a p
    ∂originalFullMeasure S

theorem retainedMass_nonneg (a : OriginalCore S 1 R1) :
    0 ≤ retainedMass x d n S hS anchor hn w R1 a := by
  apply integral_nonneg
  intro p
  exact mul_nonneg (Knot036.Quadrant.original x d n S hn anchor w.B p).1.1
    (P043OriginalEnergyReadback.energy_nonneg S hS R1 0 a p)

end Original

section Rotation
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "forwardAt" a => P043RotationCompactOriginal.core x d n S hn anchor w hS hAb pos hR R1 a


theorem retained_mass_product (a : OriginalCore S 1 R1) :
    retainedMass x d n S hS anchor hn w R1 a ≤
      ‖originalOrderedCoreMap S hS 1 0 R1 a‖ * ‖(CC).sourceInsertion 0 (forwardAt a)‖ := by
  let E := P043OriginalEnergyReadback.energy S hS R1 0 a
  let f := fA x d n S hn anchor w.B
  let N := ‖originalOrderedCoreMap S hS 1 0 R1 a‖
  let M := ‖(CC).sourceInsertion 0 (forwardAt a)‖
  have hE : Integrable E (originalFullMeasure S) :=
    (P043OriginalEnergyReadback.energy_spec S hS R1 0 a).2.2.1
  have hNonneg := P043OriginalEnergyReadback.energy_nonneg S hS R1 0 a
  have hMeas := retained_f_measurable x d n S anchor hn w
  have hRange (p : Completion.Ambient d.disk) : f p ∈ Icc (0 : ℝ) 1 :=
    (Knot036.Quadrant.original x d n S hn anchor w.B p).1
  have hNorm := physicalJetMapLinear_norm_sq S hS R1 0 a
  have hEnergy : (∫ p, E p ∂originalFullMeasure S) =
      (KnotHolonomy.P036OriginalTargetSpace.orderedForm S hS 0 1 R1).inner a a := rfl
  have hInput : (∫ p, E p ∂originalFullMeasure S) ≤ N ^ 2 := by
    k036_done (hEnergy.trans hNorm.symm).le
  have hOutput := retained_mass x d n S hS hAb pos anchor hn w hR hphi mu R1 a
  have h := Knot036.Excision.cutoff_mass (originalFullMeasure S) E f N M
    (norm_nonneg _) (norm_nonneg _) hE hNonneg hMeas hRange hInput hOutput
  k036_done h.2

#print axioms retained_f_measurable
#print axioms retainedMass_nonneg
#print axioms retained_mass_product

end Rotation
end Knot036.Neck
end
