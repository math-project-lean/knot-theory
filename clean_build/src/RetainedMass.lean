import K036TargetReadbacks
import RetainedMassRead
import NeckPieces
import K036PhysicalMixed

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 12288

open Set Function Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold BigOperators

namespace Knot036.Neck

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction P026Connection
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001 SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P043NativeMultiplierEnergy P043NativeTensorAlgebra NativeFiniteJets
open P037OriginalSourceSections P037SameWitness P043RotationPhysicalCutoff

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

private theorem integral_on_retained {X Y U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (f : U → X) (g : U → Y) (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
    (mu : Measure X) (nu : Measure Y)
    (hmeasure : nu.restrict (range g) = Measure.map g (Measure.comap f mu))
    (e : X → ℝ) (E : Y → ℝ) (he : Integrable e mu) (hnonneg : ∀ x, 0 ≤ e x)
    (hzero : ∀ y ∉ range g, E y = 0) (hpoint : ∀ p, E (g p) = e (f p)) :
    (∫ y, E y ∂nu) ≤ ∫ x, e x ∂mu := by
  have hrestrict : (∫ y in range g, E y ∂nu) = ∫ y, E y ∂nu := by
    rw [← setIntegral_univ (f := E) (μ := nu)]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
      (subset_univ _) (fun y hy => hzero y hy.2)).symm
  calc
    (∫ y, E y ∂nu) = ∫ y in range g, E y ∂nu := hrestrict.symm
    _ = ∫ p, E (g p) ∂Measure.comap f mu := by
      rw [hmeasure]
      exact hg.integral_map E
    _ = ∫ p, e (f p) ∂Measure.comap f mu :=
      integral_congr_ae (Eventually.of_forall hpoint)
    _ = ∫ x in range f, e x ∂mu := by
      rw [← hf.map_comap]
      exact (hf.integral_map e).symm
    _ ≤ ∫ x, e x ∂mu :=
      integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hnonneg) he

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "fOriginal" => fA x d n S hn anchor w.B
variable {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)

local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "forwardAt" a => P043RotationCompactOriginal.core x d n S hn anchor w hS hAb pos hR R1 a
local notation "g" => retainedOriginalAmbientPoint x d S.completion w.B.gamma
local notation "inc" => retainedOriginalInclusion x d S.completion w.B.gamma


theorem retained_mass (a : OriginalCore S 1 R1) :
    (∫ p, ((fOriginal) p) ^ 2 * P043OriginalEnergyReadback.energy S hS R1 0 a p
      ∂originalFullMeasure S) ≤ ‖(CC).sourceInsertion 0 (forwardAt a)‖ ^ 2 := by
  letI : MeasurableSpace (retainedOriginalOpen x d S.completion w.B.gamma) := borel _
  letI : BorelSpace (retainedOriginalOpen x d S.completion w.B.gamma) := ⟨rfl⟩
  let E := fun p => ((fOriginal) p) ^ 2 * P043OriginalEnergyReadback.energy S hS R1 0 a p
  let e := P043GlobalOrderedChannelEnergy.energy (CC) 1 0 (forwardAt a)
  have hzero : ∀ p ∉ range (g), E p = 0 := by
    intro p hp
    have hOut : p ∉ tsupport (thetaA x d n S hn anchor w.B) := by
      intro hθ
      have hpiece := P043RotationTensorInverseFactory.support_originalPiece x d n S hn anchor w.B hθ
      have hheight := P043RotationTensorInverseFactory.support_height x d n S hn anchor w.B p hθ
      apply hp
      refine ⟨⟨⟨p, hpiece⟩, ?_⟩, rfl⟩
      change KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime d.disk p <
        2 + w.B.gamma
      have hg : 0 < w.B.gamma := w.B.gamma_pos
      linarith only [hheight, hg]
    have hθ := image_eq_zero_of_notMem_tsupport hOut
    have hF : (fOriginal) p = 0 := by
      change entryF (thetaA x d n S hn anchor w.B p) = 0
      rw [hθ, entryF_zero]
    change ((fOriginal) p) ^ 2 * P043OriginalEnergyReadback.energy S hS R1 0 a p = 0
    rw [hF, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have hPoint : ∀ p : retainedOriginalOpen x d S.completion w.B.gamma, E ((g) p) = e ((inc) p) := by
    intro p
    k036_done (retained_point_read x d n S hS hAb pos anchor hn w hR hphi mu R1 a p).symm
  have hNorm := P043ChannelMeasureTransport.source_norm_sq_integral (CC) 0 (forwardAt a)
  have hResult := integral_on_retained (inc) (g)
    (retainedOriginalInclusion_isOpenEmbedding x d S.completion w.B.gamma).measurableEmbedding
    (retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion w.B.gamma).measurableEmbedding
    w.Q.mu (originalFullMeasure S) (P043GlobalRetainedMeasure.original_restriction x d n S hS hn anchor w)
    e E (P043GlobalOrderedChannelEnergy.energy_integrable (CC) 1 0 (forwardAt a))
    (P043GlobalOrderedChannelEnergy.energy_nonneg (CC) 1 0 (forwardAt a)) hzero hPoint
  k036_done hResult.trans_eq hNorm.symm

#print axioms retained_mass

end Knot036.Neck
end
