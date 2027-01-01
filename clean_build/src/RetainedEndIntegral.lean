import PointGap
import RetainedMassProduct

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9600
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Set Filter MeasureTheory
open scoped Topology
namespace Knot036.Neck

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open P037SameWitness P036OriginalTargetDensity
open P043RotationPhysicalCutoff P043OriginalPhysicalEndEnergy
open GG39bOriginalNative GG39bOriginalTails GG39bOriginalNativeProduct
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hn : 0 < n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  (δ μ : ℝ) (a : OriginalCore S 1 R1)

local notation "weightedEnergy" =>
  (fun p : Completion.Ambient d.disk => fA x d n S hn anchor w.B p *
    P043OriginalEnergyReadback.energy S hS R1 0 a p)


private theorem retained_end_integral (side : Bool) (nu : Measure (UnitS3 × ℝ))
    (hmeasure : nu.restrict P043GlobalPhysicalEndIntegral.tail =
      Measure.map P043GlobalPhysicalEndIntegral.inclusion
        (physicalEndMeasure d.representative (n : ℝ) side))
    (E : UnitS3 × ℝ → ℝ) (hEC : Continuous E) (hE : Integrable E nu)
    (K : ℝ) (hK : 0 ≤ K)
    (hzero : ∀ p : UnitS3 × ℝ, p.2 ≤ 1 → E p = 0)
    (hpoint : ∀ p : UnitS3 × Completion.PositiveTime,
      E (P043GlobalPhysicalEndIntegral.inclusion p) ≤ K * (weightedEnergy) (physicalEndPoint S side p)) :
    (∫ p, E p ∂nu) ≤ K * retainedMass x d n S hS anchor hn w R1 a := by
  let f := fA x d n S hn anchor w.B
  let e₀ := P043OriginalEnergyReadback.energy S hS R1 0 a
  let e := (weightedEnergy)
  have hf : Continuous f :=
    entryF_smooth.continuous.comp
      (GG39bOriginalNative.originalCutoff_continuous x d n S hn w.B.D
        (sameBandLevels x d n S hn anchor w.B))
  have hSpec := P043OriginalEnergyReadback.energy_spec S hS R1 0 a
  have heC : Continuous e := hf.mul hSpec.1
  have he₀ (p : Completion.Ambient d.disk) : 0 ≤ e₀ p :=
    P043OriginalEnergyReadback.energy_nonneg S hS R1 0 a p
  have hF (p : Completion.Ambient d.disk) : f p ∈ Icc (0 : ℝ) 1 :=
    (Knot036.Quadrant.original x d n S hn anchor w.B p).1
  have he0 (p : Completion.Ambient d.disk) : 0 ≤ e p := mul_nonneg (hF p).1 (he₀ p)
  have he : Integrable e (originalFullMeasure S) := by
    refine hSpec.2.2.1.mono' heC.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    exact (Real.norm_of_nonneg (he0 p)).trans_le
      ((mul_le_mul_of_nonneg_right (hF p).2 (he₀ p)).trans_eq (one_mul _))
  have hsqrt := Real.sq_sqrt hK
  have hpoint' (p : UnitS3 × Completion.PositiveTime) :
      E (P043GlobalPhysicalEndIntegral.inclusion p) ≤ (Real.sqrt K) ^ 2 * e (physicalEndPoint S side p) :=
    (hpoint p).trans_eq (congrArg (fun c : ℝ => c * e (physicalEndPoint S side p)) hsqrt.symm)
  have hBound := P043GlobalPhysicalEndIntegral.integral_bound S hS anchor side nu hmeasure
    e E heC hEC he hE he0 hzero (Real.sqrt K) hpoint'
  have hScale := congrArg (fun c : ℝ => c * retainedMass x d n S hS anchor hn w R1 a) hsqrt
  k036_done hBound.trans_eq hScale

local notation "incomingTarget" =>
  P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ μ
local notation "outgoingTarget" =>
  P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ μ


theorem retained_incoming_integral (t : (incomingTarget).TargetCore) (K : ℝ) (hK : 0 ≤ K)
    (hzero : ∀ p : UnitS3 × ℝ, p.2 ≤ 1 →
      P043ChannelMeasureTransport.targetEnergy (incomingTarget) 0 t p = 0)
    (hpoint : ∀ p : UnitS3 × Completion.PositiveTime,
      P043ChannelMeasureTransport.targetEnergy (incomingTarget) 0 t (P043GlobalPhysicalEndIntegral.inclusion p) ≤
        K * (weightedEnergy) (physicalEndPoint S false p)) :
    ‖(incomingTarget).targetInsertion 0 t‖ ^ 2 ≤ K * retainedMass x d n S hS anchor hn w R1 a := by
  let E := P043ChannelMeasureTransport.targetEnergy (incomingTarget) 0 t
  have hNorm := P043ChannelMeasureTransport.target_norm_sq_integral (incomingTarget) 0 t
  have hResult := retained_end_integral x d n S hS anchor hn w R1 a false (incomingTarget).measure
    (P043GlobalPhysicalEndIntegral.incoming_measure x d n S hS hn anchor w.B) E
    (P043ChannelMeasureTransport.targetEnergy_continuous (incomingTarget) 0 t)
    (P043ChannelMeasureTransport.targetEnergy_integrable (incomingTarget) 0 t) K hK hzero hpoint
  k036_done hNorm.trans_le hResult


theorem retained_outgoing_integral (t : (outgoingTarget).TargetCore) (K : ℝ) (hK : 0 ≤ K)
    (hzero : ∀ p : UnitS3 × ℝ, p.2 ≤ 1 →
      P043ChannelMeasureTransport.targetEnergy (outgoingTarget) 0 t p = 0)
    (hpoint : ∀ p : UnitS3 × Completion.PositiveTime,
      P043ChannelMeasureTransport.targetEnergy (outgoingTarget) 0 t (P043GlobalPhysicalEndIntegral.inclusion p) ≤
        K * (weightedEnergy) (physicalEndPoint S true p)) :
    ‖(outgoingTarget).targetInsertion 0 t‖ ^ 2 ≤ K * retainedMass x d n S hS anchor hn w R1 a := by
  let E := P043ChannelMeasureTransport.targetEnergy (outgoingTarget) 0 t
  have hNorm := P043ChannelMeasureTransport.target_norm_sq_integral (outgoingTarget) 0 t
  have hResult := retained_end_integral x d n S hS anchor hn w R1 a true (outgoingTarget).measure
    (P043GlobalPhysicalEndIntegral.outgoing_measure x d n S hS hn anchor w.B) E
    (P043ChannelMeasureTransport.targetEnergy_continuous (outgoingTarget) 0 t)
    (P043ChannelMeasureTransport.targetEnergy_integrable (outgoingTarget) 0 t) K hK hzero hpoint
  k036_done hNorm.trans_le hResult

#print axioms retained_incoming_integral
#print axioms retained_outgoing_integral


end Knot036.Neck
end
