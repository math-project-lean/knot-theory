import PointGap
import RetainedMassProduct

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

open Set Function Filter Topology MeasureTheory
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
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (μ₀ : Bool → ℝ)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi μ₀ hR
local notation "Retained" => retainedOriginalOpen x d S.completion w.B.gamma
local notation "inc" => retainedOriginalInclusion x d S.completion w.B.gamma
local notation "intoOriginal" => retainedOriginalAmbientPoint x d S.completion w.B.gamma
local notation "targetE" t => P043ChannelMeasureTransport.targetEnergy (CC) 0 t
local notation "originalE" a => P043OriginalEnergyReadback.energy S hS R1 0 a
local notation "massE" a => fun p => fA x d n S hn anchor w.B p * (originalE a) p

private theorem massE_integrable (a : OriginalCore S 1 R1) :
    Integrable (massE a) (originalFullMeasure S) := by
  have he := (P043OriginalEnergyReadback.energy_spec S hS R1 0 a).2.2.1
  have hf := retained_f_measurable x d n S anchor hn w
  refine he.mono' (hf.aestronglyMeasurable.mul he.aestronglyMeasurable) ?_
  apply Eventually.of_forall
  intro p
  have hRange := (Knot036.Quadrant.original x d n S hn anchor w.B p).1
  have hEnergy := P043OriginalEnergyReadback.energy_nonneg S hS R1 0 a p
  change ‖fA x d n S hn anchor w.B p * (originalE a) p‖ ≤ (originalE a) p
  rw [Real.norm_of_nonneg (mul_nonneg hRange.1 hEnergy)]
  exact (mul_le_mul_of_nonneg_right hRange.2 hEnergy).trans_eq (one_mul _)


private theorem retained_bound_linear {X : Type*} {Y : Type*} {U : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]
    (f : U → X) (g : U → Y) (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
    (mu : Measure X) (nu : Measure Y)
    (hm : nu.restrict (range g) = Measure.map g (Measure.comap f mu))
    (e : X → ℝ) (E : Y → ℝ) (heM : StronglyMeasurable e) (hEM : StronglyMeasurable E)
    (he : Integrable e mu) (hE : Integrable E nu) (he0 : ∀ p, 0 ≤ e p)
    (hzero : ∀ p ∉ range g, E p = 0) (K : ℝ) (hK : 0 ≤ K)
    (hpoint : ∀ p, E (g p) ≤ K * e (f p)) :
    (∫ p, E p ∂nu) ≤ K * (∫ p, e p ∂mu) := by
  have hs := Real.sq_sqrt hK
  have hp (p : U) : E (g p) ≤ (Real.sqrt K) ^ 2 * e (f p) :=
    (hpoint p).trans_eq (congrArg (fun c : ℝ => c * e (f p)) hs.symm)
  have hb := P043GlobalRestrictedEnergyIntegration.integral_bound f g hf hg mu nu hm
    e E heM hEM he hE he0 hzero (Real.sqrt K) hp
  exact hb.trans_eq (congrArg (fun c : ℝ => c * (∫ p, e p ∂mu)) hs)


theorem retained_closed_integral (a : OriginalCore S 1 R1) (t : (CC).TargetCore)
    (K : ℝ) (hK : 0 ≤ K)
    (hzero : ∀ p ∉ range (inc), (targetE t) p = 0)
    (hpoint : ∀ p : Retained, (targetE t) ((inc) p) ≤ K * (massE a) ((intoOriginal) p)) :
    ‖(CC).targetInsertion 0 t‖ ^ 2 ≤ K * retainedMass x d n S hS anchor hn w R1 a := by
  let : MeasurableSpace Retained := borel _
  let : BorelSpace Retained := ⟨rfl⟩
  let e := massE a
  let E := targetE t
  have he := massE_integrable x d n S hS anchor hn w R1 a
  have he0 (p : Completion.Ambient d.disk) : 0 ≤ e p :=
    mul_nonneg (Knot036.Quadrant.original x d n S hn anchor w.B p).1.1
      (P043OriginalEnergyReadback.energy_nonneg S hS R1 0 a p)
  have heM : StronglyMeasurable e :=
    (retained_f_measurable x d n S anchor hn w).stronglyMeasurable.mul
      (P043OriginalEnergyReadback.energy_spec S hS R1 0 a).1.stronglyMeasurable
  have hEM := (P043ChannelMeasureTransport.targetEnergy_continuous (CC) 0 t).stronglyMeasurable
  have hE := P043ChannelMeasureTransport.targetEnergy_integrable (CC) 0 t
  have hInc := (retainedOriginalInclusion_isOpenEmbedding x d S.completion w.B.gamma).measurableEmbedding
  have hOriginal :=
    (retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion w.B.gamma).measurableEmbedding
  have hMeasure : w.Q.mu.restrict (range (inc)) =
      Measure.map (inc) (Measure.comap (intoOriginal) (originalFullMeasure S)) := by
    have hPull := P043GlobalRetainedMeasure.retained_pullback x d n S hS hn anchor w
    k036_done (hInc.map_comap w.Q.mu).symm.trans (congrArg (Measure.map (inc)) hPull)
  have hBound := retained_bound_linear (intoOriginal) (inc)
    hOriginal hInc (originalFullMeasure S) w.Q.mu hMeasure e E heM hEM he hE he0 hzero
    K hK hpoint
  have hNorm := P043ChannelMeasureTransport.target_norm_sq_integral (CC) 0 t
  k036_done hNorm.trans_le hBound


private theorem original_complement_dense :
    Dense (↑(S.completion.complementOpen) : Set (Completion.Ambient d.disk)) := by
  intro p
  obtain ⟨i, z, hz, rfl⟩ := (originalNativeAtlas S).covers p
  let U := (originalNativeAtlas S).domain i ∩ originalNativeOffAxisSet S i
  have hzcl : z ∈ closure U :=
    originalNativeOpenSource_subset_closure_offAxis S i
      ((originalNativeAtlas S).domain_open i) (Subset.refl _) hz
  have hproj : ContinuousWithinAt ((originalNativeAtlas S).projection i) U z :=
    ((originalNativeAtlas S).projection_continuous i z hz).mono inter_subset_left
  apply closure_mono ?_ (hproj.mem_closure_image hzcl)
  rintro _ ⟨y, hy, rfl⟩
  exact (originalNativePoint S i ⟨y, hy.2⟩).property

private theorem le_of_dense_continuous {U : Type*} [TopologicalSpace U]
    (V : Set U) (hV : Dense V) (F G : U → ℝ)
    (hF : Continuous F) (hG : Continuous G)
    (h : ∀ p ∈ V, F p ≤ G p) (p : U) : F p ≤ G p := by
  have hSubset : V ⊆ {q | F q ≤ G q} := fun q hq => h q hq
  exact closure_minimal hSubset (isClosed_le hF hG) (hV p)


theorem retained_closed_integral_regular (a : OriginalCore S 1 R1) (t : (CC).TargetCore)
    (K : ℝ) (hK : 0 ≤ K)
    (hzero : ∀ p ∉ range (inc), (targetE t) p = 0)
    (hpoint : ∀ p : Retained,
      (intoOriginal) p ∈ (↑(S.completion.complementOpen) : Set (Completion.Ambient d.disk)) →
      (targetE t) ((inc) p) ≤ K * (massE a) ((intoOriginal) p)) :
    ‖(CC).targetInsertion 0 t‖ ^ 2 ≤ K * retainedMass x d n S hS anchor hn w R1 a := by
  let ordinary : Set Retained :=
    (intoOriginal) ⁻¹' (↑(S.completion.complementOpen) : Set (Completion.Ambient d.disk))
  let left : Retained → ℝ := fun p => (targetE t) ((inc) p)
  let right : Retained → ℝ := fun p => K * (massE a) ((intoOriginal) p)
  have hInc := retainedOriginalInclusion_isOpenEmbedding x d S.completion w.B.gamma
  have hOriginal := retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion w.B.gamma
  have hd : Dense ordinary := by
    k036_done (original_complement_dense x d n S).preimage hOriginal.isOpenMap
  have hF : Continuous (fA x d n S hn anchor w.B) := by
    have hCut := GG39bOriginalNative.originalCutoff_continuous x d n S hn w.B.D
      (GG39bOriginalNative.sameBandLevels x d n S hn anchor w.B)
    k036_done entryF_smooth.continuous.comp hCut
  have hEnergy := (P043OriginalEnergyReadback.energy_spec S hS R1 0 a).1
  have hRight : Continuous right := by
    have hMass := (hF.mul hEnergy).comp hOriginal.continuous
    k036_done hMass.const_mul K
  have hLeft : Continuous left := by
    have hEnergy := P043ChannelMeasureTransport.targetEnergy_continuous (CC) 0 t
    k036_done hEnergy.comp hInc.continuous
  have hOrdinary : ∀ p ∈ ordinary, left p ≤ right p := by
    intro p hp
    k036_done hpoint p hp
  have hAll (p : Retained) : left p ≤ right p := by
    k036_done le_of_dense_continuous ordinary hd left right hLeft hRight hOrdinary p
  k036_bind (retained_closed_integral x d n S hS hAb pos anchor hn w hR hphi μ₀ R1 a t K hK)
    from_slots [hzero, hAll]

#print axioms retained_closed_integral
#print axioms retained_closed_integral_regular

end Knot036.Neck
end
