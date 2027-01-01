import P043RetainedRawNoncapEnergy
import P043GlobalRetainedIndependentEnergyPrefix
import P043GlobalOutgoingChartEnergyAssembly
set_option linter.unusedSectionVars false
set_option linter.unusedSectionVars false

/-! Preserved helper: P043GlobalRetainedMeasure. -/
section P043GlobalRetainedEnergyAssemblyPart2


/-! The whole retained restriction of the SAME Q.mu is the actual original
physical measure transported through the literal retained inclusion.
Full-gamma seam equality is proved from the preserved boundary measures. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
open Set Function MeasureTheory Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingPhysicalMeasure001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapMeasurePartition
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapDirectFiniteMeasure001
open KnotHolonomy.ContractRevision20261111.SourceActualIncomingMeasureSeam005
open P043CollarMeasurePullbackTools P043GlobalSeamMeasureTools P043OutgoingSameBSeamGeometry
attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hn : 0<n) (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor)
/- Reuse the nine original public dictionaries from the qualified prefix,
   in their original declaration order and this same local section scope. -/
attribute [local instance]
  KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedMeasure.instTopologicalSpaceActualTwoCapAttachmentCompletion_p043GlobalRetainedIndependentEnergyPrefix
  KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedMeasure.instMeasurableSpaceActualTwoCapAttachmentCompletion_p043GlobalRetainedIndependentEnergyPrefix
  KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedMeasure.instBorelSpaceActualTwoCapAttachmentCompletion_p043GlobalRetainedIndependentEnergyPrefix
  KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedMeasure.instMeasurableSpaceElemE4UnitS3_p043GlobalRetainedIndependentEnergyPrefix
  KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedMeasure.instBorelSpaceElemE4UnitS3_p043GlobalRetainedIndependentEnergyPrefix
  KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedMeasure.instMeasurableSpaceSubtypeE4MemOpensCapAttachmentBall_p043GlobalRetainedIndependentEnergyPrefix
  KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedMeasure.instBorelSpaceSubtypeE4MemOpensCapAttachmentBall_p043GlobalRetainedIndependentEnergyPrefix
  KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedMeasure.instMeasurableSpaceSubtypeAmbientDiskMemOpensCapAttachmentOriginalPieceCompletionRetainedOriginalOpen_p043GlobalRetainedIndependentEnergyPrefix
  KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedMeasure.instBorelSpaceSubtypeAmbientDiskMemOpensCapAttachmentOriginalPieceCompletionRetainedOriginalOpen_p043GlobalRetainedIndependentEnergyPrefix

include hS in
theorem retained_pullback :
    Measure.comap (retainedOriginalInclusion x d S.completion w.B.gamma) w.Q.mu=
      Measure.comap (retainedOriginalAmbientPoint x d S.completion w.B.gamma)
        (KnotHolonomy.P002I02.originalFullMeasure S) := by
  exact comap_of_map_eq_restrict
    (retainedOriginalInclusion x d S.completion w.B.gamma)
    (retainedOriginalInclusion_isOpenEmbedding x d S.completion w.B.gamma).measurableEmbedding
    (retainedOriginalPhysicalMeasure x d S w.B.gamma) w.Q.mu
    (retained x d n S hS hn anchor w).symm

include hS in
theorem original_restriction :
    (KnotHolonomy.P002I02.originalFullMeasure S).restrict
        (range (retainedOriginalAmbientPoint x d S.completion w.B.gamma))=
      Measure.map (retainedOriginalAmbientPoint x d S.completion w.B.gamma)
        (Measure.comap (retainedOriginalInclusion x d S.completion w.B.gamma) w.Q.mu) := by
  exact ((retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion w.B.gamma).measurableEmbedding.map_comap
    (KnotHolonomy.P002I02.originalFullMeasure S)).symm.trans
      (congrArg (Measure.map (retainedOriginalAmbientPoint x d S.completion w.B.gamma))
        (retained_pullback x d n S hS hn anchor w).symm)


#print axioms outgoing_seam
#print axioms retained
#print axioms retained_pullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedMeasure

end
end P043GlobalRetainedEnergyAssemblyPart2

/-! Preserved helper: P043GlobalRetainedColumnEnergy. -/
section P043GlobalRetainedEnergyAssemblyPart3


/-! Local energy bound for the actual f-column of the compact rotation,
for every tensor rank. The full normalized field is read on each genuine
original retained chart, then compared through the same-Q augmented
metric and the unchanged original physical energy. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedColumnEnergy
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction P026Connection
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P043NativeMultiplierEnergy P043NativeTensorAlgebra NativeFiniteJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "J" => Normalized809Index x d n S
local notation "J0" => P026NoncapBundle.Index x d n S
local notation "D0" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "D28" j => P043GlobalAddedChartData.D28 x d n S hn anchor w hS hAb pos hR j
local notation "D31" j => P043GlobalAddedChartData.D31 x d n S hn anchor w hS hAb pos hR j
local notation "F0" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "FA" j => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "C0" => D01NativeCore.originalCoefficients w.Q.D7.native w.Q.D8.metric F0
  (selectedCoefficients x d S hS hAb anchor hn w.Q.D7)
local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
variable (r : ℕ)
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r) (a : OriginalCore S r R)
  (s : Normalized809Index x d n S→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=(P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z (s i z v))
  (hread : ∀j : P026NoncapBundle.Index x d n S,∀z,z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).domain→
    s (.inr (.inr j)) z=(P043RotationPhysicalCutoff.fC x d n S hn anchor w.B) ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z) •
      P043RotationNoncap.ordered x d n S R a j z)

set_option maxHeartbeats 1000000 in
include hread in
theorem at_retained_chart (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric f k i z)≤B)
    (i : w.Q.D7.native.Chart) (z : E4) (hz : z∈w.Q.D7.native.domain i)
    (j : J0) (y : E4) (hy : y∈(D7 (.inr (.inr j))).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (hp : w.Q.D7.native.projection i z=(D7 (.inr (.inr j))).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) y) :
    nativeJetEnergy C0 w.Q.D8.metric
      (P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR r s hsm hcov) m i z≤
      (multiplierBudget 4 r m B)^2 * P043OriginalEnergyReadback.energy S hS R m a
        (P043GlobalNoncapMultiplier.originalPoint x d n S j y) := by
  let jj : J := .inr (.inr j)
  -- Local aliases of the unchanged original selected-fibre structures.
  letI : NormedAddCommGroup (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) := selectedFibreNormed x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))
  letI : InnerProductSpace ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) := selectedFibreInner x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))
  letI : NormedSpace ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) := (selectedFibreInner x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toNormedSpace
  letI : Module ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) := (selectedFibreInner x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toNormedSpace.toModule
  letI : MulAction ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    (selectedFibreInner x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toNormedSpace.toModule.toDistribMulAction.toMulAction
  letI actualFibreTopologicalAddGroup : IsTopologicalAddGroup (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    @SeminormedAddCommGroup.toIsTopologicalAddGroup (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
      (selectedFibreNormed x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toSeminormedAddCommGroup
  letI : ContinuousAdd (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) := actualFibreTopologicalAddGroup.toContinuousAdd
  letI : AddCommMonoid (NativeOrdered 4 r (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))) :=
    ContinuousMultilinearMap.addCommMonoid (R := ℝ) (M₁ := fun _ : Fin r => NativeE 4) (M₂ := (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))))
  letI : TopologicalSpace (NativeOrdered 4 r (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))) :=
    ContinuousMultilinearMap.instTopologicalSpace (𝕜 := ℝ) (E := fun _ : Fin r => NativeE 4) (F := (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))))
  letI actualFibreIsBoundedSMul : IsBoundedSMul ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    @NormedSpace.toIsBoundedSMul ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) inferInstance
      (selectedFibreNormed x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toSeminormedAddCommGroup
      (selectedFibreInner x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toNormedSpace
  letI actualFibreContinuousSMul : ContinuousSMul ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    @IsBoundedSMul.continuousSMul ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
      inferInstance inferInstance inferInstance inferInstance inferInstance actualFibreIsBoundedSMul
  letI actualFibreContinuousConstSMul : ContinuousConstSMul ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    @ContinuousSMul.continuousConstSMul ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
      inferInstance inferInstance inferInstance actualFibreContinuousSMul
  letI : SMul ℝ (NativeOrdered 4 r
      (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))) :=
    ContinuousMultilinearMap.instSMul (R' := ℝ) (A := ℝ)
      (M₁ := fun _ : Fin r => NativeE 4)
      (M₂ := selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
  let rho : E4→ℝ := fun u=>f ((D7 jj).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) u)
  let raw := P043GlobalNoncapMultiplier.raw x d n S hS hAb anchor hn (D7 jj) R a (0 : Fin (w.Q.D7.charts.finite.size + 1)) j
  have hsmooth : ContDiffOn ℝ ∞ rho ((D7 jj).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1))) := by
    have hbeta : w.Q.D7.charts.beta=w.B.D.charts.beta :=
      congrArg (fun D : GG07Data x d n S hn=>D.charts.beta) w.chart_eq
    have hsNormalized : ContDiffOn ℝ ∞
        (fun u : E4 => f ((normalized809Family x d n S hn w.Q.D7.charts.beta jj).projection u))
        (normalized809Family x d n S hn w.Q.D7.charts.beta jj).domain := by
      simpa only [hbeta,Function.comp_def] using
        P043RotationPhysicalCutoff.compact_f_smooth x d n S hn anchor w.B jj
    exact hsNormalized
  have hAdded := P043GlobalAddedChartEnergy.energy_at_added x d n S hn anchor w hS hAb pos hR
    r s hsm hcov jj m i z y hz hy hp
  have hCoordinates := P043OutgoingAbstractScalarRead.coordinates_read
    (E := E4)
    (V := selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (W := AdjointModel) (Z := AdjointModel) (r := r)
    (selectedCoordinates x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (LinearIsometryEquiv.refl ℝ AdjointModel)
    raw (P043RotationNoncap.ordered x d n S R a j) (s jj) rho
    ((D7 jj).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    (fun u v => P043GlobalNoncapMultiplier.raw_read x d n S hS hAb anchor hn
      (D7 jj) R a (0 : Fin (w.Q.D7.charts.finite.size + 1)) j u v)
    (fun u hu v =>
      (congrArg (fun T : NativeOrdered 4 r AdjointModel => T v) (hread j u hu)).trans
        (ContinuousMultilinearMap.smul_apply
          (M := ℝ) (F := NativeOrdered 4 r AdjointModel)
          (α := Fin r → E4) (β := AdjointModel)
          (P043RotationNoncap.ordered x d n S R a j u) (rho u) v))
  have hLocal := P043GlobalAddedChartEnergy.added_energy_of_local x d n S hn anchor w hS hAb pos hR
    r s hsm hcov jj m (fun u=>rho u • raw u) ((D7 jj).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    ((D7 jj).native.domain_open (0 : Fin (w.Q.D7.charts.finite.size + 1))) (Subset.refl _) hCoordinates y hy
  have hBound := P043GlobalNoncapMultiplier.multiplied_energy x d n S hS hAb anchor hn (D7 jj)
    R a w.Q.g (D8 jj) (D28 jj).model (D31 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)) j rfl rho hsmooth m y hy B hB
      (fun k hk=>hb jj k hk (0 : Fin (w.Q.D7.charts.finite.size + 1)) y hy)
  exact le_of_eq_of_le (hAdded.trans hLocal) hBound

#print axioms at_retained_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedColumnEnergy

end
end P043GlobalRetainedEnergyAssemblyPart3

/-! Preserved helper: P043GlobalRetainedColumnGeometry. -/
section P043GlobalRetainedEnergyAssemblyPart4


/-! The retained local field and original ambient point refer to the
same physical point. The actual f-support lies strictly in the retained
measure image, including its full normal axes. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedColumnGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing SourceTruncatedCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualTwoCapShrunkCover
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry996
open Geometry.GG02.Reentry983 Geometry.GG02.OriginalFrame809 Geometry.GG06.Rescue809
open GG39bOriginalNative
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem original_point_read (beta : ℝ) (j : P026NoncapBundle.Index x d n S)
    (z : E4) (hz : z∈(normalized809Family x d n S hn beta (.inr (.inr j))).domain)
    (p : capAttachmentOriginalPiece x d S.completion)
    (hp : (normalized809Family x d n S hn beta (.inr (.inr j))).projection z=
      rightInclusion (actualTwoCapOverlap x d S.completion) p) :
    P043GlobalNoncapMultiplier.originalPoint x d n S j z=p.val := by
  cases j with
  | inl j=>
    rcases j with ⟨q,a⟩
    obtain ⟨hs,hproj,_,_⟩ := retained996_readback x d n S hn beta q a z hz
    have hpoint := (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).injective
      (hproj.symm.trans hp)
    exact congrArg Subtype.val hpoint
  | inr j=>
    rcases j with ⟨q,a⟩
    obtain ⟨t,ht,hproj⟩ := P043OrdinaryPhysicalCoverage.point_projection x d n S beta q a z hz
    have hpoint : t=p :=
      (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).injective
        (hproj.symm.trans hp)
    exact ht.symm.trans (congrArg Subtype.val hpoint)

variable (anchor : Circle) (w : P037SameWitness.Paired x d n S hn anchor)
local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B

theorem support_retained : tsupport f⊆
    range (retainedOriginalInclusion x d S.completion w.B.gamma) := by
  intro p hp
  have hSupportSubset := (@P043RotationPhysicalCutoff.f_support.{u} x d n S hn anchor w.B)
  have hSupportPoint := (@hSupportSubset p hp)
  obtain ⟨q,hq,hcopy⟩ := hSupportPoint
  refine ⟨⟨q,?_⟩,hcopy⟩
  change KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime d.disk q.val<2+w.B.gamma
  change KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime d.disk q.val<2+2*w.B.gamma/3 at hq
  have hg : 0<w.B.gamma := w.B.gamma_pos
  linarith only [hq, hg]

set_option maxHeartbeats 1000000 in
theorem support_cover (p : ActualTwoCapAttachment x d S.completion) (hp : p∈tsupport f) :
    ∃j : P026NoncapBundle.Index x d n S,∃z : E4,
      z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).domain ∧
      (normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z=p := by
  have hCoverSupplier := (@P043RotationPhysicalCutoff.f_support_retained_cover.{u} x d n S hn anchor w.B)
  have hCoverPoint := (@hCoverSupplier p hp)
  obtain ⟨j,z,⟨j0,rfl⟩,hz,hp⟩ := hCoverPoint
  have hb : w.Q.D7.charts.beta=w.B.D.charts.beta :=
    congrArg (fun D : GG07Data x d n S hn=>D.charts.beta) w.chart_eq
  exact ⟨j0,z,hb.symm ▸ hz,hb.symm ▸ hp⟩

theorem retained_cover (p : retainedOriginalOpen x d S.completion w.B.gamma) :
    ∃j : P026NoncapBundle.Index x d n S,∃z : E4,
      z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).domain ∧
      (normalized809Family x d n S hn w.Q.D7.charts.beta (.inr (.inr j))).projection z=
        retainedOriginalInclusion x d S.completion w.B.gamma p := by
  have hbeta : w.Q.D7.charts.beta=w.B.gamma :=
    (congrArg (fun D : GG07Data x d n S hn=>D.charts.beta) w.chart_eq).trans w.B.same_beta
  have htime : KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime
      d.disk p.val.val < (1+w.Q.D7.charts.beta)+1 := by
    have hret := p.property
    change KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime
      d.disk p.val.val < 2+w.B.gamma at hret
    linarith only [hret,hbeta]
  have hBetaReadback := (@Geometry.GG02.OriginalBeta809.actual950_retained_beta_readback
      x d S.completion w.Q.D7.charts.beta p.val)
  have hp := (hBetaReadback.mpr htime)
  have hCoverSupplier := (@P037OriginalSourceCover.retained_normalized_cover.{u} x d n S hn w.Q.D7.charts.beta)
  have hCoverPoint := (@hCoverSupplier p.val hp)
  obtain ⟨j,⟨j0,rfl⟩,z,hz,hproj⟩ := hCoverPoint
  exact ⟨j0,z,hz,hproj⟩


#print axioms original_point_read
#print axioms support_retained
#print axioms support_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalRetainedColumnGeometry

end
end P043GlobalRetainedEnergyAssemblyPart4
