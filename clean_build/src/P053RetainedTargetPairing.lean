import P053ChartNormComposition
import P053RetainedTargetChartCore
import P053RetainedTargetReconstructionBound
import P053NativeTargetLocalizedReadback
import P053NativeTargetLocalizedValueReadback
import GeometryPhysicalSchwartz
import P053NormalizedTargetFramePairing
import P053NormalizedTargetReadout
import P053NativeTargetCorePairing
import P053RawPhysicalChartPairing
import P053RawDeckPhysicalAdjoint
import P053ChartSchwartzPairing

/- Original unverified source: P053RetainedTargetLocalization.lean. Named declarations retained. -/
#check "P053RetainedTargetLocalization_BLOCK_BEGIN"
/-! Actual retained positive localization. The cutoff is the original
finite invariant native cutoff descended to the same physical base, and
the completion map is proved bounded in the original global I03 norm. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped Topology ContDiff ENNReal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion P038.Cutoffs
namespace P053.RetainedTargetLocalized
open P053E28
attribute [local instance] E29RetainedI13.sdBase E29RetainedI13.tBase
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
  {i : (originalNativeAtlas S).Chart} {K : Set (NativeE 4)}
  (η : NativeCutoff (originalNativeAtlas S) i K)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

 theorem coarse_cutoff_coordinate_zero (z : NativeE 4)
    (hz : z ∈ (originalNativeAtlas S).domain i) (hnot : z ∉ η.carrier) :
    coarseCutoff η ((originalNativeAtlas S).projection i z) = 0 := by
  rw [coarseCutoff_on η z hz]
  exact cutoff_zero_of_out η.support_subset hnot

def localCore : E29RetainedI13.targetCore S hS →ₗ[ℝ] Stage S hS i η.carrier :=
  NativeTargetLocalizedStage.localize (RetainedPacket.ordered S 0) (RetainedPacket.alternating S)
    (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i η.carrier (coarseCutoff η)
    (coarseCutoff_native_smooth (originalNativeAtlas_lift_complete S) η)
    (coarse_cutoff_coordinate_zero S η) (coarseCutoff_support η)

 theorem localCore_readback (a : E29RetainedI13.targetCore S hS) (z : NativeE 4)
    (hz : z ∈ (originalNativeAtlas S).domain i) :
    P038.TargetChartCore.nativeField (RetainedPacket.ordered S 0) (RetainedPacket.alternating S)
      (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i η.carrier (localCore S hS η a) z =
      η.value z • (a.1.val i z,a.2.val.val i z) := by
  unfold localCore
  exact NativeTargetLocalizedValueReadback.nativeField_localize_of_value
    (RetainedPacket.ordered S 0) (RetainedPacket.alternating S)
    (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i η.carrier
    (coarseCutoff η) (coarseCutoff_native_smooth (originalNativeAtlas_lift_complete S) η)
    (coarse_cutoff_coordinate_zero S η) (coarseCutoff_support η) a z
    (η.value z) (coarseCutoff_on η z hz)

 theorem localCore_bound (m : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ a : E29RetainedI13.targetCore S hS,
    ‖coreInsertion (E29RetainedI13.targetForm S hS m) (localCore S hS η a).val‖ ≤
      c * ‖coreInsertion (E29RetainedI13.targetForm S hS m) a‖ := by
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact OriginalNativeLocalizationBound.raw_target_bound
    (originalNativeAdjoint S) (originalNativeAtlas_lift_complete S)
    (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS) (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m (originalFullMeasure S)
    i η.carrier η.compact_carrier η.carrier_subset
    (coarseCutoff η) (coarseCutoff_native_smooth (originalNativeAtlas_lift_complete S) η)
    (coarse_cutoff_coordinate_zero S η) (coarseCutoff_support η)
    (RetainedPacket.ordered S 0) (RetainedPacket.alternating S)
    (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) 1

variable (δ : NativeCutoff (originalNativeAtlas S) i η.carrier) (m : ℕ)

def localizePositiveCore : E29RetainedI13.targetCore S hS →ₗ[ℝ] SchwartzGraphCompletion 4 12 m :=
  (chartCore S hS i η.carrier η.compact_carrier η.carrier_subset δ m).comp (localCore S hS η)

 theorem localizePositiveCore_bound : ∃ B : ℝ, ∀ a : E29RetainedI13.targetCore S hS,
    ‖localizePositiveCore S hS η δ m a‖ ≤
      B * ‖coreInsertion (E29RetainedI13.targetForm S hS m) a‖ := by
  exact ChartNormComposition.weighted_localization
    (localCore S hS η)
    (rawChart S hS i η.carrier η.compact_carrier η.carrier_subset m)
    (physicalInsertion S hS i η.carrier m)
    (fun s => coreInsertion (E29RetainedI13.targetForm S hS m) s.val)
    (coreInsertion (E29RetainedI13.targetForm S hS m))
    (P038.ChartMatrixTransport.multiplier δ (matrix S hS i) (matrix_smooth S hS i) m)
    1 (by norm_num) (localCore_bound S hS η m)
    (raw_two_sided S hS i η.carrier η.compact_carrier η.carrier_subset δ m)
    (fun s => le_of_eq (one_mul _).symm)

def localizePositive : completedCore (E29RetainedI13.targetForm S hS m) →L[ℝ]
    SchwartzGraphCompletion 4 12 m :=
  (localizePositiveCore S hS η δ m).extendOfNorm
    (coreInsertion (E29RetainedI13.targetForm S hS m))

 theorem localizePositive_core (a : E29RetainedI13.targetCore S hS) :
    localizePositive S hS η δ m (coreInsertion (E29RetainedI13.targetForm S hS m) a) =
      localizePositiveCore S hS η δ m a :=
  LinearMap.extendOfNorm_eq (coreInsertion_denseRange (E29RetainedI13.targetForm S hS m))
    (localizePositiveCore_bound S hS η δ m) a

/-- One literal physical test supplies every finite original target order. -/
def physicalTest (a : E29RetainedI13.targetCore S hS) : SchwartzMap (NativeE 4) (NativeE 12) :=
  P038.TargetPhysicalSchwartz.field (RetainedPacket.ordered S 0) (RetainedPacket.alternating S)
    (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i η.carrier
    η.compact_carrier η.carrier_subset (fixedCoordinates S hS i) δ
    (matrix S hS i) (matrix_smooth S hS i) (localCore S hS η a)

 theorem physicalTest_apply (a : E29RetainedI13.targetCore S hS) (z : NativeE 4)
    (hz : z ∈ (originalNativeAtlas S).domain i) :
    physicalTest S hS η δ a z = η.value z •
      RetainedFrame.originalPhysicalTarget S hS i z (a.1.val i z 0,a.2.val.val i z) := by
  have hfield := P038.TargetPhysicalSchwartz.field_apply
    (RetainedPacket.ordered S 0) (RetainedPacket.alternating S)
    (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i η.carrier
    η.compact_carrier η.carrier_subset (fixedCoordinates S hS i) δ
    (matrix S hS i) (matrix_smooth S hS i) (localCore S hS η a) z
  have hlocal := localCore_readback S hS η a z hz
  have hcoords : matrix S hS i z (fixedCoordinates S hS i (a.1.val i z,a.2.val.val i z)) =
      RetainedFrame.originalPhysicalTarget S hS i z (a.1.val i z 0,a.2.val.val i z) := by
    exact congrArg (RetainedFrame.originalPhysicalTarget S hS i z)
      ((ambientCoordinates S hS i).symm_apply_apply (a.1.val i z 0,a.2.val.val i z))
  exact hfield.trans ((congrArg (fun v => matrix S hS i z (fixedCoordinates S hS i v)) hlocal).trans
    ((((matrix S hS i z).comp (fixedCoordinates S hS i).toContinuousLinearMap).map_smul
      (η.value z) (a.1.val i z,a.2.val.val i z)).trans
      (congrArg (fun v => η.value z • v) hcoords)))

 theorem localizePositiveCore_sameTest (a : E29RetainedI13.targetCore S hS) :
    localizePositiveCore S hS η δ m a =
      ((show SchwartzGraphCore 4 12 m from physicalTest S hS η δ a) : SchwartzGraphCompletion 4 12 m) :=
  P038.TargetPhysicalSchwartz.original_graph (RetainedPacket.ordered S 0) (RetainedPacket.alternating S)
    (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i η.carrier
    η.compact_carrier η.carrier_subset (fixedCoordinates S hS i) δ
    (matrix S hS i) (matrix_smooth S hS i) m (localCore S hS η a)

#print axioms localCore_bound
#print axioms localizePositive_core
#print axioms physicalTest_apply
#print axioms localizePositiveCore_sameTest
end P053.RetainedTargetLocalized

end -- close original noncomputable section

/- Original unverified source: P053RetainedTargetPointPairing.lean. Named declarations retained. -/
#check "P053RetainedTargetPointPairing_BLOCK_BEGIN"
/-! Actual retained inverse-frame readback on the original genuine target
fibre, including both orientation signs and the singular chart axes. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped Topology ContDiff ENNReal InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeFiniteJets NativeEuclideanL2 NativeSobolevCompletion P038.Cutoffs
namespace P053.RetainedTargetReconstruction
attribute [local instance] RetainedFrame.retainedColourNorm RetainedFrame.retainedColourInner
  RetainedFrame.retainedColourSpace RetainedFrame.retainedFormNorm RetainedFrame.retainedFormSeminorm
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
  (i : (originalNativeAtlas S).Chart) (z : (originalNativeAtlas S).domain i)

 theorem reconstructionInverse_genuine_read
    (p : NativeChartLocalization.genuineTargetFibre (RetainedHodge.hodgeTwo S hS)
      (originalNativeMetric S hS) (originalNativeAdjoint S) i z) :
    reconstructionInverse S hS i z.val (RetainedFrame.originalTargetFrame S hS i z p) =
      NormalizedChartDensity.inverseHalf (originalNativeMetric S hS) i z.val •
        GenuineTargetPairing.read (originalNativeAtlas S) (OriginalNativeColour S)
          (originalNativeAdjoint S) (originalNativeMetric S hS) (RetainedHodge.hodgeTwo S hS) i z p := by
  have hp := RetainedFrame.originalTarget_inverse_readout S hS i z p
  rw [← RetainedFrame.originalTargetFrame_readout S hS i z p] at hp
  simp only [reconstructionInverse,RawTargetReconstructionData.inverse,
    ContinuousLinearMap.comp_apply,RetainedFrame.originalPhysicalTargetInverse,
    ContinuousLinearMap.smul_apply]
  exact NormalizedTargetReadout.of_value
    (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S)
    (originalNativeMetric S hS) (RetainedHodge.hodgeTwo S hS) i z
    (NormalizedChartDensity.inverseHalf (originalNativeMetric S hS) i z)
    (RetainedFrame.originalTargetInverse S hS i z.val
      (RetainedFrame.originalTargetFrame S hS i z p)) p hp

 theorem physicalTarget_genuine_read
    (p : NativeChartLocalization.genuineTargetFibre (RetainedHodge.hodgeTwo S hS)
      (originalNativeMetric S hS) (originalNativeAdjoint S) i z) :
    RetainedFrame.originalPhysicalTarget S hS i z.val (p.1,p.2.val) =
      NormalizedChartDensity.half (originalNativeMetric S hS) i z •
        RetainedFrame.originalTargetIsometry S hS i z p := by
  change NormalizedChartDensity.half (originalNativeMetric S hS) i z •
    RetainedFrame.originalTargetReadout S hS i z.val (p.1,p.2.val) = _
  rw [← RetainedFrame.originalTargetFrame_readout S hS i z p]
  rfl

 theorem density_inverse_pairing
    (p : NativeChartLocalization.genuineTargetFibre (RetainedHodge.hodgeTwo S hS)
      (originalNativeMetric S hS) (originalNativeAdjoint S) i z) (w : NativeE 12) :
    DeckPhysicalMeasure.density (originalNativeAtlas S) (originalNativeMetric S hS) i z *
      DeckPhysicalPairing.genuineTargetPairingCLM (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeMetric S hS) i z
        (GenuineTargetPairing.read (originalNativeAtlas S) (OriginalNativeColour S)
          (originalNativeAdjoint S) (originalNativeMetric S hS) (RetainedHodge.hodgeTwo S hS) i z p)
        (reconstructionInverse S hS i z.val w) =
      inner ℝ (RetainedFrame.originalPhysicalTarget S hS i z.val (p.1,p.2.val)) w := by
  have h := NormalizedTargetFramePairing.from_frame (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) (originalNativeMetric S hS) (RetainedHodge.hodgeTwo S hS) i z
    (RetainedFrame.originalTargetIsometry S hS i z) (reconstructionInverse S hS i z.val)
    (reconstructionInverse_genuine_read S hS i z) p w
  exact h.trans (congrArg (fun v : NativeE 12 => inner ℝ v w)
    (physicalTarget_genuine_read S hS i z p).symm)

#print axioms reconstructionInverse_genuine_read
#print axioms density_inverse_pairing
end P053.RetainedTargetReconstruction

end -- close original noncomputable section

/- Original unverified source: P053RetainedTargetPairing.lean. Named declarations retained. -/
#check "P053RetainedTargetPairing_BLOCK_BEGIN"
/-! Actual original retained genuine-target localization/reconstruction
adjointness, with the physical measure, original Hodge sector and the
one-half ordered exterior coefficient kept literally. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped Topology ContDiff ENNReal InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeFiniteJets NativeEuclideanL2 NativeSobolevCompletion P038.Cutoffs
namespace P053.RetainedTargetLocalized
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
  {i : (originalNativeAtlas S).Chart} {K : Set (NativeE 4)}
  (η : NativeCutoff (originalNativeAtlas S) i K)
  (δ : NativeCutoff (originalNativeAtlas S) i η.carrier)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

 theorem physicalTest_zero_outside (a : E29RetainedI13.targetCore S hS)
    (z : NativeE 4) (hz : z ∉ (originalNativeAtlas S).domain i) :
    physicalTest S hS η δ a z = 0 :=
  P038.TargetPhysicalSchwartz.field_zero_outside (RetainedPacket.ordered S 0) (RetainedPacket.alternating S)
    (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i η.carrier
    η.compact_carrier η.carrier_subset (fixedCoordinates S hS i) δ
    (matrix S hS i) (matrix_smooth S hS i) (localCore S hS η a) z
    (fun hh => hz (η.carrier_subset hh))

 theorem target_density_pairing (a : E29RetainedI13.targetCore S hS)
    (φ : SchwartzMap (NativeE 4) (NativeE 12))
    (z : NativeE 4) (hz : z ∈ (originalNativeAtlas S).domain i) :
    DeckPhysicalMeasure.density (originalNativeAtlas S) (originalNativeMetric S hS) i z *
      DeckPhysicalPairing.genuineTargetPairingCLM (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeMetric S hS) i z (η.value z • (a.1.val i z,a.2.val.val i z))
        (RetainedTargetReconstruction.reconstructionInverse S hS i z (φ z)) =
      inner ℝ (physicalTest S hS η δ a z) (φ z) := by
  have h := NativeTargetCorePairing.scaled_pairing (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) (originalNativeMetric S hS) (RetainedHodge.hodgeTwo S hS)
    (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) i ⟨z,hz⟩
    (RetainedFrame.originalPhysicalTarget S hS i z)
    (RetainedTargetReconstruction.reconstructionInverse S hS i z)
    (RetainedTargetReconstruction.density_inverse_pairing S hS i ⟨z,hz⟩) a (η.value z) (φ z)
  exact h.trans (congrArg (fun v : NativeE 12 => inner ℝ v (φ z))
    (physicalTest_apply S hS η δ a z hz).symm)

 theorem core_physical_pairing (a : E29RetainedI13.targetCore S hS)
    (φ : SchwartzMap (NativeE 4) (NativeE 12)) :
    (E29RetainedI13.targetForm S hS 0).inner a
      (RetainedTargetReconstruction.reconstructCoreStage S hS η φ).val =
      inner ℝ ((physicalTest S hS η δ a).toLp 2 volume) (φ.toLp 2 volume) := by
  letI := originalFullMeasure_finiteOnCompacts S hS
  let f : NativeE 4 → ℝ := fun z =>
    DeckPhysicalPairing.genuineTargetPairingCLM (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeMetric S hS) i z (η.value z • (a.1.val i z,a.2.val.val i z))
      (RetainedTargetReconstruction.reconstructionInverse S hS i z (φ z))
  have hint : Integrable f (DeckPhysicalMeasure.chartMeasure
      (originalNativeAtlas S) (originalNativeMetric S hS) i) :=
    ChartSchwartzPairing.physical_integrable (originalNativeAtlas S) (originalNativeMetric S hS) i
      f (physicalTest S hS η δ a) φ (target_density_pairing S hS η δ a φ)
  have hright : (∫ z, f z ∂DeckPhysicalMeasure.chartMeasure
      (originalNativeAtlas S) (originalNativeMetric S hS) i) =
      inner ℝ ((physicalTest S hS η δ a).toLp 2 volume) (φ.toLp 2 volume) :=
    ChartSchwartzPairing.physical_integral (originalNativeAtlas S) (originalNativeMetric S hS) i
      f (physicalTest S hS η δ a) φ (target_density_pairing S hS η δ a φ)
      (physicalTest_zero_outside S hS η δ a)
  have hglobal := RawPhysicalChartPairing.genuine_target (originalNativeAtlas_lift_complete S)
    (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS) (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) (originalFullMeasure S)
    i η.carrier η.compact_carrier η.carrier_subset
    (RetainedMeasure.originalNativeChart_measure S hS i)
    (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2)
    (RetainedHodge.hodgeTwo S hS) a (RetainedTargetReconstruction.reconstructCoreStage S hS η φ)
  change (E29RetainedI13.targetForm S hS 0).inner a
    (RetainedTargetReconstruction.reconstructCoreStage S hS η φ).val = _ at hglobal
  rw [hglobal]
  simp_rw [RetainedTargetReconstruction.reconstructCoreStage_readback S hS η φ]
  exact (RawDeckActual.genuine_target_actual_field (originalNativeAtlas S) (RetainedPacket.atlasLaws S)
    (OriginalNativeColour S) (originalNativeAdjoint S) (RetainedPacket.adjointLaws S)
    (originalNativeMetric S hS) i η (RetainedTargetReconstruction.reconstructionInverse S hS i)
    (fun z => (a.1.val i z,a.2.val.val i z)) φ
    (fun k z hz => Prod.ext (a.1.property.2.1.1 i k z hz) (a.2.val.property.2.1.1 i k z hz)) hint).trans hright

#print axioms target_density_pairing
#print axioms core_physical_pairing
end P053.RetainedTargetLocalized

end -- close original noncomputable section
