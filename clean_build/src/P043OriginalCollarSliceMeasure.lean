import P043OriginalCollarSliceGeometry
import P043OriginalEndMeasure
import P043MeasureEmbeddingTransport

/-! The actual original full physical measure on the finite collar slice,
including the original null axis, with its unchanged patched-cone factor. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Set Function MeasureTheory Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalCollarSliceMeasure
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261020.NativeProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.P002I02
open Geometry.GG41Original Geometry.GG41OutgoingPhysicalMeasure
open P043OriginalCollarSliceTime P043OriginalCollarSliceGeometry P043CollarMeasurePullbackTools
attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace
  KnotHolonomy.P002I02.originalComplementMeasurableSpace
  KnotHolonomy.P002I02.originalComplementBorelSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
local instance originalBoundaryRegularMeasurable (K : Representative) :
    MeasurableSpace (KnotHolonomy.Family.KnotComplement.Complement K) := inferInstance
local instance originalBoundaryRegularBorel (K : Representative) :
    BorelSpace (KnotHolonomy.Family.KnotComplement.Complement K) := inferInstance
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩

def physicalBoundaryMeasure (K : Representative) (nu : ℝ) : Measure UnitS3 :=
  Measure.map (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement K → UnitS3)
    (patchedConeMeasure K nu)

variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
  (anchor : Circle) (side : Bool) (epsilon : ℝ)
include hS anchor

theorem regular_pullback :
    Measure.comap (regularPoint S side epsilon) S.measure=
      (patchedConeMeasure (ASDGeometry.endKnot (K:=K) side) (n:ℝ)).prod
        (outgoingAcceptedRawTimeMeasure epsilon) := by
  letI := patchedConeMeasure_sigmaFinite (ASDGeometry.endKnot (K:=K) side) (n:ℝ)
  letI := nativeEndTailTimeMeasure_sigmaFinite
  letI : IsFiniteMeasure (Measure.comap (shiftedTime epsilon) nativeEndTailTimeMeasure) := by
    rw [shiftedTime_comap]
    exact outgoingAcceptedRawTimeMeasure_finite epsilon
  have hj : MeasurableEmbedding
      (Prod.map (id : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K:=K) side) → _ ) (shiftedTime epsilon)) :=
    MeasurableEmbedding.id.prodMap
      (shiftedTime_isOpenEmbedding epsilon).measurableEmbedding
  have hp := (nativeProductEndPoint_isOpenEmbedding S.completion side).measurableEmbedding
  have he := (regularPoint_isOpenEmbedding S side epsilon).measurableEmbedding
  let E := nativeProductEndPoint S.completion side '' nativeProductEndTail K side
  have hn : Measure.comap (nativeProductEndPoint S.completion side) (S.measure.restrict E)=
      nativeProductEndTailMeasure K (n:ℝ) side := by
    have h := congrArg (Measure.comap (nativeProductEndPoint S.completion side))
      (P043OriginalEndMeasure.original_pushforward S hS anchor side)
    rw [hp.comap_map] at h
    exact h.symm
  calc
    _ = Measure.comap (regularPoint S side epsilon) (S.measure.restrict E) :=
      (comap_restrict_of_range _ he S.measure E
        (regularPoint_range_tail S side epsilon)).symm
    _ = Measure.comap (Prod.map id (shiftedTime epsilon))
        (Measure.comap (nativeProductEndPoint S.completion side) (S.measure.restrict E)) :=
      (Measure.comap_comap (fun s hs=>hj.measurableSet_image.mpr hs)
        hp.injective (fun s hs=>hp.measurableSet_image.mpr hs)
        (S.measure.restrict E)).symm
    _ = Measure.comap (Prod.map id (shiftedTime epsilon))
        (nativeProductEndTailMeasure K (n:ℝ) side) :=
      congrArg (Measure.comap (Prod.map id (shiftedTime epsilon))) hn
    _ = (patchedConeMeasure (ASDGeometry.endKnot (K:=K) side) (n:ℝ)).prod
        (Measure.comap (shiftedTime epsilon) nativeEndTailTimeMeasure) :=
      comap_prod_right _ _ _ (shiftedTime_isOpenEmbedding epsilon).measurableEmbedding
    _ = _ := by rw [shiftedTime_comap]

theorem physical_pullback :
    Measure.comap (physicalPoint S side epsilon) (originalFullMeasure S)=
      (physicalBoundaryMeasure (ASDGeometry.endKnot (K:=K) side) (n:ℝ)).prod
        (outgoingAcceptedRawTimeMeasure epsilon) := by
  letI := patchedConeMeasure_sigmaFinite (ASDGeometry.endKnot (K:=K) side) (n:ℝ)
  letI := outgoingAcceptedRawTimeMeasure_finite epsilon
  have heA := (regularPoint_isOpenEmbedding S side epsilon).measurableEmbedding
  have heB := (physicalPoint_isOpenEmbedding S side epsilon).measurableEmbedding
  have hi := originalInclusion_measurableEmbedding S
  have hqtop : IsOpenEmbedding (boundaryInclusion K side epsilon) :=
    ((KnotHolonomy.Family.KnotComplement.complementOpen
      (ASDGeometry.endKnot (K:=K) side)).isOpen.isOpenEmbedding_subtypeVal.prodMap
        IsOpenEmbedding.id)
  have hq := hqtop.measurableEmbedding
  change Measure.comap (physicalPoint S side epsilon)
    (Measure.map (originalInclusion S) S.measure)=_
  calc
    _ = Measure.map (boundaryInclusion K side epsilon)
        (Measure.comap (regularPoint S side epsilon) S.measure) :=
      (P043MeasureEmbeddingTransport.map_comap_square
        (regularPoint S side epsilon) (physicalPoint S side epsilon)
        (originalInclusion S) (boundaryInclusion K side epsilon) heA heB
        hi.measurable hq.measurable (physical_square S side epsilon)
        (regular_preimage S side epsilon) S.measure).symm
    _ = Measure.map (boundaryInclusion K side epsilon)
        ((patchedConeMeasure (ASDGeometry.endKnot (K:=K) side) (n:ℝ)).prod
          (outgoingAcceptedRawTimeMeasure epsilon)) :=
      congrArg (Measure.map (boundaryInclusion K side epsilon))
        (regular_pullback S hS anchor side epsilon)
    _ = _ := by
      simpa only [boundaryInclusion,physicalBoundaryMeasure,Measure.map_id] using
        (Measure.map_prod_map
          (f := (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
            (ASDGeometry.endKnot (K:=K) side) → UnitS3))
          (g := (id : outgoingSmallTime epsilon → outgoingSmallTime epsilon))
          (patchedConeMeasure (ASDGeometry.endKnot (K:=K) side) (n:ℝ))
          (outgoingAcceptedRawTimeMeasure epsilon)
          (show Continuous (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
            (ASDGeometry.endKnot (K:=K) side) → UnitS3) from continuous_subtype_val).measurable
          measurable_id).symm

#print axioms regular_pullback
#print axioms physical_pullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalCollarSliceMeasure

