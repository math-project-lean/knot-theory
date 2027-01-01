import P043OutgoingCollarSliceGeometry
import P043CollarMeasurePullbackTools
import P037ActualBandMeasures

/-! The unchanged B.nu pulled to any smaller physical collar is exactly
the unchanged B boundary factor times the original restricted time measure. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
open Set Function MeasureTheory Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingCollarSliceMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG41Original Geometry.GG41OutgoingPhysicalMeasure
open P043OutgoingCollarSliceGeometry P043CollarMeasurePullbackTools
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local notation "lambda" => outgoingPhysicalBoundaryMeasure x d n S hn anchor B
include hS

theorem accepted_pullback :
    Measure.comap (outgoingPhysicalProductCap x d B.gamma B.gamma_lt_width.le) B.nu=
      (lambda).prod (outgoingAcceptedRawTimeMeasure B.gamma) :=
  comap_of_map_eq_restrict _
    (physicalCap_isOpenEmbedding x d B.gamma B.gamma_lt_width.le).measurableEmbedding
    _ _ (sameOutgoingPhysicalMeasure_product_pushforward x d n S hn anchor B hS)

theorem slice_pullback (epsilon : ℝ) (hsmall : epsilon≤B.gamma) :
    Measure.comap
      (outgoingPhysicalProductCap x d epsilon (hsmall.trans B.gamma_lt_width.le)) B.nu=
      (lambda).prod (outgoingAcceptedRawTimeMeasure epsilon) := by
  letI := P037ActualBandMeasure.outgoingPhysicalBoundary_finite x d n hn S anchor B
  letI := outgoingAcceptedRawTimeMeasure_finite B.gamma
  have ht := (timeInclusion_isOpenEmbedding hsmall).measurableEmbedding
  have he : MeasurableEmbedding (Prod.map (id:UnitS3→UnitS3) (timeInclusion hsmall)) :=
    MeasurableEmbedding.id.prodMap ht
  have hf := (physicalCap_isOpenEmbedding x d B.gamma B.gamma_lt_width.le).measurableEmbedding
  calc
    _ = Measure.comap (Prod.map (id:UnitS3→UnitS3) (timeInclusion hsmall))
        (Measure.comap (outgoingPhysicalProductCap x d B.gamma B.gamma_lt_width.le) B.nu) := by
      rw [Measure.comap_comap (fun s hs=>he.measurableSet_image.mpr hs)
        hf.injective (fun s hs=>hf.measurableSet_image.mpr hs),
        physicalCap_comp_inclusion x d hsmall B.gamma_lt_width.le]
    _ = Measure.comap (Prod.map id (timeInclusion hsmall))
        ((lambda).prod (outgoingAcceptedRawTimeMeasure B.gamma)) :=
      congrArg (Measure.comap (Prod.map id (timeInclusion hsmall)))
        (accepted_pullback x d n S hn anchor B hS)
    _ = (lambda).prod (Measure.comap (timeInclusion hsmall)
        (outgoingAcceptedRawTimeMeasure B.gamma)) :=
      comap_prod_right _ _ _ ht
    _ = _ := by rw [timeInclusion_comap]

#print axioms accepted_pullback
#print axioms slice_pullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingCollarSliceMeasure

