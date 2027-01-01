import KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
import KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature

/-! Restrict the existing physical volume-preserving end map to an
arbitrary measurable set of times. The only cut is made on the time
carrier, and the four-dimensional side retains the original measure. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
namespace Knot036.Bands
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020
open NativeProductEndSmoothOneForm NativeEndParameterGeometry NativeEndPhysicalInverse
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualPhysicalEndTimeBand (side : Bool) (J : Set Completion.PositiveTime) :
    Set (ASDGeometry.Complement S.completion) :=
  nativeProductEndPoint S.completion side '' (nativeProductEndTail K side ∩ univ ×ˢ J)

theorem actualPhysicalEndTimeBand_measurable (side : Bool) (J : Set Completion.PositiveTime)
    (hJ : MeasurableSet J) : MeasurableSet (actualPhysicalEndTimeBand S side J) :=
  (nativeProductEndPoint_isOpenEmbedding S.completion side).measurableEmbedding.measurableSet_image.mpr
    ((nativeProductEndTail_measurable K side).inter (MeasurableSet.univ.prod hJ))

include hS in
theorem timeBand_preserving (z₀ : Circle) (side : Bool) (J : Set Completion.PositiveTime)
    (hJ : MeasurableSet J) :
    MeasurePreserving (nativeProductEndPoint S.completion side)
      ((patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu:ℝ)).prod
        (nativeEndTailTimeMeasure.restrict J))
      (S.measure.restrict (actualPhysicalEndTimeBand S side J)) := by
  let A := nativeProductEndTail K side
  let P := nativeProductEndPoint S.completion side
  let B : Set (NativeEndProduct K side) := univ ×ˢ J
  let M := nativeProductEndTailMeasure K (nu:ℝ) side
  have hP := (nativeProductEndPoint_isOpenEmbedding S.completion side).measurableEmbedding
  have hB : MeasurableSet B := MeasurableSet.univ.prod hJ
  have hsub : actualPhysicalEndTimeBand S side J ⊆ P '' A := image_mono inter_subset_left
  have hband := actualPhysicalEndTimeBand_measurable S side J hJ
  have h := (nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
    hS.metric S.measure hS.volume z₀ side).restrict_preimage hband
  have hp : P ⁻¹' (actualPhysicalEndTimeBand S side J) = B ∩ A :=
    (preimage_image_eq _ hP.injective).trans (inter_comm _ _)
  change MeasurePreserving P (M.restrict (P ⁻¹' actualPhysicalEndTimeBand S side J))
    ((S.measure.restrict (P '' A)).restrict (actualPhysicalEndTimeBand S side J)) at h
  rw [Measure.restrict_restrict hband,inter_eq_left.mpr hsub,hp,
    ← Measure.restrict_restrict hB] at h
  have htail : M.restrict A = M := nativeProductEndTailMeasure_restrict K (nu:ℝ) side z₀
  rw [htail] at h
  unfold M B nativeProductEndTailMeasure at h
  rw [← Measure.prod_restrict,Measure.restrict_univ] at h
  exact h

#print axioms actualPhysicalEndTimeBand_measurable
#print axioms timeBand_preserving
end Knot036.Bands
end
