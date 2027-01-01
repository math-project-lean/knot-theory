import P040DG03OriginalTube
import DG07OriginalProductNormalization
import P040ReusePD05ActualEightTimeOrderOrientation

/-! Original product orientation, independent of the selected native chart
index in the same PD11 generator family. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
open Set Function Filter Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Product
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GC01 GC02 DG01 DG01.RationalCap
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (G : GC01.ActualDoubleGenerator x d n hn →
  OpenPartialHomeomorph (GC01.ActualAuxiliaryDouble x d n hn) PD05.RawDoubleCoords)
variable (law : GC01.ProducedGeneratorOrientationLaws x d n hn G (GC01.actualGC01Data x d n hn).atlas)
theorem correctedGeneratorChart_positive_overlap
    (i j : GC01.ActualDoubleGenerator x d n hn)
    (p : GC01.ActualAuxiliaryDouble x d n hn) (hi : p ∈ (G i).source) (hj : p ∈ (G j).source) :
    DifferentiableAt ℝ (PD05.actualRelativeChartOverlap
      (SC25.correctedGeneratorChart x d n hn G law i p)
      (SC25.correctedGeneratorChart x d n hn G law j p))
      (SC25.correctedGeneratorChart x d n hn G law i p p) ∧
    0 < (fderiv ℝ (PD05.actualRelativeChartOverlap
      (SC25.correctedGeneratorChart x d n hn G law i p)
      (SC25.correctedGeneratorChart x d n hn G law j p))
      (SC25.correctedGeneratorChart x d n hn G law i p p)).det := by
  letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
  let α := GC01.actualDoubleGeneratorCalibration x d n hn i (G i p)
  let β := GC01.actualDoubleGeneratorCalibration x d n hn j (G j p)
  have hα : α ^ 2 = 1 := law.2.1 i (G i p)
  have hβ : β ^ 2 = 1 := law.2.1 j (G j p)
  let A := PD05.actualPointOrientationCorrectionIso α hα
  let B := PD05.actualPointOrientationCorrectionIso β hβ
  let c := PD05.signedNativePointChart (G i) α hα
  have hc : p ∈ c.source := by
    simpa [c, PD05.signedNativePointChart, PD05.convertChartModel] using hi
  have hdi := SC25.generator_overlap_differentiable x d n hn G law i j p hi hj
  have hpu : 0 < (fderiv ℝ (fun w => A w) (G i p)).det * α := by
    rw [A.hasFDerivAt.fderiv]
    exact PD05.actualPointOrientationCorrection_det_pos α hα
  have hdh : DifferentiableAt ℝ (↑(PD05.actualRelativeChartOverlap c
      (PD05.signedNativePointChart (G j) β hβ))) (c p) := by
    change DifferentiableAt ℝ (fun w => B (G j ((G i).symm (A.symm w)))) (A (G i p))
    have hmid : DifferentiableAt ℝ (fun w => G j ((G i).symm w)) (A.symm (A (G i p))) := by
      simpa only [A.symm_apply_apply] using hdi
    exact B.differentiableAt.comp _ (hmid.comp _ A.symm.differentiableAt)
  have hpos := PD05.actual_double_cube_overlap_positive x d n hn G
    (GC01.actualGC01Data x d n hn).atlas law i j p hi hj c hc (fun w => A w)
    (fun q => rfl) A.differentiableAt hdi hpu hdh
  exact hpos

def indexedProductChart (i : ActualAuxiliaryDouble x d n hn → ActualDoubleGenerator x d n hn)
    (p : ActualAuxiliaryDouble x d n hn × ActualAuxiliaryDouble x d n hn) :
    OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn × ActualAuxiliaryDouble x d n hn)
      (PD04.V 8) :=
  PD05.convertChartModel DG07.originalPositiveProductCoordinates
    ((SC25.correctedGeneratorChart x d n hn G law (i p.1) p.1).prod
      (SC25.correctedGeneratorChart x d n hn G law (i p.2) p.2))

theorem indexedProductChart_mem
    (i : ActualAuxiliaryDouble x d n hn → ActualDoubleGenerator x d n hn)
    (hi : ∀ p, p ∈ (G (i p)).source)
    (p : ActualAuxiliaryDouble x d n hn × ActualAuxiliaryDouble x d n hn) :
    p ∈ (indexedProductChart x d n hn G law i p).source := by
  exact ⟨⟨SC25.correctedGeneratorChart_mem x d n hn G law _ _ (hi p.1),
    SC25.correctedGeneratorChart_mem x d n hn G law _ _ (hi p.2)⟩, trivial⟩

theorem indexedProduct_orientation_independent
    (i j : ActualAuxiliaryDouble x d n hn → ActualDoubleGenerator x d n hn)
    (hi : ∀ p, p ∈ (G (i p)).source) (hj : ∀ p, p ∈ (G (j p)).source) :
    letI := actualAuxiliaryDouble_hausdorff x d n hn
    PD05.primitivePointOrientation 8 PD04.literalEightClass
      (indexedProductChart x d n hn G law i) (indexedProductChart_mem x d n hn G law i hi) =
    PD05.primitivePointOrientation 8 PD04.literalEightClass
      (indexedProductChart x d n hn G law j) (indexedProductChart_mem x d n hn G law j hj) := by
  letI := actualAuxiliaryDouble_hausdorff x d n hn
  apply PD05.samePrimitivePointOrientation 8 PD04.literalEightClass
  intro p
  have ha := correctedGeneratorChart_positive_overlap x d n hn G law
    (i p.1) (j p.1) p.1 (hi p.1) (hj p.1)
  have hb := correctedGeneratorChart_positive_overlap x d n hn G law
    (i p.2) (j p.2) p.2 (hi p.2) (hj p.2)
  have hp := PD05.actual_product_chart_positive_overlap DG07.originalPositiveProductCoordinates
    (SC25.correctedGeneratorChart x d n hn G law (i p.1) p.1)
    (SC25.correctedGeneratorChart x d n hn G law (j p.1) p.1)
    (SC25.correctedGeneratorChart x d n hn G law (i p.2) p.2)
    (SC25.correctedGeneratorChart x d n hn G law (j p.2) p.2)
    p.1 p.2 ha.1 hb.1 ha.2 hb.2
  exact PD05.physicalChartToZero_positive_overlap _ _ p _ _ hp.1 hp.2 7 (by simp [PD04.V])

theorem originalPositiveProductCoordinates_eq :
    DG07.originalPositiveProductCoordinates = PD06.joinNativePlanes := rfl

theorem product_convert_timeFirst
    (e f : OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) DoubleCoordinates) :
    PD05.convertChartModel DG07.originalPositiveProductCoordinates
      ((PD05.convertChartModel tangentNormalSplit4.symm e).prod
        (PD05.convertChartModel tangentNormalSplit4.symm f)) =
    PD05.convertChartModel PD06.timeFirstDoubleEight (e.prod f) := by
  apply OpenPartialHomeomorph.ext
  · intro p
    rfl
  · intro v
    rfl
  · ext p
    simp [PD05.convertChartModel, OpenPartialHomeomorph.trans_source]

#print axioms correctedGeneratorChart_positive_overlap
#print axioms indexedProduct_orientation_independent
#print axioms product_convert_timeFirst
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Product
