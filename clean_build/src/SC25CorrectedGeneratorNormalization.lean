import SC25CanonicalGenerators

/-! Corrected point normalization is independent of the selected index
inside the SAME proved generator family. This is only used with the
literal canonical family when comparing to the original SC09 orientation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (G : GC01.ActualDoubleGenerator x d n hn →
  OpenPartialHomeomorph (GC01.ActualAuxiliaryDouble x d n hn) PD05.RawDoubleCoords)
variable (law : GC01.ProducedGeneratorOrientationLaws x d n hn G (GC01.actualGC01Data x d n hn).atlas)

include law in
theorem generator_overlap_differentiable (i j : GC01.ActualDoubleGenerator x d n hn)
    (p : GC01.ActualAuxiliaryDouble x d n hn) (hi : p ∈ (G i).source) (hj : p ∈ (G j).source) :
    DifferentiableAt ℝ (fun v => G j ((G i).symm v)) (G i p) := by
  have hpos := law.2.2.2 i j (G i p)
    ⟨(G i).map_source hi, by
      change (G i).symm (G i p) ∈ (G j).source
      rw [(G i).left_inv hi]
      exact hj⟩
  by_contra hd
  have hz := fderiv_zero_of_not_differentiableAt hd
  have dim : Module.finrank ℝ PD05.RawDoubleCoords = 4 := by
    norm_num [PD05.RawDoubleCoords, Module.finrank_prod]
  have hzdet : (fderiv ℝ (fun v => G j ((G i).symm v)) (G i p)).det = 0 := by
    rw [hz]
    change LinearMap.det (0 : PD05.RawDoubleCoords →ₗ[ℝ] PD05.RawDoubleCoords) = 0
    rw [LinearMap.det_zero, dim]
    norm_num
  have hzdet' : LinearMap.det ((fderiv ℝ (fun v => G j ((G i).symm v)) (G i p)).toLinearMap) = 0 := hzdet
  rw [hzdet', mul_zero, zero_mul] at hpos
  exact (lt_irrefl 0) hpos

def correctedGeneratorChart (i : GC01.ActualDoubleGenerator x d n hn)
    (p : GC01.ActualAuxiliaryDouble x d n hn) :=
  PD05.convertChartModel GC01.tangentNormalSplit4.symm
    (PD05.signedNativePointChart (G i)
      (GC01.actualDoubleGeneratorCalibration x d n hn i (G i p))
      (law.2.1 i (G i p)))

theorem correctedGeneratorChart_mem (i : GC01.ActualDoubleGenerator x d n hn)
    (p : GC01.ActualAuxiliaryDouble x d n hn) (hp : p ∈ (G i).source) :
    p ∈ (correctedGeneratorChart x d n hn G law i p).source := by
  simpa [correctedGeneratorChart, PD05.signedNativePointChart, PD05.convertChartModel] using hp

theorem correctedGeneratorChart_normalization_eq
    (i j : GC01.ActualDoubleGenerator x d n hn)
    (p : GC01.ActualAuxiliaryDouble x d n hn) (hi : p ∈ (G i).source) (hj : p ∈ (G j).source) :
    letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
    PD05.physicalChartToZero 4 (correctedGeneratorChart x d n hn G law i p) p
        (correctedGeneratorChart_mem x d n hn G law i p hi) =
      PD05.physicalChartToZero 4 (correctedGeneratorChart x d n hn G law j p) p
        (correctedGeneratorChart_mem x d n hn G law j p hj) := by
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
  have hdi := generator_overlap_differentiable x d n hn G law i j p hi hj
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
  apply PD05.physicalChartToZero_positive_overlap _ _ p _ _ hpos.1 hpos.2 3
  norm_num [PD04.V]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
