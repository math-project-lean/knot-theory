import KnotHolonomy.ContractRevision20261029.ActualNormalTubeRadialDeformation
import KnotHolonomy.ContractRevision20261029.ActualNormalCoordinateVolume
import KnotHolonomy.ContractRevision20261029.ActualProjectedCurvatureClosed
import KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
import KnotHolonomy.ContractRevision20261029.ActualNormalChartLocalizedMeasure

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ContractRevision20261020.NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient
open KnotHolonomy.ContractRevision20261025.NativeOrientationPullbackDensity
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryNormalCharts
open KnotHolonomy.ContractRevision20261027.NativeActualJointRaw
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral

namespace KnotHolonomy.ContractRevision20261029.ActualNormalSurfaceOrientation
universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Geometry d)

theorem positiveNormalChart_basis_sign (C : AdaptedNormalChart G)
    (hC : PositiveNormalChartCondition G C) (p : Surface d)
    (hp : surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts; letI := G.surfaceCharts
    nativeScalarOrientationSign (G.ambientOrientation.topForm (surfaceMap d p)
      (chartAmbientBasis G C p hp)) =
    nativeScalarOrientationSign (G.surfaceOrientation.topForm p
      (surfaceCoordinateBasis G C p hp)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let b := surfaceCoordinateBasis G C p hp
  let A := G.ambientOrientation.topForm (surfaceMap d p)
  let B := G.surfaceOrientation.topForm p
  let D := mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p
  have hb : (b : Fin 2 → TangentSpace (𝓡 2) p) = ![b 0,b 1] := by
    funext i; fin_cases i <;> rfl
  have hframe := chartAmbientBasis_frame G C p hp
  have hforward (h : 0 < B b) : 0 < A (chartAmbientBasis G C p hp) := by
    rw [hframe]
    exact hC p hp b h
  have hback (h : ¬ 0 < B b) : A (chartAmbientBasis G C p hp) < 0 := by
    have hne : B b ≠ 0 := surfaceCoordinateBasis_topForm_ne_zero G C p hp
    have hn : B b < 0 := lt_of_le_of_ne (le_of_not_gt h) hne
    have hneg : B ![-b 0,b 1] = - B b := by
      rw [hb]
      simpa only [neg_one_smul,smul_eq_mul,neg_one_mul,Matrix.cons_val_zero,Matrix.cons_val_one] using
        B.vecCons_smul ![b 1] (-1 : ℝ) (b 0)
    have ha := hC p hp ![-b 0,b 1] (by rw [hneg]; exact neg_pos.mpr hn)
    change 0 < A ![D (-b 0),D (b 1),chartNormalFrame G C p 0,chartNormalFrame G C p 1] at ha
    have hnegA : A ![D (-b 0),D (b 1),chartNormalFrame G C p 0,chartNormalFrame G C p 1] =
        -A (chartAmbientBasis G C p hp) := by
      rw [hframe,map_neg]
      simpa only [neg_one_smul,smul_eq_mul,neg_one_mul] using
        A.vecCons_smul ![D (b 1),chartNormalFrame G C p 0,chartNormalFrame G C p 1]
          (-1 : ℝ) (D (b 0))
    rw [hnegA] at ha
    exact neg_pos.mp ha
  have hi : (0 < A (chartAmbientBasis G C p hp)) ↔ 0 < B b := by
    constructor
    · intro ha
      by_contra hb
      exact (not_lt_of_ge (hback hb).le) ha
    · exact hforward
  change nativeScalarOrientationSign (A (chartAmbientBasis G C p hp)) =
    nativeScalarOrientationSign (B b)
  simp only [nativeScalarOrientationSign,hi]

theorem normalAmbientCoefficient_eq_basis (C : AdaptedNormalChart G) (p : Surface d)
    (hp : surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts; letI := G.surfaceCharts
    normalAmbientOrientationCoefficient G C (surfaceCoordinates G C p) =
      G.ambientOrientation.topForm (surfaceMap d p) (chartAmbientBasis G C p hp) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  unfold normalAmbientOrientationCoefficient nativeOrientationParameterCoefficient
  rw [show C.chart (surfaceCoordinates G C p) = surfaceMap d p from C.chart.right_inv hp]
  congr 1
end KnotHolonomy.ContractRevision20261029.ActualNormalSurfaceOrientation
end
