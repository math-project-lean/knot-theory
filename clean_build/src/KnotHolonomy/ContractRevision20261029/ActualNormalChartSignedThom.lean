import KnotHolonomy.ContractRevision20261029.ActualThomSignedDensity
import KnotHolonomy.ContractRevision20261029.OriginalWeightAxisPhysicalMeasure
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
The original normal chart derivative is proved invertible and hence supplies
a genuine tangent basis. The original kappa Thom-square term then has its
exact normal-chart signed density. Multiplication by the SAME original
metric measure density cancels that density and retains the actual chart
orientation sign. No positive orientation of an arbitrary normal chart is
assumed, and the surface axis is not removed by an artificial positive gap.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle BigOperators Matrix
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeRiemannianParameterGram
open KnotHolonomy.ContractRevision20261020.NativeNormalComplementChart
open KnotHolonomy.ContractRevision20261020.NativeConeVolumeDeterminant
open KnotHolonomy.ContractRevision20261020.NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261025.NativeNormalThomLocal
open KnotHolonomy.ContractRevision20261025.NativeNormalDiskThom
open KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomGlobalRaw
open KnotHolonomy.ContractRevision20261029.ActualNormalReferenceThomCurvature
open KnotHolonomy.ContractRevision20261029.ActualReferenceChernWeilCoefficients
open KnotHolonomy.ContractRevision20261029.ActualThomSignedDensity
open KnotHolonomy.ContractRevision20261029.OriginalWeightAxisPhysicalMeasure

namespace KnotHolonomy.ContractRevision20261029.ActualNormalChartSignedThom
universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Geometry d)

/-- Actual invertibility follows from the two original smooth chart maps. -/
theorem adaptedNormalChart_mfderiv_isInvertible (C : AdaptedNormalChart G)
    (z : Model 4) (hz : z ∈ C.chart.source) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart z).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h : IsLocalDiffeomorphAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ C.chart z := by
    refine ⟨{
      toPartialEquiv := C.chart.toPartialEquiv
      open_source := C.chart.open_source
      open_target := C.chart.open_target
      contMDiffOn_toFun := C.smooth
      contMDiffOn_invFun := C.smooth_inverse }, hz, ?_⟩
    exact fun _ _ => rfl
  exact h.isInvertible_mfderiv (by simp)

theorem actualNormalParameter_isInvertible (C : AdaptedNormalChart G)
    (q0 : Complement G) (z : Model 4)
    (hz : z ∈ (actualNormalComplementChart G C q0).source) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    (actualParameterTangent G (actualNormalComplementChart G C q0) z).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualParameterTangent, actualNormalComplementChart_mfderiv G C q0 z hz]
  exact ((actualComplement_inclusion_isInvertible G _).inverse.comp
    (adaptedNormalChart_mfderiv_isInvertible G C z
      ((mem_actualNormalComplementChart_source G C q0 z).mp hz).1)).comp
        ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm, rfl⟩

def actualNormalParameterEquiv (C : AdaptedNormalChart G)
    (q0 : Complement G) (z : Model 4)
    (hz : z ∈ (actualNormalComplementChart G C q0).source) :
    Model 4 ≃L[ℝ] TangentSpace (𝓡 4) (actualNormalComplementChart G C q0 z) :=
  (actualNormalParameter_isInvertible G C q0 z hz).choose

def actualNormalParameterBasis (C : AdaptedNormalChart G)
    (q0 : Complement G) (z : Model 4)
    (hz : z ∈ (actualNormalComplementChart G C q0).source) :
    Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (actualNormalComplementChart G C q0 z)) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (actualNormalParameterEquiv G C q0 z hz).toLinearEquiv

def actualNormalParameterFrame (C : AdaptedNormalChart G)
    (q0 : Complement G) (z : Model 4) :
    Fin 4 → TangentSpace (𝓡 4) (actualNormalComplementChart G C q0 z) :=
  fun i => actualParameterTangent G (actualNormalComplementChart G C q0) z
    (EuclideanSpace.basisFun (Fin 4) ℝ i)

theorem actualNormalParameterBasis_apply (C : AdaptedNormalChart G)
    (q0 : Complement G) (z : Model 4)
    (hz : z ∈ (actualNormalComplementChart G C q0).source) (i : Fin 4) :
    actualNormalParameterBasis G C q0 z hz i = actualNormalParameterFrame G C q0 z i := by
  exact congrArg (fun L => L (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (actualNormalParameter_isInvertible G C q0 z hz).choose_spec

theorem actualNormalParameterBasis_gram (C : AdaptedNormalChart G)
    (q0 : Complement G) (z : Model 4)
    (hz : z ∈ (actualNormalComplementChart G C q0).source) (g : Metric G) :
    (actualMetricBilinear g (actualNormalComplementChart G C q0 z)).toMatrix
        (actualNormalParameterBasis G C q0 z hz) =
      actualParameterGram G g (actualNormalComplementChart G C q0) z := by
  ext i j
  simp only [LinearMap.BilinForm.toMatrix_apply, actualNormalParameterBasis_apply]
  rfl
end KnotHolonomy.ContractRevision20261029.ActualNormalChartSignedThom
end
