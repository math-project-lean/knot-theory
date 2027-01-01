import KnotHolonomy.FullContracts20261013.ASDGeometry
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Compactness.Lindelof

/- Exact original non-import body 1. -/
section

/-!
Actual first coordinate suppliers for the ORIGINAL MetricVolumeCondition.

The metric is an arbitrary existing SmoothMetric on the SAME actual
Complement G. Every Gram matrix below is literally ASDGeometry.chartMetricGram.
The full coordinate change is the actual extended-chart inverse followed by
the other actual extended chart, on its true open source/target. No overlap
measure law, chosen density, orientation or new geometric hypothesis is assumed.

The only tangent-space cast used below is accompanied by a proved equality
of the actual base points. It transports the same vector at that point;
no new norm, tangent identification or metric is installed.

This source supplies full derivative Gram covariance, its sqrt(det) Jacobian
law, positive determinant and target-relative density regularity. It does not
yet glue local measures or supply VolumeGoal/Raw, and it has not been run.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold Matrix ENNReal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricExtChart,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricExtChart_toPartialEquiv,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricChartChange,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricChartChange_source,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricChartChange_target,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricChartChange_contDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricChartChange_hasFDerivAt,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricChartJacobian,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricChartInverseDerivative,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricChartInverseDerivative_injective,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetric_tangentSpaceCast,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricChartInverseDerivative_change,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricCoordinateBilin,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricCoordinateBilin_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.chartMetricGram_eq_toMatrix,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.chartMetricGram_posDef,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.chartMetricGram_det_pos,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricCoordinateBilin_change,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.chartMetricGram_change,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.chartMetricGram_det_change,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.chartMetricGram_sqrt_det_change,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.chartMetricGram_continuousOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.chartMetricGram_det_continuousOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricChartDensity,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricChartDensity_continuousOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricChartDensity_subtype_measurable,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricChartDensitySupported,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricChartDensitySupported_measurable,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricChartDensitySupported_eq_on_target,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates.actualMetricChartDensity_change
  ] do
    if env.contains name then
      throwError "Actual metric volume coordinate declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates

variable {K : Representative} {d : ImmersedDisk K}

/-- The very same extChartAt, with the boundaryless openness proofs recorded. -/
def actualMetricExtChart (G : Geometry d) (a : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    OpenPartialHomeomorph (Complement G) (Model 4) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    { toPartialEquiv := extChartAt (𝓡 4) a
      open_source := isOpen_extChartAt_source a
      open_target := isOpen_extChartAt_target a
      continuousOn_toFun := continuousOn_extChartAt a
      continuousOn_invFun := continuousOn_extChartAt_symm a }

theorem actualMetricExtChart_toPartialEquiv (G : Geometry d) (a : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (actualMetricExtChart G a).toPartialEquiv = extChartAt (𝓡 4) a := rfl

/-- Whole actual coordinate change; its source is the genuine chart overlap. -/
def actualMetricChartChange (G : Geometry d) (a b : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    OpenPartialHomeomorph (Model 4) (Model 4) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (actualMetricExtChart G a).symm.trans (actualMetricExtChart G b)

theorem actualMetricChartChange_source (G : Geometry d) (a b : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (actualMetricChartChange G a b).source =
      (extChartAt (𝓡 4) a).target ∩
        (extChartAt (𝓡 4) a).symm ⁻¹' (extChartAt (𝓡 4) b).source := rfl

theorem actualMetricChartChange_target (G : Geometry d) (a b : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (actualMetricChartChange G a b).target =
      (extChartAt (𝓡 4) b).target ∩
        (extChartAt (𝓡 4) b).symm ⁻¹' (extChartAt (𝓡 4) a).source := rfl

theorem actualMetricChartChange_contDiffOn (G : Geometry d) (a b : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContDiffOn ℝ ∞ (actualMetricChartChange G a b)
      (actualMetricChartChange G a b).source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro x hx
  change x ∈ (extChartAt (𝓡 4) a).target ∩
    (extChartAt (𝓡 4) a).symm ⁻¹' (extChartAt (𝓡 4) b).source at hx
  have ha : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞
      (extChartAt (𝓡 4) a).symm x :=
    (contMDiffOn_extChartAt_symm a).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hx.1)
  have hb : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞
      (extChartAt (𝓡 4) b) ((extChartAt (𝓡 4) a).symm x) :=
    contMDiffAt_extChartAt' (by simpa only [Set.mem_preimage, extChartAt_source] using hx.2)
  exact ((hb.comp x ha).contDiffAt).contDiffWithinAt

theorem actualMetricChartChange_hasFDerivAt (G : Geometry d) (a b : Complement G)
    (x : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    x ∈ (actualMetricChartChange G a b).source →
      HasFDerivAt (actualMetricChartChange G a b)
        (fderiv ℝ (actualMetricChartChange G a b) x) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hx
  exact (((actualMetricChartChange_contDiffOn G a b).contDiffAt
    ((actualMetricChartChange G a b).open_source.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt

/-- Matrix of the FULL actual coordinate differential in the original ordered basis. -/
def actualMetricChartJacobian (G : Geometry d) (a b : Complement G) (x : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    Matrix (Fin 4) (Fin 4) ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (fderiv ℝ (actualMetricChartChange G a b) x).toLinearMap

/-- Inverse-chart differential with only the canonical tangent of the normed source removed. -/
def actualMetricChartInverseDerivative (G : Geometry d) (a : Complement G) (x : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    Model 4 →L[ℝ] TangentSpace (𝓡 4) ((extChartAt (𝓡 4) a).symm x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm x).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap

theorem actualMetricChartInverseDerivative_injective (G : Geometry d)
    (a : Complement G) (x : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    x ∈ (extChartAt (𝓡 4) a).target →
      Function.Injective (actualMetricChartInverseDerivative G a x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hx
  have hi : (mfderiv 𝓘(ℝ, Model 4) (𝓡 4)
      (extChartAt (𝓡 4) a).symm x).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) (x := a) hx)
  exact hi.injective.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.injective

/-- A cast is consumed only when the SAME actual base point equality is proved. -/
theorem actualMetric_tangentSpaceCast (G : Geometry d) (g : Metric G)
    (p q : Complement G) (hpq : p = q) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ u v : TangentSpace (𝓡 4) p,
      g.tensor q (tangentSpaceCast (𝓡 4) p q u) (tangentSpaceCast (𝓡 4) p q v) =
        g.tensor p u v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  subst q
  intro u v
  rfl

/-- The two actual inverse derivatives agree after the full coordinate change.
The displayed cast is between equal points, by the actual chart inverse law. -/
theorem actualMetricChartInverseDerivative_change (G : Geometry d)
    (a b : Complement G) (x u : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    x ∈ (actualMetricChartChange G a b).source →
      actualMetricChartInverseDerivative G a x u =
        tangentSpaceCast (𝓡 4)
          ((extChartAt (𝓡 4) b).symm (actualMetricChartChange G a b x))
          ((extChartAt (𝓡 4) a).symm x)
          (actualMetricChartInverseDerivative G b (actualMetricChartChange G a b x)
            (fderiv ℝ (actualMetricChartChange G a b) x u)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hx
  change x ∈ (extChartAt (𝓡 4) a).target ∩
    (extChartAt (𝓡 4) a).symm ⁻¹' (extChartAt (𝓡 4) b).source at hx
  let F : Model 4 → Model 4 := actualMetricChartChange G a b
  have ha : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4)
      (extChartAt (𝓡 4) a).symm x :=
    ((contMDiffOn_extChartAt_symm (n := ∞) a).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hx.1)).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) F x :=
    (actualMetricChartChange_hasFDerivAt G a b x hx).hasMFDerivAt.mdifferentiableAt
  have hbx : F x ∈ (extChartAt (𝓡 4) b).target :=
    (extChartAt (𝓡 4) b).map_source hx.2
  have hb : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4)
      (extChartAt (𝓡 4) b).symm (F x) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) b).contMDiffAt
      ((isOpen_extChartAt_target b).mem_nhds hbx)).mdifferentiableAt (by simp)
  have he : (extChartAt (𝓡 4) a).symm =ᶠ[𝓝 x]
      (extChartAt (𝓡 4) b).symm ∘ F := by
    filter_upwards [ha.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source b).mem_nhds hx.2)] with z hz
    exact ((extChartAt (𝓡 4) b).left_inv hz).symm
  have hd := congrArg
    (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u))
    (he.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4))
  rw [mfderiv_comp x hb hF, mfderiv_eq_fderiv (f := F) (x := x)] at hd
  change actualMetricChartInverseDerivative G a x u =
    tangentSpaceCast (𝓡 4) ((extChartAt (𝓡 4) b).symm (F x))
      ((extChartAt (𝓡 4) a).symm x)
      (actualMetricChartInverseDerivative G b (F x)
        (fderiv ℝ F x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)))) at hd
  simpa only [ContinuousLinearEquiv.apply_symm_apply, F] using hd

/-- The genuine pulled back bilinear tensor; no density or chart-compatibility premise. -/
def actualMetricCoordinateBilin (G : Geometry d) (g : Metric G)
    (a : Complement G) (x : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    LinearMap.BilinForm ℝ (Model 4) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (g.tensor ((extChartAt (𝓡 4) a).symm x)).toBilinForm.compl₁₂
    (actualMetricChartInverseDerivative G a x).toLinearMap
    (actualMetricChartInverseDerivative G a x).toLinearMap

theorem actualMetricCoordinateBilin_apply (G : Geometry d) (g : Metric G)
    (a : Complement G) (x u v : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualMetricCoordinateBilin G g a x u v =
      g.tensor ((extChartAt (𝓡 4) a).symm x)
        (actualMetricChartInverseDerivative G a x u)
        (actualMetricChartInverseDerivative G a x v) := rfl

/-- Exactly the original chartMetricGram, in its original ordered Euclidean basis. -/
theorem chartMetricGram_eq_toMatrix (G : Geometry d) (g : Metric G)
    (a : Complement G) (x : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    chartMetricGram G g a x =
      LinearMap.toMatrix₂ (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (actualMetricCoordinateBilin G g a x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  ext i j
  rw [LinearMap.toMatrix₂_apply]
  rfl

theorem chartMetricGram_posDef (G : Geometry d) (g : Metric G)
    (a : Complement G) (x : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    x ∈ (extChartAt (𝓡 4) a).target → (chartMetricGram G g a x).PosDef := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hx
  let B := actualMetricCoordinateBilin G g a x
  have hsym : B.IsSymm := ⟨fun u v => g.symmetric _ _ _⟩
  have hpos : B.toQuadraticMap.PosDef := by
    intro u hu
    change 0 < g.tensor ((extChartAt (𝓡 4) a).symm x)
      (actualMetricChartInverseDerivative G a x u)
      (actualMetricChartInverseDerivative G a x u)
    apply g.positive
    intro hz
    exact hu ((actualMetricChartInverseDerivative_injective G a x hx)
      (hz.trans (map_zero (actualMetricChartInverseDerivative G a x)).symm))
  rw [chartMetricGram_eq_toMatrix G g a x]
  exact (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis B hsym).mp hpos

theorem chartMetricGram_det_pos (G : Geometry d) (g : Metric G)
    (a : Complement G) (x : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    x ∈ (extChartAt (𝓡 4) a).target → 0 < (chartMetricGram G g a x).det := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hx
  exact (chartMetricGram_posDef G g a x hx).det_pos

theorem actualMetricCoordinateBilin_change (G : Geometry d) (g : Metric G)
    (a b : Complement G) (x : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    x ∈ (actualMetricChartChange G a b).source →
      actualMetricCoordinateBilin G g a x =
        (actualMetricCoordinateBilin G g b (actualMetricChartChange G a b x)).compl₁₂
          (fderiv ℝ (actualMetricChartChange G a b) x).toLinearMap
          (fderiv ℝ (actualMetricChartChange G a b) x).toLinearMap := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hx
  have hpoint :
      (extChartAt (𝓡 4) b).symm (actualMetricChartChange G a b x) =
        (extChartAt (𝓡 4) a).symm x :=
    (extChartAt (𝓡 4) b).left_inv hx.2
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  change g.tensor ((extChartAt (𝓡 4) a).symm x)
      (actualMetricChartInverseDerivative G a x u)
      (actualMetricChartInverseDerivative G a x v) =
    g.tensor ((extChartAt (𝓡 4) b).symm (actualMetricChartChange G a b x))
      (actualMetricChartInverseDerivative G b (actualMetricChartChange G a b x)
        (fderiv ℝ (actualMetricChartChange G a b) x u))
      (actualMetricChartInverseDerivative G b (actualMetricChartChange G a b x)
        (fderiv ℝ (actualMetricChartChange G a b) x v))
  rw [actualMetricChartInverseDerivative_change G a b x u hx,
    actualMetricChartInverseDerivative_change G a b x v hx]
  exact actualMetric_tangentSpaceCast G g _ _ hpoint _ _

/-- The full four-by-four covariance law in the original chart frames. -/
theorem chartMetricGram_change (G : Geometry d) (g : Metric G)
    (a b : Complement G) (x : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    x ∈ (actualMetricChartChange G a b).source →
      chartMetricGram G g a x =
        (actualMetricChartJacobian G a b x)ᵀ *
          chartMetricGram G g b (actualMetricChartChange G a b x) *
          actualMetricChartJacobian G a b x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hx
  rw [chartMetricGram_eq_toMatrix G g a x,
    chartMetricGram_eq_toMatrix G g b (actualMetricChartChange G a b x),
    actualMetricCoordinateBilin_change G g a b x hx]
  exact LinearMap.toMatrix₂_compl₁₂
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (actualMetricCoordinateBilin G g b (actualMetricChartChange G a b x))
    (fderiv ℝ (actualMetricChartChange G a b) x).toLinearMap
    (fderiv ℝ (actualMetricChartChange G a b) x).toLinearMap

theorem chartMetricGram_det_change (G : Geometry d) (g : Metric G)
    (a b : Complement G) (x : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    x ∈ (actualMetricChartChange G a b).source →
      (chartMetricGram G g a x).det =
        (fderiv ℝ (actualMetricChartChange G a b) x).det ^ 2 *
          (chartMetricGram G g b (actualMetricChartChange G a b x)).det := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hx
  rw [chartMetricGram_change G g a b x hx, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  simp only [actualMetricChartJacobian, LinearMap.det_toMatrix]
  ring

/-- Literal sqrt(det g) change of variables, with absolute FULL Jacobian.
No orientation or determinant sign is substituted into the original density. -/
theorem chartMetricGram_sqrt_det_change (G : Geometry d) (g : Metric G)
    (a b : Complement G) (x : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    x ∈ (actualMetricChartChange G a b).source →
      Real.sqrt (chartMetricGram G g a x).det =
        |(fderiv ℝ (actualMetricChartChange G a b) x).det| *
          Real.sqrt (chartMetricGram G g b (actualMetricChartChange G a b x)).det := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hx
  rw [chartMetricGram_det_change G g a b x hx,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem chartMetricGram_continuousOn (G : Geometry d) (g : Metric G)
    (a : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContinuousOn (chartMetricGram G g a) (extChartAt (𝓡 4) a).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  exact (g.coefficients_smooth a i j).continuousOn

theorem chartMetricGram_det_continuousOn (G : Geometry d) (g : Metric G)
    (a : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContinuousOn (fun x => (chartMetricGram G g a x).det)
      (extChartAt (𝓡 4) a).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ((continuous_id : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => A)).matrix_det)
    |>.comp_continuousOn (chartMetricGram_continuousOn G g a)

/-- EXACT density required by MetricVolumeCondition, with no replacement factor. -/
def actualMetricChartDensity (G : Geometry d) (g : Metric G) (a : Complement G)
    (x : Model 4) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (chartMetricGram G g a x).det)

theorem actualMetricChartDensity_continuousOn (G : Geometry d) (g : Metric G)
    (a : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContinuousOn (actualMetricChartDensity G g a) (extChartAt (𝓡 4) a).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ENNReal.continuous_ofReal.comp_continuousOn
    (Real.continuous_sqrt.comp_continuousOn (chartMetricGram_det_continuousOn G g a))

theorem actualMetricChartDensity_subtype_measurable (G : Geometry d) (g : Metric G)
    (a : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    Measurable (fun x : (extChartAt (𝓡 4) a).target =>
      actualMetricChartDensity G g a x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (actualMetricChartDensity_continuousOn G g a).domRestrict.measurable

/-- Zero extension is only a measurable technical representative outside the
true chart target; the required target density is unchanged. -/
def actualMetricChartDensitySupported (G : Geometry d) (g : Metric G)
    (a : Complement G) : Model 4 → ℝ≥0∞ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  exact (extChartAt (𝓡 4) a).target.piecewise
    (actualMetricChartDensity G g a) (fun _ => 0)

theorem actualMetricChartDensitySupported_measurable (G : Geometry d) (g : Metric G)
    (a : Complement G) : Measurable (actualMetricChartDensitySupported G g a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  exact (actualMetricChartDensity_continuousOn G g a).measurable_piecewise
    continuousOn_const (isOpen_extChartAt_target a).measurableSet

theorem actualMetricChartDensitySupported_eq_on_target (G : Geometry d) (g : Metric G)
    (a : Complement G) (x : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    x ∈ (extChartAt (𝓡 4) a).target →
      actualMetricChartDensitySupported G g a x =
        ENNReal.ofReal (Real.sqrt (chartMetricGram G g a x).det) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hx
  simp only [actualMetricChartDensitySupported, Set.piecewise, hx, if_pos,
    actualMetricChartDensity]

theorem actualMetricChartDensity_change (G : Geometry d) (g : Metric G)
    (a b : Complement G) (x : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    x ∈ (actualMetricChartChange G a b).source →
      actualMetricChartDensity G g a x =
        ENNReal.ofReal |(fderiv ℝ (actualMetricChartChange G a b) x).det| *
          actualMetricChartDensity G g b (actualMetricChartChange G a b x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hx
  unfold actualMetricChartDensity
  rw [chartMetricGram_sqrt_det_change G g a b x hx, ENNReal.ofReal_mul (abs_nonneg _)]

end KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates
end

end

/- Exact original non-import body 2. -/
section

/-!
Actual measure construction for the ORIGINAL MetricVolumeCondition.

The coordinate measures are made from the literal sqrt(det chartMetricGram)
of the given original metric, using the same actual chart source embedding.
The actual full coordinate Jacobian theorem proves agreement on every
measurable overlap. Existing second countability then supplies a countable
chart cover; disjointed pieces give one global Borel measure. No density,
overlap agreement, measure or VolumeGoal conclusion is assumed.

This candidate depends on the unexecuted coordinate supplier at authoring
time. It does not claim native/strict success or supply the remaining Raw
fields, operator identities or full contract.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeCoordinates

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.actualMetricChartEmbedding,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.actualMetricChartEmbedding_measurableEmbedding,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.actualMetricChartEmbedding_range,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.actualMetricChartEmbedding_image_preimage,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.actualMetricExtChart_image_inter_measurable,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.actualMetricChartLocalMeasure,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.actualMetricChartLocalMeasure_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.actualMetricChartLocalMeasure_restrict_source,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.actualMetricChartLocalMeasure_overlap,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.actualMetricChartLocalMeasure_map,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.exists_actualMetricChartCountableCover,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.actualMetricChartCountableCover,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.actualMetricChartCountableCover_covers,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.actualMetricVolumeNonempty,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.actualMetricVolumeNonempty_restrict_chart,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.actualMetricVolume,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.actualMetricVolume_restrict_chart,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.actualMetricVolume_metricVolumeCondition,
    `KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure.actualOriginalVolumeGoal
  ] do
    if env.contains name then
      throwError "Actual metric volume measure declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure

variable {K : Representative} {d : ImmersedDisk K}

/-- The actual chart, restricted only to its true source. -/
def actualMetricChartEmbedding (G : Geometry d) (a : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (actualMetricExtChart G a).source → Model 4 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact fun x => actualMetricExtChart G a x

theorem actualMetricChartEmbedding_measurableEmbedding (G : Geometry d)
    (a : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (Complement G) := borel (Complement G)
    MeasurableEmbedding (actualMetricChartEmbedding G a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (Complement G) := borel (Complement G)
  letI : BorelSpace (Complement G) := ⟨rfl⟩
  let e := actualMetricExtChart G a
  change MeasurableEmbedding
    ((Subtype.val : e.target → Model 4) ∘ e.toHomeomorphSourceTarget)
  exact (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).comp
    e.toHomeomorphSourceTarget.measurableEmbedding

theorem actualMetricChartEmbedding_range (G : Geometry d) (a : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    Set.range (actualMetricChartEmbedding G a) = (actualMetricExtChart G a).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let e := actualMetricExtChart G a
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact e.map_source x.property
  · intro hy
    exact ⟨⟨e.symm y, e.map_target hy⟩, e.right_inv hy⟩

theorem actualMetricChartEmbedding_image_preimage (G : Geometry d)
    (a : Complement G) (s : Set (Complement G)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualMetricChartEmbedding G a ''
      ((Subtype.val : (actualMetricExtChart G a).source → Complement G) ⁻¹' s) =
        actualMetricExtChart G a '' (s ∩ (actualMetricExtChart G a).source) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, ⟨hx, x.property⟩, rfl⟩
  · rintro ⟨x, ⟨hs, hx⟩, rfl⟩
    exact ⟨⟨x, hx⟩, hs, rfl⟩

theorem actualMetricExtChart_image_inter_measurable (G : Geometry d)
    (a : Complement G) (s : Set (Complement G)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (Complement G) := borel (Complement G)
    MeasurableSet s →
      MeasurableSet (actualMetricExtChart G a '' (s ∩ (actualMetricExtChart G a).source)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (Complement G) := borel (Complement G)
  intro hs
  rw [← actualMetricChartEmbedding_image_preimage G a s]
  exact (actualMetricChartEmbedding_measurableEmbedding G a).measurableSet_image.mpr
    (measurable_subtype_coe hs)

/-- Pull back the ORIGINAL literal density along the actual chart source
embedding and extend by its original source inclusion. -/
def actualMetricChartLocalMeasure (G : Geometry d) (g : Metric G)
    (a : Complement G) : VolumeMeasure G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (Complement G) := borel (Complement G)
  exact Measure.map
    (Subtype.val : (actualMetricExtChart G a).source → Complement G)
    (((volume : Measure (Model 4)).withDensity (actualMetricChartDensity G g a)).comap
      (actualMetricChartEmbedding G a))

theorem actualMetricChartLocalMeasure_apply (G : Geometry d) (g : Metric G)
    (a : Complement G) (s : Set (Complement G)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (Complement G) := borel (Complement G)
    MeasurableSet s →
      actualMetricChartLocalMeasure G g a s =
        ∫⁻ x in actualMetricExtChart G a '' (s ∩ (actualMetricExtChart G a).source),
          actualMetricChartDensity G g a x ∂(volume : Measure (Model 4)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (Complement G) := borel (Complement G)
  intro hs
  rw [actualMetricChartLocalMeasure, Measure.map_apply measurable_subtype_coe hs,
    (actualMetricChartEmbedding_measurableEmbedding G a).comap_apply,
    actualMetricChartEmbedding_image_preimage G a s]
  exact withDensity_apply _ (actualMetricExtChart_image_inter_measurable G a s hs)

theorem actualMetricChartLocalMeasure_restrict_source (G : Geometry d) (g : Metric G)
    (a : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (actualMetricChartLocalMeasure G g a).restrict (actualMetricExtChart G a).source =
      actualMetricChartLocalMeasure G g a := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (Complement G) := borel (Complement G)
  letI : BorelSpace (Complement G) := ⟨rfl⟩
  apply Measure.ext
  intro s hs
  rw [Measure.restrict_apply hs,
    actualMetricChartLocalMeasure_apply G g a (s ∩ (actualMetricExtChart G a).source)
      (hs.inter (actualMetricExtChart G a).open_source.measurableSet),
    actualMetricChartLocalMeasure_apply G g a s hs, inter_assoc, inter_self]

/-- Actual full-Jacobian change of variables proves local measure agreement;
no measure-overlap certificate is accepted as an argument. -/
theorem actualMetricChartLocalMeasure_overlap (G : Geometry d) (g : Metric G)
    (a b : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (actualMetricChartLocalMeasure G g a).restrict (actualMetricExtChart G b).source =
      (actualMetricChartLocalMeasure G g b).restrict (actualMetricExtChart G a).source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (Complement G) := borel (Complement G)
  letI : BorelSpace (Complement G) := ⟨rfl⟩
  let ea := actualMetricExtChart G a
  let eb := actualMetricExtChart G b
  let F := actualMetricChartChange G a b
  apply Measure.ext
  intro s hs
  let A : Set (Complement G) := (s ∩ ea.source) ∩ eb.source
  let X : Set (Model 4) := ea '' A
  have hA : MeasurableSet A :=
    (hs.inter ea.open_source.measurableSet).inter eb.open_source.measurableSet
  have hAa : A ⊆ ea.source := fun _ h => h.1.2
  have hAb : A ⊆ eb.source := fun _ h => h.2
  have hX : MeasurableSet X := by
    have h := actualMetricExtChart_image_inter_measurable G a A hA
    change MeasurableSet (ea '' (A ∩ ea.source)) at h
    rw [inter_eq_self_of_subset_left hAa] at h
    exact h
  have hXF : X ⊆ F.source := by
    rintro y ⟨p, hp, rfl⟩
    change ea p ∈ ea.target ∩ ea.symm ⁻¹' eb.source
    exact ⟨ea.map_source (hAa hp), by
      simpa only [Set.mem_preimage, ea.left_inv (hAa hp)] using hAb hp⟩
  have himage : F '' X = eb '' A := by
    ext y
    constructor
    · rintro ⟨z, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      change eb p = eb (ea.symm (ea p))
      rw [ea.left_inv (hAa hp)]
    · rintro ⟨p, hp, rfl⟩
      refine ⟨ea p, ⟨p, hp, rfl⟩, ?_⟩
      change eb (ea.symm (ea p)) = eb p
      rw [ea.left_inv (hAa hp)]
  have hJac :
      (∫⁻ x in F '' X, actualMetricChartDensity G g b x ∂(volume : Measure (Model 4))) =
        ∫⁻ x in X, ENNReal.ofReal |(fderiv ℝ F x).det| *
          actualMetricChartDensity G g b (F x) ∂(volume : Measure (Model 4)) :=
    lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (Model 4)) hX
      (fun x hx => (actualMetricChartChange_hasFDerivAt G a b x (hXF hx)).hasFDerivWithinAt)
      (F.injOn.mono hXF) (actualMetricChartDensity G g b)
  have hdomain : (s ∩ eb.source) ∩ ea.source = A := by
    ext p
    simp only [A, mem_inter_iff, and_assoc, and_left_comm, and_comm]
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    actualMetricChartLocalMeasure_apply G g a (s ∩ eb.source)
      (hs.inter eb.open_source.measurableSet),
    actualMetricChartLocalMeasure_apply G g b (s ∩ ea.source)
      (hs.inter ea.open_source.measurableSet), hdomain]
  change (∫⁻ x in X, actualMetricChartDensity G g a x ∂(volume : Measure (Model 4))) =
    ∫⁻ x in eb '' A, actualMetricChartDensity G g b x ∂(volume : Measure (Model 4))
  rw [← himage]
  exact (setLIntegral_congr_fun hX
    (fun x hx => actualMetricChartDensity_change G g a b x (hXF hx))).trans hJac.symm

/-- Each constructed local measure already has the exact original chart law. -/
theorem actualMetricChartLocalMeasure_map (G : Geometry d) (g : Metric G)
    (a : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (Complement G) := borel (Complement G)
    Measure.map (extChartAt (𝓡 4) a) (actualMetricChartLocalMeasure G g a) =
      ((volume : Measure (Model 4)).withDensity
        (fun x => ENNReal.ofReal (Real.sqrt (chartMetricGram G g a x).det))).restrict
          (extChartAt (𝓡 4) a).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (Complement G) := borel (Complement G)
  letI : BorelSpace (Complement G) := ⟨rfl⟩
  let e := actualMetricExtChart G a
  let ν : Measure e.source :=
    ((volume : Measure (Model 4)).withDensity (actualMetricChartDensity G g a)).comap
      (actualMetricChartEmbedding G a)
  have he : AEMeasurable e (actualMetricChartLocalMeasure G g a) := by
    have h := e.continuousOn.aemeasurable
      (μ := actualMetricChartLocalMeasure G g a) e.open_source.measurableSet
    rwa [actualMetricChartLocalMeasure_restrict_source G g a] at h
  have hm := he.map_map_of_aemeasurable
    (μ := ν) (f := (Subtype.val : e.source → Complement G))
    measurable_subtype_coe.aemeasurable
  calc
    Measure.map (extChartAt (𝓡 4) a) (actualMetricChartLocalMeasure G g a) =
        Measure.map (actualMetricChartEmbedding G a) ν := hm
    _ = ((volume : Measure (Model 4)).withDensity (actualMetricChartDensity G g a)).restrict
        (Set.range (actualMetricChartEmbedding G a)) :=
      (actualMetricChartEmbedding_measurableEmbedding G a).map_comap _
    _ = _ := by
      rw [actualMetricChartEmbedding_range G a] <;> rfl

/-- Countability comes from the original G topology. Nonemptiness is only
used inside this branch; the final measure has a separate empty branch. -/
theorem exists_actualMetricChartCountableCover (G : Geometry d)
    (h : Nonempty (Complement G)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ f : ℕ → Complement G, ⋃ n, (actualMetricExtChart G (f n)).source = Set.univ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : Nonempty (Complement G) := h
  have hcov : (Set.univ : Set (Complement G)) ⊆
      ⋃ a : Complement G, (actualMetricExtChart G a).source := by
    intro x hx
    exact mem_iUnion.mpr ⟨x, mem_extChartAt_source x⟩
  obtain ⟨f, hf⟩ := isLindelof_univ.indexed_countable_subcover
    (fun a : Complement G => (actualMetricExtChart G a).source)
    (fun a => (actualMetricExtChart G a).open_source) hcov
  exact ⟨f, Set.univ_subset_iff.mp hf⟩

def actualMetricChartCountableCover (G : Geometry d)
    (h : Nonempty (Complement G)) : ℕ → Complement G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Classical.choose (exists_actualMetricChartCountableCover G h)

theorem actualMetricChartCountableCover_covers (G : Geometry d)
    (h : Nonempty (Complement G)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ⋃ n, (actualMetricExtChart G (actualMetricChartCountableCover G h n)).source =
      Set.univ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Classical.choose_spec (exists_actualMetricChartCountableCover G h)

/-- Countable sum over actual disjoint measurable chart pieces. -/
def actualMetricVolumeNonempty (G : Geometry d) (g : Metric G)
    (h : Nonempty (Complement G)) : VolumeMeasure G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (Complement G) := borel (Complement G)
  let f := actualMetricChartCountableCover G h
  exact Measure.sum (fun n =>
    (actualMetricChartLocalMeasure G g (f n)).restrict
      (disjointed (fun j => (actualMetricExtChart G (f j)).source) n))

theorem actualMetricVolumeNonempty_restrict_chart (G : Geometry d) (g : Metric G)
    (h : Nonempty (Complement G)) (a : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (actualMetricVolumeNonempty G g h).restrict (actualMetricExtChart G a).source =
      actualMetricChartLocalMeasure G g a := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (Complement G) := borel (Complement G)
  letI : BorelSpace (Complement G) := ⟨rfl⟩
  let f := actualMetricChartCountableCover G h
  let U : ℕ → Set (Complement G) := fun n => (actualMetricExtChart G (f n)).source
  let D : ℕ → Set (Complement G) := disjointed U
  have hU : ∀ n, MeasurableSet (U n) := fun n =>
    (actualMetricExtChart G (f n)).open_source.measurableSet
  have hD : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hU
  have hDU : ∀ n, D n ⊆ U n := disjointed_subset U
  have hcover : ⋃ n, D n = Set.univ := by
    rw [iUnion_disjointed]
    exact actualMetricChartCountableCover_covers G h
  have hterm (n : ℕ) :
      ((actualMetricChartLocalMeasure G g (f n)).restrict (D n)).restrict
        (actualMetricExtChart G a).source =
      (actualMetricChartLocalMeasure G g a).restrict (D n) := by
    rw [Measure.restrict_comm (actualMetricExtChart G a).open_source.measurableSet,
      actualMetricChartLocalMeasure_overlap G g (f n) a,
      Measure.restrict_restrict_of_subset (hDU n)]
  change (Measure.sum (fun n =>
    (actualMetricChartLocalMeasure G g (f n)).restrict (D n))).restrict
      (actualMetricExtChart G a).source = _
  rw [Measure.restrict_sum_of_countable]
  simp_rw [hterm]
  rw [← Measure.restrict_iUnion (disjoint_disjointed U) hD, hcover,
    Measure.restrict_univ]

/-- The actual global Borel measure, defined also when the original complement is empty. -/
def actualMetricVolume (G : Geometry d) (g : Metric G) : VolumeMeasure G := by
  classical
  exact if h : Nonempty (Complement G) then actualMetricVolumeNonempty G g h else 0

theorem actualMetricVolume_restrict_chart (G : Geometry d) (g : Metric G)
    (a : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (actualMetricVolume G g).restrict (actualMetricExtChart G a).source =
      actualMetricChartLocalMeasure G g a := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  have h : Nonempty (Complement G) := ⟨a⟩
  rw [actualMetricVolume, dif_pos h]
  exact actualMetricVolumeNonempty_restrict_chart G g h a

/-- All original preferred charts satisfy the literal sqrt(det g) density law. -/
theorem actualMetricVolume_metricVolumeCondition (G : Geometry d) (g : Metric G) :
    MetricVolumeCondition G g (actualMetricVolume G g) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (Complement G) := borel (Complement G)
  intro a
  change Measure.map (extChartAt (𝓡 4) a)
      ((actualMetricVolume G g).restrict (actualMetricExtChart G a).source) = _
  rw [actualMetricVolume_restrict_chart G g a]
  exact actualMetricChartLocalMeasure_map G g a

/-- The original VolumeGoal for any original G and its actual smooth metric.
There are no added fields or desired-conclusion hypotheses. -/
theorem actualOriginalVolumeGoal (G : Geometry d) (g : Metric G) : VolumeGoal G g :=
  ⟨actualMetricVolume G g, actualMetricVolume_metricVolumeCondition G g⟩

end KnotHolonomy.ContractRevision20261026.NativeActualMetricVolumeMeasure
end

end
