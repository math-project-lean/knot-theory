import KnotHolonomy.P002I02.OriginalNormalChartTransition
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! Metric Gram and Jacobian identities for the actual original adapted
normal charts and the preferred charts used in the original volume condition. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory Manifold
open scoped Topology Manifold Matrix BigOperators ContDiff

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

/-- The determinant of a literal Cartesian Gram pullback. No metric or
Jacobian determinant identity is included as an input. -/
theorem cartesianGram_pullback_det
    (g : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) (L : Model 4 →L[ℝ] Model 4) :
    Matrix.det (fun i j : Fin 4 => g (L (EuclideanSpace.basisFun (Fin 4) ℝ i))
      (L (EuclideanSpace.basisFun (Fin 4) ℝ j))) =
      L.det ^ 2 * Matrix.det (fun i j : Fin 4 => g (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j)) := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hm := LinearMap.BilinForm.toMatrix_comp b b g.toBilinForm L.toLinearMap L.toLinearMap
  have hd := congrArg Matrix.det hm
  simp only [Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix] at hd
  have hmatrix (B : LinearMap.BilinForm ℝ (Model 4)) :
      B.toMatrix b = (fun i j => B (b i) (b j)) := by
    ext i j
    exact LinearMap.BilinForm.toMatrix_apply b B i j
  simp only [hmatrix] at hd
  change Matrix.det (fun i j : Fin 4 => g (L (EuclideanSpace.basisFun (Fin 4) ℝ i))
      (L (EuclideanSpace.basisFun (Fin 4) ℝ j))) =
    L.det * Matrix.det (fun i j : Fin 4 => g (EuclideanSpace.basisFun (Fin 4) ℝ i)
      (EuclideanSpace.basisFun (Fin 4) ℝ j)) * L.det at hd
  rw [hd]
  ring

theorem cartesianGram_pullback_density
    (g : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) (L : Model 4 →L[ℝ] Model 4) :
    Real.sqrt (Matrix.det (fun i j : Fin 4 => g (L (EuclideanSpace.basisFun (Fin 4) ℝ i))
      (L (EuclideanSpace.basisFun (Fin 4) ℝ j)))) =
      |L.det| * Real.sqrt (Matrix.det (fun i j : Fin 4 => g (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (EuclideanSpace.basisFun (Fin 4) ℝ j))) := by
  rw [cartesianGram_pullback_det, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

theorem originalInclusionPartialHomeomorph_symm_contMDiffAt
    (a : ASDGeometry.Complement S.completion) (q : Completion.Ambient d)
    (hq : q ∈ (originalInclusionPartialHomeomorph S a).target) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (originalInclusionPartialHomeomorph S a).symm q := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  apply (ContMDiffAt.subtypeVal_comp_iff S.completion.complementOpen _ q).mp
  apply contMDiffAt_id.congr_of_eventuallyEq
  filter_upwards [(originalInclusionPartialHomeomorph S a).open_target.mem_nhds hq] with y hy
  exact (originalInclusionPartialHomeomorph S a).right_inv hy

theorem originalInclusionDerivativeInverse_eq
    (a q : ASDGeometry.Complement S.completion) :
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    ASDGeometry.inclusionDerivativeInverse S.completion q =
      mfderiv (𝓡 4) (𝓡 4) (originalInclusionPartialHomeomorph S a).symm q.val := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let e := originalInclusionPartialHomeomorph S a
  have hq : q.val ∈ e.target := by
    rw [originalInclusionPartialHomeomorph_target]
    exact q.property
  have hqleft : e.symm q.val = q := e.left_inv (by trivial)
  have hi : MDifferentiableAt (𝓡 4) (𝓡 4) e.symm q.val :=
    (originalInclusionPartialHomeomorph_symm_contMDiffAt S a q.val hq).mdifferentiableAt
      (by simp)
  have hf (p : ASDGeometry.Complement S.completion) :
      MDifferentiableAt (𝓡 4) (𝓡 4) e p :=
    (contMDiff_subtype_val (I := 𝓡 4) (n := ∞) p).mdifferentiableAt (by simp)
  have heR : (e ∘ e.symm) =ᶠ[𝓝 q.val] id := by
    filter_upwards [e.open_target.mem_nhds hq] with y hy
    exact e.right_inv hy
  have heL : (e.symm ∘ e) =ᶠ[𝓝 q] id := by
    filter_upwards [e.open_source.mem_nhds (show q ∈ e.source from by trivial)] with y hy
    exact e.left_inv hy
  have hR := heR.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  rw [mfderiv_comp q.val (hf _) hi, mfderiv_id, hqleft] at hR
  have hL := heL.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  have hiE : MDifferentiableAt (𝓡 4) (𝓡 4) e.symm (e q) := hi
  rw [mfderiv_comp q hiE (hf q), mfderiv_id] at hL
  simp only [tangentSpaceCast, ContinuousLinearMap.comp_id] at hR hL
  exact ContinuousLinearMap.inverse_eq hR hL

theorem originalNormalRegularChart_contMDiffAt
    (s : Completion.Surface d) (a : ASDGeometry.Complement S.completion)
    (z : Model 4) (hz : z ∈ (originalNormalRegularChart S s a).source) :
    ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ (originalNormalRegularChart S s a) z := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  have hC := (S.metricData.normalCharts s).smooth.contMDiffAt
    ((S.metricData.normalCharts s).chart.open_source.mem_nhds hz.1)
  exact (originalInclusionPartialHomeomorph_symm_contMDiffAt S a
    ((S.metricData.normalCharts s).chart z) hz.2).comp z hC

theorem originalNormalChartVector_eq_mfderiv
    (s : Completion.Surface d) (a : ASDGeometry.Complement S.completion)
    (z : Model 4) (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (u : Model 4) :
    ASDGeometry.normalChartVector S.completion (S.metricData.normalCharts s) z hz hn u =
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (originalNormalRegularChart S s a) z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let q := ASDGeometry.normalChartPoint S.completion (S.metricData.normalCharts s) z hz hn
  have hq : q.val ∈ (originalInclusionPartialHomeomorph S a).target := by
    rw [originalInclusionPartialHomeomorph_target]
    exact q.property
  have hC := ((S.metricData.normalCharts s).smooth.contMDiffAt
    ((S.metricData.normalCharts s).chart.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hi := (originalInclusionPartialHomeomorph_symm_contMDiffAt S a q.val hq).mdifferentiableAt
    (by simp)
  have hc := mfderiv_comp z hi hC
  change ASDGeometry.inclusionDerivativeInverse S.completion q
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (S.metricData.normalCharts s).chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)) = _
  rw [originalInclusionDerivativeInverse_eq S a q]
  exact (congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)) hc).symm

theorem originalNormalPreferredTransition_contDiffAt
    (s : Completion.Surface d) (a : ASDGeometry.Complement S.completion)
    (z : Model 4) (hz : z ∈ (originalNormalPreferredTransition S s a).source) :
    ContDiffAt ℝ ∞ (originalNormalPreferredTransition S s a) z := by
  have hs := (originalNormalPreferredTransition_source_iff S s a z).mp hz
  have hchart : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ (extChartAt (𝓡 4) a)
      (originalNormalRegularChart S s a z) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hs.2)
  exact (hchart.comp z (originalNormalRegularChart_contMDiffAt S s a z hs.1)).contDiffAt

theorem originalNormalPreferredTransition_hasFDerivWithinAt
    (s : Completion.Surface d) (a : ASDGeometry.Complement S.completion)
    (z : Model 4) (hz : z ∈ (originalNormalPreferredTransition S s a).source) :
    HasFDerivWithinAt (originalNormalPreferredTransition S s a)
      (fderiv ℝ (originalNormalPreferredTransition S s a) z)
      (originalNormalPreferredTransition S s a).source z :=
  ((originalNormalPreferredTransition_contDiffAt S s a z hz).differentiableAt
    (by simp)).hasFDerivAt.hasFDerivWithinAt

/-- The actual preferred inverse-chart derivative, evaluated on a Cartesian
model vector. Its basis values are exactly the original `chartFrame`. -/
def originalPreferredChartTangentMap (a : ASDGeometry.Complement S.completion) (x : Model 4) :
    Model 4 →L[ℝ] TangentSpace (𝓡 4) ((extChartAt (𝓡 4) a).symm x) :=
  (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm x).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap

theorem originalNormalChartVector_eq_preferredDerivative
    (s : Completion.Surface d) (a : ASDGeometry.Complement S.completion)
    (z : Model 4) (hz : z ∈ (originalNormalPreferredTransition S s a).source)
    (hzC : z ∈ (S.metricData.normalCharts s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (u : Model 4) :
    ASDGeometry.normalChartVector S.completion (S.metricData.normalCharts s) z hzC hn u =
      originalPreferredChartTangentMap S a (originalNormalPreferredTransition S s a z)
        (fderiv ℝ (originalNormalPreferredTransition S s a) z u) := by
  have hs := (originalNormalPreferredTransition_source_iff S s a z).mp hz
  have ht : originalNormalPreferredTransition S s a z ∈ (extChartAt (𝓡 4) a).target := by
    rw [originalNormalPreferredTransition_apply]
    exact (extChartAt (𝓡 4) a).map_source hs.2
  have hi : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm
      (originalNormalPreferredTransition S s a z) := by
    exact ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds ht)).mdifferentiableAt (by simp)
  have hτ := (originalNormalPreferredTransition_contDiffAt S s a z hz).contMDiffAt.mdifferentiableAt
    (by simp)
  have he : ((extChartAt (𝓡 4) a).symm ∘ originalNormalPreferredTransition S s a) =ᶠ[𝓝 z]
      originalNormalRegularChart S s a := by
    filter_upwards [(originalNormalPreferredTransition S s a).open_source.mem_nhds hz]
      with y hy
    rw [Function.comp_apply, originalNormalPreferredTransition_apply]
    exact (extChartAt (𝓡 4) a).left_inv
      ((originalNormalPreferredTransition_source_iff S s a y).mp hy).2
  have hd := he.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)
  rw [mfderiv_comp z hi hτ, mfderiv_eq_fderiv] at hd
  simp only [tangentSpaceCast] at hd
  rw [originalNormalChartVector_eq_mfderiv S s a z hzC hn u]
  exact (congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)) hd).symm

/-- The original preferred coordinate tensor, formed by actual tangent
pullback rather than by an independent Gram matrix. -/
def originalPreferredChartTensor (a : ASDGeometry.Complement S.completion) (x : Model 4) :
    Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ :=
  ((S.metricData.metric.tensor ((extChartAt (𝓡 4) a).symm x)).toBilinForm.comp
    (originalPreferredChartTangentMap S a x).toLinearMap
    (originalPreferredChartTangentMap S a x).toLinearMap).toContinuousBilinearMap

theorem originalNormalChartGram_eq_preferredPullback
    (s : Completion.Surface d) (a : ASDGeometry.Complement S.completion)
    (z : Model 4) (hz : z ∈ (originalNormalPreferredTransition S s a).source)
    (hzC : z ∈ (S.metricData.normalCharts s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    originalNormalChartGram S s z hzC hn =
      (fun i j : Fin 4 =>
        originalPreferredChartTensor S a (originalNormalPreferredTransition S s a z)
          (fderiv ℝ (originalNormalPreferredTransition S s a) z
            (EuclideanSpace.basisFun (Fin 4) ℝ i))
          (fderiv ℝ (originalNormalPreferredTransition S s a) z
            (EuclideanSpace.basisFun (Fin 4) ℝ j))) := by
  have hs := (originalNormalPreferredTransition_source_iff S s a z).mp hz
  have hp : (extChartAt (𝓡 4) a).symm (originalNormalPreferredTransition S s a z) =
      ASDGeometry.normalChartPoint S.completion (S.metricData.normalCharts s) z hzC hn := by
    rw [originalNormalPreferredTransition_apply, (extChartAt (𝓡 4) a).left_inv hs.2,
      originalNormalRegularChart_eq_point S s a z hzC hn]
  ext i j
  change S.metricData.metric.tensor
      (ASDGeometry.normalChartPoint S.completion (S.metricData.normalCharts s) z hzC hn)
      (ASDGeometry.normalChartVector S.completion (S.metricData.normalCharts s) z hzC hn
        (EuclideanSpace.basisFun (Fin 4) ℝ i))
      (ASDGeometry.normalChartVector S.completion (S.metricData.normalCharts s) z hzC hn
        (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
    S.metricData.metric.tensor
      ((extChartAt (𝓡 4) a).symm (originalNormalPreferredTransition S s a z))
      (originalPreferredChartTangentMap S a (originalNormalPreferredTransition S s a z)
        (fderiv ℝ (originalNormalPreferredTransition S s a) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i)))
      (originalPreferredChartTangentMap S a (originalNormalPreferredTransition S s a z)
        (fderiv ℝ (originalNormalPreferredTransition S s a) z
          (EuclideanSpace.basisFun (Fin 4) ℝ j)))
  rw [hp, originalNormalChartVector_eq_preferredDerivative S s a z hz hzC hn,
    originalNormalChartVector_eq_preferredDerivative S s a z hz hzC hn]
  rfl

/-- The required Jacobian formula on the actual original preferred-normal
overlap. The cone density comes from `hS.metric`, and the preferred density
is exactly the one occurring in `hS.volume`; neither is an extra input. -/
theorem originalNormalPreferredTransition_densityJacobian (hS : S.GeometryConditions)
    (s : Completion.Surface d) (a : ASDGeometry.Complement S.completion)
    (z : Model 4) (hz : z ∈ (originalNormalPreferredTransition S s a).source) :
    originalConeDensityExtension nu (S.metricData.surfaceMetrics s) z =
      |(fderiv ℝ (originalNormalPreferredTransition S s a) z).det| *
        originalChartDensity S a (originalNormalPreferredTransition S s a z) := by
  have hs := (originalNormalPreferredTransition_source_iff S s a z).mp hz
  have hC := (originalNormalRegularChart_source_iff S s a z).mp hs.1
  rw [← originalNormalChartDensity_eq_extension S hS s z hC.1 hC.2,
    originalNormalChartGram_eq_preferredPullback S s a z hz hC.1 hC.2,
    cartesianGram_pullback_density]
  rfl

#print axioms cartesianGram_pullback_det
#print axioms cartesianGram_pullback_density
#print axioms originalInclusionDerivativeInverse_eq
#print axioms originalNormalChartVector_eq_mfderiv
#print axioms originalNormalPreferredTransition_contDiffAt
#print axioms originalNormalChartVector_eq_preferredDerivative
#print axioms originalNormalChartGram_eq_preferredPullback
#print axioms originalNormalPreferredTransition_densityJacobian

end KnotHolonomy.P002I02
