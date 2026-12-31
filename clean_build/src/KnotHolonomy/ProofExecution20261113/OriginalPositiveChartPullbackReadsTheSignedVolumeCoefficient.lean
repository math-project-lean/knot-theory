import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Ring
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.AdjointCoordinateDensity

noncomputable section
open Set Filter Function Bundle Manifold Module
open scoped Topology ContDiff Manifold BigOperators Bundle Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

open MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveChartPullbackReadsTheSignedVolumeCoefficient

universe u

private theorem gram_matrix_of_frame_change {V : Type} [TopologicalSpace V]
    [AddCommGroup V] [Module ℝ V] (T : V →L[ℝ] V →L[ℝ] ℝ)
    (ea eb : Fin 4 → V) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hframe : ∀ i, eb i = ∑ k, A k i • ea k) :
    Matrix.of (fun i j => T (eb i) (eb j)) =
      A.transpose * Matrix.of (fun i j => T (ea i) (ea j)) * A := by
  classical
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  simp only [hframe, map_sum, map_smul,
    sum_apply, smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  ring

private theorem gram_sqrt_covariance (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    Real.sqrt ((A.transpose * B * A).det) = |A.det| * Real.sqrt B.det := by
  have hd : (A.transpose * B * A).det = A.det ^ 2 * B.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [hd, Real.sqrt_mul (sq_nonneg A.det), Real.sqrt_sq_eq_abs]


private theorem pullback_columns {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Model 4) X] [IsManifold (𝓡 4) ∞ X]
    (τ : Model 4 → X) (y : Model 4) (b : X)
    (ht : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) τ y)
    (hp : τ y ∈ (extChartAt (𝓡 4) b).source) :
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (E i))
    let e := extChartAt (𝓡 4) b
    let D := fderiv ℝ (e ∘ τ) y
    let A := LinearMap.toMatrix E E D.toLinearMap
    ∀ i, w i = ∑ k, A k i • chartFrame b (e (τ y)) k := by
  intro E w e D A i
  let F := e ∘ τ
  have hs : τ y ∈ (chartAt (Model 4) b).source := by
    simpa only [extChartAt_source] using hp
  have hF : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) F y :=
    (mdifferentiableAt_extChartAt (I := 𝓡 4) hs).comp y ht
  have hz : F y ∈ e.target := e.map_source hp
  have ha : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) e.symm (F y) :=
    (mdifferentiableOn_extChartAt_symm (I := 𝓡 4) (x := b) _ hz).mdifferentiableAt
      ((isOpen_extChartAt_target b).mem_nhds hz)
  have he : e.symm ∘ F =ᶠ[𝓝 y] τ := by
    filter_upwards [ht.continuousAt.eventually ((chartAt (Model 4) b).open_source.mem_nhds hs)]
      with t h
    exact e.left_inv (by unfold e; rw [extChartAt_source]; exact h)
  have hc := he.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)
  change mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (e.symm ∘ F) y = _ at hc
  rw [mfderiv_comp y ha hF] at hc
  have hw := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (E i))) hc
  simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv] at hw
  let L := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e.symm (F y)
  let c := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F y)).symm
  have hv := congrArg (fun v : Model 4 => L (c v)) (E.sum_repr (D (E i)))
  simp only [map_sum, map_smul] at hv
  have hw' : w i = L (c (D (E i))) := by
    simpa [w, L, c, D, F, tangentSpaceCast, NormedSpace.fromTangentSpace,
      tangentSpaceCastModel] using hw.symm
  rw [hw']
  simp only [A, LinearMap.toMatrix_apply]
  exact hv.symm


private theorem pullback_coefficient {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Model 4) X] [IsManifold (𝓡 4) ∞ X]
    (τ : Model 4 → X) (y : Model 4) (b : X)
    (T : (x : X) → TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ)
    (C : TangentSpace (𝓡 4) (τ y) ≃L[ℝ] Model 4)
    (ht : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) τ y)
    (hp : τ y ∈ (extChartAt (𝓡 4) b).source) :
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (E i))
    let e := extChartAt (𝓡 4) b
    let D := fderiv ℝ (e ∘ τ) y
    let z := e (τ y)
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j => (C (w j)).ofLp i
    let J := C.toContinuousLinearMap.comp ((mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ y).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap)
    J.det = M.det ∧
    |D.det| * Real.sqrt (Matrix.of (fun i j =>
      T (e.symm z) (chartFrame b z i) (chartFrame b z j))).det =
      Real.sqrt (Matrix.of (fun i j => T (τ y) (C.symm (E i)) (C.symm (E j)))).det * |M.det| := by
  intro E w e D z M J
  let A := LinearMap.toMatrix E E D.toLinearMap
  have hdet : A.det = D.det := by
    unfold A
    rw [LinearMap.det_toMatrix]
  have hm : LinearMap.toMatrix E E J.toLinearMap = M := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    rfl
  refine ⟨?_, ?_⟩
  · rw [← hm, LinearMap.det_toMatrix]
  have hw (i : Fin 4) : w i = ∑ k, M k i • C.symm (E k) := by
    have h := congrArg (fun t : Model 4 => C.symm t) (E.sum_repr (C (w i)))
    simp only [map_sum, map_smul, ContinuousLinearEquiv.symm_apply_apply] at h
    exact h.symm
  have h₁ := gram_matrix_of_frame_change (T (τ y)) (fun i => C.symm (E i)) w M hw
  have h₂ := gram_matrix_of_frame_change (T (τ y)) (chartFrame b z) w A
    (pullback_columns τ y b ht hp)
  have hs := congrArg (fun m : Matrix (Fin 4) (Fin 4) ℝ => Real.sqrt m.det) (h₂.symm.trans h₁)
  rw [gram_sqrt_covariance, gram_sqrt_covariance, hdet, mul_comm |M.det|] at hs
  have he : e.symm z = τ y := e.left_inv hp
  have hh : Matrix.of (fun i j => T (e.symm z) (chartFrame b z i) (chartFrame b z j)) =
      Matrix.of (fun i j => T (τ y) (chartFrame b z i) (chartFrame b z j)) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [he]
  rw [hh]
  exact hs

theorem the_positive_chart_pullback_reads_the_signed_volume_coefficient :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (τ : Model 4 → ASDGeometry.Complement S.completion)
    (y₀ : Model 4) (b : ASDGeometry.Complement S.completion),
    let p := τ y₀
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ y₀
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).symm (E i))
    let e := extChartAt (𝓡 4) b
    let D := fderiv ℝ (e ∘ τ) y₀
    let z := e p
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion p (w j)).ofLp i
    let V := ASDGeometry.volumeCoefficient S.completion S.metricData.metric p
    let J := (ASDGeometry.tangentCoordinates S.completion p).toContinuousLinearMap.comp
      ((mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ y₀).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).symm.toContinuousLinearMap)
    MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) τ y₀ → p ∈ e.source → 0 < V * M.det →
    J.det = M.det ∧
    |D.det| * AdjointCoordinateDensity.density S.completion S.metricData.metric b z = |V| * |M.det| ∧
    |V| * |M.det| = V * M.det ∧
    |D.det| * AdjointCoordinateDensity.density S.completion S.metricData.metric b z = V * M.det ∧
    D.det ≠ 0 ∧
    (letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
     S.GeometryConditions →
       Measure.map e (S.measure.restrict e.source) =
        ((volume : Measure (Model 4)).restrict e.target).withDensity
          (fun t => ENNReal.ofReal (AdjointCoordinateDensity.density S.completion S.metricData.metric b t))) := by
  intro K d ν omega S τ y₀ b p E w e D z M V J ht hp hpos
  have hx := pullback_coefficient τ y₀ b S.metricData.metric.tensor
    (ASDGeometry.tangentCoordinates S.completion p) ht hp
  have hv : |V| = Real.sqrt (ASDGeometry.metricGram S.completion S.metricData.metric p).det := by
    unfold V ASDGeometry.volumeCoefficient
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    split <;> simp
  have hd : |D.det| * AdjointCoordinateDensity.density S.completion S.metricData.metric b z =
      |V| * |M.det| := by
    rw [hv]
    exact hx.2
  have hs : |V| * |M.det| = V * M.det := by rw [← abs_mul, abs_of_pos hpos]
  have h := hd.trans hs
  refine ⟨hx.1, hd, hs, h, ?_, ?_⟩
  · intro hzero
    rw [hzero, abs_zero, zero_mul] at h
    exact hpos.ne h
  · let : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    intro hg
    exact AdjointCoordinateDensity.metricVolume_map_density (G := S.completion)
      S.metricData.metric b S.measure hg.volume

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (τ : Model 4 → ASDGeometry.Complement S.completion)
    (y₀ : Model 4) (b : ASDGeometry.Complement S.completion),
    let p := τ y₀
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ y₀
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).symm (E i))
    let e := extChartAt (𝓡 4) b
    let D := fderiv ℝ (e ∘ τ) y₀
    let z := e p
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates S.completion p (w j)).ofLp i
    let V := ASDGeometry.volumeCoefficient S.completion S.metricData.metric p
    let J := (ASDGeometry.tangentCoordinates S.completion p).toContinuousLinearMap.comp
      ((mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ y₀).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).symm.toContinuousLinearMap)
    MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) τ y₀ → p ∈ e.source → 0 < V * M.det →
    J.det = M.det ∧
    |D.det| * AdjointCoordinateDensity.density S.completion S.metricData.metric b z = |V| * |M.det| ∧
    |V| * |M.det| = V * M.det ∧
    |D.det| * AdjointCoordinateDensity.density S.completion S.metricData.metric b z = V * M.det ∧
    D.det ≠ 0 ∧
    (letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
     S.GeometryConditions →
       Measure.map e (S.measure.restrict e.source) =
        ((volume : Measure (Model 4)).restrict e.target).withDensity
          (fun t => ENNReal.ofReal (AdjointCoordinateDensity.density S.completion S.metricData.metric b t))) := the_positive_chart_pullback_reads_the_signed_volume_coefficient.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPositiveChartPullbackReadsTheSignedVolumeCoefficient
