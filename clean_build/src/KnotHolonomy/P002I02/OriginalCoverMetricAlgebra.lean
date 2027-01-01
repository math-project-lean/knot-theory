import KnotHolonomy.P002I02.OriginalAxisMeasure

/-! Full-cover metric formula from the original surface metric and normal
connection, with no independent chosen metric or isometry premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Manifold
open scoped Topology Manifold ContDiff InnerProductSpace BigOperators
namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis

/-- The same fixed ordered first two coordinates, as a continuous linear map. -/
def originalBaseCoordinateCLM : Model 4 →L[ℝ] Model 2 :=
  (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 1).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 1)

@[simp] theorem originalBaseCoordinateCLM_apply (u : Model 4) :
    originalBaseCoordinateCLM u = ASDGeometry.baseCoordinates u := rfl

@[simp] theorem originalSurfaceTangent_add (p u v : Model 2) :
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (u + v) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm u +
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v := rfl

@[simp] theorem originalSurfaceTangent_smul (p u : Model 2) (r : ℝ) :
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (r • u) =
      r • (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm u := rfl

/-- Literal completed-square full-cover metric. The normal connection term
and its original 1/nu factor are retained. -/
def originalCoverMetricTensor (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4) : ℝ :=
  b.tensor (ASDGeometry.baseCoordinates z)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
      (ASDGeometry.baseCoordinates u))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
      (ASDGeometry.baseCoordinates v)) +
    inner ℝ
      (ASDGeometry.normalProjection u +
        (a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u) / (nu : ℝ)) •
          NormalCone.quarterTurn (ASDGeometry.normalProjection z))
      (ASDGeometry.normalProjection v +
        (a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates v) / (nu : ℝ)) •
          NormalCone.quarterTurn (ASDGeometry.normalProjection z))

theorem originalCoverMetricTensor_symmetric (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z u v : Model 4) :
    originalCoverMetricTensor nu b a z u v = originalCoverMetricTensor nu b a z v u := by
  unfold originalCoverMetricTensor
  rw [b.symmetric, real_inner_comm]

private theorem surfaceBilinear_add (b : SmoothMetric (n := 2) (Model 2))
    (p u v w : Model 2) :
    b.tensor p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm u +
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm w) =
    b.tensor p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm u)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm w) +
    b.tensor p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm w) :=
  congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm w))
    ((b.tensor p).map_add _ _)

private theorem surfaceBilinear_smul (b : SmoothMetric (n := 2) (Model 2))
    (p u v : Model 2) (r : ℝ) :
    b.tensor p (r • (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm u)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v) =
    r * b.tensor p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm u)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v) :=
  congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v))
    ((b.tensor p).map_smul r _)

theorem originalCoverMetricTensor_add_left (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z u v w : Model 4) :
    originalCoverMetricTensor nu b a z (u + v) w =
      originalCoverMetricTensor nu b a z u w + originalCoverMetricTensor nu b a z v w := by
  simp only [originalCoverMetricTensor, ← originalBaseCoordinateCLM_apply,
    map_add, originalSurfaceTangent_add, surfaceBilinear_add, add_div, add_smul]
  rw [show ASDGeometry.normalProjection u + ASDGeometry.normalProjection v +
      ((a (originalBaseCoordinateCLM z) (originalBaseCoordinateCLM u) / (nu : ℝ)) •
        NormalCone.quarterTurn (ASDGeometry.normalProjection z) +
       (a (originalBaseCoordinateCLM z) (originalBaseCoordinateCLM v) / (nu : ℝ)) •
        NormalCone.quarterTurn (ASDGeometry.normalProjection z)) =
      (ASDGeometry.normalProjection u +
        (a (originalBaseCoordinateCLM z) (originalBaseCoordinateCLM u) / (nu : ℝ)) •
          NormalCone.quarterTurn (ASDGeometry.normalProjection z)) +
      (ASDGeometry.normalProjection v +
        (a (originalBaseCoordinateCLM z) (originalBaseCoordinateCLM v) / (nu : ℝ)) •
          NormalCone.quarterTurn (ASDGeometry.normalProjection z)) by abel]
  rw [inner_add_left]
  ring

theorem originalCoverMetricTensor_smul_left (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z u v : Model 4) (r : ℝ) :
    originalCoverMetricTensor nu b a z (r • u) v =
      r * originalCoverMetricTensor nu b a z u v := by
  simp only [originalCoverMetricTensor, ← originalBaseCoordinateCLM_apply,
    map_smul, originalSurfaceTangent_smul, surfaceBilinear_smul, smul_eq_mul, mul_div_assoc, mul_smul,
    ← smul_add, inner_smul_left, RCLike.conj_to_real]
  ring

def originalCoverMetricBilinear (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ := by
  let L : Model 4 →ₗ[ℝ] Model 4 →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (originalCoverMetricTensor nu b a z)
    (originalCoverMetricTensor_add_left nu b a z)
    (fun r u v => originalCoverMetricTensor_smul_left nu b a z u v r)
    (by intro u v w; rw [originalCoverMetricTensor_symmetric nu b a z u (v+w),
      originalCoverMetricTensor_add_left, originalCoverMetricTensor_symmetric nu b a z v u,
      originalCoverMetricTensor_symmetric nu b a z w u])
    (by intro r u v; rw [originalCoverMetricTensor_symmetric nu b a z u (r • v),
      originalCoverMetricTensor_smul_left, originalCoverMetricTensor_symmetric nu b a z v u]; rfl)
  exact LinearMap.toContinuousLinearMap
    { toFun := fun u => (L u).toContinuousLinearMap
      map_add' := by intro u v; ext w; exact congrArg (fun T => T w) (L.map_add u v)
      map_smul' := by intro r u; ext w; exact congrArg (fun T => T w) (L.map_smul r u) }

@[simp] theorem originalCoverMetricBilinear_apply (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z u v : Model 4) :
    originalCoverMetricBilinear nu b a z u v = originalCoverMetricTensor nu b a z u v := rfl

theorem originalBaseNormal_joint_injective (u : Model 4)
    (hb : ASDGeometry.baseCoordinates u = 0)
    (hn : ASDGeometry.normalProjection u = 0) : u = 0 := by
  have hb0 := congrArg (fun v : Model 2 => v 0) hb
  have hb1 := congrArg (fun v : Model 2 => v 1) hb
  have hn0 := congrArg (fun v : Model 2 => v 0) hn
  have hn1 := congrArg (fun v : Model 2 => v 1) hn
  simp [ASDGeometry.baseCoordinates] at hb0 hb1
  simp [ASDGeometry.normalProjection, PiLp.inner_apply] at hn0 hn1
  ext i
  fin_cases i <;> simp_all

theorem originalCoverMetricTensor_positive (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z u : Model 4) (hu : u ≠ 0) : 0 < originalCoverMetricTensor nu b a z u u := by
  by_cases hb : ASDGeometry.baseCoordinates u = 0
  · have hn : ASDGeometry.normalProjection u ≠ 0 :=
      fun h => hu (originalBaseNormal_joint_injective u hb h)
    simpa [originalCoverMetricTensor, hb] using real_inner_self_pos.mpr hn
  · have hv : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
        (ASDGeometry.baseCoordinates u) ≠ 0 := by
      intro he
      apply hb
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm.injective
        (he.trans (map_zero _).symm)
    exact add_pos_of_pos_of_nonneg (b.positive _ _ hv) (real_inner_self_nonneg)

theorem surfaceCartesianCoefficient_smooth
    (b : SmoothMetric (n := 2) (Model 2)) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun p : Model 2 => b.tensor p
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (EuclideanSpace.basisFun (Fin 2) ℝ i))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (EuclideanSpace.basisFun (Fin 2) ℝ j))) := by
  have h := b.coefficients_smooth (0 : Model 2) i j
  simpa [chartFrame, extChartAt_model_space_eq_id, mfderiv_id, contDiffOn_univ] using h

theorem originalSurfaceBaseMetric_smooth (b : SmoothMetric (n := 2) (Model 2))
    (u v : Model 4) :
    ContDiff ℝ ∞ (fun z : Model 4 =>
      b.tensor (ASDGeometry.baseCoordinates z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
          (ASDGeometry.baseCoordinates u))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
          (ASDGeometry.baseCoordinates v))) := by
  have hc (i j : Fin 2) : ContDiff ℝ ∞ (fun z : Model 4 => surfaceCartesianGram b z i j) :=
    (surfaceCartesianCoefficient_smooth b i j).comp originalBaseCoordinateCLM.contDiff
  have hs : ContDiff ℝ ∞ (fun z : Model 4 =>
      ∑ i : Fin 2, ∑ j : Fin 2, (u (Fin.castAdd 2 i) * v (Fin.castAdd 2 j)) * surfaceCartesianGram b z i j) := by
    apply ContDiff.sum
    intro i _
    apply ContDiff.sum
    intro j _
    exact contDiff_const.mul (hc i j)
  convert hs using 1
  funext z
  have hcast0 : Fin.castAdd 2 (0 : Fin 2) = (0 : Fin 4) := rfl
  have hcast1 : Fin.castAdd 2 (1 : Fin 2) = (1 : Fin 4) := rfl
  simp only [surfaceCartesianGram, Fin.sum_univ_two, hcast0, hcast1]
  change b.tensor (ASDGeometry.baseCoordinates z)
      (u 0 • (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
          (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
        u 1 • (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
          (EuclideanSpace.basisFun (Fin 2) ℝ 1))
      (v 0 • (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
          (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
        v 1 • (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
          (EuclideanSpace.basisFun (Fin 2) ℝ 1)) = _
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

theorem originalCoverMetricTensor_smooth (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) (u v : Model 4) :
    ContDiff ℝ ∞ (fun z => originalCoverMetricTensor nu b a z u v) := by
  have hn (w : Model 4) : ContDiff ℝ ∞ (fun z : Model 4 =>
      ASDGeometry.normalProjection w +
        (a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates w) / (nu : ℝ)) •
          NormalCone.quarterTurn (ASDGeometry.normalProjection z)) :=
    contDiff_const.add (((ha.comp originalBaseCoordinateCLM.contDiff).clm_apply
      contDiff_const).div_const (nu : ℝ) |>.smul
        (NormalCone.quarterTurn.contDiff.comp ASDGeometry.normalProjection.contDiff))
  exact (originalSurfaceBaseMetric_smooth b u v).add ((hn u).inner ℝ (hn v))

theorem originalCoverMetricBilinear_smooth (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (originalCoverMetricBilinear nu b a) := by
  rw [← contDiffOn_univ]
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  simpa only [originalCoverMetricBilinear_apply] using
    (originalCoverMetricTensor_smooth nu b a ha u v).contDiffOn

#print axioms originalCoverMetricBilinear_smooth
#print axioms originalCoverMetricTensor_positive
end KnotHolonomy.P002I02
