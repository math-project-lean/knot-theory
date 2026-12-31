import KnotHolonomy.ProofExecution20261113.OriginalASDProductEndTimeHasParallelDifferentialInTheSameCover
import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryMetricHasTheSameSmoothModelChartGerm



private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1208:{stage}:NOT_PASS {← IO.monoMsNow}"
  out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev W3 := Model 3
private abbrev Pairing3 := W3 →L[ℝ] W3 →L[ℝ] ℝ
private abbrev basis3 := EuclideanSpace.basisFun (Fin 3) ℝ

private theorem pairing_ext_basis {l r : Pairing3} (h : ∀ i j : Fin 3, l (basis3 i) (basis3 j) =
    r (basis3 i) (basis3 j)) : l = r := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  let b := basis3.toBasis
  rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  simp_rw [show ∀ i j : Fin 3, l (b i) (b j) = r (b i) (b j) from h]

private theorem model_chartFrame (a x : W3) (i : Fin 3) :
    chartFrame a x i =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((extChartAt (𝓡 3) a).symm x)).symm (basis3 i) := by
  unfold chartFrame
  rw [extChartAt_model_space_eq_id]
  change mfderiv 𝓘(ℝ,W3) 𝓘(ℝ,W3) (@id W3) x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (basis3 i)) = _
  exact congrArg (fun l : TangentSpace 𝓘(ℝ,W3) x →L[ℝ] TangentSpace 𝓘(ℝ,W3) x =>
    l ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (basis3 i))) (mfderiv_id (I := 𝓘(ℝ,W3)))

private def modelTensor (H : W3 → Pairing3) (x : W3) :
    TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  let L : TangentSpace (𝓡 3) x →ₗ[ℝ] TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun u v => H x (e u) (e v))
    (by intro u u' v; simp only [map_add,add_apply])
    (by intro r u v; simp only [map_smul,smul_apply])
    (by intro u v v'; simp only [map_add])
    (by intro r u v; simp only [map_smul])
  exact (LinearMap.toContinuousLinearMap.toLinearMap.comp L).toContinuousLinearMap

private theorem modelTensor_eval (H : W3 → Pairing3) (x : W3)
    (u v : TangentSpace (𝓡 3) x) :
    modelTensor H x u v = H x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x) u)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x) v) := rfl

private theorem modelTensor_apply (H : W3 → Pairing3) (x u v : W3) :
    modelTensor H x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v) = H x u v := by
  rw [modelTensor_eval,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]

private def modelMetric (H : W3 → Pairing3)
    (hSymm : ∀ x u v, H x u v = H x v u)
    (hPos : ∀ x (v : W3), v ≠ 0 → 0 < H x v v)
    (hSmooth : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x => H x (basis3 i) (basis3 j))) :
    SmoothMetric (n := 3) W3 where
  tensor := modelTensor H
  symmetric x u v := by
    simp only [modelTensor_eval]
    exact hSymm x _ _
  positive x v hv := by
    rw [modelTensor_eval]
    exact hPos x _ (fun hz => hv ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
      (hz.trans (map_zero (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)).symm)))
  coefficients_smooth a i j := by
    refine (hSmooth i j).contDiffOn.congr ?_
    intro x _
    change modelTensor H ((extChartAt (𝓡 3) a).symm x)
      (chartFrame a x i) (chartFrame a x j) = H x (basis3 i) (basis3 j)
    rw [model_chartFrame,model_chartFrame,modelTensor_apply,extChartAt_model_space_eq_id]
    rfl

run_cmd recordBoundary "SAME_MODEL_CHART_FRAMES"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_literal_boundary_cone_metric_has_its_same_smooth_spatial_model_germ :
∀ (K : Representative) (ν : ℝ), 0 < ν →
  let B := KnotHolonomy.Family.KnotComplement.Complement K;
  let W := Model 3;
  ∀ (a : B),
    let c := extChartAt (𝓡 3) a;
    ∀ y : W, y ∈ c.target →
      ∃ (O : Set W) (ga : SmoothMetric (n := 3) W),
        IsOpen O ∧ y ∈ O ∧ O ⊆ c.target ∧
        ∀ x ∈ O, ∀ u v : W,
          let u₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u;
          let v₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v;
          ga.tensor x u₀ v₀ =
            KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner K ν (c.symm x)
              (mfderiv 𝓘(ℝ,W) (𝓡 3) c.symm x u₀)
              (mfderiv 𝓘(ℝ,W) (𝓡 3) c.symm x v₀) := by
  classical
  intro K ν hν B W a c y hy
  let g := BoundaryConeMetric.metric K ν hν.ne'
  let tangent (x : W) := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  let D (x : W) : W →L[ℝ] TangentSpace (𝓡 3) (c.symm x) :=
    (mfderiv 𝓘(ℝ,W) (𝓡 3) c.symm x).comp (tangent x).symm.toContinuousLinearMap
  let P (x : W) : Pairing3 := by
    let L : W →ₗ[ℝ] W →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
      (fun u v => g.tensor (c.symm x) (D x u) (D x v))
      (by intro u u' v; simp only [map_add,add_apply])
      (by intro r u v; simp only [map_smul,smul_apply])
      (by intro u v v'; simp only [map_add])
      (by intro r u v; simp only [map_smul])
    exact (LinearMap.toContinuousLinearMap.toLinearMap.comp L).toContinuousLinearMap
  have hOpen : IsOpen c.target := isOpen_extChartAt_target a
  have hD_inj (x : W) (hx : x ∈ c.target) : Function.Injective (D x) := by
    have hInv : (mfderivWithin 𝓘(ℝ,W) (𝓡 3) c.symm
        (Set.range (𝓡 3 : W → W)) x).IsInvertible :=
      isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 3) (x := a) hx
    have hRange : Set.range (𝓡 3 : W → W) = Set.univ := by
      rw [modelWithCornersSelf_coe, Set.range_id]
    rw [hRange, mfderivWithin_univ] at hInv
    exact hInv.injective.comp (tangent x).symm.injective
  have hPos (x : W) (hx : x ∈ c.target) (v : W) (hv : v ≠ 0) : 0 < P x v v := by
    change 0 < g.tensor (c.symm x) (D x v) (D x v)
    apply g.positive
    exact fun h => hv (hD_inj x hx (h.trans ((D x).map_zero).symm))
  have hSymm (x u v : W) : P x u v = P x v u := g.symmetric (c.symm x) _ _
  have hCoeff (i j : Fin 3) :
      ContDiffOn ℝ ∞ (fun x => P x (basis3 i) (basis3 j)) c.target :=
    g.coefficients_smooth a i j
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp hOpen y hy
  let χ : ContDiffBump y := ⟨R / 4,R / 2,by positivity,by linarith⟩
  have hSupport : tsupport (χ : W → ℝ) ⊆ c.target := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show R / 2 < R by linarith)).trans hball
  let gE : Pairing3 := innerSL ℝ
  let H (x : W) : Pairing3 := χ x • P x + (1 - χ x) • gE
  have hHEval (x u v : W) :
      H x u v = χ x * P x u v + (1-χ x) * inner ℝ u v := rfl
  have hHSymm (x u v : W) : H x u v = H x v u := by
    rw [hHEval,hHEval,hSymm x u v,real_inner_comm u v]
  have hHPos (x v : W) (hv : v ≠ 0) : 0 < H x v v := by
    have hE : 0 < inner ℝ v v := real_inner_self_pos.mpr hv
    rw [hHEval]
    by_cases hzero : χ x = 0
    · simpa only [hzero,zero_mul,sub_zero,one_mul,zero_add] using hE
    · have hx : x ∈ c.target := hSupport (subset_tsupport (χ : W → ℝ) hzero)
      exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne χ.nonneg (fun h => hzero h.symm))
          (hPos x hx v hv)) (mul_nonneg (sub_nonneg.mpr χ.le_one) hE.le)
  have hSmooth (i j : Fin 3) : ContDiff ℝ ∞ (fun x => H x (basis3 i) (basis3 j)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ c.target
    · have hp := (hCoeff i j x hx).contDiffAt (hOpen.mem_nhds hx)
      have hc : ContDiffAt ℝ ∞ (χ : W → ℝ) x := χ.contDiff.contDiffAt
      have h₁ : ContDiffAt ℝ ∞ (fun z => 1 - χ z) x := contDiffAt_const.sub hc
      simpa only [hHEval] using
        (hc.mul hp).add (h₁.mul (contDiffAt_const (c := inner ℝ (basis3 i) (basis3 j))))
    · have hz : (χ : W → ℝ) =ᶠ[𝓝 x] (fun _ => 0) :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hSupport h))
      apply (contDiffAt_const (c := inner ℝ (basis3 i) (basis3 j))).congr_of_eventuallyEq
      filter_upwards [hz] with z hz'
      rw [hHEval]
      change χ z = 0 at hz'
      rw [hz',zero_mul,sub_zero,one_mul,zero_add]
  run_tac liftM (recordBoundary "ACTUAL_SMOOTH_POSITIVE_PATCH")
  let O : Set W := Metric.ball y (R/4)
  have hO : O ⊆ c.target :=
    (Metric.ball_subset_ball (show R/4 ≤ R by linarith)).trans hball
  refine ⟨O,modelMetric H hHSymm hHPos hSmooth,Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity),hO,?_⟩
  intro x hx u v
  have hOne : χ x = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hRead : H x = P x := by
    apply pairing_ext_basis
    intro i j
    rw [hHEval,hOne,one_mul,sub_self,zero_mul,add_zero]
  dsimp only
  change modelTensor H x ((tangent x).symm u) ((tangent x).symm v) = _
  rw [modelTensor_apply,hRead]
  exact BoundaryConeMetric.metric_tensor_apply K ν hν.ne' (c.symm x) (D x u) (D x v)

run_cmd recordBoundary "SAME_ACTUAL_MODEL_METRIC_GERM"

end KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryMetricHasTheSameSmoothModelChartGerm
