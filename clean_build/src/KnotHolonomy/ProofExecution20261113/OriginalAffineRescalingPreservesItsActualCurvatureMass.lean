import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import KnotHolonomy.ProofExecution20261113.OriginalRescaledCurvatureHasItsSameLocalEnergyLimit
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure

noncomputable section
open Filter Set MeasureTheory KnotHolonomy.FullContracts20261013
open scoped Topology BigOperators ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAffineRescalingPreservesItsActualCurvatureMass

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B934:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2771e75aba1a_B934_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Coordinates := S4StereographicMetric.E4

private def affineHomeomorph (y : Coordinates) (ρ : ℝ) (hρ : ρ ≠ 0) :
    Coordinates ≃ₜ Coordinates :=
  (Homeomorph.smulOfNeZero ρ hρ).trans (Homeomorph.addLeft y)

private theorem affine_distance (y : Coordinates) (ρ : ℝ) (hρ : 0 < ρ)
    (x z : Coordinates) :
    dist (y + ρ • x) (y + ρ • z) = ρ * dist x z := by
  simp only [dist_eq_norm]
  have h : y + ρ • x - (y + ρ • z) = ρ • (x - z) := by
    rw [smul_sub]
    abel
  rw [h, norm_smul, Real.norm_of_nonneg hρ.le]

private theorem affine_setIntegral (y : Coordinates) (ρ : ℝ) (hρ : 0 < ρ)
    (f : Coordinates → ℝ) (Q : Set Coordinates) :
    (∫ x in Q, f (y + ρ • x)) =
      (ρ ^ 4)⁻¹ * (∫ x in (fun z : Coordinates => y + ρ • z) '' Q, f x) := by
  let τ : Coordinates ≃ₜ Coordinates := Homeomorph.addLeft y
  have hTranslate : MeasurePreserving τ volume volume :=
    measurePreserving_add_left volume y
  have hImage : (fun z : Coordinates => y + ρ • z) '' Q = τ '' (ρ • Q) :=
    (Set.image_image τ (fun z : Coordinates => ρ • z) Q).symm
  have hRank : Module.finrank ℝ Coordinates = 4 := finrank_euclideanSpace_fin
  have hScale :=
    Measure.setIntegral_comp_smul_of_pos (volume : Measure Coordinates)
      (fun z => f (τ z)) Q hρ
  rw [hRank, smul_eq_mul] at hScale
  calc
    (∫ x in Q, f (y + ρ • x)) =
        (ρ ^ 4)⁻¹ * (∫ z in ρ • Q, f (τ z)) := hScale
    _ = (ρ ^ 4)⁻¹ * (∫ z in τ '' (ρ • Q), f z) :=
      congrArg ((ρ ^ 4)⁻¹ * ·) (hTranslate.setIntegral_image_emb τ.measurableEmbedding f (ρ • Q)).symm
    _ = _ := by rw [hImage]

run_cmd recordBoundary "ACTUAL_AFFINE_HAAR_CHANGE_OF_VARIABLES"

set_option linter.unusedTactic false in
theorem the_same_original_curvature_mass_is_preserved_by_affine_rescaling :
let E4 := S4StereographicMetric.E4;
  let G4 := Matrix (Fin 4) (Fin 4) ℝ;
  ∀ (m : ℕ) (κ : Fin m → Fin m → Fin m → ℝ) (H : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → Fin 4 → E4 → ℝ) (g : E4 → G4) (U : Set E4),
    IsOpen U → (∀ c i, DifferentiableOn ℝ (u c i) U) →
    ∀ (y : E4) (ρ : ℝ), 0 < ρ →
      let ψ : E4 → E4 := fun x => y + ρ • x;
      let uρ := fun c i x => ρ * u c i (ψ x);
      let gρ := fun x => g (ψ x);
      let F := fun (v : Fin m → Fin 4 → E4 → ℝ) (c : Fin m) (i j : Fin 4) (x : E4) =>
        fderiv ℝ (v c j) x (S4StereographicMetric.basis i) -
          fderiv ℝ (v c i) x (S4StereographicMetric.basis j) +
        ∑ a : Fin m, ∑ b : Fin m, κ c a b * v a i x * v b j x;
      let pairInv := fun (G : G4) (j k : Fin 6) =>
        (G⁻¹) (ASDGeometry.pairFirst j) (ASDGeometry.pairFirst k) *
          (G⁻¹) (ASDGeometry.pairSecond j) (ASDGeometry.pairSecond k) -
        (G⁻¹) (ASDGeometry.pairFirst j) (ASDGeometry.pairSecond k) *
          (G⁻¹) (ASDGeometry.pairSecond j) (ASDGeometry.pairFirst k);
      let e := fun (v : Fin m → Fin 4 → E4 → ℝ) (G : E4 → G4) (x : E4) =>
        ∑ c : Fin m, ∑ d : Fin m, ∑ j : Fin 6, ∑ k : Fin 6,
          H c d * (Real.sqrt (G x).det * pairInv (G x) j k) *
          F v c (ASDGeometry.pairFirst j) (ASDGeometry.pairSecond j) x *
          F v d (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) x;
      (∀ x, ψ x ∈ U → ∀ c i j, F uρ c i j x = ρ ^ 2 * F u c i j (ψ x)) ∧
      (∀ x, ψ x ∈ U → e uρ gρ x = ρ ^ 4 * e u g (ψ x)) ∧
      (∀ (x : E4) (r : ℝ),
        ψ '' Metric.ball x r = Metric.ball (ψ x) (ρ * r) ∧
        ψ '' Metric.closedBall x r = Metric.closedBall (ψ x) (ρ * r)) ∧
      (∀ Q : Set E4, MeasurableSet Q → ψ '' Q ⊆ U →
        (∫ x in Q, e uρ gρ x) = ∫ x in ψ '' Q, e u g x) ∧
      (∀ (x : E4) (r : ℝ), Metric.closedBall (ψ x) (ρ * r) ⊆ U →
        (∫ z in Metric.closedBall x r, e uρ gρ z) =
          ∫ z in Metric.closedBall (ψ x) (ρ * r), e u g z) := by
  intro E4 G4 m κ H u g U hU hDifferentiable y ρ hρ ψ uρ gρ F pairInv e
  have hSurj : Function.Surjective ψ := (affineHomeomorph y ρ hρ.ne').surjective
  have hDist (x z : E4) : dist (ψ x) (ψ z) = ρ * dist x z :=
    affine_distance y ρ hρ x z
  have hBalls (x : E4) (r : ℝ) :
      ψ '' Metric.ball x r = Metric.ball (ψ x) (ρ * r) ∧
        ψ '' Metric.closedBall x r = Metric.closedBall (ψ x) (ρ * r) := by
    constructor
    · ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        change dist (ψ w) (ψ x) < ρ * r
        rw [hDist]
        exact (mul_lt_mul_iff_of_pos_left hρ).mpr hw
      · intro hz
        obtain ⟨w, rfl⟩ := hSurj z
        change dist (ψ w) (ψ x) < ρ * r at hz
        rw [hDist] at hz
        exact ⟨w, (mul_lt_mul_iff_of_pos_left hρ).mp hz, rfl⟩
    · ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        change dist (ψ w) (ψ x) ≤ ρ * r
        rw [hDist]
        exact (mul_le_mul_iff_of_pos_left hρ).mpr hw
      · intro hz
        obtain ⟨w, rfl⟩ := hSurj z
        change dist (ψ w) (ψ x) ≤ ρ * r at hz
        rw [hDist] at hz
        exact ⟨w, (mul_le_mul_iff_of_pos_left hρ).mp hz, rfl⟩
  have hAffineDerivative (x : E4) :
      HasFDerivAt ψ (ρ • ContinuousLinearMap.id ℝ E4) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul ρ).const_add y
  have hDerivative (x : E4) (hx : ψ x ∈ U) (c : Fin m) (i : Fin 4) (v : E4) :
      fderiv ℝ (uρ c i) x v = ρ ^ 2 * fderiv ℝ (u c i) (ψ x) v := by
    have hOriginal := ((hDifferentiable c i (ψ x) hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have hChain := (hOriginal.comp x (hAffineDerivative x)).const_smul ρ
    calc
      fderiv ℝ (uρ c i) x v =
          (ρ • ((fderiv ℝ (u c i) (ψ x)).comp (ρ • ContinuousLinearMap.id ℝ E4))) v :=
        DFunLike.congr_fun hChain.fderiv v
      _ = _ := by
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, pow_two]
        ring
  have hCurvature (x : E4) (hx : ψ x ∈ U) (c : Fin m) (i j : Fin 4) :
      F uρ c i j x = ρ ^ 2 * F u c i j (ψ x) := by
    have hBracket :
        (∑ a : Fin m, ∑ b : Fin m, κ c a b * uρ a i x * uρ b j x) =
          ρ ^ 2 * (∑ a : Fin m, ∑ b : Fin m, κ c a b * u a i (ψ x) * u b j (ψ x)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      dsimp only [uρ]
      ring
    unfold F
    rw [hDerivative x hx c j, hDerivative x hx c i, hBracket]
    ring
  run_tac liftM (recordBoundary "ACTUAL_CURVATURE_SCALES_BY_RHO_SQUARED")
  have hDensity (x : E4) (hx : ψ x ∈ U) : e uρ gρ x = ρ ^ 4 * e u g (ψ x) := by
    unfold e
    simp only [gρ, hCurvature x hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
    ring
  run_tac liftM (recordBoundary "SAME_METRIC_AND_RHO_FOUR_ENERGY")
  have hMass (Q : Set E4) (hQ : MeasurableSet Q) (hImage : ψ '' Q ⊆ U) :
      (∫ x in Q, e uρ gρ x) = ∫ x in ψ '' Q, e u g x := by
    have hTransport :
        (∫ x in Q, e u g (ψ x)) = (ρ ^ 4)⁻¹ * (∫ x in ψ '' Q, e u g x) :=
      affine_setIntegral y ρ hρ (e u g) Q
    calc
      (∫ x in Q, e uρ gρ x) = ∫ x in Q, ρ ^ 4 * e u g (ψ x) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hQ] with x hx
        exact hDensity x (hImage ⟨x, hx, rfl⟩)
      _ = ρ ^ 4 * (∫ x in Q, e u g (ψ x)) := integral_const_mul _ _
      _ = _ := by rw [hTransport, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hρ.ne'), one_mul]
  refine ⟨hCurvature,hDensity,hBalls,hMass,?_⟩
  intro x r hBallInU
  have hImage := (hBalls x r).2
  have hIn : ψ '' Metric.closedBall x r ⊆ U := hImage.symm ▸ hBallInU
  rw [hMass (Metric.closedBall x r) measurableSet_closedBall hIn, hImage]

run_cmd recordBoundary "EXACT_AFFINE_CURVATURE_AND_MASS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalAffineRescalingPreservesItsActualCurvatureMass
