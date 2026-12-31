import KnotHolonomy.ProofExecution20261113.OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings
import Mathlib.Analysis.Calculus.BumpFunction.Basic

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalFourCompactScalarProbesRecoverTheActualSquareIntegrableCovector

private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

private def columns (F : Fin 4 → Model 4) : Mat :=
  fun i k => (F k).ofLp i

private def coordinates (F : Fin 4 → Model 4) (y : Model 4) (i : Fin 4) : ℝ :=
  ∑ k : Fin 4, (columns F)⁻¹ k i * y k

/- The plateau extends strictly beyond the small closed ball.  Its boundary
   points therefore have the same full derivative as the coordinate function. -/
private theorem plateau (z : Model 4) (R : ℝ) (hR : 0 < R) :
    ∃ χ : Model 4 → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ = Metric.closedBall z R ∧
      ∀ w ∈ Metric.closedBall z (R / 2), ∀ᶠ v in 𝓝 w, χ v = 1 := by
  let χ : ContDiffBump z := ⟨3 * R / 4, R, by positivity, by linarith⟩
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_eq, ?_⟩
  intro w hw
  have hdist : dist w z < χ.rIn := by
    change dist w z < 3 * R / 4
    exact (Metric.mem_closedBall.mp hw).trans_lt (by linarith)
  have hnbhd : Metric.ball z χ.rIn ∈ 𝓝 w :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hdist)
  filter_upwards [hnbhd] with v hv
  exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hv)

private theorem local_derivative (χ : Model 4 → ℝ) (P : Model 4 →L[ℝ] ℝ)
    (w : Model 4) (hw : ∀ᶠ v in 𝓝 w, χ v = 1) :
    fderiv ℝ (fun v => χ v * P v) w = P := by
  have heq : (fun v => χ v * P v) =ᶠ[𝓝 w] ⇑P := by
    filter_upwards [hw] with v hv
    exact (congrArg (fun t : ℝ => t * P v) hv).trans (one_mul _)
  exact (heq.fderiv_eq (𝕜 := ℝ)).trans P.hasFDerivAt.fderiv

private theorem make_probes (z : Model 4) (R : ℝ) (hR : 0 < R) :
    ∃ ψ : Fin 4 → Model 4 → ℝ,
      ∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ Metric.closedBall z R ∧
        ∀ w ∈ Metric.closedBall z (R / 2),
          fderiv ℝ (ψ i) w = EuclideanSpace.proj i := by
  obtain ⟨χ, hχ, hc, ht, hplateau⟩ := plateau z R hR
  let P : Fin 4 → Model 4 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let ψ := fun (i : Fin 4) (w : Model 4) => χ w * P i w
  refine ⟨ψ, fun i => ⟨hχ.mul (P i).contDiff, ?_, ?_, ?_⟩⟩
  · change HasCompactSupport (χ * (⇑(P i)))
    exact hc.mul_right (f' := ⇑(P i))
  · have hsub : tsupport (ψ i) ⊆ tsupport χ :=
      tsupport_mul_subset_left (f := χ) (g := ⇑(P i))
    exact hsub.trans ht.subset
  · intro w hw
    exact local_derivative χ (P i) w (hplateau w hw)

private theorem read_basis (i k : Fin 4) :
    (EuclideanSpace.proj i : Model 4 →L[ℝ] ℝ)
      (EuclideanSpace.basisFun (Fin 4) ℝ k) = if i = k then 1 else 0 := by
  rw [EuclideanSpace.basisFun_apply]
  change (EuclideanSpace.single k (1 : ℝ)) i = _
  exact PiLp.single_apply 2 ℝ k (1 : ℝ) i

private theorem read_one_row (A : Mat) (Y : Fin 4 → ℝ) (i : Fin 4) :
    (∑ k : Fin 4, ∑ j : Fin 4, A⁻¹ k j * Y j *
        (EuclideanSpace.proj i : Model 4 →L[ℝ] ℝ)
          (EuclideanSpace.basisFun (Fin 4) ℝ k)) =
      (A⁻¹ *ᵥ Y) i := by
  rw [Finset.sum_eq_single i]
  · change _ = ∑ j : Fin 4, A⁻¹ i j * Y j
    apply Finset.sum_congr rfl
    intro j _
    rw [read_basis, ite_eq_left rfl, mul_one]
  · intro k _ hki
    apply Finset.sum_eq_zero
    intro j _
    rw [read_basis, ite_eq_right (Ne.symm hki), mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private theorem metric_unit (D A : Mat) (h : Dᵀ * A * D = 1) :
    IsUnit (Matrix.det A) := by
  have hd : IsUnit (Matrix.det (Dᵀ * A * D)) := by
    rw [h, Matrix.det_one]
    exact isUnit_one
  rw [Matrix.det_mul, Matrix.det_mul] at hd
  have hleft : IsUnit ((Dᵀ).det * A.det) := isUnit_of_mul_isUnit_left hd
  exact isUnit_of_mul_isUnit_right hleft

/- The measured scalar includes the density.  Division occurs only after
   multiplying by the metric so that the reconstruction is a finite sum of
   products of measurable functions, with one strictly positive divisor. -/
private theorem undo_density (D A : Mat) (h : Dᵀ * A * D = 1)
    (r : ℝ) (hr : 0 < r) (Y Z : Fin 4 → ℝ)
    (hZ : ∀ k, Z k = r * (A⁻¹ *ᵥ Y) k) (i : Fin 4) :
    (∑ k : Fin 4, A i k * Z k) / r = Y i := by
  have hvec : A *ᵥ (A⁻¹ *ᵥ Y) = Y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (metric_unit D A h),
      Matrix.one_mulVec]
  apply (div_eq_iff hr.ne').mpr
  calc
    _ = ∑ k : Fin 4, (A i k * (A⁻¹ *ᵥ Y) k) * r := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hZ, mul_comm r, mul_assoc]
    _ = (A *ᵥ (A⁻¹ *ᵥ Y)) i * r :=
      (Finset.sum_mul Finset.univ (fun k => A i k * (A⁻¹ *ᵥ Y) k) r).symm
    _ = Y i * r := by rw [hvec]

private def readProbe (F : Fin 4 → Model 4) (y : Model 4)
    (r : ℝ) (h : Model 4 →L[ℝ] ℝ) : ℝ :=
  r * ⟪y, (WithLp.toLp 2 (fun k => h (F k)) : Model 4)⟫_ℝ

private theorem raise_from_tests (F : Fin 4 → Model 4) (A : Mat)
    (r : ℝ) (y : Model 4)
    (hpair : ∀ h : Model 4 →L[ℝ] ℝ,
      ⟪y, (WithLp.toLp 2 (fun k => h (F k)) : Model 4)⟫_ℝ =
        ∑ i : Fin 4, ∑ j : Fin 4, A⁻¹ i j * coordinates F y j *
          h (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (p : Fin 4 → Model 4 →L[ℝ] ℝ)
    (hp : ∀ k, p k = EuclideanSpace.proj k) (k : Fin 4) :
    readProbe F y r (p k) = r * (A⁻¹ *ᵥ coordinates F y) k := by
  unfold readProbe
  rw [hp, hpair]
  exact congrArg (fun t : ℝ => r * t) (read_one_row A (coordinates F y) k)

private theorem pointwise_reconstruction (F : Fin 4 → Model 4) (A : Mat)
    (r : ℝ) (hr : 0 < r) (hgram : (columns F)ᵀ * A * columns F = 1)
    (y : Model 4) (p : Fin 4 → Model 4 →L[ℝ] ℝ)
    (hp : ∀ k, p k = EuclideanSpace.proj k) (i : Fin 4) :
    (∑ k : Fin 4, A i k * readProbe F y r (p k)) / r = coordinates F y i ∧
    (coordinates F y i) ^ 2 ≤ A i i * ‖y‖ ^ 2 := by
  obtain ⟨_, _, _, hsize, hpair, _⟩ :=
    OriginalARegularMetricFrameHasOneCoordinateCovectorAndThreePairings.a_regular_metric_frame_has_one_coordinate_covector_and_three_pairings
      F A hgram y
  refine ⟨?_, hsize i⟩
  exact undo_density (columns F) A hgram r hr (coordinates F y)
    (fun k => readProbe F y r (p k))
    (raise_from_tests F A r y hpair p hp) i

/- This transfer uses only the scalar measurements on the larger window.
   In particular neither the frame columns nor their inverse appear in a
   measurability hypothesis. -/
private theorem weighted_row
    {K L : Set (Model 4)} (hK : MeasurableSet K) (hKL : K ⊆ L)
    (A : Model 4 → Mat)
    (hA : ∀ i j, ContinuousOn (fun w => A w i j) L)
    (Z : Fin 4 → Model 4 → ℝ)
    (hZ : ∀ k, Integrable (Z k) (volume.restrict L))
    (i : Fin 4) :
    AEMeasurable (fun w => ∑ k : Fin 4, A w i k * Z k w) (volume.restrict K) := by
  apply Finset.aemeasurable_fun_sum
  intro k _
  have hentry :
      AEMeasurable (fun w => A w i k) (volume.restrict K) :=
    ((hA i k).mono hKL).aemeasurable hK
  have hread : AEMeasurable (Z k) (volume.restrict K) :=
    ((hZ k).mono_measure (Measure.restrict_mono hKL le_rfl)).aemeasurable
  exact hentry.mul hread

private theorem measured_coordinates
    {K L : Set (Model 4)} (hK : MeasurableSet K) (hKL : K ⊆ L)
    (A : Model 4 → Mat) (ρ : Model 4 → ℝ)
    (hA : ∀ i j, ContinuousOn (fun w => A w i j) L)
    (hρ : ContinuousOn ρ L) (Z : Fin 4 → Model 4 → ℝ)
    (hZ : ∀ k, Integrable (Z k) (volume.restrict L))
    (Y : Model 4 → Fin 4 → ℝ) (i : Fin 4)
    (heq : ∀ w ∈ K, (∑ k : Fin 4, A w i k * Z k w) / ρ w = Y w i) :
    AEStronglyMeasurable (fun w => Y w i) (volume.restrict K) := by
  have hsum := weighted_row hK hKL A hA Z hZ i
  have hden : AEMeasurable ρ (volume.restrict K) :=
    (hρ.mono hKL).aemeasurable hK
  refine ((hsum.div hden).aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) hK] with w hw
  exact heq w hw

private theorem compact_multiplier {K : Set (Model 4)} (hK : IsCompact K)
    (a : Model 4 → ℝ) (ha : ContinuousOn a K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ K, a w ≤ C ^ 2 := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn ha
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, ?_⟩
  intro w hw
  have hbound : a w ≤ B := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB w hw)
  rw [Real.sq_sqrt']
  exact hbound.trans (le_max_left _ _)

private theorem norm_estimate (t a C : ℝ) (v : Model 4)
    (h : t ^ 2 ≤ a * ‖v‖ ^ 2) (ha : a ≤ C ^ 2) (hC : 0 ≤ C) :
    ‖t‖ ≤ C * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg _))
  calc
    ‖t‖ ^ 2 = t ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    _ ≤ a * ‖v‖ ^ 2 := h
    _ ≤ C ^ 2 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ha (sq_nonneg _)
    _ = (C * ‖v‖) ^ 2 := (mul_pow _ _ _).symm

private theorem recover_memLp
    {K L : Set (Model 4)} (hK : IsCompact K) (hKL : K ⊆ L)
    (y : Model 4 → Model 4) (hy : MemLp y 2 (volume.restrict L))
    (a : Model 4 → ℝ) (ha : ContinuousOn a L)
    (u : Model 4 → ℝ) (hu : AEStronglyMeasurable u (volume.restrict K))
    (hsize : ∀ w ∈ K, (u w) ^ 2 ≤ a w * ‖y w‖ ^ 2) :
    MemLp u 2 (volume.restrict K) := by
  obtain ⟨C, hC, hCbound⟩ := compact_multiplier hK a (ha.mono hKL)
  have hyK : MemLp y 2 (volume.restrict K) :=
    hy.mono_measure (Measure.restrict_mono hKL le_rfl)
  have hmajor : MemLp (fun w => C * ‖y w‖) 2 (volume.restrict K) :=
    hyK.norm.const_mul C
  refine hmajor.mono' hu ?_
  filter_upwards [ae_restrict_mem (μ := volume) hK.measurableSet] with w hw
  exact norm_estimate (u w) (a w) C (y w) (hsize w hw) (hCbound w hw) hC

/- Assemble the scalar observations before passing to L².  The same
   pointwise computation supplies the exact diagonal estimate, which is
   retained alongside the almost-everywhere statement. -/
private theorem recover_on_window
    {K L : Set (Model 4)} (hK : IsCompact K) (hKL : K ⊆ L)
    (ψ : Fin 4 → Model 4 → ℝ)
    (hp : ∀ i, ∀ w ∈ K, fderiv ℝ (ψ i) w = EuclideanSpace.proj i)
    (F : Model 4 → Fin 4 → Model 4) (A : Model 4 → Mat) (ρ : Model 4 → ℝ)
    (hA : ∀ i j, ContinuousOn (fun w => A w i j) L)
    (hρ : ContinuousOn ρ L)
    (hframe : ∀ w ∈ L, 0 < ρ w ∧ (columns (F w))ᵀ * A w * columns (F w) = 1)
    (y : Model 4 → Model 4) (hy : MemLp y 2 (volume.restrict L))
    (hread : ∀ i, Integrable (fun w =>
      readProbe (F w) (y w) (ρ w) (fderiv ℝ (ψ i) w)) (volume.restrict L)) :
    ∀ i, MemLp (fun w => coordinates (F w) (y w) i) 2 (volume.restrict K) ∧
      ∀ w ∈ K, (coordinates (F w) (y w) i) ^ 2 ≤ A w i i * ‖y w‖ ^ 2 := by
  let Z := fun (i : Fin 4) (w : Model 4) =>
    readProbe (F w) (y w) (ρ w) (fderiv ℝ (ψ i) w)
  let Y := fun (w : Model 4) => coordinates (F w) (y w)
  intro i
  have hpoint (w : Model 4) (hw : w ∈ K) :
      (∑ k : Fin 4, A w i k * Z k w) / ρ w = Y w i ∧
      (Y w i) ^ 2 ≤ A w i i * ‖y w‖ ^ 2 := by
    obtain ⟨hpos, hgram⟩ := hframe w (hKL hw)
    exact pointwise_reconstruction (F w) (A w) (ρ w) hpos hgram (y w)
      (fun k => fderiv ℝ (ψ k) w) (fun k => hp k w hw) i
  have hmeas : AEStronglyMeasurable (fun w => Y w i) (volume.restrict K) :=
    measured_coordinates hK.measurableSet hKL A ρ hA hρ Z hread Y i
      (fun w hw => (hpoint w hw).1)
  have hsize : ∀ w ∈ K, (Y w i) ^ 2 ≤ A w i i * ‖y w‖ ^ 2 :=
    fun w hw => (hpoint w hw).2
  exact ⟨recover_memLp hK hKL y hy (fun w => A w i i) (hA i i)
    (fun w => Y w i) hmeas hsize, hsize⟩

/-- The probes depend only on the ball. Their four weighted pairings
    determine the actual inverse-transpose coordinates of every L² input
    in any orthonormal frame for the continuous metric. -/
theorem recoverCovector :
  ∀ (z : Model 4) (R : ℝ), 0 < R →
    let L := Metric.closedBall z R;
    let K := Metric.closedBall z (R / 2);
    ∃ ψ : Fin 4 → Model 4 → ℝ,
      (∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧ tsupport (ψ i) ⊆ L ∧
        ∀ w ∈ K, fderiv ℝ (ψ i) w = EuclideanSpace.proj i) ∧
      ∀ (F : Model 4 → Fin 4 → Model 4) (A : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
        (ρ : Model 4 → ℝ),
        let D : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun w i k => (F w k).ofLp i;
        (∀ i j, ContinuousOn (fun w => A w i j) L) → ContinuousOn ρ L →
        (∀ w ∈ L, 0 < ρ w ∧ (D w)ᵀ * A w * D w = 1) →
        ∀ y : Model 4 → Model 4, MemLp y 2 (volume.restrict L) →
          (∀ i, Integrable (fun w => ρ w * ⟪y w,
            (WithLp.toLp 2 (fun k => fderiv ℝ (ψ i) w (F w k)) : Model 4)⟫_ℝ)
              (volume.restrict L)) →
          let Y := fun (w : Model 4) (i : Fin 4) => ∑ k : Fin 4, (D w)⁻¹ k i * y w k;
          ∀ i, MemLp (fun w => Y w i) 2 (volume.restrict K) ∧
            ∀ w ∈ K, (Y w i) ^ 2 ≤ A w i i * ‖y w‖ ^ 2 := by
  intro z R hR L K
  obtain ⟨ψ, hψ⟩ := make_probes z R hR
  refine ⟨ψ, hψ, ?_⟩
  intro F A ρ D hA hρ hframe y hy hread Y
  have hKL : K ⊆ L := Metric.closedBall_subset_closedBall (half_lt_self hR).le
  have hK : IsCompact K := isCompact_closedBall z (R / 2)
  have hp (i : Fin 4) :
      ∀ w ∈ K, fderiv ℝ (ψ i) w = EuclideanSpace.proj i :=
    (hψ i).2.2.2
  have hlocal (w : Model 4) (hw : w ∈ L) :
      0 < ρ w ∧ (columns (F w))ᵀ * A w * columns (F w) = 1 := by
    have hD : columns (F w) = D w := rfl
    rw [hD]
    exact hframe w hw
  have hint (i : Fin 4) :
      Integrable (fun w => readProbe (F w) (y w) (ρ w) (fderiv ℝ (ψ i) w))
        (volume.restrict L) := hread i
  have recov := recover_on_window hK hKL ψ hp F A ρ hA hρ hlocal y hy hint
  intro i
  have hY : (fun w => Y w i) = (fun w => coordinates (F w) (y w) i) := rfl
  constructor
  · rw [hY]
    exact (recov i).1
  · intro w hw
    have hvalue : Y w i = coordinates (F w) (y w) i := congrFun hY w
    rw [hvalue]
    exact (recov i).2 w hw

private theorem checkedExpected :
  ∀ (z : Model 4) (R : ℝ), 0 < R →
    let L := Metric.closedBall z R;
    let K := Metric.closedBall z (R / 2);
    ∃ ψ : Fin 4 → Model 4 → ℝ,
      (∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧ tsupport (ψ i) ⊆ L ∧
        ∀ w ∈ K, fderiv ℝ (ψ i) w = EuclideanSpace.proj i) ∧
      ∀ (F : Model 4 → Fin 4 → Model 4) (A : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
        (ρ : Model 4 → ℝ),
        let D : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun w i k => (F w k).ofLp i;
        (∀ i j, ContinuousOn (fun w => A w i j) L) → ContinuousOn ρ L →
        (∀ w ∈ L, 0 < ρ w ∧ (D w)ᵀ * A w * D w = 1) →
        ∀ y : Model 4 → Model 4, MemLp y 2 (volume.restrict L) →
          (∀ i, Integrable (fun w => ρ w * ⟪y w,
            (WithLp.toLp 2 (fun k => fderiv ℝ (ψ i) w (F w k)) : Model 4)⟫_ℝ)
              (volume.restrict L)) →
          let Y := fun (w : Model 4) (i : Fin 4) => ∑ k : Fin 4, (D w)⁻¹ k i * y w k;
          ∀ i, MemLp (fun w => Y w i) 2 (volume.restrict K) ∧
            ∀ w ∈ K, (Y w i) ^ 2 ≤ A w i i * ‖y w‖ ^ 2 := recoverCovector

end KnotHolonomy.ProofExecution20261113.OriginalFourCompactScalarProbesRecoverTheActualSquareIntegrableCovector
