import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalChartNormalizesItsActualGramAndDeck
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyExtendsItsActualMetricCoefficientsPeriodically
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 21000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarChartsGiveActualNestedBodySupports

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1205:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_721c1e3bb42d_B1205_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open Function

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private def periodicBox : Set E4 :=
  {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi}

private theorem periodicBox_open : IsOpen periodicBox := by
  have hEq : periodicBox =
      ⋂ i : Fin 4, (fun z : E4 => z.ofLp i) ⁻¹' Ioo (-Real.pi) Real.pi := by
    ext z
    simp only [periodicBox, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [hEq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private theorem zero_mem_periodicBox : (0 : E4) ∈ periodicBox := by
  intro i
  change (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi
  exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩

private def radialCut (center : E4) (r R : ℝ) (z : E4) : ℝ :=
  Real.smoothTransition ((R ^ 2 - ‖z - center‖ ^ 2) / (R ^ 2 - r ^ 2))

private theorem radialCut_smooth (center : E4) (r R : ℝ) :
    ContDiff ℝ ∞ (radialCut center r R) := by
  have hSub : ContDiff ℝ ∞ (fun z : E4 => z - center) := contDiff_id.sub contDiff_const
  have hNorm : ContDiff ℝ ∞ (fun z : E4 => ‖z - center‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp hSub
  have hArg : ContDiff ℝ ∞ (fun z : E4 => (R ^ 2 - ‖z - center‖ ^ 2) / (R ^ 2 - r ^ 2)) :=
    (contDiff_const.sub hNorm).div_const _
  exact Real.smoothTransition.contDiff.comp hArg

private theorem radialCut_range (center z : E4) (r R : ℝ) :
    radialCut center r R z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem radial_den_pos {r R : ℝ} (hr : 0 ≤ r) (h : r < R) : 0 < R ^ 2 - r ^ 2 :=
  sub_pos.mpr ((sq_lt_sq₀ hr (hr.trans h.le)).2 h)

private theorem radialCut_one {center z : E4} {r R : ℝ} (hr : 0 ≤ r) (h : r < R)
    (hz : z ∈ Metric.closedBall center r) : radialCut center r R z = 1 := by
  have hd : ‖z - center‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have hs := (sq_le_sq₀ (norm_nonneg (z - center)) hr).2 hd
  apply Real.smoothTransition.one_of_one_le
  apply (one_le_div (radial_den_pos hr h)).2
  linarith

private theorem radialCut_support (center : E4) {r R : ℝ} (hr : 0 ≤ r) (h : r < R) :
    tsupport (radialCut center r R) ⊆ Metric.closedBall center R := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  by_contra habs
  have hd : R < ‖z - center‖ := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using habs
  have hs := (sq_le_sq₀ (hr.trans h.le) (norm_nonneg (z - center))).2 hd.le
  exact hz (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (radial_den_pos hr h).le))

private theorem centered_norm (D : E4 ≃ₗᵢ[ℝ] E4) {center : E4} (h : D center = center)
    (z : E4) : ‖D z - center‖ = ‖z - center‖ := by
  calc
    ‖D z - center‖ = ‖D z - D center‖ := congrArg (fun x : E4 => ‖D z - x‖) h.symm
    _ = ‖D (z - center)‖ := by rw [map_sub]
    _ = ‖z - center‖ := D.norm_map _

private theorem deck_closedBall (D : E4 ≃ₗᵢ[ℝ] E4) {center : E4} (h : D center = center)
    (R : ℝ) : MapsTo (D : E4 → E4) (Metric.closedBall center R) (Metric.closedBall center R) := by
  intro z hz
  simpa only [Metric.mem_closedBall, dist_eq_norm, centered_norm D h z] using hz

private theorem radialCut_invariant (D : E4 ≃ₗᵢ[ℝ] E4) {center : E4} (h : D center = center)
    (r R : ℝ) (z : E4) : radialCut center r R (D z) = radialCut center r R z := by
  unfold radialCut
  rw [centered_norm D h]

private theorem nested_radial_cutoffs (center : E4) (R : ℝ) (hR : 0 < R)
    (D : ℤ → E4 ≃ₗᵢ[ℝ] E4) (hD : ∀ k, D k center = center) :
    ∃ (χ η : E4 → ℝ), ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η ∧
      (∀ z : E4, χ z ∈ Icc (0 : ℝ) 1 ∧ η z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ Metric.ball center (R / 8), χ z = 1) ∧
      tsupport χ ⊆ interior {z | η z = 1} ∧
      tsupport η ⊆ interior (Metric.closedBall center R) ∧
      tsupport χ ⊆ interior (Metric.closedBall center R) ∧
      (∀ (k : ℤ) (z : E4), χ (D k z) = χ z ∧ η (D k z) = η z) := by
  let χ := radialCut center (R / 8) (R / 4)
  let η := radialCut center (R / 2) (3 * R / 4)
  have hχr : (0 : ℝ) ≤ R / 8 := by positivity
  have hηr : (0 : ℝ) ≤ R / 2 := by positivity
  have hχR : R / 8 < R / 4 := by linarith
  have hηR : R / 2 < 3 * R / 4 := by linarith
  have hχSupp : tsupport χ ⊆ Metric.closedBall center (R / 4) := radialCut_support center hχr hχR
  have hηSupp : tsupport η ⊆ Metric.closedBall center (3 * R / 4) := radialCut_support center hηr hηR
  have hPlateau : Metric.ball center (R / 2) ⊆ interior {z | η z = 1} := by
    apply interior_maximal _ Metric.isOpen_ball
    intro z hz
    exact radialCut_one hηr hηR (Metric.ball_subset_closedBall hz)
  have hQ : Metric.ball center R ⊆ interior (Metric.closedBall center R) :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
  refine ⟨χ, η, radialCut_smooth _ _ _, radialCut_smooth _ _ _,
    (fun z => ⟨radialCut_range center z _ _, radialCut_range center z _ _⟩),
    (fun _ hz => radialCut_one hχr hχR (Metric.ball_subset_closedBall hz)), ?_, ?_, ?_, ?_⟩
  · exact hχSupp.trans ((Metric.closedBall_subset_ball (by linarith : R / 4 < R / 2)).trans hPlateau)
  · exact hηSupp.trans ((Metric.closedBall_subset_ball (by linarith : 3 * R / 4 < R)).trans hQ)
  · exact hχSupp.trans ((Metric.closedBall_subset_ball (by linarith : R / 4 < R)).trans hQ)
  · exact fun k z => ⟨radialCut_invariant (D k) (hD k) _ _ z, radialCut_invariant (D k) (hD k) _ _ z⟩

run_cmd recordBoundary "EXACT_NESTED_DECK_INVARIANT_RADIAL_CUTOFFS"

set_option linter.unusedTactic false in
theorem same_normalized_body_chart_has_nested_physical_cutoffs_in_its_small_cell :
∀ (C : Type u) [NormedAddCommGroup C] [NormedSpace ℝ C],
  let E := EuclideanSpace ℝ (Fin 4);
  let Mat := Matrix (Fin 4) (Fin 4) ℝ;
  let mi := fun (M : Mat) => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv M;
  let mOne : Mat := fun i j => if i = j then 1 else 0;
  let EndC := C →L[ℝ] C;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let bin := fun (M : Mat) (u v : E) => ∑ i : Fin 4, ∑ j : Fin 4, u.ofLp i * M i j * v.ofLp j;
  let op := fun (G : E → Mat) (b : Fin 4 → E → EndC) (c : E → EndC)
      (f : E → C) (x : E) =>
    -(∑ i : Fin 4, ∑ j : Fin 4, mi (G x) i j • fderiv ℝ (fun z => fderiv ℝ f z (d j)) x (d i)) +
     (∑ i : Fin 4, b i x (fderiv ℝ f x (d i))) + c x (f x);
  ∀ (U : Set E) (x0 : E), IsOpen U → x0 ∈ U →
  ∀ (G : E → Mat) (b : Fin 4 → E → EndC) (c : E → EndC),
    ContDiffOn ℝ ∞ G U → (∀ x ∈ U, Matrix.PosDef (G x)) →
    (∀ i, ContDiffOn ℝ ∞ (b i) U) → ContDiffOn ℝ ∞ c U →
    ∀ (D : ℤ → E ≃ₗᵢ[ℝ] E), (∀ k : ℤ, D k x0 = x0) →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 16 →
    ∃ L : E ≃L[ℝ] E,
      let chart := fun x : E => x0 + L x;
      let Uhat := chart ⁻¹' U;
      let Ghat := fun x => (fun i j => bin (G (chart x)) (L (d i)) (L (d j)) : Mat);
      let bhat := fun i x => ∑ j : Fin 4, (L.symm (d j)).ofLp i • b j (chart x);
      let chat := c ∘ chart;
      let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
      IsOpen Uhat ∧ 0 ∈ Uhat ∧ Ghat 0 = mOne ∧
      ContDiffOn ℝ ∞ Ghat Uhat ∧ (∀ x ∈ Uhat, Matrix.PosDef (Ghat x)) ∧
      (∀ i, ContDiffOn ℝ ∞ (bhat i) Uhat) ∧ ContDiffOn ℝ ∞ chat Uhat ∧
      0 < jac ∧ Measure.map chart (volume : Measure E) = ENNReal.ofReal jac⁻¹ • volume ∧
      (∀ (f : E → C), ContDiff ℝ ∞ f →
        ∀ x ∈ Uhat, op Ghat bhat chat (f ∘ chart) x = op G b c f (chart x)) ∧
      (∀ D0 : E ≃ₗᵢ[ℝ] E, D0 x0 = x0 →
        (∀ v w : E, bin (G x0) (D0 v) (D0 w) = bin (G x0) v w) →
        ∃! Dhat : E ≃ₗᵢ[ℝ] E, ∀ x : E, chart (Dhat x) = D0 (chart x)) ∧
      let box : Set E := {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi};
      let back := fun z : E => L.symm (z - x0);
      ∃ Vsmall : Set E, IsOpen Vsmall ∧ 0 ∈ Vsmall ∧ IsCompact (closure Vsmall) ∧
        closure Vsmall ⊆ Uhat ∩ box ∧
        (∀ i j z, z ∈ Vsmall → |mOne i j - mi (Ghat z) i j| ≤ ε) ∧
        ∃ r R : ℝ, 0 < r ∧ r < R ∧
          let Q := Metric.closedBall x0 R;
          IsCompact Q ∧ Q ⊆ U ∧ back '' Q ⊆ Vsmall ∧
          (∀ k : ℤ, MapsTo (D k : E → E) Q Q) ∧
          ∃ (χ η : E → ℝ), ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η ∧
            (∀ z : E, χ z ∈ Icc (0 : ℝ) 1 ∧ η z ∈ Icc (0 : ℝ) 1) ∧
            (∀ z ∈ Metric.ball x0 r, χ z = 1) ∧
            tsupport χ ⊆ interior {z | η z = 1} ∧
            tsupport η ⊆ interior Q ∧ tsupport χ ⊆ interior Q ∧
            (∀ (k : ℤ) (z : E), χ (D k z) = χ z ∧ η (D k z) = η z)


:= by
  classical
  intro C _ _ E Mat mi mOne EndC d bin op U x0 hU hx0 G b c hG hPos hb hc D hD ε hε hSmall
  obtain ⟨L, hOpen, h0, hOne, hGhat, hGhPos, hBhat, hChat, hJac, hVolume, hOp, hDeck⟩ :=
    OriginalASDScalarPhysicalChartNormalizesItsActualGramAndDeck.the_same_physical_scalar_operator_normalizes_its_actual_gram_and_deck
      C U x0 hU hx0 G b c hG hPos hb hc
  run_tac liftM (recordBoundary "SAME_B1162_AFFINE_NORMALIZATION_RETAINED")
  refine ⟨L, ?_⟩
  intro chart Uhat Ghat bhat chat jac
  refine ⟨hOpen, h0, hOne, hGhat, hGhPos, hBhat, hChat, hJac, hVolume, hOp, hDeck, ?_⟩
  intro box back
  have hBox : IsOpen box := periodicBox_open
  have hBox0 : (0 : E) ∈ box := zero_mem_periodicBox
  have hMOne : mOne = (1 : Mat) := by
    ext i j
    exact Matrix.one_apply.symm
  have hOne' : Ghat 0 = (1 : Mat) := hOne.trans hMOne
  let region := Uhat ∩ box
  have hRegion : IsOpen region := hOpen.inter hBox
  have hRegion0 : (0 : E) ∈ region := ⟨h0, hBox0⟩
  have hGhat' : ContDiffOn ℝ ∞ Ghat region := hGhat.mono inter_subset_left
  have hPos' (z : E) (hz : z ∈ region) : Matrix.PosDef (Ghat z) := hGhPos z hz.1
  have hBhat' (i : Fin 4) : ContDiffOn ℝ ∞ (bhat i) region := (hBhat i).mono inter_subset_left
  have hChat' : ContDiffOn ℝ ∞ chat region := hChat.mono inter_subset_left
  obtain ⟨Vsmall, hVO, hV0, hVC, hVsub, hErr, _⟩ :=
    OriginalASDScalarBodyExtendsItsActualMetricCoefficientsPeriodically.the_actual_scalar_body_coefficients_extend_with_the_same_small_principal_error
      C region 0 hRegion hRegion0 inter_subset_right Ghat bhat chat hGhat' hPos' hOne' hBhat' hChat' ε hε hSmall
  have hBound (i j : Fin 4) (z : E) (hz : z ∈ Vsmall) :
      |mOne i j - mi (Ghat z) i j| ≤ ε := hErr i j z hz
  run_tac liftM (recordBoundary "SAME_B1143_SMALL_NORMALIZED_COEFFICIENT_CELL")
  refine ⟨Vsmall, hVO, hV0, hVC, hVsub, hBound, ?_⟩
  have hBack : Continuous back := L.symm.continuous.comp (continuous_id.sub continuous_const)
  have hBack0 : back x0 = 0 := by
    change L.symm (x0 - x0) = 0
    rw [sub_self, map_zero]
  let physicalRegion := U ∩ back ⁻¹' Vsmall
  have hPhysicalRegion : IsOpen physicalRegion := hU.inter (hVO.preimage hBack)
  have hCenter : x0 ∈ physicalRegion := ⟨hx0, by
    change back x0 ∈ Vsmall
    rwa [hBack0]⟩
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp (hPhysicalRegion.mem_nhds hCenter)
  let R : ℝ := ρ / 2
  have hR : 0 < R := half_pos hρ
  have hRρ : R < ρ := half_lt_self hρ
  let Q := Metric.closedBall x0 R
  have hQreg : Q ⊆ physicalRegion := (Metric.closedBall_subset_ball hRρ).trans hρsub
  have hQU : Q ⊆ U := hQreg.trans inter_subset_left
  have hBackQ : back '' Q ⊆ Vsmall := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hQreg hz).2
  run_tac liftM (recordBoundary "ACTUAL_PHYSICAL_CLOSED_BALL_INSIDE_SAME_AFFINE_CELL")
  exact ⟨R / 8, R, by positivity, by linarith, isCompact_closedBall x0 R, hQU, hBackQ,
    (fun k => deck_closedBall (D k) (hD k) R), nested_radial_cutoffs x0 R hR D hD⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarChartsGiveActualNestedBodySupports
