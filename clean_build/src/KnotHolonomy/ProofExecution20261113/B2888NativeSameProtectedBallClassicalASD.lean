import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
import KnotHolonomy.ProofExecution20261113.OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit
import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombLimitIsActuallySmoothOnItsPhysicalWindow

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.B2888NativeSameProtectedBallClassicalASD

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf stageCurvature)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue nativeLimitOrderedJet)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (nativePairRead)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow matrixRead)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open ASDGeometry (pairFirst pairSecond complementaryPair)

def ExpectedB2888ActualNativeSameProtectedBallClassicalASD : Prop :=
  let K := Metric.closedBall (0 : E4) (1 / 6)
  let O := Metric.ball (0 : E4) (1 / 6)
  let P := Metric.closedBall (0 : E4) (1 / 8)
  let W := Metric.ball (0 : E4) (1 / 8)
  let μP := (volume : Measure E4).restrict P
  let μW := (volume : Measure E4).restrict W
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
      (s : ℕ → NativeCoulombStage X) (L : NativeCoulombLimit K m),
    let A := nativeLimitValue b L
    let J := nativeLimitOrderedJet b L
    let Jcl := fun j i => derivativeRow (A i) j
    let Fweak := actualCommonLimitCurvature b L
    let Fcl := fun x => curvatureRow (fun i => A i x) (fun j i => Jcl j i x)
    let B := fun k x => matrixRead (A k x)
    let Fmat := nativeMatrixCurvature B (fun j k => derivativeRow (B k) j)
    NativeCoulombLimitOf O P b s L →
    (∀ i, ContDiffOn ℝ ∞ (A i) O) ∧
    μW = μP ∧
    (∀ᵐ x ∂μP, ∀ j i, Jcl j i x = J j i x) ∧
    (∀ᵐ x ∂μP, ∀ i j, Fcl x i j = Fweak x i j) ∧
    (∀ x ∈ O, ∀ i j, Fmat i j x = matrixRead (Fcl x i j)) ∧
    (∀ i j, ContDiffOn ℝ ∞ (Fmat i j) O ∧ MemLp (fun x => Fcl x i j) 2 μP) ∧
    (∀ x ∈ W, ∀ p,
      Fmat (pairFirst p) (pairSecond p) x +
        Fmat (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) x = 0) ∧
    (∀ i j, Tendsto (fun n =>
      eLpNorm (fun x => stageCurvature (s n) x i j - Fcl x i j) 2 μP) atTop (𝓝 0)) ∧
    (∫ x in W, coordinateTwoSquare (Fcl x)) = (∫ x in P, coordinateTwoSquare (Fweak x)) ∧
    ((¬ (∀ᵐ x ∂μP, ∀ i j, Fweak x i j = 0)) →
      ∃ x ∈ W, ∃ i j, Fmat i j x ≠ 0)


open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows
  (the_same_actual_atlas_limit_has_its_native_strong_six_read
    the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets
  (StrongSixOn WeakFirstJet the_actual_smooth_approximants_keep_their_same_first_weak_jet
    the_actual_supported_test_integral_tends_along_the_same_strong_lp_six)

private theorem ball_restrict_eq_closedBall (r : ℝ) :
    (volume : Measure E4).restrict (Metric.ball 0 r) =
      volume.restrict (Metric.closedBall 0 r) := by
  have hSphere : (volume : Measure E4) (Metric.sphere 0 r) = 0 :=
    Measure.addHaar_sphere volume 0 r
  apply Measure.restrict_congr_set
  have hOutside : ∀ᵐ x ∂(volume : Measure E4), x ∉ Metric.sphere 0 r := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hSphere
  filter_upwards [hOutside] with x hx
  apply propext
  refine ⟨fun hBall => Metric.ball_subset_closedBall hBall, fun hClosed => ?_⟩
  by_contra hBall
  apply hx
  rw [← Metric.closedBall_sdiff_ball]
  exact ⟨hClosed, hBall⟩

private theorem classical_row_contDiff {U : Set E4} {f : E4 → V}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (j : Fin 4) :
    ContDiffOn ℝ ∞ (derivativeRow f j) U :=
  (hf.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const

private theorem compact_window_memLp_six {P W : Set E4} {f : E4 → V}
    (hP : IsCompact P) (hW : IsOpen W) (hWP : W ⊆ P) (hf : ContinuousOn f P)
    [IsFiniteMeasure ((volume : Measure E4).restrict W)] :
    MemLp f 6 (volume.restrict W) := by
  obtain ⟨M, hM⟩ := (hP.image_of_continuousOn hf.norm).bddAbove
  refine MemLp.of_bound ((hf.mono hWP).aestronglyMeasurable hW.measurableSet) M ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hW.measurableSet] with x hx
  exact hM ⟨x, hWP hx, rfl⟩

private theorem constant_strong_six {E : Type} [NormedAddCommGroup E]
    {W : Set E4} {f : E4 → E}
    (hf : MemLp f 6 ((volume : Measure E4).restrict W)) :
    StrongSixOn W (fun _ => f) f := by
  refine ⟨fun _ => hf, hf, ?_⟩
  simp only [sub_self, eLpNorm_fun_zero]
  exact tendsto_const_nhds

private theorem supported_test_smul_integrable {W : Set E4} {f : E4 → V}
    {φ : E4 → ℝ} (hW : IsOpen W) (hf : MemLp f 6 (volume.restrict W))
    (hφ : Continuous φ) (hCompact : HasCompactSupport φ) :
    Integrable (fun x => φ x • f x) (volume.restrict W) :=
  (the_actual_supported_test_integral_tends_along_the_same_strong_lp_six
    V W (fun _ => f) f φ hW (constant_strong_six hf) hφ hCompact).2.1

private theorem native_ordered_weak_first_jet {W : Set E4}
    {A : Fin 4 → E4 → V} {J : Fin 4 → Fin 4 → E4 → V}
    (hW : IsOpen W) (hRows : OriginalNativeAffineWeakRows W W A J)
    (hA : ∀ i, MemLp (A i) 6 (volume.restrict W))
    (hJ : ∀ j i, MemLp (J j i) 6 (volume.restrict W)) (i : Fin 4) :
    WeakFirstJet W (A i) (fun j => J j i) := by
  refine ⟨hA i, fun j => ⟨hJ j i, ?_⟩⟩
  intro φ hφ hCompact hSupport
  have hDerivative : Continuous (derivativeRow φ j) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDerivativeCompact : HasCompactSupport (derivativeRow φ j) :=
    hCompact.fderiv_apply _ _
  exact ⟨supported_test_smul_integrable hW (hJ j i) hφ.continuous hCompact,
    supported_test_smul_integrable hW (hA i) hDerivative hDerivativeCompact,
    hRows.2.2 φ hφ hCompact hSupport j i⟩

private theorem smooth_native_weak_first_jet {O P W : Set E4} {f : E4 → V}
    (hO : IsOpen O) (hP : IsCompact P) (hPO : P ⊆ O) (hW : IsOpen W) (hWP : W ⊆ P)
    (hf : ContDiffOn ℝ ∞ f O) (hfSix : MemLp f 6 (volume.restrict W))
    [IsFiniteMeasure ((volume : Measure E4).restrict W)] :
    WeakFirstJet W f (derivativeRow f) := by
  apply the_actual_smooth_approximants_keep_their_same_first_weak_jet
    V W (fun _ => f) f (derivativeRow f) hW
  refine ⟨fun _ => hf.mono (hWP.trans hPO), ?_, constant_strong_six hfSix, fun j => ?_⟩
  · exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      Eventually.of_forall fun _ _ _ => by simpa using hε
  · exact constant_strong_six (compact_window_memLp_six hP hW hWP
      ((classical_row_contDiff hO hf j).continuousOn.mono hPO))

private theorem same_weak_directional_values {W : Set E4} {f : E4 → V}
    {D J : Fin 4 → E4 → V} (hW : IsOpen W) (hD : WeakFirstJet W f D)
    (hJ : WeakFirstJet W f J) (j : Fin 4)
    [IsFiniteMeasure ((volume : Measure E4).restrict W)] :
    D j =ᵐ[(volume : Measure E4).restrict W] J j := by
  let μ : Measure E4 := volume.restrict W
  have hInt : Integrable (fun x => D j x - J j x) μ :=
    ((hD.2 j).1.integrable (by norm_num)).sub ((hJ.2 j).1.integrable (by norm_num))
  have hZero : ∀ᵐ x ∂μ, x ∈ W → D j x - J j x = 0 := by
    apply hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hInt.locallyIntegrable.locallyIntegrableOn W)
    intro φ hφ hCompact hSupport
    obtain ⟨hDφ, _, hDtest⟩ := (hD.2 j).2 φ hφ hCompact hSupport
    obtain ⟨hJφ, _, hJtest⟩ := (hJ.2 j).2 φ hφ hCompact hSupport
    simp_rw [smul_sub]
    rw [integral_sub hDφ hJφ, hDtest, hJtest, sub_self]
  filter_upwards [hZero, ae_restrict_mem (μ := (volume : Measure E4)) hW.measurableSet] with x hx hxW
  exact sub_eq_zero.mp (hx hxW)

private def matrixReadCLM : V →L[ℝ] Matrix2 :=
  (show V →ₗ[ℝ] Matrix2 from
    { toFun := matrixRead
      map_add' := the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1
      map_smul' := by
        intro r v
        ext i j
        rfl }).toContinuousLinearMap

private theorem derivativeRow_matrixRead {f : E4 → V} {x : E4}
    (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    derivativeRow (fun y => matrixRead (f y)) i x = matrixRead (derivativeRow f i x) := by
  have hDerivative := matrixReadCLM.hasFDerivAt.comp x hf.hasFDerivAt
  exact congrArg (fun D : E4 →L[ℝ] Matrix2 => D (S4StereographicMetric.basis i))
    hDerivative.fderiv

private theorem smooth_matrix_mul {O : Set E4} {f g : E4 → Matrix2}
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) :
    ContDiffOn ℝ ∞ (fun x => f x * g x) O := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _ =>
    ((contDiffOn_pi.mp (contDiffOn_pi.mp hf i) k).mul
      (contDiffOn_pi.mp (contDiffOn_pi.mp hg k) j))

theorem the_actual_b2888_fixed_native_limit_is_smooth_and_classical_on_its_same_protected_window :
    ExpectedB2888ActualNativeSameProtectedBallClassicalASD := by
  unfold ExpectedB2888ActualNativeSameProtectedBallClassicalASD
  intro K O P W μP μW m b X s L A J Jcl Fweak Fcl B Fmat hLimit
  have hK : IsCompact K := isCompact_closedBall _ _
  have hO : IsOpen O := Metric.isOpen_ball
  have hP : IsCompact P := isCompact_closedBall _ _
  have hW : IsOpen W := Metric.isOpen_ball
  have hWP : W ⊆ P := Metric.ball_subset_closedBall
  have hPO : P ⊆ O := Metric.closedBall_subset_ball (by norm_num)
  have hWO := hWP.trans hPO
  have hOK : O ⊆ K := Metric.ball_subset_closedBall
  have hOUnit : O ⊆ OriginalMetricNormalZeroGraphHasItsActualP2Estimate.Ball :=
    Metric.ball_subset_ball (by norm_num : (1 / 6 : ℝ) ≤ 1)
  have hSmooth : ∀ i, ContDiffOn ℝ ∞ (A i) O :=
    KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombLimitIsActuallySmoothOnItsPhysicalWindow.the_same_actual_stored_flat_coulomb_limit_is_smooth_on_its_physical_window
      b s L hK hO hOK hOUnit hLimit
  have hWK := hWO.trans hOK
  have hμ : μW = μP := ball_restrict_eq_closedBall _
  let : IsFiniteMeasure ((volume : Measure E4).restrict W) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hWP).trans_lt hP.measure_lt_top⟩

  obtain ⟨hSix, _⟩ := the_same_actual_atlas_limit_has_its_native_strong_six_read
    K O P P m b X s L hK hP.isClosed.measurableSet (hPO.trans hOK) hLimit
  have hValue (i : Fin 4) : MemLp (A i) 6 (volume.restrict W) :=
    (((hSix i).2.2 P hP Subset.rfl).2.1).mono_measure (Measure.restrict_mono hWP le_rfl)
  obtain ⟨hWeak, hJet, _⟩ := the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window
    K O P W m b X s L hK hW hWO hOK hLimit
  have hJetW : ∀ᵐ x ∂μW, ∀ j i, Jcl j i x = J j i x := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => ?_
    exact same_weak_directional_values hW
      (smooth_native_weak_first_jet hO hP hPO hW hWP (hSmooth i) (hValue i))
      (native_ordered_weak_first_jet hW hWeak hValue hJet i) j
  have hJetP : ∀ᵐ x ∂μP, ∀ j i, Jcl j i x = J j i x := hμ ▸ hJetW
  have hCurvW : ∀ᵐ x ∂μW, ∀ i j, Fcl x i j = Fweak x i j := by
    filter_upwards [hJetW] with x hx i j
    change curvatureRow (fun k => A k x) (fun l k => Jcl l k x) i j =
      curvatureRow (fun k => A k x) (fun l k => J l k x) i j
    simp only [curvatureRow, hx]
  have hCurvP : ∀ᵐ x ∂μP, ∀ i j, Fcl x i j = Fweak x i j := hμ ▸ hCurvW

  obtain ⟨hReadInjective, hReadSub, hReadAdd, hReadBracket, _⟩ :=
    the_original_adjoint_rows_read_the_same_unitary_matrix
  have hReadZero : matrixRead (0 : V) = 0 := matrixReadCLM.map_zero
  have hMatrix (x : E4) (hx : x ∈ O) (i j : Fin 4) :
      Fmat i j x = matrixRead (Fcl x i j) := by
    have hDerivative (l k : Fin 4) : derivativeRow (B k) l x = matrixRead (Jcl l k x) :=
      derivativeRow_matrixRead
        (((hSmooth k).differentiableOn (by simp) x hx).differentiableAt (hO.mem_nhds hx)) l
    change nativeMatrixCurvature B (fun l k => derivativeRow (B k) l) i j x =
      matrixRead (curvatureRow (fun k => A k x) (fun l k => Jcl l k x) i j)
    simp only [nativeMatrixCurvature, curvatureRow, hDerivative, hReadAdd, hReadSub, hReadBracket, B]

  have hSmoothMatrixRows (i : Fin 4) : ContDiffOn ℝ ∞ (B i) O :=
    matrixReadCLM.contDiff.comp_contDiffOn (hSmooth i)
  have hSmoothMatrixJet (j i : Fin 4) : ContDiffOn ℝ ∞ (derivativeRow (B i) j) O :=
    ((hSmoothMatrixRows i).fderiv_of_isOpen (m := ∞) hO (by simp)).clm_apply contDiffOn_const
  have hSmoothMatrixCurv (i j : Fin 4) : ContDiffOn ℝ ∞ (Fmat i j) O :=
    ((hSmoothMatrixJet i j).sub (hSmoothMatrixJet j i)).add
      ((smooth_matrix_mul (hSmoothMatrixRows i) (hSmoothMatrixRows j)).sub
        (smooth_matrix_mul (hSmoothMatrixRows j) (hSmoothMatrixRows i)))

  obtain ⟨_, _, _, _, _, hWeakASD, _, hWeakLp, hStrong, _, _⟩ := hLimit
  change (∀ᵐ x ∂(volume : Measure E4).restrict K, ∀ p,
    nativePairRead (Fweak x) p + nativePairRead (Fweak x) (complementaryPair p) = 0) at hWeakASD
  change (∀ i j, MemLp (fun x => Fweak x i j) 2 μP) at hWeakLp
  change (∀ i j, Tendsto (fun n =>
    eLpNorm (fun x => stageCurvature (s n) x i j - Fweak x i j) 2 μP) atTop (𝓝 0)) at hStrong
  have hWeakASDOnW := ae_mono (Measure.restrict_mono hWK le_rfl) hWeakASD
  have hPointwiseASD (x : E4) (hx : x ∈ W) (p : Fin 6) :
      Fmat (pairFirst p) (pairSecond p) x +
        Fmat (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) x = 0 := by
    let q := complementaryPair p
    let C := fun y => Fmat (pairFirst p) (pairSecond p) y + Fmat (pairFirst q) (pairSecond q) y
    have hAE : C =ᵐ[μW] (fun _ => 0) := by
      filter_upwards [hCurvW, hWeakASDOnW, ae_restrict_mem (μ := (volume : Measure E4)) hW.measurableSet]
        with y hEq hASD hy
      change Fmat (pairFirst p) (pairSecond p) y + Fmat (pairFirst q) (pairSecond q) y = 0
      rw [hMatrix y (hWO hy), hMatrix y (hWO hy),
        hEq (pairFirst p) (pairSecond p), hEq (pairFirst q) (pairSecond q), ← hReadAdd]
      change matrixRead (nativePairRead (Fweak y) p + nativePairRead (Fweak y) q) = 0
      rw [hASD p, hReadZero]
    exact Measure.eqOn_open_of_ae_eq hAE hW
      (((hSmoothMatrixCurv (pairFirst p) (pairSecond p)).continuousOn.add
        (hSmoothMatrixCurv (pairFirst q) (pairSecond q)).continuousOn).mono hWO)
      continuousOn_const hx

  refine ⟨hSmooth, hμ, hJetP, hCurvP, hMatrix, ?_, hPointwiseASD, ?_, ?_, ?_⟩
  · intro i j
    exact ⟨hSmoothMatrixCurv i j, (memLp_congr_ae (hCurvP.mono fun _ hx => hx i j)).mpr (hWeakLp i j)⟩
  · intro i j
    refine (hStrong i j).congr' (Eventually.of_forall fun n => ?_)
    exact eLpNorm_congr_ae (hCurvP.mono fun x hx =>
      congrArg (fun F => stageCurvature (s n) x i j - F) (hx i j).symm)
  · change (∫ x, coordinateTwoSquare (Fcl x) ∂μW) = ∫ x, coordinateTwoSquare (Fweak x) ∂μP
    rw [hμ]
    apply integral_congr_ae
    filter_upwards [hCurvP] with x hx
    exact congrArg coordinateTwoSquare (funext fun i => funext (hx i))
  · intro hNonflat
    by_contra! hFlat
    apply hNonflat
    rw [← hμ]
    filter_upwards [hCurvW, ae_restrict_mem (μ := (volume : Measure E4)) hW.measurableSet]
      with x hx hxW i j
    apply hReadInjective
    rw [← hx i j, ← hMatrix x (hWO hxW), hFlat x hxW i j, hReadZero]


end KnotHolonomy.ProofExecution20261113.B2888NativeSameProtectedBallClassicalASD

#print axioms KnotHolonomy.ProofExecution20261113.B2888NativeSameProtectedBallClassicalASD.the_actual_b2888_fixed_native_limit_is_smooth_and_classical_on_its_same_protected_window

open Lean in
run_cmd do
  let env ← getEnv
  let origin := `KnotHolonomy.ProofExecution20261113.B2888NativeSameProtectedBallClassicalASD.the_actual_b2888_fixed_native_limit_is_smooth_and_classical_on_its_same_protected_window
  let duties : Array (Name × String × Nat) := #[
    (`KnotHolonomy.ProofExecution20261113.OriginalStoredFlatCoulombLimitIsActuallySmoothOnItsPhysicalWindow, "the_same_actual_stored_flat_coulomb_limit_is_smooth_on_its_physical_window", 13),
    (`KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows, "the_same_actual_atlas_limit_has_its_native_strong_six_read", 13),
    (`KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows, "the_same_actual_atlas_limit_keeps_its_weak_ordered_rows_on_its_window", 14)]
  let seen ← IO.mkRef (#[origin] : Array Name)
  let pending ← IO.mkRef (#[origin] : Array Name)
  let calls ← IO.mkRef (#[] : Array (Name × Name × Nat))
  for _ in List.range 500 do
    let queue ← pending.get
    if queue.isEmpty then break
    let n := queue.back!
    pending.set queue.pop
    let some d := env.find? n | throwError "B2888_STAGE_A_MISSING {n}"
    let some pf := d.value? (allowOpaque := true) | continue
    let walk : BaseIO Unit := pf.forEach fun e => do
      if let .const f _ := e then
        if (env.getModuleIdxFor? f).isNone && !(← seen.get).contains f then
          seen.modify (·.push f)
          pending.modify (·.push f)
      if e.isApp then
        if let .const f _ := e.getAppFn then
          if duties.any (fun row => f.toString.endsWith ("." ++ row.2.1)) then
            calls.modify (·.push (f,n,e.getAppNumArgs'))
    liftM walk
  unless (← pending.get).isEmpty do throwError "B2888_STAGE_A_REACHABILITY_LIMIT"
  for (home,leaf,k) in duties do
    let us := (← calls.get).filter (fun z => z.1.toString.endsWith ("." ++ leaf))
    let ar := us.foldl (fun m z => max m z.2.2) 0
    unless !us.isEmpty && ar == k do throwError "B2888_STAGE_A_ACTUAL_ARGC {leaf} expected={k} actual={ar}"
    let selected := us.filter (fun z => z.2.2 == k)
    unless selected.all (fun z => (env.getModuleIdxFor? z.1).map (fun i => env.header.moduleNames[i]!) == some home) do
      throwError "B2888_STAGE_A_ACTUAL_ORIGIN {leaf}"
    logInfo m!"B2888_STAGE_A_ACTUAL {leaf} argv={ar} home={home} proof={selected.toList}"
  let ax ← Lean.collectAxioms origin
  unless ax.all (fun n => [`propext,`Classical.choice,`Quot.sound].contains n) do
    throwError "B2888_STAGE_A_NONSTANDARD_AXIOMS {ax}"
  logInfo m!"B2888_STAGE_A_STD3 {origin} {ax}"
