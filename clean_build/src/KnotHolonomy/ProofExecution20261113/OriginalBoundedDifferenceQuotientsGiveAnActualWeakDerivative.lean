import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallActualWeakJetsHaveSmoothCoreDensity

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundedDifferenceQuotientsGiveAnActualWeakDerivative

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B959:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6e8edde68a14_B959_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B959" then
    IO.FS.withFile "B959_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Coord := S4StereographicMetric.E4
private abbrev ball (r : ℝ) : Set Coord := Metric.ball 0 r
private abbrev volBall (r : ℝ) : Measure Coord := (volume : Measure Coord).restrict (ball r)

private instance finiteBall (r : ℝ) : IsFiniteMeasure (volBall r) :=
  ⟨by rw [volBall, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

private abbrev quotientF (e : Coord) (h : ℝ) (f : Coord → ℝ) (x : Coord) : ℝ :=
  (f (x + h • e) - f x) / h

private abbrev quotientBack (e : Coord) (h : ℝ) (φ : Coord → ℝ) (x : Coord) : ℝ :=
  (φ x - φ (x - h • e)) / h

private theorem realL2Inner {μ : Measure Coord} (f g : Lp ℝ 2 μ) :
    inner ℝ f g = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply', conj_trivial]

private theorem restricted_pairing {r : ℝ} {f φ : Coord → ℝ}
    (hr : r ≤ 1) (hφ : tsupport φ ⊆ ball r) :
    (∫ x, f x * φ x ∂volBall r) = ∫ x, f x * φ x ∂volBall 1 := by
  have hz (x : Coord) (hx : x ∉ ball r) : f x * φ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (hφ hx')), mul_zero]
  calc
    _ = ∫ x, f x * φ x ∂(volume : Measure Coord) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hz
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hz x (fun hx' => hx (Metric.ball_subset_ball hr hx')))).symm

private theorem translated_pairing {r : ℝ} (f φ : Coord → ℝ) (v : Coord)
    (hv : ‖v‖ ≤ 1 - r) (hφ : tsupport φ ⊆ ball r) :
    (∫ x, f (x + v) * φ x ∂volBall r) = ∫ x, f x * φ (x - v) ∂volBall 1 := by
  have hz (x : Coord) (hx : x ∉ ball r) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx' => hx (hφ hx'))
  have hzShift (x : Coord) (hx : x ∉ ball 1) : φ (x - v) = 0 := by
    apply hz
    intro hp
    have hp' : ‖x - v‖ < r := by simpa only [ball, Metric.mem_ball, dist_zero_right] using hp
    have hTri : ‖x‖ ≤ ‖x - v‖ + ‖v‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - v) v
    apply hx
    rw [ball, Metric.mem_ball, dist_zero_right]
    linarith
  calc
    _ = ∫ x, f (x + v) * φ x ∂(volume : Measure Coord) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hz x hx, mul_zero])
    _ = ∫ x, f x * φ (x - v) ∂(volume : Measure Coord) := by
      simpa only [add_sub_cancel_right] using
        integral_add_right_eq_self (μ := (volume : Measure Coord)) (fun x => f x * φ (x - v)) v
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hzShift x hx, mul_zero])).symm

private theorem integral_div_sub {μ : Measure Coord} {a b : Coord → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (h : ℝ) :
    (∫ x, (a x - b x) / h ∂μ) = ((∫ x, a x ∂μ) - ∫ x, b x ∂μ) / h := by
  simp only [div_eq_inv_mul, integral_const_mul, integral_sub ha hb]

private theorem positive_step_pairing {r h : ℝ} (hr : r ≤ 1) (hh : 0 < h)
    (e : Coord) (he : ‖h • e‖ ≤ 1 - r) (f φ : Coord → ℝ)
    (hf : MemLp f 2 (volBall 1)) (hS : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ)
    (hφ : tsupport φ ⊆ ball r) (hD : MemLp (quotientF e h f) 2 (volBall r)) :
    (∫ x, quotientF e h f x * φ x ∂volBall r) =
      -(∫ x, f x * quotientBack e h φ x ∂volBall 1) := by
  have hν : volBall r ≤ volBall 1 := Measure.restrict_mono (Metric.ball_subset_ball hr) le_rfl
  have hPlain : Integrable (fun x => f x * φ x) (volBall r) :=
    (hf.mono_measure hν).integrable_mul (hS.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volBall r) hK)
  have hDif : Integrable (fun x => quotientF e h f x * φ x) (volBall r) :=
    hD.integrable_mul (hS.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volBall r) hK)
  have hShift : Integrable (fun x => f (x + h • e) * φ x) (volBall r) := by
    refine ((hDif.const_mul h).add hPlain).congr (Eventually.of_forall fun x => ?_)
    change h * (quotientF e h f x * φ x) + f x * φ x = _
    dsimp [quotientF]
    field_simp [ne_of_gt hh]; ring
  obtain ⟨C, hC⟩ := hS.continuous.bounded_above_of_compact_support hK
  have hF1 := hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hPlain' : Integrable (fun x => f x * φ x) (volBall 1) :=
    hF1.mul_bdd hS.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have hBack : Integrable (fun x => f x * φ (x - h • e)) (volBall 1) :=
    hF1.mul_bdd (hS.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => hC (x - h • e))
  calc
    _ = ∫ x, (f (x + h • e) * φ x - f x * φ x) / h ∂volBall r := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by dsimp [quotientF]; ring)
    _ = ((∫ x, f (x + h • e) * φ x ∂volBall r) - ∫ x, f x * φ x ∂volBall r) / h :=
      integral_div_sub hShift hPlain h
    _ = -(((∫ x, f x * φ x ∂volBall 1) - ∫ x, f x * φ (x - h • e) ∂volBall 1) / h) := by
      rw [translated_pairing f φ _ he hφ, restricted_pairing hr hφ]
      ring
    _ = _ := by
      rw [← integral_div_sub hPlain' hBack]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by dsimp [quotientBack]; ring)

private theorem back_tendsto (e : Coord) (φ : Coord → ℝ) (hS : ContDiff ℝ ∞ φ)
    (x : Coord) : Tendsto (fun h => quotientBack e h φ x) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ φ x e)) := by
  have hDer := ((hS.differentiable (by simp) x).hasFDerivAt).hasLineDerivAt (-e)
  have h := hDer.tendsto_slope_zero_right.neg
  rw [map_neg, neg_neg] at h
  refine h.congr' (Eventually.of_forall fun h => ?_)
  simp only [quotientBack, smul_neg, ← sub_eq_add_neg, smul_eq_mul, div_eq_inv_mul, ← mul_neg, neg_sub]

private theorem back_limit (e : Coord) (f φ : Coord → ℝ) (hf : Integrable f (volBall 1))
    (hS : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ) :
    Tendsto (fun h : ℝ => ∫ x, f x * quotientBack e h φ x ∂volBall 1)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, f x * fderiv ℝ φ x e ∂volBall 1)) := by
  have hKF : HasCompactSupport (fderiv ℝ φ) := HasCompactSupport.fderiv ℝ hK
  obtain ⟨L, hL⟩ := (hS.continuous_fderiv (by simp)).bounded_above_of_compact_support hKF
  have hL0 : 0 ≤ L := (norm_nonneg (fderiv ℝ φ 0)).trans (hL 0)
  let C : ℝ≥0 := ⟨L, hL0⟩
  have hLip : LipschitzWith C φ :=
    lipschitzWith_of_nnnorm_fderiv_le (hS.differentiable (by simp)) hL
  have hDiv (h : ℝ) (hh : 0 < h) (x : Coord) : ‖quotientBack e h φ x‖ ≤ L * ‖e‖ := by
    rw [quotientBack, norm_div, Real.norm_eq_abs h, abs_of_pos hh]
    apply (div_le_iff₀ hh).mpr
    have hBound := hLip.dist_le_mul x (x - h • e)
    rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs h, abs_of_pos hh] at hBound
    change ‖φ x - φ (x - h • e)‖ ≤ L * (h * ‖e‖) at hBound
    convert hBound using 1
    ring
  apply tendsto_integral_filter_of_dominated_convergence (fun x => (L * ‖e‖) * ‖f x‖)
  · apply Eventually.of_forall
    intro h
    have hh : Continuous (quotientBack e h φ) :=
      (hS.continuous.sub (hS.continuous.comp (continuous_id.sub
        (continuous_const (y := h • e))))).div_const h
    exact hf.aestronglyMeasurable.mul hh.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact Eventually.of_forall (fun x => by
      rw [norm_mul, mul_comm (L * ‖e‖)]
      exact mul_le_mul_of_nonneg_left (hDiv h hh x) (norm_nonneg _))
  · exact hf.norm.const_mul _
  · exact Eventually.of_forall (fun x => (back_tendsto e φ hS x).const_mul (f x))

run_cmd recordBoundary "ACTUAL_HAAR_TRANSLATION_AND_DOMINATED_BACKWARD_TEST_LIMIT"

private theorem limit_pair_bound {r M δ : ℝ} (hr : r ≤ 1) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hδr : δ ≤ 1 - r) (e : Coord) (he : ‖e‖ = 1) (f φ : Coord → ℝ)
    (hf : MemLp f 2 (volBall 1)) (hS : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ)
    (hφ : tsupport φ ⊆ ball r) (hTest : MemLp φ 2 (volBall r))
    (hQ : ∀ h : ℝ, 0 < h → h < δ → MemLp (quotientF e h f) 2 (volBall r) ∧
      eLpNorm (quotientF e h f) 2 (volBall r) ≤ ENNReal.ofReal M) :
    ‖-(∫ x, f x * fderiv ℝ φ x e ∂volBall r)‖ ≤ M * ‖hTest.toLp φ‖ := by
  have hSmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < δ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with h hp hl
    exact ⟨hp, hl⟩
  have hEq : (fun h : ℝ => -(∫ x, f x * quotientBack e h φ x ∂volBall 1)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun h : ℝ => ∫ x, quotientF e h f x * φ x ∂volBall r) := by
    filter_upwards [hSmall] with h hs
    have hStep : ‖h • e‖ ≤ 1 - r := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs h, abs_of_pos hs.1]
      exact hs.2.le.trans hδr
    exact (positive_step_pairing hr hs.1 e hStep f φ hf hS hK hφ (hQ h hs.1 hs.2).1).symm
  have hDerivSupp : tsupport (fun x => fderiv ℝ φ x e) ⊆ ball r :=
    (tsupport_fderiv_apply_subset ℝ e).trans hφ
  have hLim := (back_limit e f φ (hf.integrable (by norm_num)) hS hK).neg.congr' hEq
  rw [← restricted_pairing (f := f) hr hDerivSupp] at hLim
  apply le_of_tendsto hLim.norm
  filter_upwards [hSmall] with h hs
  obtain ⟨hq,hbound⟩ := hQ h hs.1 hs.2
  let Q := hq.toLp (quotientF e h f)
  let P := hTest.toLp φ
  have hQN : ‖Q‖ ≤ M := by
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal hM)
  have hPair : inner ℝ Q P = ∫ x, quotientF e h f x * φ x ∂volBall r :=
    (realL2Inner Q P).trans (integral_congr_ae (hq.coeFn_toLp.mul hTest.coeFn_toLp))
  rw [← hPair, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm Q P).trans (mul_le_mul_of_nonneg_right hQN (norm_nonneg P))

run_cmd recordBoundary "ACTUAL_TEST_PAIR_BOUND_IN_THE_SMALLER_L2_NORM"

private def smoothTests (U : Set Coord) : Submodule ℝ (Coord → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U}
  zero_mem' := ⟨contDiff_zero_fun, HasCompactSupport.zero, by simp only [tsupport_zero, empty_subset]⟩
  add_mem' {φ ψ} hφ hψ :=
    ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩
  smul_mem' t φ hφ :=
    ⟨hφ.1.const_smul t, hφ.2.1.smul_left, (tsupport_smul_subset_right (fun _ : Coord => t) φ).trans hφ.2.2⟩

private theorem isTest {U : Set Coord} (φ : smoothTests U) :
    ContDiff ℝ ∞ φ.val ∧ HasCompactSupport φ.val ∧ tsupport φ.val ⊆ U := φ.property

private theorem testMemLp {r : ℝ} (φ : smoothTests (ball r)) : MemLp φ.val 2 (volBall r) :=
  (isTest φ).1.continuous.memLp_of_hasCompactSupport (isTest φ).2.1

private def testToLp (r : ℝ) : smoothTests (ball r) →ₗ[ℝ] Lp ℝ 2 (volBall r) where
  toFun φ := (testMemLp φ).toLp φ.val
  map_add' φ ψ := (testMemLp φ).toLp_add (testMemLp ψ)
  map_smul' t φ := (testMemLp φ).toLp_const_smul t

private theorem testDerivativeIntegrable {r : ℝ} (hr : r ≤ 1) (e : Coord)
    (f : Lp ℝ 2 (volBall 1)) (φ : smoothTests (ball r)) :
    Integrable (fun x => f x * fderiv ℝ φ.val x e) (volBall r) := by
  have hν : volBall r ≤ volBall 1 := Measure.restrict_mono (Metric.ball_subset_ball hr) le_rfl
  have hCont : Continuous (fun x => fderiv ℝ φ.val x e) :=
    ((isTest φ).1.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ((Lp.memLp f).mono_measure hν).integrable_mul
    (hCont.memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.fderiv_apply ℝ (isTest φ).2.1 e))

private def onTests {r : ℝ} (hr : r ≤ 1) (e : Coord) (f : Lp ℝ 2 (volBall 1)) :
    smoothTests (ball r) →ₗ[ℝ] ℝ where
  toFun φ := -(∫ x, f x * fderiv ℝ φ.val x e ∂volBall r)
  map_add' φ ψ := by
    change -(∫ x, f x * fderiv ℝ (φ.val + ψ.val) x e ∂volBall r) =
      -(∫ x, f x * fderiv ℝ φ.val x e ∂volBall r) + -(∫ x, f x * fderiv ℝ ψ.val x e ∂volBall r)
    have hRead (x : Coord) : f x * fderiv ℝ (φ.val + ψ.val) x e =
        f x * fderiv ℝ φ.val x e + f x * fderiv ℝ ψ.val x e := by
      rw [fderiv_add ((isTest φ).1.differentiable (by simp) x) ((isTest ψ).1.differentiable (by simp) x)]
      exact mul_add _ _ _
    rw [integral_congr_ae (Eventually.of_forall hRead),
      integral_add (testDerivativeIntegrable hr e f φ) (testDerivativeIntegrable hr e f ψ), neg_add]
  map_smul' t φ := by
    change -(∫ x, f x * fderiv ℝ (t • φ.val) x e ∂volBall r) =
      t * -(∫ x, f x * fderiv ℝ φ.val x e ∂volBall r)
    have hRead (x : Coord) : f x * fderiv ℝ (t • φ.val) x e =
        t * (f x * fderiv ℝ φ.val x e) := by
      rw [fderiv_const_smul ((isTest φ).1.differentiable (by simp) x)]
      change f x * (t * fderiv ℝ φ.val x e) = _
      ring
    rw [integral_congr_ae (Eventually.of_forall hRead), integral_const_mul, mul_neg]

private theorem representTests {T X : Type} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (J : T →ₗ[ℝ] X) (L : T →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ φ, ‖L φ‖ ≤ M * ‖J φ‖) :
    ∃ g : X, ‖g‖ ≤ M ∧ ∀ φ, inner ℝ g (J φ) = L φ := by
  have hKer : LinearMap.ker J ≤ LinearMap.ker L := by
    intro φ hφ
    change L φ = 0
    have hh : J φ = 0 := hφ
    simpa only [hh, norm_zero, mul_zero, norm_le_zero_iff] using hBound φ
  let raw : LinearMap.range J →ₗ[ℝ] ℝ :=
    ((LinearMap.ker J).liftQ L hKer).comp J.quotKerEquivRange.symm.toLinearMap
  have hVal (φ : T) : raw (J.rangeRestrict φ) = L φ := by
    change (LinearMap.ker J).liftQ L hKer
      (J.quotKerEquivRange.symm ⟨J φ, LinearMap.mem_range_self J φ⟩) = _
    rw [J.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hb (z : LinearMap.range J) : ‖raw z‖ ≤ M * ‖z‖ := by
    obtain ⟨φ,rfl⟩ := J.surjective_rangeRestrict z
    rw [hVal]
    exact hBound φ
  let F := raw.mkContinuous M hb
  have hF : ‖F‖ ≤ M := F.opNorm_le_bound hM hb
  obtain ⟨Fext, hExt, hNorm⟩ := exists_extension_norm_eq (LinearMap.range J) F
  let g := (InnerProductSpace.toDual ℝ X).symm Fext
  refine ⟨g, ?_, fun φ => ?_⟩
  · change ‖(InnerProductSpace.toDual ℝ X).symm Fext‖ ≤ M
    rw [LinearIsometryEquiv.norm_map, hNorm]
    exact hF
  · change inner ℝ ((InnerProductSpace.toDual ℝ X).symm Fext) (J φ) = L φ
    rw [InnerProductSpace.toDual_symm_apply]
    exact (hExt (J.rangeRestrict φ)).trans (hVal φ)

private theorem unique_from_tests {r : ℝ} (g g' : Lp ℝ 2 (volBall r))
    (h : ∀ φ : Coord → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball r →
      (∫ x, g' x * φ x ∂volBall r) = ∫ x, g x * φ x ∂volBall r) : g' = g := by
  have hU : IsOpen (ball r) := Metric.isOpen_ball
  have hDiff : Integrable (fun x => g' x - g x) (volBall r) :=
    ((Lp.memLp g').integrable (by norm_num)).sub ((Lp.memLp g).integrable (by norm_num))
  have hZero := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hDiff.locallyIntegrable.locallyIntegrableOn (ball r)) (fun φ hS hK hφ => by
      have hp := hS.continuous.memLp_of_hasCompactSupport (μ := volBall r) (p := 2) hK
      have hPoint (x : Coord) : φ x • (g' x - g x) = g' x * φ x - g x * φ x := by
        rw [smul_eq_mul]
        ring
      have hLeft : Integrable (fun x => g' x * φ x) (volBall r) := (Lp.memLp g').integrable_mul hp
      have hRight : Integrable (fun x => g x * φ x) (volBall r) := (Lp.memLp g).integrable_mul hp
      rw [integral_congr_ae (Eventually.of_forall hPoint),
        integral_sub hLeft hRight, h φ hS hK hφ, sub_self])
  apply Lp.ext
  filter_upwards [hZero, ae_restrict_mem hU.measurableSet] with x hx hxU
  exact sub_eq_zero.mp (hx hxU)

run_cmd recordBoundary "ACTUAL_HAHN_BANACH_RIESZ_AND_DISTRIBUTIONAL_UNIQUENESS"

set_option linter.unusedTactic false in
theorem the_bounded_actual_difference_quotients_have_their_unique_weak_directional_derivative :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let B := Metric.ball (0 : E4) 1;
  let m : Measure E4 := volume;
  let μ := m.restrict B;
  let F := Lp ℝ 2 μ;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let q := fun (i : Fin 4) (h : ℝ) (f : E4 → ℝ) (x : E4) =>
    (f (x + h • b i) - f x) / h;
  ∀ r : ℝ, 0 < r → r < 1 →
    let U := Metric.ball (0 : E4) r;
    let ν := m.restrict U;
    let F₀ := Lp ℝ 2 ν;
    ∀ (i : Fin 4) (f : F) (M δ : ℝ), 0 ≤ M → 0 < δ → δ ≤ 1 - r →
      (∀ h : ℝ, 0 < h → h < δ →
        MemLp (q i h (f : E4 → ℝ)) 2 ν ∧
        eLpNorm (q i h (f : E4 → ℝ)) 2 ν ≤ ENNReal.ofReal M) →
      let W := fun g : F₀ => ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ →
        HasCompactSupport φ → tsupport φ ⊆ U →
        (∫ x : E4, g x * φ x ∂ν) = -(∫ x : E4, f x * d φ i x ∂ν);
      ∃ g : F₀, ‖g‖ ≤ M ∧ W g ∧ ∀ g' : F₀, W g' → g' = g := by
  intro E4 b B m μ F d q r _hr hr U ν F₀ i f M δ hM hδ hδr hQ W
  have he : ‖b i‖ = 1 := by
    simpa only [EuclideanSpace.basisFun_apply, b, S4StereographicMetric.basis] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.norm_eq_one i
  let J := testToLp r
  let L := onTests hr.le (b i) f
  have hBound (φ : smoothTests (ball r)) : ‖L φ‖ ≤ M * ‖J φ‖ :=
    limit_pair_bound hr.le hM hδ hδr (b i) he f φ.val (Lp.memLp f)
      (isTest φ).1 (isTest φ).2.1 (isTest φ).2.2 (testMemLp φ) hQ
  obtain ⟨g, hNorm, hG⟩ := representTests J L hM hBound
  have hW : W g := by
    intro φ hS hK hφ
    let ψ : smoothTests (ball r) := ⟨φ, show ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ball r from ⟨hS, hK, hφ⟩⟩
    have hRep := hG ψ
    have hPair : inner ℝ g (J ψ) = ∫ x : E4, g x * φ x ∂ν :=
      (realL2Inner g (J ψ)).trans
        (integral_congr_ae (EventuallyEq.rfl.mul (testMemLp ψ).coeFn_toLp))
    exact hPair.symm.trans hRep
  refine ⟨g,hNorm,hW,?_⟩
  intro g' hW'
  exact unique_from_tests g g' (fun φ hS hK hφ => (hW' φ hS hK hφ).trans (hW φ hS hK hφ).symm)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalBoundedDifferenceQuotientsGiveAnActualWeakDerivative
