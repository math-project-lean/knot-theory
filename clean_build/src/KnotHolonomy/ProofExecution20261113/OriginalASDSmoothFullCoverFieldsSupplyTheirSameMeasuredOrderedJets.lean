import KnotHolonomy.ProofExecution20261113.OriginalASDZeroOrderConnectionProductsHaveTheirActualOrderedSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsAgreeWithTheSameSmoothOffAxisDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet

noncomputable section
open Set Filter MeasureTheory Function Manifold
open scoped ContDiff Manifold BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDSmoothFullCoverFieldsSupplyTheirSameMeasuredOrderedJets

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1452:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3f33541189d7_B1452_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Word := List (Fin 4)
private abbrev dir (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private abbrev D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) : E4 → F := fun x => fderiv ℝ f x (dir i)
private abbrev WD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Word) (f : E4 → F) : E4 → F := w.foldr D f

private theorem d_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiff ℝ ∞ (D i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem wd_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} (hf : ContDiff ℝ ∞ f) (w : Word) : ContDiff ℝ ∞ (WD w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact d_smooth ih i

private theorem wd_support {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E4 → F) (w : Word) : tsupport (WD w f) ⊆ tsupport f := by
  induction w with
  | nil => exact Subset.rfl
  | cons i w ih => exact (tsupport_fderiv_apply_subset ℝ (dir i)).trans ih

private theorem wd_compact {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} (hf : HasCompactSupport f) (w : Word) : HasCompactSupport (WD w f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (wd_support _ _)

private theorem supported_pair_integrable {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f v : E4 → F} (hf : MemLp f 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x => inner ℝ (f x) (v x)) volume :=
  (hf.norm.integrable_mul hv.norm).mono' (hf.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (Eventually.of_forall fun x => norm_inner_le_norm (f x) (v x))

set_option maxHeartbeats 750000 in
private theorem supported_IBP {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {U : Set E4} {f v : E4 → F}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hvs : tsupport v ⊆ U) (i : Fin 4) :
    (∫ x, inner ℝ (D i f x) (v x) ∂volume.restrict U) =
      -(∫ x, inner ℝ (f x) (D i v x) ∂volume.restrict U) := by
  have hf2 : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hv2 : MemLp v 2 volume := hv.continuous.memLp_of_hasCompactSupport hvc
  have hDf : MemLp (D i f) 2 volume :=
    (d_smooth hf i).continuous.memLp_of_hasCompactSupport (wd_compact hc [i])
  have hDv : MemLp (D i v) 2 volume :=
    (d_smooth hv i).continuous.memLp_of_hasCompactSupport (wd_compact hvc [i])
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure E4)) (f := f) (g := v) (B := innerSL ℝ) (v := dir i)
    (supported_pair_integrable hDf hv2) (supported_pair_integrable hf2 hDv)
    (supported_pair_integrable hf2 hv2)
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hv.differentiable (by simp) x)
  have hLeft : (∫ x, inner ℝ (D i f x) (v x) ∂volume.restrict U) =
      ∫ x, inner ℝ (D i f x) (v x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hc => hx (hvs hc)),inner_zero_right]
  have hRight : (∫ x, inner ℝ (f x) (D i v x) ∂volume.restrict U) =
      ∫ x, inner ℝ (f x) (D i v x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hZero : D i v x = 0 := image_eq_zero_of_notMem_tsupport (f := D i v)
      (fun hm => hx (hvs (wd_support v [i] hm)))
    rw [hZero,inner_zero_right]
  rw [hLeft,hRight]
  change (∫ x, inner ℝ (f x) (D i v x)) = -(∫ x, inner ℝ (D i f x) (v x)) at h
  simpa only [neg_neg] using (congrArg Neg.neg h).symm

run_cmd recordBoundary "ACTUAL_COMPACT_TEST_INTEGRATION_BY_PARTS"

private theorem wd_germ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E4 → F} {x : E4} (h : f =ᶠ[𝓝 x] g) (w : Word) :
    WD w f =ᶠ[𝓝 x] WD w g := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    exact ih.fderiv.mono fun y hy => congrArg (fun l : E4 →L[ℝ] F => l (dir i)) hy

private theorem support_smul_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : E4 → ℝ) (f : E4 → F) : tsupport (fun x => χ x • f x) ⊆ tsupport χ := by
  apply closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (by
    change χ x • f x = 0
    rw [image_eq_zero_of_notMem_tsupport hn,zero_smul])

private theorem smooth_compact_multiplier {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {χ : E4 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U)
    {f : E4 → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (fun x => χ x • f x) ∧ HasCompactSupport (fun x => χ x • f x) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hc.of_isClosed_subset (isClosed_tsupport _) (support_smul_left χ f)⟩
  intro x
  by_cases hx : x ∈ U
  · exact (hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx)))
  · have hz : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun ht => hx (hs ht))
    have hpoint : (fun y => χ y • f y) =ᶠ[𝓝 x] fun _ => (0 : F) :=
      hz.mono fun y hy => by
        change χ y • f y = 0
        rw [show χ y = 0 from hy, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hpoint

private theorem multiplier_plateau {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : E4 → ℝ} (f : E4 → F) {x : E4} (hχ : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ))
    (w : Word) : WD w (fun y => χ y • f y) x = WD w f x :=
  (wd_germ (hχ.mono fun y hy => by rw [show χ y = 1 from hy, one_smul]) w).eq_of_nhds

private theorem smooth_plateau_on_closed_ball (U : Set E4) (x₀ : E4) (R : ℝ)
    (hU : IsOpen U) (hR : Metric.closedBall x₀ R ⊆ U) :
    ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ x ∈ Metric.closedBall x₀ R, χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
  let O := U ∩ Metric.ball x₀ (R+1)
  have hO : IsOpen O := hU.inter Metric.isOpen_ball
  have hRO : Metric.closedBall x₀ R ⊆ O := by
    intro x hx
    exact ⟨hR hx, Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith))⟩
  have hdis : Disjoint Oᶜ (Metric.closedBall x₀ R) :=
    Set.disjoint_left.2 fun x hx hxr => hx (hRO hxr)
  obtain ⟨p, hp₀, hp₁, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (modelWithCornersSelf ℝ E4) hO.isClosed_compl Metric.isClosed_closedBall hdis (n := ⊤)
  let χ : E4 → ℝ := fun x => p x
  have hχ : ContDiff ℝ ∞ χ := p.contMDiff.contDiff
  have hSupp : tsupport χ ⊆ O := by
    intro x hx
    by_contra hxo
    have hzero : χ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      eventually_nhdsSet_iff_forall.mp hp₀ x hxo
    exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hx
  have hBound : O ⊆ Metric.closedBall x₀ (R+1) :=
    fun _ hx => Metric.ball_subset_closedBall hx.2
  have hc : HasCompactSupport χ :=
    (isCompact_closedBall x₀ (R+1)).of_isClosed_subset (isClosed_tsupport χ) (hSupp.trans hBound)
  exact ⟨χ, hχ, hc, hSupp.trans inter_subset_left, eventually_nhdsSet_iff_forall.mp hp₁⟩

run_cmd recordBoundary "COMPACT_SMOOTH_CUTOFF_IS_ONE_NEAR_THE_ORIGINAL_CLOSED_BALL"

theorem every_smooth_field_on_the_original_full_cover_ball_has_its_own_ordered_L2_weak_jets :
∀ d : ℕ,
  let E := EuclideanSpace ℝ (Fin 4);
  let A := EuclideanSpace ℝ (Fin d);
  let vol := (volume : Measure E);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (i : Fin 4) (f : E → A) x => fderiv ℝ f x (dir i);
  let iter := fun (word : List (Fin 4)) (f : E → A) => word.foldr δ f;
  ∀ (U : Set E) (x₀ : E) (R : ℝ),
    IsOpen U → 0 < R → Metric.closedBall x₀ R ⊆ U →
    let B := Metric.ball x₀ R;
    let flat := vol.restrict B;
    ∀ (f : E → A), ContDiffOn ℝ ∞ f U →
      ∃ jets : List (Fin 4) → Lp A 2 flat,
        (∀ word : List (Fin 4), (fun x : E => jets word x) =ᵐ[flat] iter word f) ∧
        (∀ (word : List (Fin 4)) (i : Fin 4) (v : E → A),
          ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ B →
          (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
            -(∫ x : E, inner ℝ (jets word x) (δ i v x) ∂flat)) ∧
        ∀ (word : List (Fin 4)) (M : ℝ),
          0 ≤ M → (∀ x ∈ B, ‖iter word f x‖ ≤ M) →
          ‖jets word‖ ≤ (measureUnivNNReal flat : ℝ) ^ ((2 : ℝ)⁻¹) * M := by
  intro d E A vol dir δ iter U x₀ R hU hR hclose B flat f hf
  obtain ⟨χ, hχ, hc, hSupp, hOne⟩ := smooth_plateau_on_closed_ball U x₀ R hU hclose
  let ext : E → A := fun x => χ x • f x
  have hExt : ContDiff ℝ ∞ ext ∧ HasCompactSupport ext :=
    smooth_compact_multiplier hU hχ hc hSupp hf
  have hMem (word : Word) : MemLp (WD word ext) 2 flat :=
    (wd_smooth hExt.1 word).continuous.memLp_of_hasCompactSupport (wd_compact hExt.2 word)
  let jets (word : Word) : Lp A 2 flat := (hMem word).toLp (WD word ext)
  have hReadExt (word : Word) : (fun x : E => jets word x) =ᵐ[flat] WD word ext :=
    (hMem word).coeFn_toLp
  have hAeBall : ∀ᵐ x ∂flat, x ∈ B := ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hRead (word : Word) : (fun x : E => jets word x) =ᵐ[flat] iter word f := by
    refine (hReadExt word).trans (hAeBall.mono ?_)
    intro x hx
    exact multiplier_plateau f (hOne x (Metric.ball_subset_closedBall hx)) word
  refine ⟨jets, hRead, ?_, ?_⟩
  · intro word i v hv hvc hvs
    have hLeft : (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
        ∫ x : E, inner ℝ (D i (WD word ext) x) (v x) ∂flat :=
      integral_congr_ae ((hReadExt (i :: word)).mono
        (fun x hx => congrArg (fun a : A => inner ℝ a (v x)) hx))
    have hRight : (∫ x : E, inner ℝ (jets word x) (δ i v x) ∂flat) =
        ∫ x : E, inner ℝ (WD word ext x) (D i v x) ∂flat :=
      integral_congr_ae ((hReadExt word).mono
        (fun x hx => congrArg (fun a : A => inner ℝ a (δ i v x)) hx))
    rw [hLeft, hRight]
    exact supported_IBP (U := B) (wd_smooth hExt.1 word) (wd_compact hExt.2 word) hv hvc hvs i
  · intro word M hM hBound
    letI : IsFiniteMeasure flat := ⟨by
      change (vol.restrict B) Set.univ < ⊤
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (Metric.ball_subset_closedBall : B ⊆ Metric.closedBall x₀ R)).trans_lt
        ((isCompact_closedBall x₀ R).measure_lt_top (μ := vol))⟩
    have hAeBound : ∀ᵐ x ∂flat, ‖jets word x‖ ≤ M := by
      filter_upwards [hRead word, hAeBall] with x he hx
      rw [he]
      exact hBound x hx
    simpa only [ENNReal.toReal_ofNat] using Lp.norm_le_of_ae_bound hM hAeBound

run_cmd recordBoundary "EXACT_ORDERED_WEAK_JETS_AND_LITERAL_BALL_VOLUME_FACTOR"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSmoothFullCoverFieldsSupplyTheirSameMeasuredOrderedJets
