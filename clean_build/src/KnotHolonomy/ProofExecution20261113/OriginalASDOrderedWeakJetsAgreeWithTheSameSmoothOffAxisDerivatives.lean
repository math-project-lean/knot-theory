import KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisOrderedJetsHaveCompactDeckEquivariantCores
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredOrderedJetsMultiplyByTheActualSmoothScalar
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsAgreeWithTheSameSmoothOffAxisDerivatives

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1436:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8218f648092a_B1436_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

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

private theorem wd_smoothOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set E4} (hO : IsOpen O) {f : E4 → F} (hf : ContDiffOn ℝ ∞ f O) (w : Word) :
    ContDiffOn ℝ ∞ (WD w f) O := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    exact ((contDiffOn_infty_iff_fderiv_of_isOpen hO).mp ih).2.clm_apply contDiffOn_const

private theorem compact_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K O : Set E4} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (f : E4 → F) (hf : ContDiffOn ℝ ∞ f O) :
    ∃ g : E4 → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨ε,hε,hεO⟩ := hK.exists_cthickening_subset_open hO hKO
  let V := Metric.thickening (2 * ε / 3) K
  let T := Metric.cthickening (ε / 3) K
  have hTV : T ⊆ V := Metric.cthickening_subset_thickening' (by linarith) (by linarith) K
  obtain ⟨χ,hχ,_,hSupp,hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      Metric.isOpen_thickening Metric.isClosed_cthickening hTV
  have hSuppK : tsupport χ ⊆ Metric.cthickening ε K := by
    change closure (Function.support χ) ⊆ _
    rw [hSupp]
    exact (Metric.closure_thickening_subset_cthickening _ K).trans
      (Metric.cthickening_mono (by linarith) K)
  have hχC : HasCompactSupport χ :=
    hK.cthickening.of_isClosed_subset (isClosed_tsupport _) hSuppK
  let g (x : E4) := χ x • f x
  refine ⟨g,?_,hχC.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left χ f),?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ O
    · exact hχ.contDiffAt.smul ((hf x hx).contDiffAt (hO.mem_nhds hx))
    · have hn : x ∉ tsupport χ := fun h => hx (hεO (hSuppK h))
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
      change χ y • f y = 0
      rw [show χ y = 0 from hy,zero_smul]
  · intro x hx
    have hp : ∀ᶠ y in 𝓝 x, y ∈ Metric.thickening (ε / 3) K :=
      Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening (by linarith) K hx)
    filter_upwards [hp] with y hy
    change χ y • f y = f y
    rw [(hOne y).mp (Metric.thickening_subset_cthickening _ K hy),one_smul]

run_cmd recordBoundary "COMPACT_CLASSICAL_EXTENSION_ON_THE_EXACT_TEST_SUPPORT"

section Pairings

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private abbrev Test (O : Set E4) (v : E4 → F) :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O

private def pair (μ : Measure E4) (f v : E4 → F) : ℝ := ∫ x, inner ℝ (f x) (v x) ∂μ

private theorem pair_congr_ae {μ : Measure E4} {f g : E4 → F}
    (h : f =ᵐ[μ] g) (v : E4 → F) : pair μ f v = pair μ g v :=
  integral_congr_ae (h.mono fun x hx => congrArg (fun z => inner ℝ z (v x)) hx)

private theorem pair_congr_support (μ : Measure E4) {f g v : E4 → F}
    (h : EqOn f g (tsupport v)) : pair μ f v = pair μ g v := by
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change inner ℝ (f x) (v x) = inner ℝ (g x) (v x)
  by_cases hx : x ∈ tsupport v
  · rw [h hx]
  · rw [image_eq_zero_of_notMem_tsupport hx,inner_zero_right,inner_zero_right]

private theorem pair_restrict {B O : Set E4} (hOB : O ⊆ B) {f v : E4 → F}
    (hv : tsupport v ⊆ O) :
    pair (volume.restrict B) f v = pair (volume.restrict O) f v := by
  have hEq := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := (volume : Measure E4).restrict B)
    (s := O) (f := fun x => inner ℝ (f x) (v x)) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hv h)),inner_zero_right]
  rw [Measure.restrict_restrict_of_subset hOB] at hEq
  exact hEq.symm

private theorem pair_integrable {μ : Measure E4} {f v : E4 → F}
    (hf : MemLp f 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => inner ℝ (f x) (v x)) μ :=
  (hf.norm.integrable_mul hv.norm).mono' (hf.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (Eventually.of_forall fun x => norm_inner_le_norm (f x) (v x))

private theorem test_derivative {O : Set E4} {v : E4 → F} (hv : Test O v) (i : Fin 4) :
    Test O (D i v) := by
  have hs : tsupport (D i v) ⊆ tsupport v := tsupport_fderiv_apply_subset ℝ (dir i)
  exact ⟨d_smooth hv.1 i,hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hv.2.2⟩

private theorem compact_ibp {O : Set E4} {f v : E4 → F}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hv : Test O v) (i : Fin 4) :
    pair (volume.restrict O) (D i f) v = -pair (volume.restrict O) f (D i v) := by
  have hf2 : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hv2 : MemLp v 2 volume := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
  have hDf : MemLp (D i f) 2 volume := (d_smooth hf i).continuous.memLp_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ (dir i)))
  have hd := test_derivative hv i
  have hDv : MemLp (D i v) 2 volume := hd.1.continuous.memLp_of_hasCompactSupport hd.2.1
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure E4)) (f := f) (g := v) (B := innerSL ℝ) (v := dir i)
    (pair_integrable hDf hv2) (pair_integrable hf2 hDv) (pair_integrable hf2 hv2)
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hv.1.differentiable (by simp) x)
  have hL : pair (volume.restrict O) (D i f) v = pair volume (D i f) v := by
    unfold pair
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hv.2.2 hs)),inner_zero_right]
  have hR : pair (volume.restrict O) f (D i v) = pair volume f (D i v) := by
    unfold pair
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hd.2.2 hs)),inner_zero_right]
  rw [hL,hR]
  change pair volume f (D i v) = -pair volume (D i f) v at h
  linarith

private theorem local_ibp {O : Set E4} (hO : IsOpen O) {f v : E4 → F}
    (hf : ContDiffOn ℝ ∞ f O) (hv : Test O v) (i : Fin 4) :
    pair (volume.restrict O) (D i f) v = -pair (volume.restrict O) f (D i v) := by
  obtain ⟨g,hg,hgc,hGerm⟩ := compact_extension hv.2.1 hO hv.2.2 f hf
  have hL : pair (volume.restrict O) (D i g) v = pair (volume.restrict O) (D i f) v := by
    apply pair_congr_support
    intro x hx
    exact DFunLike.congr_fun ((hGerm x hx).fderiv_eq (𝕜 := ℝ)) (dir i)
  have hR : pair (volume.restrict O) g (D i v) = pair (volume.restrict O) f (D i v) := by
    apply pair_congr_support
    intro x hx
    exact (hGerm x (tsupport_fderiv_apply_subset ℝ (dir i) hx)).eq_of_nhds
  rw [← hL,← hR]
  exact compact_ibp hg hgc hv i

run_cmd recordBoundary "CLASSICAL_IBP_WITHOUT_GLOBAL_SMOOTHNESS_OR_L2"

private theorem ae_eq_of_local_pairings [CompleteSpace F] {O : Set E4} (hO : IsOpen O)
    {a b : E4 → F} (ha : MemLp a 2 ((volume : Measure E4).restrict O))
    (hb : ContDiffOn ℝ ∞ b O)
    (hPair : ∀ v, Test O v → pair (volume.restrict O) a v = pair (volume.restrict O) b v) :
    a =ᵐ[(volume : Measure E4).restrict O] b := by
  let μ := (volume : Measure E4).restrict O
  let diff (x : E4) := a x - b x
  have hLocA : LocallyIntegrableOn a O volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (ha.locallyIntegrable (by norm_num))
  have hLocB : LocallyIntegrableOn b O volume :=
    hb.continuousOn.locallyIntegrableOn hO.measurableSet
  have hLoc : LocallyIntegrableOn diff O volume := hLocA.sub hLocB
  have hSeparate (g : E4 → ℝ) (hg : ContDiff ℝ ∞ g) (hgC : HasCompactSupport g)
      (hgO : tsupport g ⊆ O) : (∫ x, g x • diff x ∂volume) = 0 := by
    obtain ⟨b',hb',hb'C,hGerm⟩ := compact_extension hgC hO hgO b hb
    have hEq : (fun x => g x • diff x) = fun x => g x • (a x - b' x) := by
      funext x
      by_cases hx : x ∈ tsupport g
      · rw [show b' x = b x from (hGerm x hx).eq_of_nhds]
      · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := O) (f := fun x => g x • diff x)
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hgO h)),zero_smul]),hEq]
    have hbL : MemLp b' 2 μ := hb'.continuous.memLp_of_hasCompactSupport hb'C
    have hgL : MemLp g 2 μ := hg.continuous.memLp_of_hasCompactSupport hgC
    have hInt : Integrable (fun x => g x • (a x - b' x)) μ :=
      memLp_one_iff_integrable.mp (hgL.smul (ha.sub hbL))
    apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hInt
    intro z
    let v (x : E4) := g x • z
    have hvSub : tsupport v ⊆ tsupport g := tsupport_smul_subset_left g (fun _ => z)
    have hv : Test O v := ⟨hg.smul contDiff_const,hgC.of_isClosed_subset (isClosed_tsupport _) hvSub,
      hvSub.trans hgO⟩
    have hPair' : pair μ a v = pair μ b' v :=
      (hPair v hv).trans (pair_congr_support μ (fun x hx => (hGerm x (hvSub hx)).eq_of_nhds.symm))
    have hvL : MemLp v 2 μ := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
    calc
      (∫ x, inner ℝ z (g x • (a x - b' x)) ∂μ) =
          ∫ x, (inner ℝ (a x) (v x) - inner ℝ (b' x) (v x)) ∂μ := by
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        dsimp only
        rw [real_inner_comm (g x • (a x - b' x)) z]
        simp only [v,real_inner_smul_left,real_inner_smul_right,inner_sub_left,mul_sub]
      _ = 0 := by
        rw [integral_sub (pair_integrable ha hvL) (pair_integrable hbL hvL)]
        change pair μ a v - pair μ b' v = 0
        exact sub_eq_zero.mpr hPair'
  have hAe := (ae_restrict_iff' hO.measurableSet).mpr
    (hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc hSeparate)
  exact hAe.mono fun x hx => sub_eq_zero.mp (show a x - b x = 0 from hx)

end Pairings

run_cmd recordBoundary "SAME_LOCAL_L1_CLASSICAL_FIELDS_SEPARATED_BY_COMPACT_TESTS"
set_option linter.unusedTactic false in
theorem the_same_ordered_weak_jets_agree_with_every_classical_derivative_on_the_open_regular_part :
∀ r : ℕ,
  let E := EuclideanSpace ℝ (Fin 4);
  let F := fun r : ℕ => EuclideanSpace ℝ (Fin r);
  let vol := (volume : Measure E);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (r : ℕ) (v : E → F r) (i : Fin 4) x => fderiv ℝ v x (dir i);
  let Test := fun (r : ℕ) (O : Set E) (v : E → F r) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let W := fun (r : ℕ) (O : Set E) (m : ℕ) (jets : List (Fin 4) → Lp (F r) 2 (vol.restrict O)) =>
    ∀ (word : List (Fin 4)) (i : Fin 4), word.length < m → ∀ v, Test r O v →
      (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict O)) =
        -(∫ x : E, inner ℝ (jets word x) (δ r v i x) ∂(vol.restrict O));
  let iter := fun (word : List (Fin 4)) (v : E → F r) =>
    word.foldr (fun i g => δ r g i) v;
  ∀ (B O : Set E), IsOpen B → IsOpen O → O ⊆ B →
    let μ := vol.restrict B;
    let μO := vol.restrict O;
    ∀ (k : ℕ) (jets : List (Fin 4) → Lp (F r) 2 μ), W r B k jets →
    ∀ f : E → F r, ContDiffOn ℝ ∞ f O →
      (fun x : E => jets [] x) =ᵐ[μO] f →
      (∀ word, word.length ≤ k → (fun x : E => jets word x) =ᵐ[μO] iter word f) ∧
      (μ (B \ O) = 0 → ∀ word, word.length ≤ k →
        (fun x : E => jets word x) =ᵐ[μ] iter word f) := by
  intro r E F vol dir₀ δ Tst W iter B O hB hO hOB μ μO k jets hWeak f hf hZero
  have hMeasure : μO ≤ μ := Measure.restrict_mono hOB le_rfl
  have hSame (w : Word) (hw : w.length ≤ k) :
      (fun x : E => jets w x) =ᵐ[μO] WD w f := by
    induction w with
    | nil => exact hZero
    | cons i w ih =>
      have hw' : w.length < k := Nat.lt_of_succ_le hw
      have hPrev := ih hw'.le
      have hClass : ContDiffOn ℝ ∞ (WD w f) O := wd_smoothOn hO hf w
      have hClassNext : ContDiffOn ℝ ∞ (WD (i :: w) f) O := wd_smoothOn hO hf (i :: w)
      have hL2 : MemLp (fun x : E => jets (i :: w) x) 2 μO :=
        (Lp.memLp (jets (i :: w))).mono_measure hMeasure
      apply ae_eq_of_local_pairings hO hL2 hClassNext
      intro v hv
      have hWeak₀ := hWeak w i hw' v ⟨hv.1,hv.2.1,hv.2.2.trans hOB⟩
      change pair μ (fun x => jets (i :: w) x) v = -pair μ (fun x => jets w x) (D i v) at hWeak₀
      rw [pair_restrict hOB hv.2.2, pair_restrict hOB (test_derivative hv i).2.2,
        pair_congr_ae hPrev] at hWeak₀
      exact hWeak₀.trans (local_ibp hO hClass hv i).symm
  refine ⟨hSame,?_⟩
  run_tac liftM (recordBoundary "ACTUAL_ORDERED_DERIVATIVES_ON_THE_SAME_OPEN_PART")
  intro hNull w hw
  have hOnB : ∀ᵐ x ∂μ, x ∈ B := ae_restrict_mem hB.measurableSet
  have hOutside : ∀ᵐ x ∂μ, x ∉ (B \ O) := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hNull
  have hOnO : ∀ᵐ x ∂μ, x ∈ O := by
    filter_upwards [hOnB,hOutside] with x hx hnot
    by_contra hn
    exact hnot ⟨hx,hn⟩
  have hEq : μO = μ := by
    calc
      μO = μ.restrict O := (Measure.restrict_restrict_of_subset hOB).symm
      _ = μ := Measure.restrict_eq_self_of_ae_mem hOnO
  exact (congrArg (fun m : Measure E => (fun x : E => jets w x) =ᵐ[m] WD w f) hEq).mp (hSame w hw)

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_ordered_weak_jets_agree_with_every_classical_derivative_on_the_open_regular_part

end KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsAgreeWithTheSameSmoothOffAxisDerivatives
