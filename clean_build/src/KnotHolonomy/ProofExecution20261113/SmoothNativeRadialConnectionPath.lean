import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1600000

namespace KnotHolonomy.ProofExecution20261113.SmoothNativeRadialConnectionPath

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B647:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_163ba61608f2_B647_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B647" then
    IO.FS.withFile "B647_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Time := Set.Icc (0 : ℝ) 1

private theorem tube_variation {E F : Type}
    [NormedAddCommGroup E] [ProperSpace E] [PseudoMetricSpace F]
    {O : Set E} {W : Set (ℝ × E)} {f : ℝ × E → F}
    (hO : IsOpen O) (hOW : Time ×ˢ O ⊆ W) (hf : ContinuousOn f W)
    {x : E} (hx : x ∈ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, Metric.ball x r ⊆ O ∧
      ∀ y ∈ Metric.ball x r, ∀ s : Time, dist (f ((s : ℝ), y)) (f ((s : ℝ), x)) < ε := by
  obtain ⟨R, hR, hRO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hx)
  let K : Set (ℝ × E) := Time ×ˢ Metric.closedBall x (R / 2)
  have hhalf : 0 < R / 2 := half_pos hR
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x (R / 2))
  have hClosed : Metric.closedBall x (R / 2) ⊆ O :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRO
  have hKW : K ⊆ W := fun _ hz => hOW ⟨hz.1, hClosed hz.2⟩
  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous (hf.mono hKW)) ε hε
  have hsub : Metric.ball x (min (R / 2) δ) ⊆ Metric.closedBall x (R / 2) :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans Metric.ball_subset_closedBall
  refine ⟨min (R / 2) δ, lt_min hhalf hδ, hsub.trans hClosed, ?_⟩
  intro y hy s
  have hdist : dist ((s : ℝ), y) ((s : ℝ), x) < δ := by
    rw [Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨hδ, lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)⟩
  exact hmod _ ⟨s.property, hsub hy⟩ _ ⟨s.property, Metric.mem_closedBall_self hhalf.le⟩ hdist

private def curryOn {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {O : Set E} {W : Set (ℝ × E)} (f : ℝ × E → F)
    (hOW : Time ×ˢ O ⊆ W) (hf : ContinuousOn f W) (z : E) : C(Time, F) := by
  classical
  exact if hz : z ∈ O then
      ⟨fun s => f ((s : ℝ), z), hf.comp_continuous
        (continuous_subtype_val.prodMk continuous_const) (fun s => hOW ⟨s.property, hz⟩)⟩
    else 0

private theorem curryOn_apply {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {O : Set E} {W : Set (ℝ × E)} (f : ℝ × E → F)
    (hOW : Time ×ˢ O ⊆ W) (hf : ContinuousOn f W)
    {z : E} (hz : z ∈ O) (s : Time) :
    curryOn f hOW hf z s = f ((s : ℝ), z) := by
  simp [curryOn, hz]

private theorem curryOn_continuousOn {E F : Type}
    [NormedAddCommGroup E] [ProperSpace E] [NormedAddCommGroup F]
    {O : Set E} {W : Set (ℝ × E)} (f : ℝ × E → F)
    (hO : IsOpen O) (hOW : Time ×ˢ O ⊆ W) (hf : ContinuousOn f W) :
    ContinuousOn (curryOn f hOW hf) O := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨r, hr, hsub, hsmall⟩ := tube_variation hO hOW hf hx (half_pos hε)
  refine ⟨r, hr, ?_⟩
  intro y hy
  have hball : y ∈ Metric.ball x r := Metric.mem_ball.mpr hy
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (ContinuousMap.norm_le _ (half_pos hε).le).2
  intro s
  rw [ContinuousMap.sub_apply, curryOn_apply f hOW hf (hsub hball), curryOn_apply f hOW hf hx]
  exact le_of_lt (by simpa only [dist_eq_norm] using hsmall y hball s)

run_cmd recordBoundary "COMPACT_TUBE_UNIFORM_CURRY_CONTINUITY"

private def applyAtTime {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : C(Time, E →L[ℝ] F)) (w : E) : C(Time, F) :=
  ⟨fun s => p s w, p.continuous.clm_apply continuous_const⟩

private theorem applyAtTime_bound {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : C(Time, E →L[ℝ] F)) (w : E) :
    ‖applyAtTime p w‖ ≤ ‖p‖ * ‖w‖ := by
  apply (ContinuousMap.norm_le (applyAtTime p w) (mul_nonneg (norm_nonneg p) (norm_nonneg w))).2
  intro s
  change ‖p s w‖ ≤ ‖p‖ * ‖w‖
  exact ((p s).le_opNorm w).trans (mul_le_mul_of_nonneg_right (p.norm_coe_le_norm s) (norm_nonneg w))

private def transposeAtTime {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : C(Time, E →L[ℝ] F)) :
    E →L[ℝ] C(Time, F) :=
  LinearMap.mkContinuous
    { toFun := applyAtTime p
      map_add' := by
        intro w v
        ext s
        exact map_add (p s) w v
      map_smul' := by
        intro a w
        ext s
        exact map_smul (p s) a w }
    ‖p‖ (applyAtTime_bound p)

private theorem transposeAtTime_bound {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : C(Time, E →L[ℝ] F)) : ‖transposeAtTime p‖ ≤ ‖p‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) (applyAtTime_bound p)

private theorem transposeAtTime_isBoundedLinearMap {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsBoundedLinearMap ℝ (fun p : C(Time, E →L[ℝ] F) => transposeAtTime p) := by
  refine ⟨⟨?_, ?_⟩, ⟨1, zero_lt_one, ?_⟩⟩
  · intro p q
    apply ContinuousLinearMap.ext
    intro w
    apply ContinuousMap.ext
    intro s
    rfl
  · intro r p
    apply ContinuousLinearMap.ext
    intro w
    apply ContinuousMap.ext
    intro s
    rfl
  · intro p
    rw [one_mul]
    exact transposeAtTime_bound p

private def transposeTimeCLM {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  (transposeAtTime_isBoundedLinearMap (E := E) (F := F)).toContinuousLinearMap

private theorem transposeTimeCLM_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : C(Time, E →L[ℝ] F)) (w : E) (s : Time) :
    transposeTimeCLM p w s = p s w := rfl

private theorem transposeTime_contDiff {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ∞ω) :
    ContDiff ℝ m (fun p : C(Time, E →L[ℝ] F) => transposeTimeCLM p) :=
  transposeAtTime_isBoundedLinearMap.contDiff

run_cmd recordBoundary "BOUNDED_COMPACT_TIME_TRANSPOSE"

private theorem curryOn_hasFDerivAt {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set E} {W : Set (ℝ × E)}
    (f : ℝ × E → F) (D : ℝ × E → E →L[ℝ] F)
    (hO : IsOpen O) (hOW : Time ×ˢ O ⊆ W)
    (hf : ContinuousOn f W) (hD : ContinuousOn D W)
    (hd : ∀ (s : Time) (y : E), y ∈ O → HasFDerivAt (fun y => f ((s : ℝ), y)) (D ((s : ℝ), y)) y)
    {x : E} (hx : x ∈ O) :
    HasFDerivAt (curryOn f hOW hf) (transposeTimeCLM (curryOn D hOW hD x)) x := by
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound (fun ε hε => ?_)
  obtain ⟨r, hr, hsub, hsmall⟩ := tube_variation hO hOW hD hx hε
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2
  intro s
  rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, curryOn_apply f hOW hf (hsub hy),
    curryOn_apply f hOW hf hx, transposeTimeCLM_apply, curryOn_apply D hOW hD hx]
  let D₀ := D ((s : ℝ), x)
  have hDsub : ∀ u ∈ Metric.ball x r,
      HasFDerivWithinAt (fun u => f ((s : ℝ), u) - D₀ u)
        (D ((s : ℝ), u) - D₀) (Metric.ball x r) u :=
    fun u hu => ((hd s u (hsub hu)).sub D₀.hasFDerivAt).hasFDerivWithinAt
  have hDnorm : ∀ u ∈ Metric.ball x r, ‖D ((s : ℝ), u) - D₀‖ ≤ ε := by
    intro u hu
    exact le_of_lt (by simpa only [dist_eq_norm, D₀] using hsmall u hu s)
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hDsub hDnorm
    (convex_ball x r) (Metric.mem_ball_self hr) hy
  calc
    ‖f ((s : ℝ), y) - f ((s : ℝ), x) - D₀ (y - x)‖ =
        ‖(f ((s : ℝ), y) - D₀ y) - (f ((s : ℝ), x) - D₀ x)‖ := by
      congr 1
      rw [map_sub]
      abel
    _ ≤ ε * ‖y - x‖ := hmv

run_cmd recordBoundary "COMPACT_TIME_SUPNORM_FRECHET_DERIVATIVE"


private def parameterDerivative {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × E → F) (q : ℝ × E) :
    E →L[ℝ] F :=
  (fderiv ℝ f q).comp (ContinuousLinearMap.inr ℝ ℝ E)

private theorem parameterDerivative_contDiffOn {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set (ℝ × E)} {f : ℝ × E → F} {m n : ℕ∞ω}
    (hW : IsOpen W) (hf : ContDiffOn ℝ n f W) (hm : m + 1 ≤ n) :
    ContDiffOn ℝ m (parameterDerivative f) W := by
  let R : ((ℝ × E) →L[ℝ] F) →L[ℝ] E →L[ℝ] F :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip (ContinuousLinearMap.inr ℝ ℝ E)
  exact R.contDiff.comp_contDiffOn (hf.fderiv_of_isOpen hW hm)

private theorem hasFDerivAt_section {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} {s : ℝ} {x : E} (hf : DifferentiableAt ℝ f (s, x)) :
    HasFDerivAt (fun y => f (s, y)) (parameterDerivative f (s, x)) x :=
  hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x)

private theorem curryOn_contDiffOn_nat {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {O : Set E} {W : Set (ℝ × E)}
    (hO : IsOpen O) (hW : IsOpen W) (hOW : Time ×ˢ O ⊆ W) :
    ∀ (k : ℕ) (F : Type), ∀ [NormedAddCommGroup F] [NormedSpace ℝ F],
      ∀ (f : ℝ × E → F) (hf : ContDiffOn ℝ (k : ℕ∞ω) f W),
        ContDiffOn ℝ (k : ℕ∞ω) (curryOn f hOW hf.continuousOn) O := by
  intro k
  induction k with
  | zero =>
      intro F _ _ f hf
      exact contDiffOn_zero.2 (curryOn_continuousOn f hO hOW hf.continuousOn)
  | succ k ih =>
      intro F _ _ f hf
      have hD : ContDiffOn ℝ (k : ℕ∞ω) (parameterDerivative f) W :=
        parameterDerivative_contDiffOn hW hf (by simp)
      have hd (s : Time) (y : E) (hy : y ∈ O) :
          HasFDerivAt (fun z => f ((s : ℝ), z)) (parameterDerivative f ((s : ℝ), y)) y :=
        hasFDerivAt_section
          ((hf.contDiffAt (hW.mem_nhds (hOW ⟨s.property, hy⟩))).differentiableAt (by simp))
      have hDeriv (x : E) (hx : x ∈ O) :=
        curryOn_hasFDerivAt f (parameterDerivative f) hO hOW hf.continuousOn hD.continuousOn hd hx
      have hSmoothD := (transposeTime_contDiff (E := E) (F := F) (k : ℕ∞ω)).comp_contDiffOn
        (ih (E →L[ℝ] F) (parameterDerivative f) hD)
      let A := curryOn f hOW hf.continuousOn
      have hSucc : ContDiffOn ℝ ((k : ℕ∞ω) + 1) A O := by
        apply (contDiffOn_succ_iff_fderiv_of_isOpen hO).2
        refine ⟨(fun x hx => (hDeriv x hx).differentiableAt.differentiableWithinAt), by simp, ?_⟩
        exact hSmoothD.congr (fun x hx => (hDeriv x hx).fderiv)
      change ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) A O
      simpa only [Nat.cast_succ] using hSucc

private theorem curryOn_smooth_and_fderiv {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set E} {W : Set (ℝ × E)} (f : ℝ × E → F)
    (hO : IsOpen O) (hW : IsOpen W) (hOW : Time ×ˢ O ⊆ W) (hf : ContDiffOn ℝ ∞ f W) :
    let A := curryOn f hOW hf.continuousOn
    ContDiffOn ℝ ∞ A O ∧ ∀ x ∈ O, ∀ w : E, ∀ s : Time,
      fderiv ℝ A x w s = parameterDerivative f ((s : ℝ), x) w := by
  intro A
  refine ⟨contDiffOn_infty.2 (fun k => curryOn_contDiffOn_nat hO hW hOW k F f (contDiffOn_infty.1 hf k)), ?_⟩
  have hD : ContDiffOn ℝ ∞ (parameterDerivative f) W :=
    parameterDerivative_contDiffOn hW hf (by simp)
  have hd (s : Time) (y : E) (hy : y ∈ O) :
      HasFDerivAt (fun z => f ((s : ℝ), z)) (parameterDerivative f ((s : ℝ), y)) y :=
    hasFDerivAt_section
      ((hf.contDiffAt (hW.mem_nhds (hOW ⟨s.property, hy⟩))).differentiableAt (by simp))
  intro x hx w s
  have hDeriv : HasFDerivAt A
      (transposeTimeCLM (curryOn (parameterDerivative f) hOW hD.continuousOn x)) x :=
    curryOn_hasFDerivAt f (parameterDerivative f) hO hOW hf.continuousOn hD.continuousOn hd hx
  rw [hDeriv.fderiv, transposeTimeCLM_apply,
    curryOn_apply (parameterDerivative f) hOW hD.continuousOn hx]

run_cmd recordBoundary "COMPACT_TIME_CURRY_IS_SMOOTH_ALL_FINITE_ORDERS"

private theorem adjoint_real_smul {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (r : ℝ) (M : H →L[ℂ] H) :
    (r • M).adjoint = r • M.adjoint := by
  rw [← algebraMap_smul ℂ r M, ← algebraMap_smul ℂ r M.adjoint]
  change ((r : ℂ) • M).adjoint = (r : ℂ) • M.adjoint
  simp only [map_smulₛₗ, Complex.conj_ofReal]

run_cmd recordBoundary "REAL_SCALAR_ADJOINT_COMPATIBILITY"

private abbrev Four := EuclideanSpace ℝ (Fin 4)
private abbrev FourPair := Four × Four

private def radialMap (q : ℝ × FourPair) : FourPair :=
  (q.1 • q.2.1, q.2.2)

private theorem radialMap_smooth : ContDiff ℝ ∞ radialMap := by
  have hs : ContDiff ℝ ∞ (Prod.fst : ℝ × FourPair → ℝ) := contDiff_fst
  have hv : ContDiff ℝ ∞ (fun q : ℝ × FourPair => q.2.1) := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℝ ∞ (fun q : ℝ × FourPair => q.2.2) := contDiff_snd.comp contDiff_snd
  exact (hs.smul hv).prodMk hy

private def radialContraction {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    (Γ : Fin 4 → FourPair → L) (q : ℝ × FourPair) : L :=
  ∑ j : Fin 4, q.2.1 j • Γ j (radialMap q)

private theorem radialContraction_smooth {L : Type}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {O : Set FourPair}
    (Γ : Fin 4 → FourPair → L) (hΓ : ∀ j, ContDiffOn ℝ ∞ (Γ j) O) :
    ContDiffOn ℝ ∞ (radialContraction Γ) (radialMap ⁻¹' O) := by
  apply ContDiffOn.sum
  intro j _
  have hv : ContDiff ℝ ∞ (fun q : ℝ × FourPair => q.2.1) := contDiff_fst.comp contDiff_snd
  have hcoord : ContDiff ℝ ∞ (fun q : ℝ × FourPair => q.2.1 j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hv
  exact hcoord.contDiffOn.smul ((hΓ j).comp radialMap_smooth.contDiffOn (fun _ h => h))

private def radialSlice (s : ℝ) : FourPair →L[ℝ] FourPair :=
  (s • ContinuousLinearMap.fst ℝ Four Four).prod (ContinuousLinearMap.snd ℝ Four Four)

private def normalCoordinate (j : Fin 4) : FourPair →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).comp (ContinuousLinearMap.fst ℝ Four Four)

private def radialDerivative {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    (Γ : Fin 4 → FourPair → L) (s : ℝ) (z : FourPair) : FourPair →L[ℝ] L :=
  ∑ j : Fin 4, (z.1 j • (fderiv ℝ (Γ j) (radialSlice s z)).comp (radialSlice s) +
    (normalCoordinate j).smulRight (Γ j (radialSlice s z)))

private theorem radialContraction_section_hasFDerivAt {L : Type}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {O : Set FourPair}
    (hO : IsOpen O) (Γ : Fin 4 → FourPair → L) (hΓ : ∀ j, ContDiffOn ℝ ∞ (Γ j) O)
    (s : ℝ) (z : FourPair) (hz : radialMap (s, z) ∈ O) :
    HasFDerivAt (fun v => radialContraction Γ (s, v)) (radialDerivative Γ s z) z := by
  have hTerm (j : Fin 4) : HasFDerivAt
      (fun y : FourPair => y.1 j • Γ j (radialSlice s y))
      (z.1 j • (fderiv ℝ (Γ j) (radialSlice s z)).comp (radialSlice s) +
        (normalCoordinate j).smulRight (Γ j (radialSlice s z))) z := by
    have hγDiff : DifferentiableAt ℝ (Γ j) (radialSlice s z) :=
      ((hΓ j).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    exact (normalCoordinate j).hasFDerivAt.fun_smul
      (hγDiff.hasFDerivAt.comp z (radialSlice s).hasFDerivAt)
  exact HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hTerm j)

private theorem radialContraction_parameterDerivative {L : Type}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {O : Set FourPair}
    (hO : IsOpen O) (Γ : Fin 4 → FourPair → L) (hΓ : ∀ j, ContDiffOn ℝ ∞ (Γ j) O)
    (s : ℝ) (z w : FourPair) (hz : radialMap (s, z) ∈ O) :
    parameterDerivative (radialContraction Γ) (s, z) w =
      ∑ j : Fin 4, (w.1 j • Γ j (s • z.1, z.2) +
        z.1 j • (fderiv ℝ (Γ j) (s • z.1, z.2)) (s • w.1, w.2)) := by
  have hF : DifferentiableAt ℝ (radialContraction Γ) (s, z) :=
    ((radialContraction_smooth Γ hΓ).contDiffAt
      ((hO.preimage radialMap_smooth.continuous).mem_nhds (show (s, z) ∈ radialMap ⁻¹' O from hz))).differentiableAt
      (by simp)
  have hd : parameterDerivative (radialContraction Γ) (s, z) = radialDerivative Γ s z :=
    (hasFDerivAt_section hF).fderiv.symm.trans
      (radialContraction_section_hasFDerivAt hO Γ hΓ s z hz).fderiv
  rw [hd, radialDerivative, sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change z.1 j • (fderiv ℝ (Γ j) (s • z.1, z.2)) (s • w.1, w.2) +
    w.1 j • Γ j (s • z.1, z.2) =
      w.1 j • Γ j (s • z.1, z.2) +
        z.1 j • (fderiv ℝ (Γ j) (s • z.1, z.2)) (s • w.1, w.2)
  exact add_comm _ _

run_cmd recordBoundary "FIXED_FOUR_DIRECTION_CHAIN_AND_PRODUCT_RULE"

set_option linter.unusedTactic false in
theorem native_radial_contraction_is_a_smooth_compact_time_path :
    let E4 := EuclideanSpace ℝ (Fin 4)
    let Z := E4 × E4
    ∀ (n : ℕ), 0 < n →
    let H := EuclideanSpace ℂ (Fin n)
    let L := H →L[ℂ] H
    let I := Set.Icc (0 : ℝ) 1
    let Path := ContinuousMap I L
    ∀ (ρ : ℝ), 0 < ρ →
    ∀ (Y : Set E4), IsOpen Y →
    let Ω := (Metric.ball (0 : E4) ρ) ×ˢ Y
    ∀ (Γ : Fin 4 → Z → L), (∀ j, ContDiffOn ℝ ∞ (Γ j) Ω) →
    ∃ A : Z → Path,
      ContDiffOn ℝ ∞ A Ω ∧
      (∀ (z : Z), z ∈ Ω → ∀ s : I,
        A z s = ∑ j : Fin 4, z.1 j • Γ j ((s : ℝ) • z.1, z.2)) ∧
      (∀ (z : Z), z ∈ Ω → ∀ (w : Z) (s : I),
        (fderiv ℝ A z w) s =
          ∑ j : Fin 4, (w.1 j • Γ j ((s : ℝ) • z.1, z.2) +
            z.1 j • (fderiv ℝ (Γ j) ((s : ℝ) • z.1, z.2)) ((s : ℝ) • w.1, w.2))) ∧
      ((∀ j z, z ∈ Ω → (Γ j z).adjoint = -(Γ j z)) →
        ∀ z ∈ Ω, ∀ s : I, (A z s).adjoint = -(A z s)) := by
  intro E4 Z n _hn H L I Path ρ _hρ Y hY Ω Γ hΓ
  have hΩ : IsOpen Ω := Metric.isOpen_ball.prod hY
  let W : Set (ℝ × Z) := radialMap ⁻¹' Ω
  have hW : IsOpen W := hΩ.preimage radialMap_smooth.continuous
  have hRayIn (s : I) (z : Z) (hz : z ∈ Ω) : radialMap ((s : ℝ), z) ∈ Ω := by
    have hz₁ : ‖z.1‖ < ρ := by simpa only [Metric.mem_ball, dist_zero_right] using hz.1
    have hsz : ‖(s : ℝ) • z.1‖ ≤ ‖z.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg s.property.1]
      exact mul_le_of_le_one_left (norm_nonneg _) s.property.2
    change ((s : ℝ) • z.1, z.2) ∈ Ω
    have hfirst : (s : ℝ) • z.1 ∈ Metric.ball (0 : E4) ρ :=
      Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hsz.trans_lt hz₁)
    exact ⟨hfirst, hz.2⟩
  have hOW : Time ×ˢ Ω ⊆ W := fun z hz => hRayIn (⟨z.1, hz.1⟩ : I) z.2 hz.2
  let F : ℝ × Z → L := radialContraction Γ
  have hF : ContDiffOn ℝ ∞ F W := radialContraction_smooth Γ hΓ
  let A : Z → Path := curryOn F hOW hF.continuousOn
  have hJoint := curryOn_smooth_and_fderiv F hΩ hW hOW hF
  have hA (z : Z) (hz : z ∈ Ω) (s : I) :
      A z s = ∑ j : Fin 4, z.1 j • Γ j ((s : ℝ) • z.1, z.2) :=
    curryOn_apply F hOW hF.continuousOn hz s
  run_tac do liftM (recordBoundary "ORIGINAL_FOUR_COEFFICIENT_COMPACT_TIME_PATH")
  refine ⟨A, hJoint.1, hA, ?_, ?_⟩
  · intro z hz w s
    calc
      fderiv ℝ A z w s = parameterDerivative F ((s : ℝ), z) w := hJoint.2 z hz w s
      _ = _ := radialContraction_parameterDerivative hΩ Γ hΓ s z w (hRayIn s z hz)
  · intro hSkew z hz s
    have hzRadial : ((s : ℝ) • z.1, z.2) ∈ Ω := hRayIn s z hz
    rw [hA z hz s, map_sum]
    calc
      _ = ∑ j : Fin 4, -(z.1 j • Γ j ((s : ℝ) • z.1, z.2)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [adjoint_real_smul, hSkew j _ hzRadial, smul_neg]
      _ = _ := Finset.sum_neg_distrib _

run_cmd recordBoundary "EXACT_RADIAL_VALUE_DERIVATIVE_AND_ADJOINT"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SmoothNativeRadialConnectionPath
