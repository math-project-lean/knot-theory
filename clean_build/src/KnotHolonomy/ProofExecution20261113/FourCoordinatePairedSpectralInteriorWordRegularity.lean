import KnotHolonomy.ProofExecution20261113.FourCoordinatePairedCompactWeakDiracWordEstimate
import KnotHolonomy.ProofExecution20261113.FourCoordinatePairedSpectralCutoffForcing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter Function
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace
open scoped BoundedContinuousFunction NNReal Pointwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePairedSpectralInteriorWordRegularity


private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Operator := Coordinates →L[ℂ] Coordinates
private abbrev Field := E4 → Coordinates
private abbrev Word := List (Fin 4)
private abbrev volume4 : Measure E4 := volume

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B587:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c41d56cf0dbe_B587_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B587" then
    IO.FS.withFile "B587_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev cutoff (u : Field) (chi : E4 → ℝ) : Field :=
  fun x => chi x • u x

private abbrev Controlled (K : Set E4) (u : Field) (M : ℝ) : Prop :=
  ∃ h : MemLp u 2 volume4, Function.support u ⊆ K ∧ ‖h.toLp u‖ ≤ M

private theorem actual_cutoff_norm {U : Set E4} (hU : MeasurableSet U)
    (chi : E4 → ℝ) (hChi : Continuous chi) (hChiC : HasCompactSupport chi)
    (hChiU : tsupport chi ⊆ U) {C₀ L : ℝ} (hChiNorm : ∀ x, ‖chi x‖ ≤ C₀)
    (u : Field) (hu : MemLp u 2 (volume4.restrict U)) (huL : ‖hu.toLp u‖ ≤ L) :
    Controlled (tsupport chi) (cutoff u chi) (C₀ * L) := by
  let w : Field := U.indicator u
  have hw : MemLp w 2 volume4 := (memLp_indicator_iff_restrict hU).2 hu
  have hNorm : ‖hw.toLp w‖ = ‖hu.toLp u‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact congrArg ENNReal.toReal (eLpNorm_indicator_eq_eLpNorm_restrict hU)
  let v := cutoff u chi
  have hChiTop : MemLp chi ⊤ volume4 := hChi.memLp_top_of_hasCompactSupport hChiC volume4
  have hChiZero (x : E4) (hx : x ∉ tsupport chi) : chi x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have hCut : (fun x => chi x • w x) = v := by
    funext x
    by_cases hx : x ∈ U
    · simp only [w, v, cutoff, indicator_of_mem hx]
    · have hZero := hChiZero x (fun hK => hx (hChiU hK))
      simp only [v, cutoff, hZero, zero_smul]
  have hv : MemLp v 2 volume4 := by
    rw [← hCut]
    exact hChiTop.smul hw
  refine ⟨hv, ?_, ?_⟩
  · intro x hx
    by_contra hOut
    exact hx (by simp only [cutoff, hChiZero x hOut, zero_smul])
  · have hvNorm : ‖hv.toLp v‖ ≤ C₀ * ‖hw.toLp w‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hv.coeFn_toLp, hw.coeFn_toLp] with x hvx hwx
      rw [hvx, hwx, ← congrFun hCut x, norm_smul]
      exact mul_le_mul_of_nonneg_right (hChiNorm x) (norm_nonneg _)
    rw [hNorm] at hvNorm
    have hC₀ : 0 ≤ C₀ := (norm_nonneg (chi 0)).trans (hChiNorm 0)
    exact hvNorm.trans (mul_le_mul_of_nonneg_left huL hC₀)

run_cmd recordBoundary "RESTRICTED_NORM_AND_BASE_CUTOFF_READY"

private theorem larger_cutoff {c : E4} {R : ℝ} (hR : 0 < R) {K : Set E4}
    (hK : IsCompact K) (hKU : K ⊆ Metric.ball c R) :
    ∃ η : E4 → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Metric.ball c R ∧ ∀ x ∈ K, η x = 1 := by
  let S := insert c K
  have hS : IsCompact S := hK.insert c
  have hnS : S.Nonempty := ⟨c, Set.mem_insert c K⟩
  have hSU : S ⊆ Metric.ball c R :=
    Set.insert_subset_iff.mpr ⟨Metric.mem_ball_self hR, hKU⟩
  obtain ⟨q, hq, hmax⟩ := hS.exists_isMaxOn hnS
    ((continuous_id.dist continuous_const).continuousOn : ContinuousOn (fun x : E4 => dist x c) S)
  have hqR : dist q c < R := Metric.mem_ball.mp (hSU hq)
  let first := (dist q c + R) / 2
  let second := (first + R) / 2
  have hf0 : 0 < first := by dsimp only [first]; linarith [dist_nonneg (x := q) (y := c)]
  have hqf : dist q c < first := by dsimp only [first]; linarith
  have hfr : first < R := by dsimp only [first]; linarith
  have hfs : first < second := by dsimp only [second]; linarith
  have hsr : second < R := by dsimp only [second]; linarith
  let b : ContDiffBump c := ⟨first, second, hf0, hfs⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, ?_⟩
  · rw [b.tsupport_eq]
    intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt hsr)
  · intro x hx
    apply b.one_of_mem_closedBall
    have hxq : dist x c ≤ dist q c := isMaxOn_iff.mp hmax x (Set.mem_insert_of_mem c hx)
    exact Metric.mem_closedBall.mpr (hxq.trans hqf.le)

run_cmd recordBoundary "LARGER_SAME_BALL_PLATEAU_READY"

set_option linter.unusedTactic false in
theorem original_local_paired_spectral_cutoff_has_all_words_and_polynomial_l2_bound :
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    let F := C →L[ℂ] C;
    let μ : Measure E4 := volume;
    let d := fun (u : E4 → C) (i : Fin 4) (x : E4) => fderiv ℝ u x (basis i);
    let WD := fun (i : Fin 4) (u v : E4 → C) =>
      ∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x : E4 => inner ℂ (φ x) (v x)) μ ∧
        Integrable (fun x : E4 => inner ℂ (d φ i x) (u x)) μ ∧
        (∫ x : E4, inner ℂ (φ x) (v x) ∂μ) = -(∫ x : E4, inner ℂ (d φ i x) (u x) ∂μ);
    let adj := fun (A : Fin 4 → E4 → F) (B : E4 → F) (φ : E4 → C) (x : E4) =>
      -(∑ i : Fin 4, d (fun y : E4 => (A i y).adjoint (φ y)) i x) + (B x).adjoint (φ x);
    let Word := List (Fin 4);
    let Field := E4 → C;
    let LocalEqn := fun (U : Set E4) (A : Fin 4 → E4 → F) (B : E4 → F) (u f : Field) =>
      ∀ phi : Field, ContDiff ℝ ∞ phi → HasCompactSupport phi → tsupport phi ⊆ U →
        Integrable (fun x : E4 => inner ℂ (phi x) (f x)) μ ∧
        Integrable (fun x : E4 => inner ℂ (adj A B phi x) (u x)) μ ∧
        (∫ x : E4, inner ℂ (phi x) (f x) ∂μ) =
          ∫ x : E4, inner ℂ (adj A B phi x) (u x) ∂μ;
    ∀ (c : E4) (R : ℝ), 0 < R →
    let U := Metric.ball c R;
    ∀ (A : Bool → Fin 4 → E4 → F) (B : Bool → E4 → F),
      (∀ (s : Bool) (i : Fin 4), ContDiff ℝ ∞ (A s i) ∧ HasCompactSupport (A s i)) →
      (∀ s : Bool, ContDiff ℝ ∞ (B s) ∧ HasCompactSupport (B s)) →
      ∀ (A₀ : Bool → Fin 4 → F) (ellipticity M : ℝ),
        0 < ellipticity → 0 ≤ M →
        (∀ (s : Bool) (xi : E4) (z : C),
          ellipticity * (∑ i : Fin 4, (xi i) ^ 2) * ‖z‖ ^ 2 ≤
            ‖∑ i : Fin 4, xi i • A₀ s i z‖ ^ 2) →
        (∀ (s : Bool) (x : E4), x ∈ U → (∑ i : Fin 4, ‖A s i x - A₀ s i‖ ^ 2) ≤ ellipticity / 4) →
        (∀ (s : Bool) (x : E4), x ∈ U → ‖B s x‖ ≤ M) →
        ∀ (chi : E4 → ℝ), ContDiff ℝ ∞ chi → HasCompactSupport chi → tsupport chi ⊆ U →
        let K := tsupport chi;
        ∀ r : ℕ, ∃ (m : ℕ) (C₀ : ℝ), 1 ≤ C₀ ∧
          ∀ (lam L : ℝ) (u : Bool → Field), 0 ≤ L →
            (∀ s : Bool, ∃ h : MemLp (u s) 2 (μ.restrict U), ‖h.toLp (u s)‖ ≤ L) →
            (∀ s : Bool, LocalEqn U (A s) (B s) (u s)
              (fun x : E4 => (lam : ℂ) • u (Bool.not s) x)) →
            ∃ W : Bool → Word → Field,
              (∀ s : Bool, W s [] = fun x : E4 => chi x • u s x) ∧
              (∀ (s : Bool) (w : Word), w.length ≤ r →
                ∃ hw : MemLp (W s w) 2 μ,
                  Function.support (W s w) ⊆ K ∧ ‖hw.toLp (W s w)‖ ≤ (C₀ * (1 + |lam|) ^ m) * L) ∧
              (∀ (s : Bool) (w : Word) (i : Fin 4), w.length < r →
                WD i (W s w) (W s (i :: w))) := by
  dsimp only
  intro c R hR A B hA hB A₀ ellipticity M hEll hM hSymbol hSmall hLower chi hChi hChiC hChiU r
  revert chi
  induction r with
  | zero =>
    intro chi hChi hChiC hChiU
    obtain ⟨bound, hBound⟩ := hChiC.exists_bound_of_continuous hChi.continuous
    let C₀ := max bound 1
    have hC₀ : 1 ≤ C₀ := le_max_right _ _
    have hChiNorm (x : E4) : ‖chi x‖ ≤ C₀ := (hBound x).trans (le_max_left _ _)
    refine ⟨0, C₀, hC₀, ?_⟩
    intro lam L u _hL hLp _hEq
    let W : Bool → Word → Field := fun s _ => cutoff (u s) chi
    refine ⟨W, fun _ => rfl, ?_, ?_⟩
    · intro s w _hw
      obtain ⟨hu, huL⟩ := hLp s
      simpa only [pow_zero, mul_one] using
        actual_cutoff_norm Metric.isOpen_ball.measurableSet chi hChi.continuous hChiC hChiU
          hChiNorm (u s) hu huL
    · intro s w i hw
      exact (Nat.not_lt_zero _ hw).elim
  | succ r ih =>
    intro chi hChi hChiC hChiU
    let U := Metric.ball c R
    let K := tsupport chi
    have hU : IsOpen U := Metric.isOpen_ball
    have hK : IsCompact K := hChiC
    obtain ⟨eta, hEta, hEtaC, hEtaU, hEtaOne⟩ := larger_cutoff hR hK hChiU
    obtain ⟨m, C, hC, hAtOrder⟩ := ih eta hEta hEtaC hEtaU
    run_tac do
      liftM (recordBoundary "INDUCTION_ON_LARGER_CUTOFF_READY")
    obtain ⟨Ccut, hCcut, hForcing⟩ :=
      FourCoordinatePairedSpectralCutoffForcing.original_paired_weak_spectral_cutoff_has_quantitative_commutator_words
        U A B (fun s i => (hA s i).1) (fun s => (hB s).1)
        chi eta hChi hChiC hChiU hEtaOne r
    obtain ⟨Cell, hCell, hUpgrade⟩ :=
      FourCoordinatePairedCompactWeakDiracWordEstimate.original_paired_compact_weak_dirac_words_have_uniform_spectral_bounds
        A B hA hB U hU A₀ ellipticity M hEll hM hSymbol hSmall hLower K hK hChiU r
    let C₀ := Cell * (Ccut * C)
    have hC₀ : 1 ≤ C₀ :=
      one_le_mul_of_one_le_of_one_le hCell (one_le_mul_of_one_le_of_one_le hCcut hC)
    refine ⟨m + (r + 1), C₀, hC₀, ?_⟩
    intro lam L u hL hLp hEq
    obtain ⟨W, hWzero, hWbound, hWdiff⟩ := hAtOrder lam L u hL hLp hEq
    let oldBound := (C * (1 + |lam|) ^ m) * L
    let forcingBound := Ccut * oldBound
    have hWeight : 0 ≤ 1 + |lam| := by positivity
    have hOld : 0 ≤ oldBound :=
      mul_nonneg (mul_nonneg (zero_le_one.trans hC) (pow_nonneg hWeight _)) hL
    have hForcingBound : 0 ≤ forcingBound := mul_nonneg (zero_le_one.trans hCcut) hOld
    have hLocal (s : Bool) (S : Set E4) (_hS : IsCompact S) (hSU : S ⊆ U) :
        MemLp (u s) 2 (volume4.restrict S) :=
      MemLp.mono_measure (volume4.restrict_mono_set hSU) (hLp s).choose
    have hOldWords (s : Bool) (w : Word) (hw : w.length ≤ r) :
        ∃ h : MemLp (W s w) 2 volume4, ‖h.toLp (W s w)‖ ≤ oldBound := by
      obtain ⟨h, _, hBound⟩ := hWbound s w hw
      exact ⟨h, hBound⟩
    obtain ⟨Fword, _hFzero, hVbound, hFbound, hFdiff, hVEq⟩ :=
      hForcing lam oldBound u W hOld hLocal hEq hWzero hOldWords hWdiff
    run_tac do
      liftM (recordBoundary "ACTUAL_B585_FORCING_AND_EQUATIONS_READY")
    let v : Bool → Field := fun s => cutoff (u s) chi
    obtain ⟨Vword, hVzero, hVwordBound, hVwordDiff⟩ :=
      hUpgrade lam forcingBound v Fword hForcingBound hVbound hFbound hFdiff hVEq
    run_tac do
      liftM (recordBoundary "ACTUAL_B584_NEXT_ORDER_READY")
    have hScale : (Cell * (1 + |lam|) ^ (r + 1)) * forcingBound =
        (C₀ * (1 + |lam|) ^ (m + (r + 1))) * L := by
      dsimp only [forcingBound, oldBound, C₀]
      rw [pow_add (1 + |lam|) m (r + 1)]
      ring
    refine ⟨Vword, hVzero, ?_, ?_⟩
    · intro s w hw
      obtain ⟨hv, hVS, hVN⟩ := hVwordBound s w hw
      exact ⟨hv, hVS, hVN.trans_eq hScale⟩
    · intro s w i hw
      exact hVwordDiff s w i (Nat.le_of_lt_succ hw)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePairedSpectralInteriorWordRegularity
