import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactSpectralSmoothL2Bound
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace BoundedContinuousFunction NNReal Pointwise FourierTransform

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000


private def b620Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B620:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b5e3fd70ce48_B620_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B620" then
    IO.FS.withFile "B620_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b620Boundary "BEGIN"

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCompactSpectralDerivativeBounds

private abbrev Fiber := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Field := E4 → Fiber

private abbrev direction (u : Field) (i : Fin 4) (x : E4) : Fiber :=
  fderiv ℝ u x (basis i)

private abbrev weak (i : Fin 4) (u v : Field) : Prop :=
  ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x => inner ℂ (φ x) (v x)) volume ∧
    Integrable (fun x => inner ℂ (direction φ i x) (u x)) volume ∧
    (∫ x, inner ℂ (φ x) (v x) ∂volume) =
      -(∫ x, inner ℂ (direction φ i x) (u x) ∂volume)

private def hermitianReal : Fiber →L[ℝ] Fiber →L[ℝ] ℂ :=
  (LinearMap.mk₂ ℝ (fun a b : Fiber => inner ℂ a b)
    (fun a a' b => inner_add_left a a' b)
    (fun t a b => inner_smul_left_eq_smul (𝕜 := ℂ) a b t)
    (fun a b b' => inner_add_right a b b')
    (fun t a b => inner_smul_right_eq_smul (𝕜 := ℂ) a b t)).mkContinuous₂ 1
      (fun a b => by simpa only [LinearMap.mk₂_apply, one_mul] using norm_inner_le_norm a b)

private theorem hermitianReal_value (a b : Fiber) : hermitianReal a b = inner ℂ a b := rfl

private theorem direction_smooth (i : Fin 4) {u : Field} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (direction u i) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem compact_inner_left {φ : Field} (hφ : HasCompactSupport φ) (u : Field) :
    HasCompactSupport (fun x => inner ℂ (φ x) (u x)) := by
  apply hφ.mono'
  intro x hx
  by_contra h
  exact hx (by simp [image_eq_zero_of_notMem_tsupport h])

private theorem classical_weak (i : Fin 4) {u : Field} (hu : ContDiff ℝ ∞ u) :
    weak i u (direction u i) := by
  intro φ hφ hφc
  have hφd := direction_smooth i hφ
  have hud := direction_smooth i hu
  have h₁ : Integrable (fun x => inner ℂ (direction φ i x) (u x)) volume :=
    (hφd.continuous.inner hu.continuous).integrable_of_hasCompactSupport
      (compact_inner_left (hφc.fderiv_apply ℝ (basis i)) u)
  have h₂ : Integrable (fun x => inner ℂ (φ x) (direction u i x)) volume :=
    (hφ.continuous.inner hud.continuous).integrable_of_hasCompactSupport
      (compact_inner_left hφc (direction u i))
  have h₃ : Integrable (fun x => inner ℂ (φ x) (u x)) volume :=
    (hφ.continuous.inner hu.continuous).integrable_of_hasCompactSupport
      (compact_inner_left hφc u)
  refine ⟨h₂, h₁, ?_⟩
  simp_rw [← hermitianReal_value] at h₁ h₂ h₃ ⊢
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := volume) (f := φ) (g := u) (v := basis i) (B := hermitianReal)
    h₁ h₂ h₃ (fun x _ => hφ.differentiable (by simp) x)
    (fun x _ => hu.differentiable (by simp) x)

run_cmd b620Boundary "CLASSICAL_HERMITIAN_INTEGRATION_BY_PARTS"

private theorem weak_eq_classical (i : Fin 4) {u uWeak vWeak : Field}
    (hu : ContDiff ℝ ∞ u) (hCurrent : u =ᵐ[volume] uWeak)
    (hMem : MemLp vWeak 2 volume) (hWeak : weak i uWeak vWeak) :
    direction u i =ᵐ[volume] vWeak := by
  have huLoc : LocallyIntegrable (direction u i) volume :=
    (direction_smooth i hu).continuous.locallyIntegrable
  have hvLoc : LocallyIntegrable vWeak volume := hMem.locallyIntegrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq huLoc hvLoc
  intro ψ hψ hψc
  let A : Fiber := ∫ x, ψ x • direction u i x ∂volume
  let B : Fiber := ∫ x, ψ x • vWeak x ∂volume
  have hA : Integrable (fun x => ψ x • direction u i x) volume :=
    huLoc.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
  have hB : Integrable (fun x => ψ x • vWeak x) volume :=
    hvLoc.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
  have hPair (z : Fiber) : inner ℂ z A = inner ℂ z B := by
    let φ : Field := fun x => ψ x • z
    have hφ : ContDiff ℝ ∞ φ := hψ.smul contDiff_const
    have hφc : HasCompactSupport φ := hψc.smul_right
    let T : Fiber →L[ℝ] ℂ := (innerSL ℂ z).restrictScalars ℝ
    have hT (x : E4) (a : Fiber) : T (ψ x • a) = inner ℂ (φ x) a := by
      change inner ℂ z (ψ x • a) = inner ℂ (ψ x • z) a
      rw [inner_smul_right_eq_smul, inner_smul_left_eq_smul]
    change T A = T B
    dsimp only [A, B]
    rw [← T.integral_comp_comm hA, ← T.integral_comp_comm hB]
    simp_rw [hT]
    rw [(classical_weak i hu φ hφ hφc).2.2, (hWeak φ hφ hφc).2.2]
    have hEq : (∫ x, inner ℂ (direction φ i x) (u x) ∂volume) =
        ∫ x, inner ℂ (direction φ i x) (uWeak x) ∂volume := by
      apply integral_congr_ae
      filter_upwards [hCurrent] with x hx
      rw [hx]
    rw [hEq]
  change A = B
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right]
  exact sub_eq_zero.mpr (hPair (A - B))

run_cmd b620Boundary "ORIGINAL_WEAK_AND_CLASSICAL_DERIVATIVES_AGREE"

set_option linter.unusedTactic false in
theorem same_compact_inverse_fourier_representative_recovers_and_bounds_every_finite_derivative :
let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let μ : Measure E4 := volume;
  let d := fun (u : E4 → C) (i : Fin 4) (x : E4) => fderiv ℝ u x (basis i);
  let WD := fun (i : Fin 4) (u v : E4 → C) =>
    ∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x : E4 => inner ℂ (φ x) (v x)) μ ∧
      Integrable (fun x : E4 => inner ℂ (d φ i x) (u x)) μ ∧
      (∫ x : E4, inner ℂ (φ x) (v x) ∂μ) = -(∫ x : E4, inner ℂ (d φ i x) (u x) ∂μ);
  let Word := List (Fin 4);
  let Field := E4 → C;
  ∀ (K : Set E4), IsCompact K →
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ (r : ℕ) (L : ℝ) (v : Field), 0 ≤ L →
        (∀ n : ℕ, ∃ W : Word → Field,
          W [] = v ∧
          (∀ w : Word, w.length ≤ n → MemLp (W w) 2 μ ∧ Function.support (W w) ⊆ K) ∧
          (∀ (w : Word) (i : Fin 4), w.length < n → WD i (W w) (W (i :: w)))) →
        ∀ W : Word → Field,
          W [] = v →
          (∀ w : Word, w.length ≤ r + 6 →
            ∃ hw : MemLp (W w) 2 μ, Function.support (W w) ⊆ K ∧ ‖hw.toLp (W w)‖ ≤ L) →
          (∀ (w : Word) (i : Fin 4), w.length < r + 6 → WD i (W w) (W (i :: w))) →
          let f := 𝓕⁻ (𝓕 v);
          let der := fun w : Word => List.foldr (fun i g => d g i) f w;
          ContDiff ℝ ∞ f ∧ f =ᵐ[μ] v ∧ Function.support f ⊆ K ∧
          (∀ w : Word, w.length ≤ r + 6 → der w =ᵐ[μ] W w) ∧
          (∀ w : Word, w.length ≤ r →
            ContDiff ℝ ∞ (der w) ∧ Function.support (der w) ⊆ K ∧
            ∀ x : E4, ‖der w x‖ ≤ C₀ * L)
 := by
  intro C μ d WD Word Field K hK
  obtain ⟨C₀, hC₀, hFourier⟩ :=
    FourCoordinateCompactSpectralSmoothL2Bound.same_compact_inverse_fourier_representative_is_bounded_by_actual_l2_words K hK
  refine ⟨C₀, hC₀, ?_⟩
  intro r L v hL hAll W hRoot hBounds hWeak f der
  have hSix : 6 ≤ r + 6 := by omega
  obtain ⟨hf, hfAE, hfK, _⟩ := hFourier L v hL hAll
    ⟨W, hRoot, fun w hw => hBounds w (hw.trans hSix),
      fun w i hw => hWeak w i (hw.trans_le hSix)⟩
  run_tac do liftM (b620Boundary "ACTUAL_BASE_INVERSE_FOURIER_REPRESENTATIVE")
  have hSmooth (w : Word) : ContDiff ℝ ∞ (der w) := by
    induction w with
    | nil => exact hf
    | cons i w ih => exact direction_smooth i ih
  have hTSupp (w : Word) : tsupport (der w) ⊆ K := by
    induction w with
    | nil => exact closure_minimal hfK hK.isClosed
    | cons i w ih =>
        exact (tsupport_fderiv_apply_subset ℝ (f := der w) (basis i)).trans ih
  have hSupp (w : Word) : Function.support (der w) ⊆ K :=
    (subset_tsupport (der w)).trans (hTSupp w)
  have hMem (w : Word) : MemLp (der w) 2 μ :=
    (hSmooth w).continuous.memLp_of_hasCompactSupport
      (hK.of_isClosed_subset (isClosed_tsupport (der w)) (hTSupp w))
  have hAE (w : Word) : w.length ≤ r + 6 → der w =ᵐ[μ] W w := by
    induction w with
    | nil =>
        intro _
        change f =ᵐ[μ] W []
        rw [hRoot]
        exact hfAE
    | cons i w ih =>
        intro hw
        have hShort : w.length < r + 6 := Nat.lt_of_succ_le hw
        obtain ⟨hLp, _, _⟩ := hBounds (i :: w) hw
        exact weak_eq_classical i (hSmooth w) (ih hShort.le) hLp (hWeak w i hShort)
  run_tac do liftM (b620Boundary "ACTUAL_WEAK_TABLE_RECOVERED")
  refine ⟨hf, hfAE, hfK, hAE, ?_⟩
  intro w hw
  refine ⟨hSmooth w, hSupp w, ?_⟩
  let shifted : Word → Field := fun a => der (a ++ w)
  have shiftedAll (n : ℕ) :
      ∃ U : Word → Field, U [] = der w ∧
        (∀ a : Word, a.length ≤ n → MemLp (U a) 2 μ ∧ Function.support (U a) ⊆ K) ∧
        (∀ (a : Word) (i : Fin 4), a.length < n → WD i (U a) (U (i :: a))) :=
    ⟨shifted, rfl, fun a _ => ⟨hMem (a ++ w), hSupp (a ++ w)⟩,
      fun a i _ => classical_weak i (hSmooth (a ++ w))⟩
  have shiftedBound (a : Word) (ha : a.length ≤ 6) :
      ∃ hLpa : MemLp (shifted a) 2 μ, Function.support (shifted a) ⊆ K ∧
        ‖hLpa.toLp (shifted a)‖ ≤ L := by
    have hab : (a ++ w).length ≤ r + 6 := by
      rw [List.length_append]
      omega
    obtain ⟨hwa, _, hNorm⟩ := hBounds (a ++ w) hab
    let hd := hMem (a ++ w)
    refine ⟨hd, hSupp (a ++ w), ?_⟩
    change ‖hd.toLp (der (a ++ w))‖ ≤ L
    rw [hd.toLp_congr hwa (hAE (a ++ w) hab)]
    exact hNorm
  obtain ⟨hqs, hqAE, _, hqBound⟩ := hFourier L (der w) hL shiftedAll
    ⟨shifted, rfl, shiftedBound, fun a i _ => classical_weak i (hSmooth (a ++ w))⟩
  have hSame : 𝓕⁻ (𝓕 (der w)) = der w :=
    (Continuous.ae_eq_iff_eq μ hqs.continuous (hSmooth w).continuous).1 hqAE
  intro x
  rw [← hSame]
  exact hqBound x

run_cmd b620Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCompactSpectralDerivativeBounds
