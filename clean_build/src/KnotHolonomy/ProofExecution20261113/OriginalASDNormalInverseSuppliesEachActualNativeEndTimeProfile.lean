import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsActualMeasuredAngularFirstAndMixedGraphs
import KnotHolonomy.ProofExecution20261113.OriginalASDChosenBoundaryCartanDataUsesTheSamePhysicalCutoffInverse

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseSuppliesEachActualNativeEndTimeProfile

universe u v w

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1273:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f5287724fe4c_B1273_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev timeVolume := (volume : Measure ℝ)
private abbrev TimeLp (E : Type*) [NormedAddCommGroup E] := Lp E 2 timeVolume

-- Reuse the audited modal test and Bochner evaluation lemmas in the exact B1153 object.
elab "sameAngularTime% " key:str : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsActualMeasuredAngularFirstAndMixedGraphs
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore mod (mod.str key.getString))

private theorem projected_time_identity {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (Q : X →L[ℝ] Y) (g gt : TimeLp X) (φ ψ : ℝ → ℝ)
    (hφ : MemLp φ 2 timeVolume) (hψ : MemLp ψ 2 timeVolume)
    (h : (∫ t, φ t • gt t ∂timeVolume) = -(∫ t, ψ t • g t ∂timeVolume)) :
    (∫ t, φ t • Q (gt t) ∂timeVolume) = -(∫ t, ψ t • Q (g t) ∂timeVolume) := by
  have h1 : Integrable (fun t => φ t • gt t) timeVolume :=
    (sameAngularTime% "integrable_time_test") gt φ hφ
  have h2 : Integrable (fun t => ψ t • g t) timeVolume :=
    (sameAngularTime% "integrable_time_test") g ψ hψ
  have hL := Q.integral_comp_comm h1
  have hR := Q.integral_comp_comm h2
  simp only [map_smul] at hL hR
  rw [hL, h, map_neg, hR]

private theorem contraction_of_isometry {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q : X →ₗᵢ[ℝ] Y) : ‖Q.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  exact (Q.norm_map x).le.trans (by rw [one_mul])

private def pickPhysicalColor {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    Bool → WithLp 2 (H × H) →L[ℝ] H
  | false => WithLp.fstL 2 ℝ H H
  | true => WithLp.sndL 2 ℝ H H

private theorem pickPhysicalColor_norm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (j : Bool) : ‖pickPhysicalColor (H := H) j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  cases j
  · exact WithLp.norm_fst_le (α := H) (β := H) (p := 2) x
  · exact WithLp.norm_snd_le (α := H) (β := H) (p := 2) x

run_cmd recordBoundary "ACTUAL_PHYSICAL_CONTRACTIONS_AND_BOCHNER_TRANSPORT"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_normal_inverse_supplies_the_actual_two_native_time_profile_pairs :
∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (S : Type v) [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
  ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ) (e : Bool)
    (C : V ≃ₗᵢ[ℝ] WithLp 2 (S × S)) (ι : S →ₗᵢ[ℝ] H) (T : H →ₗ.[ℝ] H),
    (∀ j : ℕ, 0 ≤ freq e j) →
    (∀ x : V, C ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-(C x).snd,(C x).fst)) →
    IsClosed (T.graph : Set (H × H)) →
    (∀ x a y z : H, (x,a) ∈ T.graph → (y,z) ∈ T.graph →
      inner ℝ a y = inner ℝ x z) →
    let W := WithLp 2 (H × H);
    let includePair : V → W := fun v => WithLp.toLp 2 (ι (C v).fst, ι (C v).snd);
    let pairGraph : W → W → Prop := fun x y =>
      (x.fst,y.fst) ∈ T.graph ∧ (x.snd,y.snd) ∈ T.graph;
    (∀ j : ℕ, ∃ h : W, pairGraph (includePair (b j)) h ∧
      pairGraph h (includePair (((freq e j : ℂ)^2) • b j))) →
    ∀ (TB : V →ₗ.[ℂ] V),
      (∀ x y : V, (x,y) ∈ TB.graph ↔
        ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
    let dt := (volume : Measure ℝ);
    let L := Lp (α := ℝ) V 2 dt;
    let LW := Lp (α := ℝ) W 2 dt;
    let F := scalarFourierModes b;
    let q := normalWeight freq e;
    let τ := normalTimeFrequency;
    let ang := fun a : ℝ × ℕ => freq e a.2;
    ∀ (T₀ : L →L[ℂ] L),
      (∀ f : L, (fun a => F (T₀ f) a) =ᵐ[ScalarModeMeasure]
        fun a => (q a : ℂ)⁻¹ * F f a) →
      ∃ Tt Ttt Tw Ttw Tww : L →L[ℂ] L,
        ‖Tt‖ ≤ 1 ∧ ‖Ttt‖ ≤ 1 ∧ ‖Tw‖ ≤ 1 ∧ ‖Ttw‖ ≤ 1 ∧ ‖Tww‖ ≤ 1 ∧
        (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
          fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) ∧
        (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
          fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) ∧
        (∀ f : L, (fun a => F (Tw f) a) =ᵐ[ScalarModeMeasure]
          fun a => ((ang a : ℂ) / (q a : ℂ)) * F f a) ∧
        (∀ f : L, (fun a => F (Ttw f) a) =ᵐ[ScalarModeMeasure]
          fun a => (Complex.I * (τ a : ℂ) * (ang a : ℂ) / (q a : ℂ)) * F f a) ∧
        (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
          fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) ∧
        (∀ f : L, ∀ (j : ℕ) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          let I := fun (g : L) (ψ : ℝ → ℝ) =>
            ∫ t : ℝ, b.repr (g t) j * (ψ t : ℂ) ∂dt;
          I (Tt f) φ = -I (T₀ f) (deriv φ) ∧
          I (Ttt f) φ = -I (Tt f) (deriv φ) ∧
          I (Ttw f) φ = -I (Tw f) (deriv φ)) ∧
        (∀ (δ : ℝ) (B : L →L[ℂ] L),
          (∀ f : L, (fun a => F (B f) a) =ᵐ[ScalarModeMeasure]
            fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
          let κ := normalShift δ e;
          B = Tww - Ttt - ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T₀) ∧
        ∃ (A At : L →L[ℝ] LW),
          ‖A‖ ≤ 1 ∧ ‖At‖ ≤ 1 ∧
          (∀ f : L, ∀ᵐ t ∂dt,
            pairGraph (includePair (T₀ f t)) (A f t) ∧
            pairGraph (A f t) (includePair (Tww f t)) ∧
            pairGraph (includePair (Tt f t)) (At f t) ∧
            ‖A f t‖ = ‖Tw f t‖ ∧ ‖At f t‖ = ‖Ttw f t‖) ∧
          (∀ (f : L) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
            (∫ t : ℝ, φ t • At f t ∂dt) = -(∫ t : ℝ, deriv φ t • A f t ∂dt)) ∧
          ∃ (Inc : V →L[ℝ] W) (Pick : Bool → W →L[ℝ] H),
            (∀ v : V, Inc v = includePair v) ∧
            (∀ x : W, Pick false x = x.fst ∧ Pick true x = x.snd) ∧
            ‖Inc‖ ≤ 1 ∧ (∀ j, ‖Pick j‖ ≤ 1) ∧
            ∀ (f : L) (j : Bool),
              let Cj := (Pick j).comp Inc;
              let u := fun t : ℝ => Cj (T₀ f t);
              let ut := fun t : ℝ => Cj (Tt f t);
              let utt := fun t : ℝ => Cj (Ttt f t);
              let g := fun t : ℝ => Pick j (A f t);
              let gt := fun t : ℝ => Pick j (At f t);
              let g2 := fun t : ℝ => Cj (Tww f t);
              MemLp u 2 dt ∧ MemLp ut 2 dt ∧ MemLp utt 2 dt ∧
              MemLp g 2 dt ∧ MemLp gt 2 dt ∧ MemLp g2 2 dt ∧
              (∀ᵐ t ∂dt, (u t,g t) ∈ T.graph ∧ (ut t,gt t) ∈ T.graph ∧
                (g t,g2 t) ∈ T.graph) ∧
              ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
                (∫ t : ℝ, φ t • ut t ∂dt) = -(∫ t : ℝ, deriv φ t • u t ∂dt) ∧
                (∫ t : ℝ, φ t • utt t ∂dt) = -(∫ t : ℝ, deriv φ t • ut t ∂dt) ∧
                (∫ t : ℝ, φ t • gt t ∂dt) = -(∫ t : ℝ, deriv φ t • g t ∂dt) := by
  intro V _ _ _ S _ _ _ H _ _ _ b freq e C ι T hNonneg hI hClosed hSym
    W includePair pairGraph hMode TB hTB dt L LW F q τ ang T₀ hT₀
  obtain ⟨Tt,Ttt,Tw,Ttw,Tww,hTtNorm,hTttNorm,hTwNorm,hTtwNorm,hTwwNorm,
    hTt,hTtt,hTw,hTtw,hTww,hWeak,hSymbol,A,At,hANorm,hAtNorm,hPair,hAngularWeak⟩ :=
    OriginalASDNormalInverseHasItsActualMeasuredAngularFirstAndMixedGraphs.the_same_normal_source_gives_the_actual_angular_Hessian_and_its_weak_time_derivative
      V S H b freq e C ι T hNonneg hI hClosed hSym hMode TB hTB T₀ hT₀
  run_tac liftM (recordBoundary "SAME_ACTUAL_NORMAL_JETS_AND_ANGULAR_GRAPH")
  refine ⟨Tt,Ttt,Tw,Ttw,Tww,hTtNorm,hTttNorm,hTwNorm,hTtwNorm,hTwwNorm,
    hTt,hTtt,hTw,hTtw,hTww,hWeak,hSymbol,A,At,hANorm,hAtNorm,hPair,hAngularWeak,?_⟩
  let IncIso : V →ₗᵢ[ℝ] W := (ι.withLpProdMap 2 ι).comp C.toLinearIsometry
  let Inc : V →L[ℝ] W := IncIso.toContinuousLinearMap
  let Pick : Bool → W →L[ℝ] H := pickPhysicalColor
  have hInc (x : V) : Inc x = includePair x := rfl
  have hPick (x : W) : Pick false x = x.fst ∧ Pick true x = x.snd := ⟨rfl,rfl⟩
  have hIncNorm : ‖Inc‖ ≤ 1 := contraction_of_isometry IncIso
  refine ⟨Inc,Pick,hInc,hPick,hIncNorm,pickPhysicalColor_norm,?_⟩
  intro f j Cj u ut utt g gt g2
  have hu : MemLp u 2 dt := Cj.comp_memLp (T₀ f)
  have hut : MemLp ut 2 dt := Cj.comp_memLp (Tt f)
  have hutt : MemLp utt 2 dt := Cj.comp_memLp (Ttt f)
  have hg : MemLp g 2 dt := (Pick j).comp_memLp (A f)
  have hgt : MemLp gt 2 dt := (Pick j).comp_memLp (At f)
  have hg2 : MemLp g2 2 dt := Cj.comp_memLp (Tww f)
  refine ⟨hu,hut,hutt,hg,hgt,hg2,?_,?_⟩
  · filter_upwards [hPair f] with t ht
    obtain ⟨h0,h2,h1,_,_⟩ := ht
    cases j
    · exact ⟨h0.1,h1.1,h2.1⟩
    · exact ⟨h0.2,h1.2,h2.2⟩
  · intro φ hφ hc
    have hφLp : MemLp φ 2 timeVolume := hφ.continuous.memLp_of_hasCompactSupport hc
    have hdφLp : MemLp (deriv φ) 2 timeVolume :=
      (hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv
    have hVt : (∫ t, φ t • Tt f t ∂dt) = -(∫ t, deriv φ t • T₀ f t ∂dt) :=
      (sameAngularTime% "same_vector_weak_identity") b (T₀ f) (Tt f) φ (deriv φ)
        hφLp hdφLp (fun k => (hWeak f k φ hφ hc).1)
    have hVtt : (∫ t, φ t • Ttt f t ∂dt) = -(∫ t, deriv φ t • Tt f t ∂dt) :=
      (sameAngularTime% "same_vector_weak_identity") b (Tt f) (Ttt f) φ (deriv φ)
        hφLp hdφLp (fun k => (hWeak f k φ hφ hc).2.1)
    run_tac liftM (recordBoundary "SAME_FIRST_AND_SECOND_MODE_TESTS_LIFTED_TO_TIME")
    exact ⟨projected_time_identity Cj (T₀ f) (Tt f) φ (deriv φ) hφLp hdφLp hVt,
      projected_time_identity Cj (Tt f) (Ttt f) φ (deriv φ) hφLp hdφLp hVtt,
      projected_time_identity (Pick j) (A f) (At f) φ (deriv φ) hφLp hdφLp
        (hAngularWeak f φ hφ hc)⟩

run_cmd recordBoundary "SAME_TWO_REAL_COLOR_PROFILES_AND_THREE_WEAK_TIMES"

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseSuppliesEachActualNativeEndTimeProfile
