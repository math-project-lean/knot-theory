import KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalLimitStrongCurvature
import KnotHolonomy.ProofExecution20261113.FourCoordinateSameFlatCutoffClassicalOnPlateau
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open scoped Matrix.Norms.Elementwise

local instance KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalLimitClassicalFlatASD.b503GramMeasurableSpace :
    MeasurableSpace (Matrix (Fin 4) (Fin 4) ℝ) := borel _

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalLimitClassicalFlatASD

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric KnotHolonomy.FullContracts20261013
open MeasureTheory Set Filter
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise BoundedContinuousFunction

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B503:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_25f7f2558e95_B503_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B503" then
    IO.FS.withFile "B503_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def compactExtension (K : Set E4) (f : K →ᵇ ℝ) (x : E4) : ℝ :=
  @dite ℝ (x ∈ K) (Classical.propDecidable (x ∈ K)) (fun hx => f ⟨x, hx⟩) (fun _ => 0)

private theorem compactExtension_measurable {K : Set E4} (hK : MeasurableSet K) (f : K →ᵇ ℝ) :
    Measurable (compactExtension K f) := by
  have hEmbed := MeasurableEmbedding.subtype_coe hK
  have hMeas : Measurable (Function.extend (Subtype.val : K → E4) (fun y : K => f y) (fun _ => 0)) :=
    hEmbed.measurable_extend f.continuous.measurable measurable_const
  have hEq : Function.extend (Subtype.val : K → E4) (fun y : K => f y) (fun _ => 0) =
      compactExtension K f := by
    funext x
    by_cases hx : x ∈ K
    · simpa only [compactExtension, dite_eq_left hx] using
        hEmbed.injective.extend_apply (fun y : K => f y) (fun _ : E4 => (0 : ℝ)) ⟨x, hx⟩
    · have hOutside : ¬ ∃ y : K, (y : E4) = x := by
        rintro ⟨y, rfl⟩
        exact hx y.property
      rw [Function.extend_apply' _ _ _ hOutside]
      simp only [compactExtension, dite_eq_right hx]
  exact hEq ▸ hMeas

run_cmd recordBoundary "SAME_COMPACT_LIMIT_MEASURABLE_EXTENSION_READY"

theorem original_same_rescaled_physical_limit_has_classical_flat_asd_curvature :
  let μ : Measure E4 := volume;
  let G4 := Matrix (Fin 4) (Fin 4) ℝ;
  let b := fun a : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) a : Fin 6);
  let h := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient;
  let S := fun (ξ : Fin 4 → ℝ) =>
    (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
       -ξ 1,  ξ 0, -ξ 3,  ξ 2;
       -ξ 2,  ξ 3,  ξ 0, -ξ 1;
       -ξ 3, -ξ 2,  ξ 1,  ξ 0] : G4);
  let A := fun j : Fin 4 => S (Pi.single j (1 : ℝ));
  let dφ := fun (φ : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ φ x (basis i);
  ∀ (K O : Set E4), IsCompact K → IsOpen O → O ⊆ K →
  let μK := μ.restrict K;
  let L := Lp ℝ 2 μK;
  let WD := fun (j : Fin 4) (a aD : E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x : E4 => aD x * φ x) μK ∧
      Integrable (fun x : E4 => a x * dφ φ j x) μK ∧
      (∫ x : E4, aD x * φ x ∂μK) = -(∫ x : E4, a x * dφ φ j x ∂μK);
  ∀ (m : ℕ) (κ : Fin m → Fin m → Fin m → ℝ) (M_u M_J M_ζ : ℝ),
    0 ≤ M_u → 0 ≤ M_J → 0 ≤ M_ζ →
  let qFlat := fun (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4) (e : Fin m) (i : Fin 4) =>
    Fin.cases (0 : ℝ) (fun r : Fin 3 =>
      ∑ k : Fin 6, ((if k = b r then 1 else 0) + h (1 : G4) (b r) k) *
        (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then κ c d e else 0)) a;
  let F := fun (a : Fin m → Fin 4 → E4 → ℝ) (J : Fin m → Fin 4 → Fin 4 → E4 → ℝ)
        (c : Fin m) (k : Fin 6) (x : E4) =>
    J c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) x -
    J c (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k) x +
    ∑ d : Fin m, ∑ e : Fin m,
      κ c d e * a d (ASDGeometry.pairFirst k) x * a e (ASDGeometry.pairSecond k) x;
  ∀ (u : ℕ → Fin m → Fin 4 → E4 → ℝ) (J : ℕ → Fin m → Fin 4 → Fin 4 → E4 → ℝ)
    (v : ℕ → Fin m → Fin 4 → (K →ᵇ ℝ)) (l : Fin m → Fin 4 → (K →ᵇ ℝ))
    (g : ℕ → E4 → G4) (ρ : ℕ → ℝ) (ζ : ℕ → Fin m → Fin 6 → E4 → ℝ)
    (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
    (∀ n c i, ∀ᵐ x ∂μK, ∀ hx : x ∈ K, v n c i ⟨x, hx⟩ = u n c i x) →
    (∀ n c i (x : K), ‖v n c i x‖ ≤ M_u) →
    (∀ c i (x : K), ‖l c i x‖ ≤ M_u) →
    (∀ c i, Tendsto (fun n => v n c i) atTop (𝓝 (l c i))) →
    (∀ n c j i, MemLp (J n c j i) 6 μK ∧ (eLpNorm (J n c j i) 6 μK).toReal ≤ M_J) →
    (∀ n c j i, WD j (u n c i) (J n c j i)) →
    (∀ n, Measurable (g n)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ‖g n x - 1‖ ≤ ε) →
    Tendsto ρ atTop (𝓝 0) →
    (∀ n c k, MemLp (ζ n c k) ⊤ μK) →
    (∀ n c k, ∀ᵐ x ∂μK, ‖ζ n c k x‖ ≤ ρ n ^ 2 * M_ζ) →
    (∀ n, ∀ᵐ x ∂μK, ∀ (c : Fin m) (a : Fin 3),
      (1 / 2 : ℝ) * (F (u n) (J n) c (b a) x +
        ∑ k : Fin 6, h (g n x) (b a) k * F (u n) (J n) c k x) = ζ n c (b a) x) →
    (∀ n j i, AEStronglyMeasurable (fun x : E4 => (g n x)⁻¹ j i) μK) →
    (∀ n j i k, AEStronglyMeasurable (fun x : E4 => Γ n x j i k) μK) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i : Fin 4,
      ‖(g n x)⁻¹ j i - (1 : G4) j i‖ ≤ ε) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i k : Fin 4,
      ‖Γ n x j i k‖ ≤ ε) →
    (∀ n, ∀ᵐ x ∂μK, ∀ c : Fin m,
      -(∑ j : Fin 4, ∑ i : Fin 4, (g n x)⁻¹ j i *
        (J n c j i x - ∑ k : Fin 4, Γ n x j i k * u n c k x)) = 0) →
    ∀ χ : E4 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
    ∀ (P : Set E4), IsCompact P → P ⊆ O →
    (∀ x ∈ P, χ x = 1 ∧ ∀ j, dφ χ j x = 0) →
    ∀ (U : Set E4) (θ : E4 → ℝ), IsOpen U → P ⊆ U → U ⊆ O →
    (∀ x ∈ U, χ x = 1 ∧ ∀ j, dφ χ j x = 0) →
    ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ O →
    (∀ x ∈ tsupport χ, θ x = 1 ∧ ∀ j : Fin 4, dφ θ j x = 0) →
    let uLim := fun (c : Fin m) (i : Fin 4) (x : E4) =>
      @dite ℝ (x ∈ K) (Classical.propDecidable (x ∈ K)) (fun hx => l c i ⟨x, hx⟩) (fun _ => 0);
    ∃ (s : ℕ → ℕ) (JLim : Fin m → Fin 4 → Fin 4 → L) (M_F : ℝ),
      StrictMono s ∧ 0 ≤ M_F ∧
      (∀ c i, Tendsto (fun n => v (s n) c i) atTop (𝓝 (l c i))) ∧
      (∀ c j i, MemLp (fun x : E4 => JLim c j i x) 6 μK ∧
        (eLpNorm (fun x : E4 => JLim c j i x) 6 μK).toReal ≤ M_J ∧
        WD j (uLim c i) (fun x : E4 => JLim c j i x)) ∧
      let FLim := F uLim (fun c j i x => JLim c j i x);
      (∀ n c k, MemLp (F (u (s n)) (J (s n)) c k) 6 μK ∧
        (eLpNorm (F (u (s n)) (J (s n)) c k) 6 μK).toReal ≤ M_F) ∧
      (∀ c k, MemLp (FLim c k) 6 μK ∧ (eLpNorm (FLim c k) 6 μK).toReal ≤ M_F) ∧
      (∀ (c : Fin m) (k : Fin 6) (ψ : E4 → ℝ), MemLp ψ ((6 : ℝ≥0∞) / 5) μK →
        Tendsto (fun n => ∫ x : E4, F (u (s n)) (J (s n)) c k x * ψ x ∂μK) atTop
          (𝓝 (∫ x : E4, FLim c k x * ψ x ∂μK))) ∧
      (∀ᵐ x ∂μK, ∀ (c : Fin m) (k : Fin 6), FLim c k x + FLim c (ASDGeometry.complementaryPair k) x = 0) ∧
      (∀ c : Fin m, ∀ᵐ x ∂(μ.restrict O), (∑ i : Fin 4, JLim c i i x) = 0) ∧
      (∀ᵐ x ∂(μ.restrict O), ∀ (c : Fin m) (a : Fin 4),
        (∑ j : Fin 4, ∑ i : Fin 4, A j a i * JLim c j i x) =
          -(∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
            qFlat c a d j e i * uLim d j x * uLim e i x)) ∧
      (∀ c i, Tendsto (fun n : ℕ => eLpNorm
        (fun x : E4 => χ x * (u (s n) c i x - uLim c i x)) 6 μ) atTop (𝓝 0)) ∧
      (∀ c j i, Tendsto (fun n : ℕ => eLpNorm (fun x : E4 =>
        (χ x * J (s n) c j i x + dφ χ j x * u (s n) c i x) -
          (χ x * JLim c j i x + dφ χ j x * uLim c i x)) 6 μ) atTop (𝓝 0)) ∧
      (∀ n c k, MemLp (F (u (s n)) (J (s n)) c k) 6 (μ.restrict P)) ∧
      (∀ c k, MemLp (FLim c k) 6 (μ.restrict P)) ∧
      (∀ c k, Tendsto (fun n : ℕ => eLpNorm (fun x : E4 =>
        F (u (s n)) (J (s n)) c k x - FLim c k x) 6 (μ.restrict P)) atTop (𝓝 0)) ∧
      ∃ W : Fin m → Fin 4 → E4 → ℝ,
        (∀ c i, ContDiff ℝ 1 (W c i)) ∧
        (∀ c i, W c i =ᵐ[μ.restrict U] uLim c i) ∧
        (∀ c j i, dφ (W c i) j =ᵐ[μ.restrict U] (fun x : E4 => JLim c j i x)) ∧
        let Jclass := fun c j i => dφ (W c i) j;
        let Fclass := F W Jclass;
        (∀ (x : E4), x ∈ U → ∀ (c : Fin m) (a : Fin 4),
          (∑ j : Fin 4, ∑ i : Fin 4, A j a i * Jclass c j i x) =
            -(∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
              qFlat c a d j e i * W d j x * W e i x)) ∧
        (∀ (x : E4), x ∈ U → ∀ (c : Fin m), (∑ i : Fin 4, Jclass c i i x) = 0) ∧
        (∀ (x : E4), x ∈ U → ∀ (c : Fin m) (k : Fin 6),
          Fclass c k x + Fclass c (ASDGeometry.complementaryPair k) x = 0) ∧
        (∀ c k, Fclass c k =ᵐ[μ.restrict U] FLim c k) ∧
        (∀ c k, MemLp (Fclass c k) 6 (μ.restrict P)) ∧
        (∀ c k, Tendsto (fun n : ℕ => eLpNorm (fun x : E4 =>
          F (u (s n)) (J (s n)) c k x - Fclass c k x) 6 (μ.restrict P)) atTop (𝓝 0)) := by
  intro μ G4 b h S A dφ K O hK hO hOK μK L WD m κ M_u M_J M_ζ hMu hMJ hMζ qFlat F
    u J v l g ρ ζ Γ hRep hvBound hlBound hvLim hJ hWD hg hGram hρ hζ hζBound hRows
    hInvMeas hΓMeas hInv hΓ hCoulomb χ hχ hχC hχO P hP hPO hPlateau
    U θ hU hPU hUO hPlateauU hθ hθC hθO hθPlateau uLim
  obtain ⟨s, JLim, M_F, hs, hMF, hFieldLimit, hGradient, hCurvatureData⟩ :=
    FourCoordinateSamePhysicalLimitStrongCurvature.original_same_rescaled_physical_limit_has_strong_actual_curvature
      K O hK hO hOK m κ M_u M_J M_ζ hMu hMJ hMζ u J v l g ρ ζ Γ
      hRep hvBound hlBound hvLim hJ hWD hg hGram hρ hζ hζBound hRows
      hInvMeas hΓMeas hInv hΓ hCoulomb χ hχ hχC hχO P hP hPO hPlateau
  obtain ⟨hCurvatureBound, hCurvatureLimitBound, hCurvatureWeak, hASD, hDivergence,
    hFlat, hStrongU, hStrongJ, hCurvatureP, hCurvatureLimitP, hStrongP⟩ := hCurvatureData
  let Jraw (c : Fin m) (j i : Fin 4) (x : E4) : ℝ := JLim c j i x
  let FLim := F uLim Jraw
  refine ⟨s, JLim, M_F, hs, hMF, hFieldLimit, hGradient, hCurvatureBound, hCurvatureLimitBound,
    hCurvatureWeak, hASD, hDivergence, hFlat, hStrongU, hStrongJ,
    hCurvatureP, hCurvatureLimitP, hStrongP, ?_⟩
  let _ : IsFiniteMeasure μK := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hLimitInput (c : Fin m) (i : Fin 4) :
      MemLp (uLim c i) 6 μK ∧ MemLp (uLim c i) ⊤ μK := by
    have hMeas : Measurable (uLim c i) := compactExtension_measurable hK.measurableSet (l c i)
    have hBound (x : E4) : ‖uLim c i x‖ ≤ M_u := by
      by_cases hx : x ∈ K
      · simpa only [uLim, dite_eq_left hx] using hlBound c i ⟨x, hx⟩
      · simpa only [uLim, dite_eq_right hx, norm_zero] using hMu
    have hTop : MemLp (uLim c i) ⊤ μK :=
      memLp_top_of_bound hMeas.aestronglyMeasurable M_u (Eventually.of_forall hBound)
    exact ⟨hTop.mono_exponent le_top, hTop⟩
  have hLimitGradientInput (c : Fin m) (j i : Fin 4) :
      MemLp (Jraw c j i) 6 μK ∧ WD j (uLim c i) (Jraw c j i) :=
    ⟨(hGradient c j i).1, (hGradient c j i).2.2⟩
  obtain ⟨_, _, hCutoff⟩ :=
    FourCoordinateSameFlatCutoffClassicalOnPlateau.original_same_flat_weak_limit_is_classical_on_actual_cutoff_plateau
  obtain ⟨_, _, hRepresentatives⟩ :=
    hCutoff K O hK hO hOK χ θ hχ hχC hχO hθ hθC hθO hθPlateau
      m qFlat uLim Jraw hLimitInput hLimitGradientInput hFlat U hU hUO hPlateauU
  obtain ⟨_, W, _, hRepresentativeData⟩ := hRepresentatives
  obtain ⟨_, _, _, _, hClassicalData⟩ := hRepresentativeData
  obtain ⟨hSmoothW, _, hWOnU, hJOnU, hFlatOnU⟩ := hClassicalData
  let Jclass (c : Fin m) (j i : Fin 4) : E4 → ℝ := dφ (W c i) j
  let Fclass := F W Jclass
  refine ⟨W, hSmoothW, hWOnU, hJOnU, hFlatOnU, ?_⟩
  have hJCont (c : Fin m) (j i : Fin 4) : Continuous (Jclass c j i) :=
    ((hSmoothW c i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hFCont (c : Fin m) (k : Fin 6) : Continuous (Fclass c k) :=
    ((hJCont c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)).sub
      (hJCont c (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k))).add
      (continuous_finsetSum _ fun d _ =>
        continuous_finsetSum _ fun e _ =>
          (continuous_const.mul (hSmoothW d (ASDGeometry.pairFirst k)).continuous).mul
            (hSmoothW e (ASDGeometry.pairSecond k)).continuous)
  have hWAll : ∀ᵐ x ∂(μ.restrict U), ∀ c i, W c i x = uLim c i x :=
    ae_all_iff.2 fun c => ae_all_iff.2 fun i => hWOnU c i
  have hJAll : ∀ᵐ x ∂(μ.restrict U), ∀ c j i, Jclass c j i x = Jraw c j i x :=
    ae_all_iff.2 fun c => ae_all_iff.2 fun j => ae_all_iff.2 fun i => hJOnU c j i
  have hFSame (c : Fin m) (k : Fin 6) : Fclass c k =ᵐ[μ.restrict U] FLim c k := by
    filter_upwards [hWAll, hJAll] with x hW hJ
    simp only [Fclass, FLim, F, hW, hJ]
  have hDivClass (c : Fin m) :
      Set.EqOn (fun x : E4 => ∑ i : Fin 4, Jclass c i i x) (fun _ => (0 : ℝ)) U := by
    have hOriginalOnU := ae_restrict_of_ae_restrict_of_subset hUO (hDivergence c)
    have hDivAE : (fun x : E4 => ∑ i : Fin 4, Jclass c i i x) =ᵐ[μ.restrict U]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hJAll, hOriginalOnU] with x hJ hDiv
      simpa only [hJ] using hDiv
    have hCont : Continuous (fun x : E4 => ∑ i : Fin 4, Jclass c i i x) :=
      continuous_finsetSum _ fun i _ => hJCont c i i
    exact Measure.eqOn_open_of_ae_eq hDivAE hU hCont.continuousOn continuousOn_const
  have hASDOnU : ∀ᵐ x ∂(μ.restrict U), ∀ (c : Fin m) (k : Fin 6),
      FLim c k x + FLim c (ASDGeometry.complementaryPair k) x = 0 :=
    ae_restrict_of_ae_restrict_of_subset (hUO.trans hOK) hASD
  have hASDClass (c : Fin m) (k : Fin 6) :
      Set.EqOn (fun x : E4 => Fclass c k x + Fclass c (ASDGeometry.complementaryPair k) x)
        (fun _ => (0 : ℝ)) U := by
    have hASDAE : (fun x : E4 => Fclass c k x + Fclass c (ASDGeometry.complementaryPair k) x)
        =ᵐ[μ.restrict U] (fun _ => (0 : ℝ)) := by
      filter_upwards [hFSame c k, hFSame c (ASDGeometry.complementaryPair k), hASDOnU]
        with x hRow hComplement hOriginal
      simpa only [hRow, hComplement] using hOriginal c k
    have hCont := (hFCont c k).add (hFCont c (ASDGeometry.complementaryPair k))
    exact Measure.eqOn_open_of_ae_eq hASDAE hU hCont.continuousOn continuousOn_const
  have hFSameOnP (c : Fin m) (k : Fin 6) : Fclass c k =ᵐ[μ.restrict P] FLim c k :=
    ae_restrict_of_ae_restrict_of_subset hPU (hFSame c k)
  have hFMem (c : Fin m) (k : Fin 6) : MemLp (Fclass c k) 6 (μ.restrict P) :=
    (memLp_congr_ae (hFSameOnP c k)).2 (hCurvatureLimitP c k)
  have hFStrong (c : Fin m) (k : Fin 6) :
      Tendsto (fun n : ℕ => eLpNorm (fun x : E4 =>
        F (u (s n)) (J (s n)) c k x - Fclass c k x) 6 (μ.restrict P)) atTop (𝓝 0) := by
    apply (hStrongP c k).congr'
    refine Eventually.of_forall fun n => eLpNorm_congr_ae ?_
    filter_upwards [hFSameOnP c k] with x hx
    change F (u (s n)) (J (s n)) c k x - FLim c k x =
      F (u (s n)) (J (s n)) c k x - Fclass c k x
    rw [hx]
  exact ⟨fun x hx c => hDivClass c hx, fun x hx c k => hASDClass c k hx,
    hFSame, hFMem, hFStrong⟩

run_cmd recordBoundary "ORIGINAL_SINGLE_SUBSEQUENCE_CLASSICAL_ASD_AND_STRONG_CURVATURE_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalLimitClassicalFlatASD
