import KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalStrongCutoffLimit
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalStrongCurvatureOnCutoffPlateau

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open scoped Matrix.Norms.Elementwise

local instance KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalLimitStrongCurvature.b481GramMeasurableSpace :
    MeasurableSpace (Matrix (Fin 4) (Fin 4) ℝ) := borel _

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalLimitStrongCurvature

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric KnotHolonomy.FullContracts20261013
open MeasureTheory Set Filter
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise BoundedContinuousFunction

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B481:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7760aed05909_B481_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B481" then
    IO.FS.withFile "B481_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev volume4 : Measure E4 := volume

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

private theorem bounded_raw_component {K : Set E4}
    (hK : MeasurableSet K) {a : E4 → ℝ} (f : K →ᵇ ℝ) {M : ℝ}
    (hRep : ∀ᵐ x ∂(volume4.restrict K), ∀ hx : x ∈ K, f ⟨x, hx⟩ = a x)
    (hBound : ∀ x : K, ‖f x‖ ≤ M) :
    AEStronglyMeasurable a (volume4.restrict K) ∧ ∀ᵐ x ∂(volume4.restrict K), ‖a x‖ ≤ M := by
  have hMem := ae_restrict_mem (μ := volume4) hK
  have hEq : compactExtension K f =ᵐ[volume4.restrict K] a := by
    filter_upwards [hMem, hRep] with x hx hMatch
    simpa only [compactExtension, dite_eq_left hx] using hMatch hx
  refine ⟨(compactExtension_measurable hK f).aestronglyMeasurable.congr hEq, ?_⟩
  filter_upwards [hMem, hRep] with x hx hMatch
  exact hMatch hx ▸ hBound ⟨x, hx⟩

run_cmd recordBoundary "SAME_ORIGINAL_COMPACT_RAW_FIELD_REPRESENTATIVES_READY"

theorem original_same_rescaled_physical_limit_has_strong_actual_curvature :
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
        F (u (s n)) (J (s n)) c k x - FLim c k x) 6 (μ.restrict P)) atTop (𝓝 0)) := by
  intro μ G4 b h S A dφ K O hK hO hOK μK L WD m κ M_u M_J M_ζ hMu hMJ hMζ qFlat F
    u J v l g ρ ζ Γ hRep hvBound hlBound hvLim hJ hWD hg hGram hρ hζ hζBound hRows
    hInvMeas hΓMeas hInv hΓ hCoulomb χ hχ hχC hχO P hP hPO hPlateau uLim
  obtain ⟨s, JLim, M_F, hs, hMF, hFieldLimit, hGradient, hCurvatureBound, hCurvatureLimitBound,
    hCurvatureWeak, hASD, hDivergence, hFlat, hStrongU, hStrongJ⟩ :=
    FourCoordinateSamePhysicalStrongCutoffLimit.original_rescaled_same_physical_field_has_strong_w16_cutoff_limit
      K O hK hO hOK m κ M_u M_J M_ζ hMu hMJ hMζ u J v l g ρ ζ Γ
      hRep hvBound hlBound hvLim hJ hWD hg hGram hρ hζ hζBound hRows
      hInvMeas hΓMeas hInv hΓ hCoulomb χ hχ hχC hχO
  let JL : Fin m → Fin 4 → Fin 4 → E4 → ℝ := fun c j i x => JLim c j i x
  let optU (n : Option ℕ) : Fin m → Fin 4 → E4 → ℝ := n.elim uLim (fun n => u (s n))
  let optJ (n : Option ℕ) : Fin m → Fin 4 → Fin 4 → E4 → ℝ := n.elim JL (fun n => J (s n))
  have hLimitRep (c : Fin m) (i : Fin 4) (x : E4) (hx : x ∈ K) :
      l c i ⟨x, hx⟩ = uLim c i x := by
    simp only [uLim, dite_eq_left hx]
  have hUK (n : Option ℕ) (c : Fin m) (i : Fin 4) :
      AEStronglyMeasurable (optU n c i) μK ∧ ∀ᵐ x ∂μK, ‖optU n c i x‖ ≤ M_u := by
    cases n with
    | none =>
      exact bounded_raw_component hK.measurableSet (l c i)
        (Eventually.of_forall fun x hx => hLimitRep c i x hx) (hlBound c i)
    | some n =>
      exact bounded_raw_component hK.measurableSet (v (s n) c i) (hRep (s n) c i) (hvBound (s n) c i)
  have hJOnK (n : Option ℕ) (c : Fin m) (j i : Fin 4) : MemLp (optJ n c j i) 6 μK := by
    cases n with
    | none => exact (hGradient c j i).1
    | some n => exact (hJ (s n) c j i).1
  have hRestrict : μ.restrict P ≤ μK := Measure.restrict_mono_set μ (hPO.trans hOK)
  have hUP (n : Option ℕ) (c : Fin m) (i : Fin 4) :
      AEStronglyMeasurable (optU n c i) (μ.restrict P) ∧
      ∀ᵐ x ∂(μ.restrict P), ‖optU n c i x‖ ≤ M_u :=
    ⟨(hUK n c i).1.mono_measure hRestrict, (hUK n c i).2.filter_mono (ae_mono hRestrict)⟩
  have hJP (n : Option ℕ) (c : Fin m) (j i : Fin 4) : MemLp (optJ n c j i) 6 (μ.restrict P) :=
    (hJOnK n c j i).mono_measure hRestrict
  obtain ⟨hOrderedMem, hOrderedStrong⟩ :=
    FourCoordinatePhysicalStrongCurvatureOnCutoffPlateau.original_same_ordered_physical_curvature_strong_l6_on_plateau
      P hP χ hPlateau m κ optU optJ M_u hMu hUP hJP hStrongU hStrongJ
  exact ⟨s, JLim, M_F, hs, hMF, hFieldLimit, hGradient, hCurvatureBound, hCurvatureLimitBound,
    hCurvatureWeak, hASD, hDivergence, hFlat, hStrongU, hStrongJ,
    (fun n c k => hOrderedMem (some n) c k), (fun c k => hOrderedMem none c k), hOrderedStrong⟩

run_cmd recordBoundary "ONE_ACTUAL_B466_WITNESS_AND_STRONG_ORDERED_CURVATURE_ON_SAME_PLATEAU_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalLimitStrongCurvature
