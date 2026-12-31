import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCoulombNormalization
import KnotHolonomy.ProofExecution20261113.FourCoordinateSameRescaledConnectionASDLimit
import KnotHolonomy.ProofExecution20261113.FourCoordinateSameRescaledCoulombDivergenceLimit

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open scoped Matrix.Norms.Elementwise

local instance KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalLimitFlatCoulombASD.b454GramMeasurableSpace :
    MeasurableSpace (Matrix (Fin 4) (Fin 4) ℝ) := borel _

local instance KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalLimitFlatCoulombASD.b454GramBorelSpace :
    BorelSpace (Matrix (Fin 4) (Fin 4) ℝ) := ⟨rfl⟩

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalLimitFlatCoulombASD

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric KnotHolonomy.FullContracts20261013 MeasureTheory Set Filter
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise BoundedContinuousFunction

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B454:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c6e017463099_B454_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B454" then
    IO.FS.withFile "B454_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Gram := Matrix (Fin 4) (Fin 4) ℝ

private abbrev positivePair (r : Fin 3) : Fin 6 := Fin.castLE (by decide : 3 ≤ 6) r

private abbrev hodgeCoeff := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient

private abbrev flatSymbol (j a i : Fin 4) : ℝ :=
  let ξ : Fin 4 → ℝ := Pi.single j 1
  (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
      -ξ 1,  ξ 0, -ξ 3,  ξ 2;
      -ξ 2,  ξ 3,  ξ 0, -ξ 1;
      -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Gram) a i

private abbrev flatQuadratic {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ)
    (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4) (e : Fin m) (i : Fin 4) : ℝ :=
  Fin.cases (0 : ℝ) (fun r : Fin 3 =>
    ∑ k : Fin 6, ((if k = positivePair r then 1 else 0) +
      hodgeCoeff (1 : Gram) (positivePair r) k) *
      (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then κ c d e else 0)) a

private abbrev curvatureAt {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ)
    (u : Fin m → Fin 4 → ℝ) (J : Fin m → Fin 4 → Fin 4 → ℝ)
    (c : Fin m) (k : Fin 6) : ℝ :=
  J c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) -
    J c (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k) +
      ∑ d : Fin m, ∑ e : Fin m,
        κ c d e * u d (ASDGeometry.pairFirst k) * u e (ASDGeometry.pairSecond k)

private theorem identity_paired_trace (D : Gram) :
    (∑ j : Fin 4, ∑ i : Fin 4, (1 : Gram) j i * D j i) = ∑ i : Fin 4, D i i := by
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [Ne.symm h]
  · simp

private theorem normalize_pointwise_flat_system {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ)
    (u : Fin m → Fin 4 → ℝ) (J : Fin m → Fin 4 → Fin 4 → ℝ)
    (hTrace : ∀ c, (∑ i : Fin 4, J c i i) = 0)
    (hASD : ∀ c (k : Fin 6), curvatureAt κ u J c k +
      curvatureAt κ u J c (ASDGeometry.complementaryPair k) = 0) :
    ∀ (c : Fin m) (a : Fin 4),
      (∑ j : Fin 4, ∑ i : Fin 4, flatSymbol j a i * J c j i) =
        -(∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
          flatQuadratic κ c a d j e i * u d j * u e i) := by
  obtain ⟨hPrincipal, _, _, _, hNormalize⟩ :=
    FourCoordinatePhysicalCoulombNormalization.original_metric_coulomb_principal_and_normalized_weak_rows
      m κ
  let P₁ (a j i : Fin 4) : ℝ :=
    Fin.cases (-((1 : Gram)⁻¹ j i)) (fun r : Fin 3 =>
      ∑ k : Fin 6, ((if k = positivePair r then 1 else 0) +
        hodgeCoeff (1 : Gram) (positivePair r) k) *
        ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
         (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) a
  have hP₁ (a j i : Fin 4) : P₁ a j i = flatSymbol j a i := hPrincipal a j i
  let Γ₀ : Fin 4 → Fin 4 → Fin 4 → ℝ := fun _ _ _ => 0
  let ζ₀ : Fin m → Fin 6 → ℝ := fun _ _ => 0
  have hCoulomb (c : Fin m) :
      -(∑ j : Fin 4, ∑ i : Fin 4, (1 : Gram)⁻¹ j i *
        (J c j i - ∑ k : Fin 4, Γ₀ j i k * u c k)) = 0 := by
    simp only [Γ₀, zero_mul, Finset.sum_const_zero, sub_zero, inv_one,
      identity_paired_trace (J c), hTrace c, neg_zero]
  have hRows (c : Fin m) (r : Fin 3) :
      (1 / 2 : ℝ) * (curvatureAt κ u J c (positivePair r) +
        ∑ k : Fin 6, hodgeCoeff (1 : Gram) (positivePair r) k * curvatureAt κ u J c k) =
          ζ₀ c (positivePair r) := by
    have hHodge :
        ∑ k : Fin 6, hodgeCoeff (1 : Gram) (positivePair r) k * curvatureAt κ u J c k =
          curvatureAt κ u J c (ASDGeometry.complementaryPair (positivePair r)) := by
      simp [FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.2.1, ite_mul]
    simp only [hHodge, hASD c (positivePair r), mul_zero, ζ₀]
  intro c a
  have hRow := hNormalize (1 : Gram) Γ₀ u J ζ₀ hCoulomb hRows c a
  let Z₀ (c : Fin m) (a : Fin 4) (d : Fin m) (i : Fin 4) : ℝ :=
    Fin.cases (if c = d then -(∑ k : Fin 4, ∑ j : Fin 4, (1 : Gram)⁻¹ k j * Γ₀ k j i) else 0)
      (fun _ : Fin 3 => 0) a
  have hZ₀ (d : Fin m) (i : Fin 4) : Z₀ c a d i = 0 := by
    refine Fin.cases ?_ (fun r => ?_) a
    · simp [Z₀, Γ₀]
    · simp [Z₀]
  have hζ₀ : ∀ t : Fin 4,
      Fin.cases (motive := fun _ : Fin 4 => ℝ) (0 : ℝ)
        (fun r : Fin 3 => 2 * ζ₀ c (positivePair r)) t = (0 : ℝ) := by
    intro t
    refine Fin.cases ?_ (fun r => ?_) t
    · rfl
    · change (2 : ℝ) * 0 = 0
      exact mul_zero _
  change (∑ j : Fin 4, ∑ i : Fin 4, flatSymbol j a i * J c j i) =
    Fin.cases (0 : ℝ) (fun r : Fin 3 => 2 * ζ₀ c (positivePair r)) a +
    (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4,
      (if d = c then flatSymbol j a i - P₁ a j i else 0) * J d j i) +
    (∑ d : Fin m, ∑ i : Fin 4, Z₀ c a d i * u d i) -
    (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
      flatQuadratic κ c a d j e i * u d j * u e i) at hRow
  simpa only [hζ₀, hP₁, sub_self, ite_self, hZ₀, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add, zero_sub] using hRow

run_cmd recordBoundary "ORIGINAL_FLAT_HODGE_AND_NEGATIVE_QUADRATIC_NORMALIZATION_READY"

theorem original_rescaled_same_limit_has_flat_coulomb_asd_system :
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
            qFlat c a d j e i * uLim d j x * uLim e i x)) := by
  intro μ G4 b h S A dφ K O hK hO hOK μK L WD m κ M_u M_J M_ζ hMu hMJ hMζ qFlat F
    u J v l g ρ ζ Γ hRep hvBound hlBound hvLim hJ hWD hg hGram hρ hζ hζBound hRows
    hInvMeas hΓMeas hInv hΓ hCoulomb uLim
  obtain ⟨s, JLim, M_F, hs, hMF, hFieldLimit, hGradient, hCurvatureBound,
    hCurvatureLimitBound, hCurvatureWeak, hASD⟩ :=
    FourCoordinateSameRescaledConnectionASDLimit.original_rescaled_physical_same_field_weak_asd_curvature_limit
      K O hK hO hOK m κ M_u M_J M_ζ hMu hMJ hMζ u J v l g ρ ζ
      hRep hvBound hlBound hvLim hJ hWD hg hGram hρ hζ hζBound hRows
  let FLim := F uLim (fun c j i x => JLim c j i x)
  have hCofinal : Tendsto s atTop atTop := hs.tendsto_atTop
  have hDivergence : ∀ c : Fin m, ∀ᵐ x ∂(μ.restrict O), (∑ i : Fin 4, JLim c i i x) = 0 :=
    FourCoordinateSameRescaledCoulombDivergenceLimit.original_same_rescaled_limit_retains_euclidean_coulomb_divergence
      K O hK hO hOK m M_u M_J hMu hMJ (fun n => u (s n)) (fun n => J (s n))
      (fun n => v (s n)) l (fun n => g (s n)) (fun n => Γ (s n))
      (fun n => hRep (s n)) (fun n => hvBound (s n)) hFieldLimit
      (fun n => hJ (s n)) (fun n => hWD (s n)) (fun n => hInvMeas (s n))
      (fun n => hΓMeas (s n)) (fun ε hε => hCofinal.eventually (hInv ε hε))
      (fun ε hε => hCofinal.eventually (hΓ ε hε)) (fun n => hCoulomb (s n))
      (fun c j i x => JLim c j i x) (fun c j i => ⟨(hGradient c j i).1, (hGradient c j i).2.2⟩)
  have hASDOn : ∀ᵐ x ∂(μ.restrict O), ∀ (c : Fin m) (k : Fin 6),
      FLim c k x + FLim c (ASDGeometry.complementaryPair k) x = 0 :=
    hASD.filter_mono (ae_mono (Measure.restrict_mono_set μ hOK))
  have hDivergenceAll : ∀ᵐ x ∂(μ.restrict O), ∀ c : Fin m, (∑ i : Fin 4, JLim c i i x) = 0 :=
    Filter.eventually_all.2 hDivergence
  have hFlat : ∀ᵐ x ∂(μ.restrict O), ∀ (c : Fin m) (a : Fin 4),
      (∑ j : Fin 4, ∑ i : Fin 4, A j a i * JLim c j i x) =
        -(∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
          qFlat c a d j e i * uLim d j x * uLim e i x) := by
    filter_upwards [hDivergenceAll, hASDOn] with x hTrace hRowsAt
    exact normalize_pointwise_flat_system κ (fun c i => uLim c i x)
      (fun c j i => JLim c j i x) hTrace hRowsAt
  exact ⟨s, JLim, M_F, hs, hMF, hFieldLimit, hGradient, hCurvatureBound,
    hCurvatureLimitBound, hCurvatureWeak, hASD, hDivergence, hFlat⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalLimitFlatCoulombASD
