import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalStrongLimitWeakDerivatives
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalWeakCurvatureLimit
import KnotHolonomy.ProofExecution20261113.FourCoordinateRescaledPhysicalASDWeakLimit

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open scoped Matrix.Norms.Elementwise

local instance KnotHolonomy.ProofExecution20261113.FourCoordinateSameRescaledConnectionASDLimit.b448GramMeasurableSpace :
    MeasurableSpace (Matrix (Fin 4) (Fin 4) ℝ) := borel _

local instance KnotHolonomy.ProofExecution20261113.FourCoordinateSameRescaledConnectionASDLimit.b448GramBorelSpace :
    BorelSpace (Matrix (Fin 4) (Fin 4) ℝ) := ⟨rfl⟩

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateSameRescaledConnectionASDLimit

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric KnotHolonomy.FullContracts20261013 MeasureTheory Set Filter
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise BoundedContinuousFunction

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B448:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8835cfe2a698_B448_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B448" then
    IO.FS.withFile "B448_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev coordinateCurvature {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ)
    (a : Fin m → Fin 4 → E4 → ℝ) (D : Fin m → Fin 4 → Fin 4 → E4 → ℝ)
    (c : Fin m) (k : Fin 6) (x : E4) : ℝ :=
  D c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) x -
    D c (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k) x +
      ∑ d : Fin m, ∑ e : Fin m,
        κ c d e * a d (ASDGeometry.pairFirst k) x * a e (ASDGeometry.pairSecond k) x

private theorem curvature_ae_congr {ν : Measure E4} {m : ℕ}
    (κ : Fin m → Fin m → Fin m → ℝ) (a : Fin m → Fin 4 → E4 → ℝ)
    {D D' : Fin m → Fin 4 → Fin 4 → E4 → ℝ}
    (hD : ∀ c j i, D c j i =ᵐ[ν] D' c j i) (c : Fin m) (k : Fin 6) :
    coordinateCurvature κ a D c k =ᵐ[ν] coordinateCurvature κ a D' c k := by
  filter_upwards [hD c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k),
    hD c (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k)] with x hFirst hSecond
  simp only [coordinateCurvature, hFirst, hSecond]

private theorem integral_pairing_congr_left {ν : Measure E4} {a b : E4 → ℝ}
    (h : a =ᵐ[ν] b) (φ : E4 → ℝ) :
    (∫ x : E4, a x * φ x ∂ν) = ∫ x : E4, b x * φ x ∂ν :=
  integral_congr_ae (h.mono fun x hx => congrArg (fun t : ℝ => t * φ x) hx)

run_cmd recordBoundary "RAW_CURVATURE_AE_AND_EXACT_TEST_PAIRING_BRIDGES_READY"

theorem original_rescaled_physical_same_field_weak_asd_curvature_limit :
let μ : Measure E4 := volume;
  let G4 := Matrix (Fin 4) (Fin 4) ℝ;
  let b := fun a : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) a : Fin 6);
  let h := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient;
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
  let F := fun (a : Fin m → Fin 4 → E4 → ℝ) (J : Fin m → Fin 4 → Fin 4 → E4 → ℝ)
        (c : Fin m) (k : Fin 6) (x : E4) =>
    J c (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) x -
    J c (ASDGeometry.pairSecond k) (ASDGeometry.pairFirst k) x +
    ∑ d : Fin m, ∑ e : Fin m,
      κ c d e * a d (ASDGeometry.pairFirst k) x * a e (ASDGeometry.pairSecond k) x;
  ∀ (u : ℕ → Fin m → Fin 4 → E4 → ℝ) (J : ℕ → Fin m → Fin 4 → Fin 4 → E4 → ℝ)
    (v : ℕ → Fin m → Fin 4 → (K →ᵇ ℝ)) (l : Fin m → Fin 4 → (K →ᵇ ℝ))
    (g : ℕ → E4 → G4) (ρ : ℕ → ℝ) (ζ : ℕ → Fin m → Fin 6 → E4 → ℝ),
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
      (∀ᵐ x ∂μK, ∀ (c : Fin m) (k : Fin 6), FLim c k x + FLim c (ASDGeometry.complementaryPair k) x = 0) := by
  intro μ G4 b h dφ K O hK hO hOK μK L WD m κ M_u M_J M_ζ hMu hMJ hMζ F
    u J v l g ρ ζ hRep hvBound hlBound hvLimit hJ hWD hg hGram hρ hζ hζBound hRows uLim
  let : IsFiniteMeasure μK := ⟨by
    change μ.restrict K Set.univ < (⊤ : ℝ≥0∞)
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hK.measure_lt_top⟩
  let N := Fintype.card (Fin m × Fin 4)
  let e : (Fin m × Fin 4) ≃ Fin N := Fintype.equivFin _
  let uFlat (n : ℕ) (a : Fin N) := u n (e.symm a).1 (e.symm a).2
  let jFlat (n : ℕ) (a : Fin N) (j : Fin 4) := J n (e.symm a).1 j (e.symm a).2
  let vFlat (n : ℕ) (a : Fin N) := v n (e.symm a).1 (e.symm a).2
  let lFlat (a : Fin N) := l (e.symm a).1 (e.symm a).2
  obtain ⟨s, gradientFlat, hs, hFieldFlatLimit, hGradientFlatBound, hGradientFlatWeak, hGradientFlatWD⟩ :=
    FourCoordinatePhysicalStrongLimitWeakDerivatives.original_compact_uniform_limit_has_same_weak_derivatives
      K O hK hO hOK N M_J hMJ uFlat jFlat vFlat lFlat
      (fun n a => hRep n (e.symm a).1 (e.symm a).2)
      (fun a => hvLimit (e.symm a).1 (e.symm a).2)
      (fun n a j => (hJ n (e.symm a).1 j (e.symm a).2).1)
      (fun n a j => (hJ n (e.symm a).1 j (e.symm a).2).2)
      (fun n a j => hWD n (e.symm a).1 j (e.symm a).2)
  let JLim : Fin m → Fin 4 → Fin 4 → L := fun c j i => gradientFlat (e (c, i)) j
  have hFieldLimit (c : Fin m) (i : Fin 4) :
      Tendsto (fun n => v (s n) c i) atTop (𝓝 (l c i)) := by
    simpa only [vFlat, lFlat, Equiv.symm_apply_apply] using hFieldFlatLimit (e (c, i))
  have hGradientBound (c : Fin m) (j i : Fin 4) :
      MemLp (fun x : E4 => JLim c j i x) 6 μK ∧
        (eLpNorm (fun x : E4 => JLim c j i x) 6 μK).toReal ≤ M_J :=
    hGradientFlatBound (e (c, i)) j
  have hGradientWeak (c : Fin m) (j i : Fin 4) (φ : L) :
      Tendsto (fun n => ∫ x : E4, J (s n) c j i x * φ x ∂μK) atTop
        (𝓝 (∫ x : E4, JLim c j i x * φ x ∂μK)) := by
    simpa only [jFlat, JLim, Equiv.symm_apply_apply] using hGradientFlatWeak (e (c, i)) j φ
  have hGradientWD (c : Fin m) (j i : Fin 4) :
      WD j (uLim c i) (fun x : E4 => JLim c j i x) := by
    dsimp only [WD, uLim, JLim]
    simpa only [lFlat, Equiv.symm_apply_apply] using hGradientFlatWD (e (c, i)) j
  have hLimitOn (c : Fin m) (i : Fin 4) (x : K) : l c i x = uLim c i x := by
    simp only [uLim, dite_eq_left x.property]
  let hJetL2 (n : ℕ) (c : Fin m) (j i : Fin 4) : MemLp (J (s n) c j i) 2 μK :=
    (hJ (s n) c j i).1.mono_exponent (by norm_num)
  let jetLp (n : ℕ) (c : Fin m) (j i : Fin 4) : L :=
    (hJetL2 n c j i).toLp (J (s n) c j i)
  have hJetRep (n : ℕ) (c : Fin m) (j i : Fin 4) :
      (fun x : E4 => jetLp n c j i x) =ᵐ[μK] J (s n) c j i :=
    (hJetL2 n c j i).coeFn_toLp
  have hJetBound (n : ℕ) (c : Fin m) (j i : Fin 4) :
      MemLp (fun x : E4 => jetLp n c j i x) 6 μK ∧
        (eLpNorm (fun x : E4 => jetLp n c j i x) 6 μK).toReal ≤ M_J := by
    refine ⟨(hJ (s n) c j i).1.ae_eq (hJetRep n c j i).symm, ?_⟩
    rw [eLpNorm_congr_ae (hJetRep n c j i)]
    exact (hJ (s n) c j i).2
  have hJetWeak (c : Fin m) (j i : Fin 4) (φ : L) :
      Tendsto (fun n => ∫ x : E4, jetLp n c j i x * φ x ∂μK) atTop
        (𝓝 (∫ x : E4, JLim c j i x * φ x ∂μK)) := by
    have hPair (n : ℕ) := integral_pairing_congr_left (hJetRep n c j i) (fun x : E4 => φ x)
    simpa only [hPair] using hGradientWeak c j i φ
  obtain ⟨M_F, hMF, hCurvatureLpBound, hCurvatureLimitBound, hCurvatureLpWeak⟩ :=
    FourCoordinatePhysicalWeakCurvatureLimit.original_same_physical_four_coordinate_curvature_weak_limit
      K hK m κ M_u M_J hMu hMJ (fun n => u (s n)) uLim (fun n => v (s n)) l
      (fun n c i => hRep (s n) c i) hLimitOn
      (fun n c i => hvBound (s n) c i) hlBound hFieldLimit
      jetLp JLim hJetBound hGradientBound hJetWeak
  let curvatureOnLp (n : ℕ) (c : Fin m) (k : Fin 6) :=
    F (u (s n)) (fun d j i x => jetLp n d j i x) c k
  let curvatureRaw (n : ℕ) (c : Fin m) (k : Fin 6) :=
    F (u (s n)) (J (s n)) c k
  let FLim (c : Fin m) (k : Fin 6) := F uLim (fun d j i x => JLim d j i x) c k
  have hRawRep (n : ℕ) (c : Fin m) (k : Fin 6) :
      curvatureOnLp n c k =ᵐ[μK] curvatureRaw n c k :=
    curvature_ae_congr κ (u (s n)) (hJetRep n) c k
  have hRawBound (n : ℕ) (c : Fin m) (k : Fin 6) :
      MemLp (curvatureRaw n c k) 6 μK ∧
        (eLpNorm (curvatureRaw n c k) 6 μK).toReal ≤ M_F := by
    have hNorm : MemLp (curvatureOnLp n c k) 6 μK ∧
        (eLpNorm (curvatureOnLp n c k) 6 μK).toReal ≤ M_F := hCurvatureLpBound n c k
    refine ⟨hNorm.1.ae_eq (hRawRep n c k), ?_⟩
    rw [← eLpNorm_congr_ae (hRawRep n c k)]
    exact hNorm.2
  have hRawWeak (c : Fin m) (k : Fin 6) (ψ : E4 → ℝ) (hψ : MemLp ψ ((6 : ℝ≥0∞) / 5) μK) :
      Tendsto (fun n => ∫ x : E4, curvatureRaw n c k x * ψ x ∂μK) atTop
        (𝓝 (∫ x : E4, FLim c k x * ψ x ∂μK)) := by
    have hOnLp : Tendsto (fun n => ∫ x : E4, curvatureOnLp n c k x * ψ x ∂μK) atTop
        (𝓝 (∫ x : E4, FLim c k x * ψ x ∂μK)) := hCurvatureLpWeak c k ψ hψ
    have hPair (n : ℕ) := integral_pairing_congr_left (hRawRep n c k) ψ
    simpa only [hPair] using hOnLp
  have hCofinal : Tendsto s atTop atTop := hs.tendsto_atTop
  have hGramSubseq (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ x ∈ K, ‖g (s n) x - 1‖ ≤ ε :=
    hCofinal.eventually (hGram ε hε)
  have hρSubseq : Tendsto (fun n => ρ (s n)) atTop (𝓝 0) := hρ.comp hCofinal
  have hASD :=
    FourCoordinateRescaledPhysicalASDWeakLimit.original_rescaled_physical_weak_curvature_has_flat_metric_asd_rows
      K hK m M_F M_ζ hMF hMζ (fun n => g (s n)) (fun n => ρ (s n)) curvatureRaw
      (fun n => ζ (s n)) FLim (fun n => hg (s n)) hGramSubseq hρSubseq
      hRawBound (fun c k => (hCurvatureLimitBound c k).1) hRawWeak
      (fun n => hζ (s n)) (fun n => hζBound (s n)) (fun n => hRows (s n))
  exact ⟨s, JLim, M_F, hs, hMF, hFieldLimit,
    (fun c j i => ⟨(hGradientBound c j i).1, (hGradientBound c j i).2, hGradientWD c j i⟩),
    hRawBound, hCurvatureLimitBound, hRawWeak, hASD⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateSameRescaledConnectionASDLimit
