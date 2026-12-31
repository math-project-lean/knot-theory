import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCoulombNormalization
import KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalLimitFlatCoulombASD
import KnotHolonomy.ProofExecution20261113.FourCoordinateFlatCutoffStrongDerivativeLimit
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCutoffForcingConvergence
import KnotHolonomy.ProofExecution20261113.FourCoordinateOriginalRescaledCoefficientsConverge

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open scoped Matrix.Norms.Elementwise

local instance KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalStrongCutoffLimit.b466GramMeasurableSpace :
    MeasurableSpace (Matrix (Fin 4) (Fin 4) ℝ) := borel _

local instance KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalStrongCutoffLimit.b466GramBorelSpace :
    BorelSpace (Matrix (Fin 4) (Fin 4) ℝ) := ⟨rfl⟩

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalStrongCutoffLimit

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric KnotHolonomy.FullContracts20261013
open MeasureTheory Set Filter
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise BoundedContinuousFunction

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B466:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_65f2f3a960f4_B466_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B466" then
    IO.FS.withFile "B466_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev volume4 : Measure E4 := volume
private abbrev Gram := Matrix (Fin 4) (Fin 4) ℝ
private abbrev Field (m : ℕ) := Fin m → Fin 4 → E4 → ℝ
private abbrev Jet (m : ℕ) := Fin m → Fin 4 → Fin 4 → E4 → ℝ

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

private theorem cutoff_field_converges {K : Set E4} (hK : MeasurableSet K)
    {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχC : HasCompactSupport χ) (hχK : tsupport χ ⊆ K)
    (w : ℕ → E4 → ℝ) (wL : E4 → ℝ) (r : ℕ → ℝ)
    (hw : ∀ n, AEStronglyMeasurable (w n) (volume4.restrict K))
    (hwL : AEStronglyMeasurable wL (volume4.restrict K))
    (hr : ∀ n, 0 ≤ r n) (hrLim : Tendsto r atTop (𝓝 0))
    (hDiff : ∀ n, ∀ᵐ x ∂(volume4.restrict K), ‖w n x - wL x‖ ≤ r n) :
    Tendsto (fun n => eLpNorm (fun x => χ x * (w n x - wL x)) 6 volume4) atTop (𝓝 0) := by
  let ν := volume4.restrict K
  let C := eLpNorm χ 6 ν
  have hχLp : MemLp χ 6 ν :=
    (hχ.continuous.memLp_of_hasCompactSupport (μ := volume4) hχC).mono_measure Measure.restrict_le_self
  have hTop : C ≠ ⊤ := hχLp.eLpNorm_ne_top
  have hBound (n : ℕ) :
      eLpNorm (fun x => χ x * (w n x - wL x)) 6 volume4 ≤ ENNReal.ofReal (r n) * C := by
    let f : E4 → ℝ := fun x => χ x * (w n x - wL x)
    have hIndicator : K.indicator f = f :=
      Set.indicator_eq_self.2 (Function.support_subset_iff'.2 (fun x hx => by
        change χ x * (w n x - wL x) = 0
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (hχK hm)), zero_mul]))
    have hRestrict : eLpNorm f 6 volume4 = eLpNorm f 6 ν := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hK, hIndicator]
    rw [hRestrict]
    calc
      eLpNorm f 6 ν ≤ eLpNorm (r n • χ) 6 ν := by
        apply eLpNorm_mono_ae (hχ.continuous.aestronglyMeasurable.mul ((hw n).sub hwL))
        filter_upwards [hDiff n] with x hx
        change ‖χ x * (w n x - wL x)‖ ≤ ‖(r n • χ) x‖
        rw [norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (hr n), mul_comm (r n)]
        exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = _ := by rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (hr n)]
  have hRate : Tendsto (fun n => ENNReal.ofReal (r n) * C) atTop (𝓝 0) := by
    have hOfReal : Tendsto (ENNReal.ofReal ∘ r) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hrLim
    simpa only [Function.comp_apply, zero_mul] using ENNReal.Tendsto.mul_const hOfReal (Or.inr hTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRate (fun _ => bot_le) hBound

run_cmd recordBoundary "ORIGINAL_COMPACT_REPRESENTATIVE_AND_STRONG_L6_CUTOFF_READY"

private abbrev positivePair (r : Fin 3) : Fin 6 := Fin.castLE (by decide : 3 ≤ 6) r

private abbrev flatSymbol (j a i : Fin 4) : ℝ :=
  let ξ : Fin 4 → ℝ := Pi.single j (1 : ℝ)
  (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
      -ξ 1,  ξ 0, -ξ 3,  ξ 2;
      -ξ 2,  ξ 3,  ξ 0, -ξ 1;
      -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Gram) a i

private abbrev hodgeRow (g : Gram) (a : Fin 3) (k : Fin 6) : ℝ :=
  (if k = positivePair a then 1 else 0) +
    FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (positivePair a) k

private abbrev principalRow (g : Gram) (a j i : Fin 4) : ℝ :=
  Fin.cases (-(g⁻¹ j i)) (fun r : Fin 3 =>
    ∑ k : Fin 6, hodgeRow g r k *
      ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
       (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) a

private abbrev errorCoeff {m : ℕ} (g : Gram) (c : Fin m) (a : Fin 4) (d : Fin m) (j i : Fin 4) : ℝ :=
  if d = c then flatSymbol j a i - principalRow g a j i else 0

private abbrev lowerCoeff {m : ℕ} (g : Gram) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (c : Fin m) (a : Fin 4) (d : Fin m) (i : Fin 4) : ℝ :=
  Fin.cases (if c = d then -(∑ k : Fin 4, ∑ j : Fin 4, g⁻¹ k j * Γ k j i) else 0)
    (fun _ : Fin 3 => 0) a

private abbrev quadraticCoeff {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ) (g : Gram)
    (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4) (e : Fin m) (i : Fin 4) : ℝ :=
  Fin.cases (0 : ℝ) (fun r : Fin 3 =>
    ∑ k : Fin 6, hodgeRow g r k *
      (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then κ c d e else 0)) a

private abbrev residual {m : ℕ} (ζ : Fin m → Fin 6 → E4 → ℝ)
    (c : Fin m) (a : Fin 4) (x : E4) : ℝ :=
  Fin.cases (0 : ℝ) (fun r : Fin 3 => 2 * ζ c (positivePair r) x) a

private theorem residual_measurable {m : ℕ} {ν : Measure E4} {ζ : Fin m → Fin 6 → E4 → ℝ}
    (hζ : ∀ c k, AEStronglyMeasurable (ζ c k) ν) (c : Fin m) (a : Fin 4) :
    AEStronglyMeasurable (residual ζ c a) ν := by
  refine Fin.cases ?_ (fun r => ?_) a
  · exact aestronglyMeasurable_const
  · exact aestronglyMeasurable_const.mul (hζ c (positivePair r))

private theorem residual_abs_le {m : ℕ} (ζ : Fin m → Fin 6 → E4 → ℝ)
    (x : E4) (C : ℝ) (hC : 0 ≤ C) (hζ : ∀ c k, ‖ζ c k x‖ ≤ C) (c : Fin m) (a : Fin 4) :
    ‖residual ζ c a x‖ ≤ 2 * C := by
  refine Fin.cases ?_ (fun r => ?_) a
  · change ‖(0 : ℝ)‖ ≤ 2 * C
    simpa only [norm_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC
  · change ‖(2 : ℝ) * ζ c (positivePair r) x‖ ≤ 2 * C
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hζ c (positivePair r)) (by norm_num)

private abbrev directional (χ : E4 → ℝ) (j : Fin 4) (x : E4) : ℝ := fderiv ℝ χ x (basis j)

private abbrev metricRow {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ)
    (g : E4 → Gram) (Γ : E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (u : Field m) (J : Jet m) (ζ : Fin m → Fin 6 → E4 → ℝ)
    (c : Fin m) (a : Fin 4) (x : E4) : ℝ :=
  residual ζ c a x +
    (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, errorCoeff (g x) c a d j i * J d j i x) +
    (∑ d : Fin m, ∑ i : Fin 4, lowerCoeff (g x) (Γ x) c a d i * u d i x) -
    (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
      quadraticCoeff κ (g x) c a d j e i * u d j x * u e i x)

private abbrev flatQuadratic {m : ℕ} (κ : Fin m → Fin m → Fin m → ℝ)
    (u : Field m) (c : Fin m) (a : Fin 4) (x : E4) : ℝ :=
  ∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
    quadraticCoeff κ (1 : Gram) c a d j e i * u d j x * u e i x

private abbrev commutator {m : ℕ} (χ : E4 → ℝ) (u : Field m)
    (c : Fin m) (a : Fin 4) (x : E4) : ℝ :=
  ∑ j : Fin 4, ∑ i : Fin 4, flatSymbol j a i * directional χ j x * u c i x

private abbrev cutoffContraction {m : ℕ} (χ : E4 → ℝ) (u : Field m) (J : Jet m)
    (c : Fin m) (a : Fin 4) (x : E4) : ℝ :=
  ∑ j : Fin 4, ∑ i : Fin 4, flatSymbol j a i * (χ x * J c j i x + directional χ j x * u c i x)

private theorem cutoffContraction_eq {m : ℕ} (χ : E4 → ℝ) (u : Field m) (J : Jet m)
    (c : Fin m) (a : Fin 4) (x : E4) :
    cutoffContraction χ u J c a x =
      χ x * (∑ j : Fin 4, ∑ i : Fin 4, flatSymbol j a i * J c j i x) + commutator χ u c a x := by
  calc
    _ = ∑ j : Fin 4, ∑ i : Fin 4,
          (χ x * (flatSymbol j a i * J c j i x) + flatSymbol j a i * directional χ j x * u c i x) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp only [commutator, Finset.sum_add_distrib, Finset.mul_sum]

private theorem cutoff_contraction_of_row {m : ℕ} {O : Set E4} (hO : MeasurableSet O) {χ : E4 → ℝ}
    (hχO : tsupport χ ⊆ O) (u : Field m) (J : Jet m) (R : Fin m → Fin 4 → E4 → ℝ)
    (c : Fin m) (a : Fin 4)
    (hRow : (fun x => ∑ j : Fin 4, ∑ i : Fin 4, flatSymbol j a i * J c j i x)
      =ᵐ[volume4.restrict O] R c a) :
    cutoffContraction χ u J c a =ᵐ[volume4] fun x => χ x * R c a x + commutator χ u c a x := by
  filter_upwards [(ae_restrict_iff' hO).1 hRow] with x hx
  rw [cutoffContraction_eq]
  by_cases h : x ∈ O
  · exact congrArg (fun y : ℝ => χ x * y + commutator χ u c a x) (hx h)
  · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => h (hχO hm))
    simp only [hχx, zero_mul]

run_cmd recordBoundary "LITERAL_SIGNED_NORMALIZED_COULOMB_AND_CUTOFF_ROWS_READY"

theorem original_rescaled_same_physical_field_has_strong_w16_cutoff_limit :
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
          (χ x * JLim c j i x + dφ χ j x * uLim c i x)) 6 μ) atTop (𝓝 0)) := by
  intro μ G4 b h S A dφ K O hK hO hOK μK L WD m κ M_u M_J M_ζ hMu hMJ hMζ qFlat F
    u J v l g ρ ζ Γ hRep hvBound hlBound hvLim hJ hWD hg hGram hρ hζ hζBound hRows
    hInvMeas hΓMeas hInv hΓ hCoulomb χ hχ hχC hχO uLim
  obtain ⟨s, JLim, M_F, hs, hMF, hFieldLimit, hGradient, hCurvatureBound, hCurvatureLimitBound,
    hCurvatureWeak, hASD, hDivergence, hFlat⟩ :=
    FourCoordinateSamePhysicalLimitFlatCoulombASD.original_rescaled_same_limit_has_flat_coulomb_asd_system
      K O hK hO hOK m κ M_u M_J M_ζ hMu hMJ hMζ u J v l g ρ ζ Γ
      hRep hvBound hlBound hvLim hJ hWD hg hGram hρ hζ hζBound hRows
      hInvMeas hΓMeas hInv hΓ hCoulomb
  refine ⟨s, JLim, M_F, hs, hMF, hFieldLimit, hGradient, hCurvatureBound, hCurvatureLimitBound,
    hCurvatureWeak, hASD, hDivergence, hFlat, ?_⟩
  let w : ℕ → Field m := fun n => u (s n)
  let wD : ℕ → Jet m := fun n => J (s n)
  let wDLim : Jet m := fun c j i x => JLim c j i x
  have hKAE : ∀ᵐ x ∂μK, x ∈ K := ae_restrict_mem hK.measurableSet
  have hLimValue (c : Fin m) (i : Fin 4) (x : E4) (hx : x ∈ K) :
      l c i ⟨x, hx⟩ = uLim c i x := by
    simp only [uLim, dite_eq_left hx]
  have hRaw (n : ℕ) (c : Fin m) (i : Fin 4) :
      AEStronglyMeasurable (w n c i) μK ∧ ∀ᵐ x ∂μK, ‖w n c i x‖ ≤ M_u :=
    bounded_raw_component hK.measurableSet (v (s n) c i) (hRep (s n) c i) (hvBound (s n) c i)
  have hRawLim (c : Fin m) (i : Fin 4) :
      AEStronglyMeasurable (uLim c i) μK ∧ ∀ᵐ x ∂μK, ‖uLim c i x‖ ≤ M_u :=
    bounded_raw_component hK.measurableSet (l c i)
      (Eventually.of_forall fun x hx => hLimValue c i x hx) (hlBound c i)
  have hDistLim (c : Fin m) (i : Fin 4) :
      Tendsto (fun n => dist (v (s n) c i) (l c i)) atTop (𝓝 0) := by
    simpa only [dist_self] using (hFieldLimit c i).dist (tendsto_const_nhds (x := l c i))
  have hRawDiff (n : ℕ) (c : Fin m) (i : Fin 4) :
      ∀ᵐ x ∂μK, ‖w n c i x - uLim c i x‖ ≤ dist (v (s n) c i) (l c i) := by
    filter_upwards [hKAE, hRep (s n) c i] with x hx hMatch
    have hDist := BoundedContinuousFunction.dist_coe_le_dist
      (f := v (s n) c i) (g := l c i) (⟨x, hx⟩ : K)
    rw [dist_eq_norm, hMatch hx, hLimValue c i x hx] at hDist
    exact hDist
  refine ⟨?_, ?_⟩
  · intro c i
    exact cutoff_field_converges hK.measurableSet hχ hχC (hχO.trans hOK)
      (fun n => w n c i) (uLim c i) (fun n => dist (v (s n) c i) (l c i))
      (fun n => (hRaw n c i).1) (hRawLim c i).1 (fun _ => dist_nonneg)
      (hDistLim c i) (fun n => hRawDiff n c i)
  have hCofinal : Tendsto s atTop atTop := hs.tendsto_atTop
  let gram (n : ℕ) := g (s n)
  let connection (n : ℕ) := Γ (s n)
  let zeta (n : ℕ) := ζ (s n)
  have hMatrixMeas (n : ℕ) : @Measurable E4 Gram _ Matrix.instMeasurableSpace (gram n) :=
    Matrix.measurable_iff.2 fun j i =>
      (continuous_id.matrix_elem j i).measurable.comp (hg (s n))
  obtain ⟨hEMeas, hZMeas, hqMeas, hCoeffSmall⟩ :=
    FourCoordinateOriginalRescaledCoefficientsConverge.original_normalized_rescaled_physical_coefficients_flat_limits
      m κ K gram connection hMatrixMeas
      (fun n => hInvMeas (s n)) (fun n => hΓMeas (s n))
      (fun ε hε => hCofinal.eventually (hGram ε hε))
      (fun ε hε => hCofinal.eventually (hInv ε hε))
      (fun ε hε => hCofinal.eventually (hΓ ε hε))
  let eCoeff (n : ℕ) (c : Fin m) (a : Fin 4) (d : Fin m) (j i : Fin 4) (x : E4) :=
    errorCoeff (gram n x) c a d j i
  let zCoeff (n : ℕ) (c : Fin m) (a : Fin 4) (d : Fin m) (i : Fin 4) (x : E4) :=
    lowerCoeff (gram n x) (connection n x) c a d i
  let qCoeff (n : ℕ) (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4) (e : Fin m) (i : Fin 4) (x : E4) :=
    quadraticCoeff κ (gram n x) c a d j e i
  let ζ4 (n : ℕ) := residual (zeta n)
  have hζMeas (n : ℕ) (c : Fin m) (a : Fin 4) : AEStronglyMeasurable (ζ4 n c a) μK :=
    residual_measurable (fun c k => (hζ (s n) c k).aestronglyMeasurable) c a
  have hζRate : Tendsto (fun n => 2 * (ρ (s n) ^ 2 * M_ζ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_zero] using
      ((((hρ.comp hCofinal).pow 2).mul_const M_ζ).const_mul (2 : ℝ))
  have hSmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ᵐ x ∂μK,
      (∀ c i, ‖w n c i x - uLim c i x‖ ≤ ε) ∧
      (∀ c a, ‖ζ4 n c a x‖ ≤ ε) ∧
      (∀ c a d j i, ‖eCoeff n c a d j i x‖ ≤ ε) ∧
      (∀ c a d i, ‖zCoeff n c a d i x‖ ≤ ε) ∧
      (∀ c a d j e i, ‖qCoeff n c a d j e i x - qFlat c a d j e i‖ ≤ ε) := by
    have hFieldSmall : ∀ᶠ n in atTop, ∀ c i, dist (v (s n) c i) (l c i) ≤ ε :=
      Filter.eventually_all.2 fun c => Filter.eventually_all.2 fun i =>
        (((tendsto_order.1 (hDistLim c i)).2 ε hε)).mono fun _ hn => hn.le
    filter_upwards [hFieldSmall, (tendsto_order.1 hζRate).2 ε hε, hCoeffSmall ε hε]
      with n hFn hζn hCn
    have hFieldAE : ∀ᵐ x ∂μK, ∀ c i, ‖w n c i x - uLim c i x‖ ≤ dist (v (s n) c i) (l c i) :=
      Filter.eventually_all.2 fun c => Filter.eventually_all.2 fun i => hRawDiff n c i
    have hζAE : ∀ᵐ x ∂μK, ∀ c k, ‖zeta n c k x‖ ≤ ρ (s n) ^ 2 * M_ζ :=
      Filter.eventually_all.2 fun c => Filter.eventually_all.2 fun k => hζBound (s n) c k
    filter_upwards [hKAE, hFieldAE, hζAE] with x hx hF hζx
    exact ⟨fun c i => (hF c i).trans (hFn c i), fun c a =>
      (residual_abs_le (zeta n) x _ (mul_nonneg (sq_nonneg _) hMζ) hζx c a).trans hζn.le,
      hCn x hx⟩
  let Q (n : ℕ) (c : Fin m) (a : Fin 4) (x : E4) :=
    χ x * metricRow κ (gram n) (connection n) (w n) (wD n) (zeta n) c a x +
      commutator χ (w n) c a x
  let QLim (c : Fin m) (a : Fin 4) (x : E4) :=
    -(χ x * flatQuadratic κ uLim c a x) + commutator χ uLim c a x
  have hForce (c : Fin m) (a : Fin 4) :
      Tendsto (fun n => eLpNorm (fun x => Q n c a x - QLim c a x) 6 μ) atTop (𝓝 0) :=
    FourCoordinatePhysicalCutoffForcingConvergence.original_physical_flat_cutoff_forcing_converges_strong_l6
      m K hK χ hχ hχC (hχO.trans hOK) w uLim wD ζ4 eCoeff zCoeff qCoeff qFlat M_u M_J hMu hMJ
      (fun n c i => (hRaw n c i).1) (fun c i => (hRawLim c i).1) (fun n => hJ (s n))
      hζMeas hEMeas hZMeas hqMeas (fun n c i => (hRaw n c i).2) (fun c i => (hRawLim c i).2)
      hSmall c a
  obtain ⟨_, _, _, _, hNormRows⟩ :=
    FourCoordinatePhysicalCoulombNormalization.original_metric_coulomb_principal_and_normalized_weak_rows m κ
  have hNormalized (n : ℕ) : ∀ᵐ x ∂(μ.restrict O), ∀ c a,
      (∑ j : Fin 4, ∑ i : Fin 4, flatSymbol j a i * wD n c j i x) =
        metricRow κ (gram n) (connection n) (w n) (wD n) (zeta n) c a x := by
    have hMeasure : μ.restrict O ≤ μK := Measure.restrict_mono_set μ hOK
    filter_upwards [(hCoulomb (s n)).filter_mono (ae_mono hMeasure),
      (hRows (s n)).filter_mono (ae_mono hMeasure)] with x hC hR
    exact hNormRows (gram n x) (connection n x) (fun c i => w n c i x)
      (fun c j i => wD n c j i x) (fun c k => zeta n c k x) hC hR
  have hSourceForce (n : ℕ) (c : Fin m) (a : Fin 4) :
      cutoffContraction χ (w n) (wD n) c a =ᵐ[μ] Q n c a :=
    cutoff_contraction_of_row hO.measurableSet hχO (w n) (wD n)
      (metricRow κ (gram n) (connection n) (w n) (wD n) (zeta n)) c a
      ((hNormalized n).mono fun _ hx => hx c a)
  have hLimitForce (c : Fin m) (a : Fin 4) :
      cutoffContraction χ uLim wDLim c a =ᵐ[μ] QLim c a := by
    have hEq := cutoff_contraction_of_row hO.measurableSet hχO uLim wDLim
      (fun c a x => -(flatQuadratic κ uLim c a x)) c a (hFlat.mono fun _ hx => hx c a)
    simpa only [QLim, mul_neg] using hEq
  have hForceOriginal (c : Fin m) (a : Fin 4) :
      Tendsto (fun n => eLpNorm
        (fun x => cutoffContraction χ (w n) (wD n) c a x - cutoffContraction χ uLim wDLim c a x) 6 μ)
        atTop (𝓝 0) :=
    (hForce c a).congr' (Eventually.of_forall fun n =>
      (eLpNorm_congr_ae ((hSourceForce n c a).sub (hLimitForce c a))).symm)
  let optU (n : Option ℕ) : Field m := n.elim uLim w
  let optJ (n : Option ℕ) : Jet m := n.elim wDLim wD
  let _ : IsFiniteMeasure μK := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hOptU (n : Option ℕ) (c : Fin m) (i : Fin 4) : MemLp (optU n c i) 6 μK := by
    cases n with
    | none => exact MemLp.of_bound (hRawLim c i).1 M_u (hRawLim c i).2
    | some n => exact MemLp.of_bound (hRaw n c i).1 M_u (hRaw n c i).2
  have hOptJ (n : Option ℕ) (c : Fin m) (j i : Fin 4) :
      MemLp (optJ n c j i) 6 μK ∧ WD j (optU n c i) (optJ n c j i) := by
    cases n with
    | none => exact ⟨(hGradient c j i).1, (hGradient c j i).2.2⟩
    | some n => exact ⟨(hJ (s n) c j i).1, hWD (s n) c j i⟩
  exact (FourCoordinateFlatCutoffStrongDerivativeLimit.original_flat_coulomb_cutoff_same_strong_weak_derivative_limit
    m K O hK hO hOK χ hχ hχC hχO optU optJ hOptU hOptJ hForceOriginal).2.2

run_cmd recordBoundary "ACTUAL_SINGLE_PHYSICAL_LIMIT_ALL_EXACT_L6_CUTOFFS_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateSamePhysicalStrongCutoffLimit
