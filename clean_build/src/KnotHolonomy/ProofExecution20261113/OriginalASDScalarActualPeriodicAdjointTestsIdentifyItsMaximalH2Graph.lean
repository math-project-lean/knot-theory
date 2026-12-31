import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyPeriodicInversePreservesActualRealCoefficientJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalTorusJetsAbsorbTheActualPositiveShift
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1159:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a34099402dcd_B1159_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

local instance fixedUnitCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev Phys := EuclideanSpace ℝ (Fin 4)
private abbrev Mode := Fin 4 → ℤ
private abbrev Color (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev Torus := UnitAddTorus (Fin 4)
private abbrev torusVolume := (volume : Measure Torus)
private abbrev ScalarLp := Lp ℂ 2 torusVolume
private abbrev VectorLp (r : ℕ) := Lp (Color r) 2 torusVolume
private abbrev Event (r : ℕ) := VectorLp r →L[ℝ] VectorLp r
private abbrev EndColor (r : ℕ) := Color r →L[ℝ] Color r
private abbrev FB : HilbertBasis Mode ℂ ScalarLp := UnitAddTorus.mFourierBasis
private abbrev period : ℝ := 2 * Real.pi
private abbrev lattice (n : Mode) : Phys := WithLp.toLp 2 (fun i => period * (n i : ℝ))
private abbrev physicalRead (z : Torus) : Phys :=
  WithLp.toLp 2 (period • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
private abbrev dir (i : Fin 4) : Phys := EuclideanSpace.single i 1
private abbrev weight (k : Mode) : ℝ := 1 + ∑ i : Fin 4, (k i : ℝ)^2

private abbrev coord {r : ℕ} (s : Fin r) : Color r →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) s)

private abbrev coeff {r : ℕ} (s : Fin r) : VectorLp r →L[ℝ] ScalarLp :=
  (coord s).compLpL 2 torusVolume

private theorem modal_ext {r : ℕ} {a b : VectorLp r}
    (h : ∀ s k, FB.repr (coeff s a) k = FB.repr (coeff s b) k) : a = b := by
  have hcoeff (s : Fin r) : coeff s a = coeff s b := by
    apply FB.repr.injective
    ext k
    exact h s k
  have hvalue (s : Fin r) : ∀ᵐ z ∂torusVolume, a z s = b z s := by
    filter_upwards [(coord s).coeFn_compLpL a, (coord s).coeFn_compLpL b] with z ha hb
    have hz := congrArg (fun c : ScalarLp => c z) (hcoeff s)
    change coeff s a z = coeff s b z at hz
    rw [ha, hb] at hz
    exact Complex.ofReal_injective hz
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hvalue] with z hz
  exact PiLp.ext hz

private theorem scalar_multiplier_norm {r : ℕ} (L : Event r) (a : Phys → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (ha : ∀ x, |a x| ≤ ε)
    (hL : ∀ f : VectorLp r, ∀ᵐ z ∂torusVolume, L f z = a (physicalRead z) • f z) :
    ‖L‖ ≤ ε := by
  apply L.opNorm_le_bound hε
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hL f] with z hz
  rw [hz, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (ha (physicalRead z)) (norm_nonneg _)

private theorem choose_common_shift (M γ : ℝ) (hM : 0 ≤ M) (hγ : 0 < γ) :
    ∃ shift : ℝ, 1 ≤ shift ∧ 4 * M * (Real.sqrt shift)⁻¹ + M * shift⁻¹ ≤ γ / 2 := by
  let K := max 1 (10 * M / γ)
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hKsq : K ≤ K ^ 2 := by nlinarith
  have hKlarge : 10 * M ≤ K * γ :=
    (div_le_iff₀ hγ).mp (le_max_right _ _)
  refine ⟨K ^ 2, hK.trans hKsq, ?_⟩
  rw [Real.sqrt_sq hKpos.le]
  have hInv : (K ^ 2)⁻¹ ≤ K⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hKpos hKsq
  calc
    _ ≤ 4 * M * K⁻¹ + M * K⁻¹ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hInv hM)
    _ = (5 * M) / K := by rw [div_eq_mul_inv]; ring
    _ ≤ γ / 2 := (div_le_iff₀ hKpos).mpr (by nlinarith)

private theorem inverse_near_one {r : ℕ} (K : Event r) (γ : ℝ)
    (hγ : 0 < γ) (hK : ‖K‖ ≤ 1 - γ / 2) :
    ∃ V : Event r, V * (1 + K) = 1 ∧ (1 + K) * V = 1 ∧ ‖V‖ ≤ 2 / γ := by
  have hs : ‖-K‖ < 1 := by rw [norm_neg]; linarith
  let V : Event r := ∑' n : ℕ, (-K) ^ n
  have hL : V * (1 + K) = 1 := by
    simpa only [sub_neg_eq_add] using geom_series_mul_neg (-K) hs
  have hR : (1 + K) * V = 1 := by
    simpa only [sub_neg_eq_add] using mul_neg_geom_series (-K) hs
  refine ⟨V, hL, hR, ?_⟩
  have hre : V = 1 - K * V := by
    apply eq_sub_of_add_eq
    simpa only [add_mul, one_mul] using hR
  have h := calc
    ‖V‖ = ‖1 - K * V‖ := congrArg norm hre
    _ ≤ ‖(1 : Event r)‖ + ‖K * V‖ := norm_sub_le _ _
    _ ≤ 1 + (1 - γ / 2) * ‖V‖ := add_le_add ContinuousLinearMap.norm_id_le
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _)))
  exact (le_div_iff₀ hγ).mpr (by nlinarith)

private theorem inverse_on_same_input {r : ℕ} (P U L V : Event r)
    (hUL : U * L = 1) (hLeft : V * (P * U) = 1) (hRight : (P * U) * V = 1) :
    (U * V) * P = 1 ∧ P * (U * V) = 1 := by
  refine ⟨?_, ?_⟩
  · calc
      U * V * P = (U * V * P) * (U * L) := by rw [hUL, mul_one]
      _ = U * (V * (P * U)) * L := by simp only [mul_assoc]
      _ = 1 := by rw [hLeft, mul_one, hUL]
  · simpa only [mul_assoc] using hRight

private theorem finite_norm_le {ι R : Type} [Fintype ι] [SeminormedAddCommGroup R]
    (f : ι → R) (c : ℝ) (h : ∀ i, ‖f i‖ ≤ c) :
    ‖∑ i, f i‖ ≤ (Fintype.card ι : ℝ) * c := by
  calc
    ‖∑ i, f i‖ ≤ ∑ i, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, c := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

private theorem perturbation_bound {r : ℕ}
    (Au X : Fin 4 → Fin 4 → Event r) (B Y : Fin 4 → Event r)
    (C J : Event r) (M ε shift : ℝ)
    (hAu : ∀ i j, ‖Au i j‖ ≤ ε) (hX : ∀ i j, ‖X i j‖ ≤ 1)
    (hB : ∀ i, ‖B i‖ ≤ M) (hY : ∀ i, ‖Y i‖ ≤ (Real.sqrt shift)⁻¹)
    (hC : ‖C‖ ≤ M) (hJ : ‖J‖ ≤ shift⁻¹) :
    ‖(∑ i, ∑ j, Au i j * X i j) + (∑ i, B i * Y i) + C * J‖ ≤
      16 * ε + (4 * M * (Real.sqrt shift)⁻¹ + M * shift⁻¹) := by
  have hM : 0 ≤ M := (norm_nonneg C).trans hC
  have hP (i j : Fin 4) : ‖Au i j * X i j‖ ≤ ε := by
    calc
      _ ≤ ‖Au i j‖ * ‖X i j‖ := norm_mul_le _ _
      _ ≤ ‖Au i j‖ * 1 := mul_le_mul_of_nonneg_left (hX i j) (norm_nonneg _)
      _ ≤ ε := by simpa only [mul_one] using hAu i j
  have hPsum : ‖∑ i, ∑ j, Au i j * X i j‖ ≤ 16 * ε := by
    have h := finite_norm_le (fun i => ∑ j, Au i j * X i j) (4 * ε) (fun i => by
      simpa using finite_norm_le (fun j => Au i j * X i j) ε (hP i))
    norm_num at h
    linarith
  have hBterm (i : Fin 4) : ‖B i * Y i‖ ≤ M * (Real.sqrt shift)⁻¹ :=
    (norm_mul_le _ _).trans (mul_le_mul (hB i) (hY i) (norm_nonneg _) hM)
  have hBsum : ‖∑ i, B i * Y i‖ ≤ 4 * (M * (Real.sqrt shift)⁻¹) := by
    simpa using finite_norm_le (fun i => B i * Y i) _ hBterm
  have hCterm : ‖C * J‖ ≤ M * shift⁻¹ :=
    (norm_mul_le _ _).trans (mul_le_mul hC hJ (norm_nonneg _) hM)
  calc
    _ ≤ (‖∑ i, ∑ j, Au i j * X i j‖ + ‖∑ i, B i * Y i‖) + ‖C * J‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (16 * ε + 4 * (M * (Real.sqrt shift)⁻¹)) + M * shift⁻¹ :=
      add_le_add (add_le_add hPsum hBsum) hCterm
    _ = _ := by ring

run_cmd recordBoundary "ACTUAL_SHIFT_INVERSE_AND_BOUNDS_HELPERS"

private abbrev physicalOperator {r : ℕ} (a : Fin 4 → Fin 4 → Phys → ℝ)
    (b : Fin 4 → Phys → EndColor r) (c : Phys → EndColor r)
    (v : Phys → Color r) (x : Phys) : Color r :=
  -(∑ i : Fin 4, fderiv ℝ (fun y => fderiv ℝ v y (dir i)) x (dir i)) +
  (∑ i : Fin 4, ∑ j : Fin 4, a i j x •
    fderiv ℝ (fun y => fderiv ℝ v y (dir j)) x (dir i)) +
  (∑ i : Fin 4, b i x (fderiv ℝ v x (dir i))) + c x (v x)

private abbrev combineJets {r : ℕ} (Au : Fin 4 → Fin 4 → Event r)
    (Bu : Fin 4 → Event r) (Cu : Event r) (x0 : VectorLp r)
    (x1 : Fin 4 → VectorLp r) (x2 : Fin 4 → Fin 4 → VectorLp r) : VectorLp r :=
  -(∑ i, x2 i i) + (∑ i, ∑ j, Au i j (x2 i j)) +
    (∑ i, Bu i (x1 i)) + Cu x0

private theorem ae_sum_read {r : ℕ} {ι : Type} [Fintype ι]
    (G : ι → VectorLp r) (g : ι → Torus → Color r)
    (h : ∀ i, ∀ᵐ z ∂torusVolume, G i z = g i z) :
    ∀ᵐ z ∂torusVolume, (∑ i, G i) z = ∑ i, g i z := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ G, ae_all_iff.mpr h] with z hz hh
  rw [hz]
  exact Finset.sum_congr rfl fun i _ => hh i

private theorem physical_jet_read {r : ℕ}
    (a : Fin 4 → Fin 4 → Phys → ℝ) (b : Fin 4 → Phys → EndColor r) (c : Phys → EndColor r)
    (Au : Fin 4 → Fin 4 → Event r) (Bu : Fin 4 → Event r) (Cu : Event r)
    (hA : ∀ f i j, ∀ᵐ z ∂torusVolume, Au i j f z = a i j (physicalRead z) • f z)
    (hB : ∀ f i, ∀ᵐ z ∂torusVolume, Bu i f z = b i (physicalRead z) (f z))
    (hC : ∀ f, ∀ᵐ z ∂torusVolume, Cu f z = c (physicalRead z) (f z))
    (v : Phys → Color r) (x0 : VectorLp r) (x1 : Fin 4 → VectorLp r)
    (x2 : Fin 4 → Fin 4 → VectorLp r)
    (h0 : ∀ᵐ z ∂torusVolume, x0 z = v (physicalRead z))
    (h1 : ∀ i, ∀ᵐ z ∂torusVolume, x1 i z = fderiv ℝ v (physicalRead z) (dir i))
    (h2 : ∀ i j, ∀ᵐ z ∂torusVolume, x2 i j z =
      fderiv ℝ (fun y => fderiv ℝ v y (dir j)) (physicalRead z) (dir i)) :
    ∀ᵐ z ∂torusVolume, (combineJets Au Bu Cu x0 x1 x2) z =
      physicalOperator a b c v (physicalRead z) := by
  let d2 (i j : Fin 4) (z : Torus) :=
    fderiv ℝ (fun y => fderiv ℝ v y (dir j)) (physicalRead z) (dir i)
  have hAu (i j : Fin 4) : ∀ᵐ z ∂torusVolume, Au i j (x2 i j) z =
      a i j (physicalRead z) • d2 i j z := by
    filter_upwards [hA (x2 i j) i j, h2 i j] with z hz hh
    rw [hz, hh]
  have hBu (i : Fin 4) : ∀ᵐ z ∂torusVolume, Bu i (x1 i) z =
      b i (physicalRead z) (fderiv ℝ v (physicalRead z) (dir i)) := by
    filter_upwards [hB (x1 i) i, h1 i] with z hz hh
    rw [hz, hh]
  have hCu : ∀ᵐ z ∂torusVolume, Cu x0 z = c (physicalRead z) (v (physicalRead z)) := by
    filter_upwards [hC x0, h0] with z hz hh
    rw [hz, hh]
  have hDiag := ae_sum_read (fun i => x2 i i) (fun i => d2 i i) (fun i => h2 i i)
  have hPrincipal := ae_sum_read (fun i => ∑ j, Au i j (x2 i j))
    (fun i z => ∑ j, a i j (physicalRead z) • d2 i j z)
    (fun i => ae_sum_read (fun j => Au i j (x2 i j))
      (fun j z => a i j (physicalRead z) • d2 i j z) (hAu i))
  have hLower := ae_sum_read (fun i => Bu i (x1 i))
    (fun i z => b i (physicalRead z) (fderiv ℝ v (physicalRead z) (dir i))) hBu
  let Q0 := ∑ i, x2 i i
  have hDiagNeg : (fun z : Torus => -Q0 z) =ᵐ[torusVolume]
      fun z => -(∑ i, d2 i i z) := by
    filter_upwards [hDiag] with z hz
    rw [show Q0 z = ∑ i, d2 i i z from hz]
  let Q2 := ∑ i, ∑ j, Au i j (x2 i j)
  let Q1 := ∑ i, Bu i (x1 i)
  exact (Lp.coeFn_add (-Q0 + Q2 + Q1) (Cu x0)).trans
    (((Lp.coeFn_add (-Q0 + Q2) Q1).trans
      (((Lp.coeFn_add (-Q0) Q2).trans (((Lp.coeFn_neg Q0).trans hDiagNeg).add hPrincipal)).add
        hLower)).add hCu)

private theorem add_shift_read {r : ℕ} (l : ℝ) (v w : Phys → Color r)
    (x0 y : VectorLp r)
    (h0 : ∀ᵐ z ∂torusVolume, x0 z = v (physicalRead z))
    (hy : ∀ᵐ z ∂torusVolume, y z = w (physicalRead z)) :
    ∀ᵐ z ∂torusVolume, (y + l • x0) z = w (physicalRead z) + l • v (physicalRead z) := by
  filter_upwards [Lp.coeFn_add y (l • x0), Lp.coeFn_smul l x0, h0, hy] with z ha hb hc hd
  rw [ha]
  change y z + (l • x0) z = _
  rw [hb]
  change y z + l • x0 z = _
  rw [hc, hd]

private theorem combined_tendsto {r : ℕ}
    (Au : Fin 4 → Fin 4 → Event r) (Bu : Fin 4 → Event r) (Cu : Event r)
    (u0 : ℕ → VectorLp r) (u1 : Fin 4 → ℕ → VectorLp r) (u2 : Fin 4 → Fin 4 → ℕ → VectorLp r)
    (v0 : VectorLp r) (v1 : Fin 4 → VectorLp r) (v2 : Fin 4 → Fin 4 → VectorLp r)
    (h0 : Tendsto u0 atTop (𝓝 v0))
    (h1 : ∀ i, Tendsto (u1 i) atTop (𝓝 (v1 i)))
    (h2 : ∀ i j, Tendsto (u2 i j) atTop (𝓝 (v2 i j))) :
    Tendsto (fun n => combineJets Au Bu Cu (u0 n) (fun i => u1 i n) (fun i j => u2 i j n))
      atTop (𝓝 (combineJets Au Bu Cu v0 v1 v2)) := by
  exact (((tendsto_finsetSum Finset.univ fun i _ => h2 i i).neg.add
    (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
      ((Au i j).continuous.tendsto _).comp (h2 i j))).add
    (tendsto_finsetSum Finset.univ fun i _ => ((Bu i).continuous.tendsto _).comp (h1 i))).add
    ((Cu.continuous.tendsto _).comp h0)

private theorem inner_congr_physical {r : ℕ} (f g : VectorLp r) (u v : Torus → Color r)
    (hf : ∀ᵐ z ∂torusVolume, f z = u z) (hg : ∀ᵐ z ∂torusVolume, g z = v z) :
    inner ℝ f g = ∫ z : Torus, inner ℝ (u z) (v z) ∂torusVolume := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hg] with z hz hw
  rw [hz, hw]

run_cmd recordBoundary "REAL_PHYSICAL_HAAR_JET_READ_AND_STRONG_LIMIT_HELPERS"

set_option linter.unusedTactic false in
theorem the_actual_periodic_weak_adjoint_graph_is_the_same_strong_H2_graph :
∀ r : ℕ,
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let E := EuclideanSpace ℝ (Fin 4);
  let C := EuclideanSpace ℝ (Fin r);
  let A := UnitAddTorus (Fin 4);
  let μ := (volume : Measure A);
  let H := Lp C 2 μ;
  let LC := Lp ℂ 2 μ;
  let F : HilbertBasis (Fin 4 → ℤ) ℂ LC := UnitAddTorus.mFourierBasis;
  let coeff := fun s : Fin r =>
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) s)).compLpL 2 μ;
  let q := fun k : Fin 4 → ℤ => 1 + ∑ i : Fin 4, (k i : ℝ)^2;
  let period := 2 * Real.pi;
  let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun i => period * (n i : ℝ)) : E);
  let physRead := fun z : A => (WithLp.toLp 2
    (period • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : E);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let EndC := C →L[ℝ] C;
  let IC := ContinuousLinearMap.id ℝ C;
  let IH := ContinuousLinearMap.id ℝ H;
  ∀ (J : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
    (∀ (f : H) s k, F.repr (coeff s (J f)) k = ((q k : ℂ)⁻¹) * F.repr (coeff s f) k) →
    (∀ (f : H) s i k,
      F.repr (coeff s (D i f)) k = (Complex.I * (k i : ℂ)) * F.repr (coeff s (J f)) k) →
    (∀ (f : H) s i j k, F.repr (coeff s (T i j f)) k =
      (Complex.I * (k i : ℂ)) * (Complex.I * (k j : ℂ)) * F.repr (coeff s (J f)) k) →
    J - (∑ i : Fin 4, T i i) = IH →
    ∀ (a : Fin 4 → Fin 4 → E → ℝ) (b : Fin 4 → E → EndC) (c : E → EndC) (ε : ℝ),
      0 ≤ ε → 16 * ε < 1 → (∀ i j x, |a i j x| ≤ ε) →
      (∀ i j, ContDiff ℝ ∞ (a i j)) → (∀ i, ContDiff ℝ ∞ (b i)) → ContDiff ℝ ∞ c →
      (∀ (n : Fin 4 → ℤ) x, (∀ i j, a i j (x+lattice n) = a i j x) ∧
        (∀ i, b i (x+lattice n) = b i x) ∧ c (x+lattice n) = c x) →
      let bstar := fun (j : Fin 4) (x : E) =>
        ((∑ i : Fin 4, (fderiv ℝ (a i j) x (dir i) + fderiv ℝ (a j i) x (dir i))) • IC) -
          (b j x).adjoint;
      let cstar := fun x : E =>
        ((∑ i : Fin 4, ∑ j : Fin 4, fderiv ℝ (fun y => fderiv ℝ (a i j) y (dir j)) x (dir i)) • IC) -
          (∑ i : Fin 4, (fderiv ℝ (b i) x (dir i)).adjoint) + (c x).adjoint;
      let Pphys := fun (B : Fin 4 → E → EndC) (Z : E → EndC) (u : E → C) (x : E) =>
        -(∑ i : Fin 4, fderiv ℝ (fun y => fderiv ℝ u y (dir i)) x (dir i)) +
        (∑ i : Fin 4, ∑ j : Fin 4,
          (a i j x) • fderiv ℝ (fun y => fderiv ℝ u y (dir j)) x (dir i)) +
        (∑ i : Fin 4, B i x (fderiv ℝ u x (dir i))) + Z x (u x);
      ∀ (Au : Fin 4 → Fin 4 → H →L[ℝ] H) (Bu Bs : Fin 4 → H →L[ℝ] H) (Cu Cs : H →L[ℝ] H),
        (∀ (f : H) i j, (fun z : A => Au i j f z) =ᵐ[μ] fun z => a i j (physRead z) • f z) →
        (∀ (f : H) i, (fun z : A => Bu i f z) =ᵐ[μ] fun z => b i (physRead z) (f z)) →
        (∀ (f : H) i, (fun z : A => Bs i f z) =ᵐ[μ] fun z => bstar i (physRead z) (f z)) →
        (∀ f : H, (fun z : A => Cu f z) =ᵐ[μ] fun z => c (physRead z) (f z)) →
        (∀ f : H, (fun z : A => Cs f z) =ᵐ[μ] fun z => cstar (physRead z) (f z)) →
        let Pnorm := fun (B : Fin 4 → H →L[ℝ] H) (Z : H →L[ℝ] H) =>
          (-(∑ i : Fin 4, T i i)) + (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
          (∑ i : Fin 4, (B i).comp (D i)) + Z.comp J;
        let P := Pnorm Bu Cu;
        let Ps := Pnorm Bs Cs;
        ∃ (lambda : ℝ) (Rp Rs : H →L[ℝ] H),
          1 ≤ lambda ∧ let Pp := P + lambda • J; let Psp := Ps + lambda • J;
          Rp.comp Pp = IH ∧ Pp.comp Rp = IH ∧ Rs.comp Psp = IH ∧ Psp.comp Rs = IH ∧
          ‖Rp‖ ≤ 2 / (1 - 16 * ε) ∧ ‖Rs‖ ≤ 2 / (1 - 16 * ε) ∧
          ∀ u g : H,
            (∀ phi : E → C, ContDiff ℝ ∞ phi → (∀ (n : Fin 4 → ℤ) x, phi (x+lattice n) = phi x) →
              ∀ v h : H,
                (fun z : A => v z) =ᵐ[μ] (fun z => phi (physRead z)) →
                (fun z : A => h z) =ᵐ[μ] (fun z => Pphys bstar cstar phi (physRead z)) →
                inner ℝ u h = inner ℝ g v) ↔
            let f := Rp (g + lambda • u);
            J f = u ∧ P f = g ∧ ‖f‖ ≤ (2 / (1 - 16 * ε)) * (‖g‖ + lambda * ‖u‖)

:= by
  classical
  intro r
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  intro J D T hJ hD hT hFlat a b c ε hε hSmall hAε ha hb hc hper
    Au Bu Bs Cu Cs hAu hBu hBs hCu hCs
  let H := VectorLp r
  let I := ContinuousLinearMap.id ℝ H
  let IC := ContinuousLinearMap.id ℝ (Color r)
  let bstar (j : Fin 4) (x : Phys) :=
    ((∑ i : Fin 4, (fderiv ℝ (a i j) x (dir i) + fderiv ℝ (a j i) x (dir i))) • IC) -
      (b j x).adjoint
  let cstar (x : Phys) :=
    ((∑ i : Fin 4, ∑ j : Fin 4,
      fderiv ℝ (fun y => fderiv ℝ (a i j) y (dir j)) x (dir i)) • IC) -
      (∑ i : Fin 4, (fderiv ℝ (b i) x (dir i)).adjoint) + (c x).adjoint
  let Pnorm (B : Fin 4 → Event r) (Z : Event r) : Event r :=
    (-(∑ i : Fin 4, T i i)) + (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
      (∑ i : Fin 4, (B i).comp (D i)) + Z.comp J
  let P := Pnorm Bu Cu
  let Ps := Pnorm Bs Cs
  have hPnorm (B : Fin 4 → Event r) (Z : Event r) (f : H) :
      Pnorm B Z f = combineJets Au B Z (J f) (fun i => D i f) (fun i j => T i j f) := by
    simp only [Pnorm, combineJets, add_apply, neg_apply, sum_apply, ContinuousLinearMap.comp_apply]
  let M : ℝ := (∑ i, ‖Bu i‖) + (∑ i, ‖Bs i‖) + ‖Cu‖ + ‖Cs‖
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hMbu (i : Fin 4) : ‖Bu i‖ ≤ M :=
    (Finset.single_le_sum (f := fun j => ‖Bu j‖) (fun j _ => norm_nonneg (Bu j))
      (Finset.mem_univ i)).trans (by
      dsimp only [M]
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg (Bs j),
        norm_nonneg Cu, norm_nonneg Cs])
  have hMbs (i : Fin 4) : ‖Bs i‖ ≤ M :=
    (Finset.single_le_sum (f := fun j => ‖Bs j‖) (fun j _ => norm_nonneg (Bs j))
      (Finset.mem_univ i)).trans (by
      dsimp only [M]
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg (Bu j),
        norm_nonneg Cu, norm_nonneg Cs])
  have hMcu : ‖Cu‖ ≤ M := by
    dsimp only [M]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg (Bu j),
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg (Bs j), norm_nonneg Cs]
  have hMcs : ‖Cs‖ ≤ M := by
    dsimp only [M]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg (Bu j),
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg (Bs j), norm_nonneg Cu]
  let γ : ℝ := 1 - 16 * ε
  have hγ : 0 < γ := sub_pos.mpr hSmall
  obtain ⟨shift, hShift, hSmallLower⟩ := choose_common_shift M γ hM0 hγ
  obtain ⟨U, hU, hUn, hJn, hDn, hTn, _, _, _, hFlatShift, _⟩ :=
    OriginalASDSamePhysicalTorusJetsAbsorbTheActualPositiveShift.the_same_real_scalar_H2_graph_has_the_exact_shift_and_uniform_lower_estimates
      r J D T hJ hD hT shift hShift
  let Pp := P + shift • J
  let Psp := Ps + shift • J
  let Pert (B : Fin 4 → Event r) (Z : Event r) : Event r :=
    (∑ i : Fin 4, ∑ j : Fin 4, Au i j * (T i j * U)) +
      (∑ i : Fin 4, B i * (D i * U)) + Z * (J * U)
  have hPert (B : Fin 4 → Event r) (Z : Event r)
      (hB : ∀ i, ‖B i‖ ≤ M) (hZ : ‖Z‖ ≤ M) :
      ‖Pert B Z‖ ≤ 1 - γ / 2 := by
    have hAn (i j : Fin 4) : ‖Au i j‖ ≤ ε :=
      scalar_multiplier_norm (Au i j) (a i j) ε hε (hAε i j) (fun f => hAu f i j)
    have hBound := perturbation_bound Au (fun i j => T i j * U) B (fun i => D i * U)
      Z (J * U) M ε shift hAn hTn hB hDn hZ hJn
    exact hBound.trans (by dsimp only [γ] at hSmallLower ⊢; linarith)
  have hFlatAt (f : H) : J f - ∑ i : Fin 4, T i i f = f := by
    have he := congrArg (fun m : Event r => m f) hFlat
    change (J - ∑ i : Fin 4, T i i) f = f at he
    simpa only [sub_apply, sum_apply] using he
  have hShiftAt (f : H) : shift • J (U f) - ∑ i : Fin 4, T i i (U f) = f := by
    have he := congrArg (fun m : Event r => m f) hFlatShift
    change (shift • (J.comp U) - ∑ i : Fin 4, (T i i).comp U) f = f at he
    simpa only [sub_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply] using he
  have hMulApp (A B : Event r) (f : H) : (A * B) f = A (B f) := rfl
  have hShiftOp (B : Fin 4 → Event r) (Z : Event r) :
      (Pnorm B Z + shift • J) * U = 1 + Pert B Z := by
    apply ContinuousLinearMap.ext
    intro f
    change Pnorm B Z (U f) + shift • J (U f) = f + Pert B Z f
    calc
      _ = (shift • J (U f) - ∑ i : Fin 4, T i i (U f)) + Pert B Z f := by
        simp only [Pnorm, Pert, add_apply, sum_apply, neg_apply, hMulApp, ContinuousLinearMap.comp_apply]
        abel
      _ = _ := by rw [hShiftAt]
  let L : Event r := 1 + (shift - 1) • J
  have hLU : L * U = 1 := by
    apply ContinuousLinearMap.ext
    intro f
    change U f + (shift - 1) • J (U f) = f
    calc
      _ = (J (U f) - ∑ i : Fin 4, T i i (U f)) + (shift - 1) • J (U f) :=
        congrArg (fun w : H => w + (shift - 1) • J (U f)) (hFlatAt (U f)).symm
      _ = shift • J (U f) - ∑ i : Fin 4, T i i (U f) := by
        rw [sub_smul, one_smul]
        abel
      _ = f := hShiftAt f
  have hUJ : U * J = J * U := by
    apply ContinuousLinearMap.ext
    intro f
    apply modal_ext
    intro s k
    change FB.repr (coeff s (U (J f))) k = FB.repr (coeff s (J (U f))) k
    change (∀ f s k, FB.repr (coeff s (J f)) k =
      ((weight k : ℂ)⁻¹) * FB.repr (coeff s f) k) at hJ
    change (∀ f s k, FB.repr (coeff s (U f)) k =
      ((weight k : ℂ) / ((shift + ∑ i : Fin 4, (k i : ℝ)^2 : ℝ) : ℂ)) *
        FB.repr (coeff s f) k) at hU
    simp only [hJ, hU]
    ring
  have hUL : U * L = 1 := by
    calc
      _ = L * U := by
        apply ContinuousLinearMap.ext
        intro f
        change U (f + (shift - 1) • J f) = U f + (shift - 1) • J (U f)
        have he := congrArg (fun m : Event r => m f) hUJ
        change U (J f) = J (U f) at he
        rw [map_add, map_smul, he]
      _ = 1 := hLU
  obtain ⟨Vp, hVlp, hVrp, hVp⟩ := inverse_near_one (Pert Bu Cu) γ hγ (hPert Bu Cu hMbu hMcu)
  obtain ⟨Vs, hVls, hVrs, hVs⟩ := inverse_near_one (Pert Bs Cs) γ hγ (hPert Bs Cs hMbs hMcs)
  let Rp : Event r := U * Vp
  let Rs : Event r := U * Vs
  obtain ⟨hLrp, hRrp⟩ := inverse_on_same_input Pp U L Vp hUL
    (by rw [show Pp * U = 1 + Pert Bu Cu from hShiftOp Bu Cu]; exact hVlp)
    (by rw [show Pp * U = 1 + Pert Bu Cu from hShiftOp Bu Cu]; exact hVrp)
  obtain ⟨hLrs, hRrs⟩ := inverse_on_same_input Psp U L Vs hUL
    (by rw [show Psp * U = 1 + Pert Bs Cs from hShiftOp Bs Cs]; exact hVls)
    (by rw [show Psp * U = 1 + Pert Bs Cs from hShiftOp Bs Cs]; exact hVrs)
  have hRp : ‖Rp‖ ≤ 2 / γ :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hUn (norm_nonneg _)).trans (by simpa using hVp))
  have hRs : ‖Rs‖ ≤ 2 / γ :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hUn (norm_nonneg _)).trans (by simpa using hVs))
  run_tac liftM (recordBoundary "SAME_SHIFTED_BOTH_INVERSES_AND_NORM")
  have hCore := fun f =>
    OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores.the_same_real_periodic_H2_resolvent_has_an_actual_smooth_physical_core
      r J D T hJ hD hT f
  have hGreen :=
    (OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart.the_actual_periodic_scalar_operator_and_formal_adjoint_have_the_same_second_order_coefficients
      r a b c ha hb hc hper).2.2.2.2
  have hReadP := physical_jet_read a b c Au Bu Cu hAu hBu hCu
  have hReadPs := physical_jet_read a bstar cstar Au Bs Cs hAu hBs hCs
  have hPair (f g : H) : inner ℝ (Pp f) (J g) = inner ℝ (J f) (Psp g) := by
    obtain ⟨v, V0, V1, V2, hv, hv0, hv1, hv2, _, hlv0, hlv1, hlv2⟩ := hCore f
    obtain ⟨w, W0, W1, W2, hw, hw0, hw1, hw2, _, hlw0, hlw1, hlw2⟩ := hCore g
    let Vf (n : ℕ) := combineJets Au Bu Cu (V0 n) (fun i => V1 i n) (fun i j => V2 i j n) + shift • V0 n
    let Wg (n : ℕ) := combineJets Au Bs Cs (W0 n) (fun i => W1 i n) (fun i j => W2 i j n) + shift • W0 n
    have hvLim : Tendsto Vf atTop (𝓝 (Pp f)) := by
      change Tendsto Vf atTop (𝓝 (Pnorm Bu Cu f + shift • J f))
      rw [hPnorm]
      exact (combined_tendsto Au Bu Cu V0 V1 V2 _ _ _ hlv0 hlv1 hlv2).add (hlv0.const_smul shift)
    have hwLim : Tendsto Wg atTop (𝓝 (Psp g)) := by
      change Tendsto Wg atTop (𝓝 (Pnorm Bs Cs g + shift • J g))
      rw [hPnorm]
      exact (combined_tendsto Au Bs Cs W0 W1 W2 _ _ _ hlw0 hlw1 hlw2).add (hlw0.const_smul shift)
    have hPairN (n : ℕ) : inner ℝ (Vf n) (W0 n) = inner ℝ (V0 n) (Wg n) := by
      have hrV := hReadP (v n) (V0 n) (fun i => V1 i n) (fun i j => V2 i j n)
        (hv0 n) (fun i => hv1 i n) (fun i j => hv2 i j n)
      have hrW := hReadPs (w n) (W0 n) (fun i => W1 i n) (fun i j => W2 i j n)
        (hw0 n) (fun i => hw1 i n) (fun i j => hw2 i j n)
      have heV := add_shift_read shift (v n) (physicalOperator a b c (v n)) (V0 n) _ (hv0 n) hrV
      have heW := add_shift_read shift (w n) (physicalOperator a bstar cstar (w n)) (W0 n) _ (hw0 n) hrW
      rw [inner_congr_physical (Vf n) (W0 n) _ _ heV (hw0 n),
          inner_congr_physical (V0 n) (Wg n) _ _ (hv0 n) heW]
      exact (hGreen shift (v n) (w n) (hv n).1 (hw n).1 (hv n).2 (hw n).2).2.2
    exact tendsto_nhds_unique_of_forall (hvLim.inner hlw0) (hlv0.inner hwLim) hPairN
  run_tac liftM (recordBoundary "SAME_PHYSICAL_CORE_ADJOINT_PAIRING_LIMIT")
  refine ⟨shift, Rp, Rs, hShift, hLrp, hRrp, hLrs, hRrs, hRp, hRs, ?_⟩
  intro u g
  let f := Rp (g + shift • u)
  have hF : Pp f = g + shift • u := by
    change (Pp * Rp) (g + shift • u) = _
    rw [show Pp * Rp = 1 from hRrp]
    rfl
  constructor
  · intro hWeak
    have hWeakAll (h : H) : inner ℝ u (Ps h) = inner ℝ g (J h) := by
      obtain ⟨v, V0, V1, V2, hv, hv0, hv1, hv2, _, hl0, hl1, hl2⟩ := hCore h
      let W (n : ℕ) := combineJets Au Bs Cs (V0 n) (fun i => V1 i n) (fun i j => V2 i j n)
      have hWL : Tendsto W atTop (𝓝 (Ps h)) := by
        change Tendsto W atTop (𝓝 (Pnorm Bs Cs h))
        rw [hPnorm]
        exact combined_tendsto Au Bs Cs V0 V1 V2 _ _ _ hl0 hl1 hl2
      apply tendsto_nhds_unique_of_forall (tendsto_const_nhds.inner hWL) (tendsto_const_nhds.inner hl0)
      intro n
      exact hWeak (v n) (hv n).1 (hv n).2 (V0 n) (W n) (hv0 n)
        (hReadPs (v n) (V0 n) (fun i => V1 i n) (fun i j => V2 i j n)
          (hv0 n) (fun i => hv1 i n) (fun i j => hv2 i j n))
    have hWeakShift (h : H) : inner ℝ u (Psp h) = inner ℝ (g + shift • u) (J h) := by
      change inner ℝ u (Ps h + shift • J h) = inner ℝ (g + shift • u) (J h)
      rw [inner_add_right, inner_smul_right, inner_add_left, inner_smul_left, hWeakAll]
      simp
    have hOrth (h : H) : inner ℝ (u - J f) (Psp h) = 0 := by
      rw [inner_sub_left, hWeakShift, ← hPair, hF, sub_self]
    have hSep : Psp (Rs (u - J f)) = u - J f := by
      change (Psp * Rs) (u - J f) = _
      rw [show Psp * Rs = 1 from hRrs]
      rfl
    have hEq : J f = u := by
      have hs := hOrth (Rs (u - J f))
      rw [hSep] at hs
      exact (sub_eq_zero.mp (inner_self_eq_zero.mp hs)).symm
    refine ⟨hEq, ?_, ?_⟩
    · change P f + shift • J f = g + shift • u at hF
      rw [hEq] at hF
      exact add_right_cancel hF
    · change ‖Rp (g + shift • u)‖ ≤ (2 / γ) * (‖g‖ + shift * ‖u‖)
      have hpos : 0 ≤ 2 / γ := by positivity
      have hLin : ‖g + shift • u‖ ≤ ‖g‖ + shift * ‖u‖ := by
        calc
          _ ≤ ‖g‖ + ‖shift • u‖ := norm_add_le _ _
          _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hShift)]
      exact (Rp.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right hRp (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hLin hpos))
  · rintro ⟨hEq, hPf, _⟩ phi hPhi hPhiPer v h hV hH
    obtain ⟨w, W0, W1, W2, hw, hw0, hw1, hw2, _, hl0, hl1, hl2⟩ := hCore f
    let G (n : ℕ) := combineJets Au Bu Cu (W0 n) (fun i => W1 i n) (fun i j => W2 i j n)
    have hGL : Tendsto G atTop (𝓝 g) := by
      rw [← hPf]
      change Tendsto G atTop (𝓝 (Pnorm Bu Cu f))
      rw [hPnorm]
      exact combined_tendsto Au Bu Cu W0 W1 W2 _ _ _ hl0 hl1 hl2
    have hULim : Tendsto W0 atTop (𝓝 u) := hEq ▸ hl0
    apply tendsto_nhds_unique_of_forall (hULim.inner tendsto_const_nhds) (hGL.inner tendsto_const_nhds)
    intro n
    have hG := hReadP (w n) (W0 n) (fun i => W1 i n) (fun i j => W2 i j n)
      (hw0 n) (fun i => hw1 i n) (fun i j => hw2 i j n)
    rw [inner_congr_physical (W0 n) h _ _ (hw0 n) hH,
      inner_congr_physical (G n) v _ _ hG hV]
    simpa only [zero_smul, add_zero] using ((hGreen 0 (w n) phi (hw n).1 hPhi (hw n).2 hPhiPer).2.2).symm

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph
