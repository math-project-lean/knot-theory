import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyPeriodicInversePreservesActualRealCoefficientJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyCutoffHasItsActualJetProductAndCompactCommutators

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1158:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_15b7686b9d5a_B1158_BOUNDARIES.log" .append fun out => do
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
private abbrev FB : HilbertBasis Mode ℂ ScalarLp := UnitAddTorus.mFourierBasis
private abbrev period : ℝ := 2 * Real.pi
private abbrev lattice (n : Mode) : Phys := WithLp.toLp 2 (fun i => period * (n i : ℝ))
private abbrev physicalRead (z : Torus) : Phys :=
  WithLp.toLp 2 (period • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
private abbrev dir (i : Fin 4) : Phys := EuclideanSpace.single i 1
private abbrev frequency (i : Fin 4) (k : Mode) : ℂ := Complex.I * (k i : ℂ)
private abbrev q (k : Mode) : ℝ := 1 + ∑ i : Fin 4, (k i : ℝ)^2

private def periodicFourierDerivativeName : Lean.Name :=
  ["KnotHolonomy", "ProofExecution20261113", "OriginalASDBodyChartParametrix",
    "smooth_periodic_fourier_derivative"].foldl Lean.Name.str
    (.num `_private.KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix 0)

local elab "publishedPeriodicFourierDerivative" : term => do
  let .thmInfo info ← Lean.getConstInfo periodicFourierDerivativeName
    | throwError "B1158 expected the published AGY17 periodic derivative theorem"
  unless info.levelParams.isEmpty && !info.type.hasSorry do
    throwError "B1158 invalid AGY17 periodic derivative theorem signature"
  pure (Lean.mkConst periodicFourierDerivativeName)

private abbrev physicalCoord {r : ℕ} (s : Fin r) : Color r →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) s)

private abbrev physicalCoeff {r : ℕ} (s : Fin r) : VectorLp r →L[ℝ] ScalarLp :=
  (physicalCoord s).compLpL 2 torusVolume

private def readCoeff {r : ℕ} (s : Fin r) (k : Mode) : VectorLp r →L[ℝ] ℂ :=
  ((innerSL ℂ (FB k : ScalarLp)).restrictScalars ℝ).comp (physicalCoeff s)

private theorem read_represented {r : ℕ} (s : Fin r) (k : Mode) (a : VectorLp r) :
    readCoeff s k a = FB.repr (physicalCoeff s a) k :=
  (FB.repr_apply_apply (physicalCoeff s a) k).symm

private theorem read_injective {r : ℕ} {a b : VectorLp r}
    (h : ∀ s k, readCoeff s k a = readCoeff s k b) : a = b := by
  have hcoeff (s : Fin r) : physicalCoeff s a = physicalCoeff s b := by
    apply FB.repr.injective
    ext k
    rw [← read_represented, ← read_represented]
    exact h s k
  have hvalue (s : Fin r) : ∀ᵐ z ∂torusVolume, a z s = b z s := by
    filter_upwards [(physicalCoord s).coeFn_compLpL a, (physicalCoord s).coeFn_compLpL b] with z ha hb
    have hz := congrArg (fun c : ScalarLp => c z) (hcoeff s)
    change physicalCoeff s a z = physicalCoeff s b z at hz
    rw [ha, hb] at hz
    exact Complex.ofReal_injective hz
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hvalue] with z hz
  exact PiLp.ext hz

private theorem read_physical {r : ℕ} (a : VectorLp r) (g : Phys → Color r)
    (h : ∀ᵐ z ∂torusVolume, a z = g (physicalRead z)) (s : Fin r) (k : Mode) :
    readCoeff s k a = UnitAddTorus.mFourierCoeff ((physicalCoord s ∘ g) ∘ physicalRead) k := by
  rw [read_represented, UnitAddTorus.mFourierBasis_repr]
  unfold UnitAddTorus.mFourierCoeff
  apply integral_congr_ae
  filter_upwards [h, (physicalCoord s).coeFn_compLpL a] with z hz hcz
  rw [hcz, hz]
  rfl

private theorem direction_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : Phys → V) (hg : ContDiff ℝ ∞ g) (i : Fin 4) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ g x (dir i)) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

private theorem direction_periodic {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : Phys → V) (hg : ContDiff ℝ ∞ g)
    (hper : ∀ n x, g (x + lattice n) = g x) (i : Fin 4) :
    ∀ n x, fderiv ℝ g (x + lattice n) (dir i) = fderiv ℝ g x (dir i) := by
  intro n x
  have he : (g ∘ fun y => y + lattice n) = g := funext (hper n)
  have hd := (hg.differentiable (by simp) (x + lattice n)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const (lattice n))
  have h := hd.fderiv
  simp only [id_eq, ContinuousLinearMap.comp_id] at h
  rw [he] at h
  exact (congrArg (fun L : Phys →L[ℝ] V => L (dir i)) h).symm

private theorem periodic_fourier_derivative (g : Phys → ℂ) (hg : ContDiff ℝ ∞ g)
    (hper : ∀ n x, g (x + lattice n) = g x) (i : Fin 4) (k : Mode) :
    UnitAddTorus.mFourierCoeff ((fun x => fderiv ℝ g x (dir i)) ∘ physicalRead) k =
      frequency i k * UnitAddTorus.mFourierCoeff (g ∘ physicalRead) k := by
  exact publishedPeriodicFourierDerivative g hg (fun n x => by
    change g (x + lattice n) = g x
    exact hper n x) i k

private theorem read_direction {r : ℕ} (g : Phys → Color r) (hg : ContDiff ℝ ∞ g)
    (hper : ∀ n x, g (x + lattice n) = g x) (i : Fin 4) (a b : VectorLp r)
    (ha : ∀ᵐ z ∂torusVolume, a z = g (physicalRead z))
    (hb : ∀ᵐ z ∂torusVolume, b z = fderiv ℝ g (physicalRead z) (dir i))
    (s : Fin r) (k : Mode) : readCoeff s k b = frequency i k * readCoeff s k a := by
  rw [read_physical a g ha, read_physical b (fun x => fderiv ℝ g x (dir i)) hb]
  have h := periodic_fourier_derivative (physicalCoord s ∘ g)
    ((physicalCoord s).contDiff.comp hg) (by intro n x; simp only [Function.comp_apply, hper]) i k
  have hchain (x : Phys) :
      fderiv ℝ (fun y => physicalCoord s (g y)) x (dir i) =
        physicalCoord s (fderiv ℝ g x (dir i)) := by
    have hd := (physicalCoord s).hasFDerivAt.comp x (hg.differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ (physicalCoord s ∘ g) x (dir i) = _
    rw [hd.fderiv]
    rfl
  simpa only [Function.comp_def, hchain] using h

private theorem q_ne_zero (k : Mode) : (q k : ℂ) ≠ 0 := by
  have hp : 0 < q k := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact_mod_cast hp.ne'

private theorem mode_weight (k : Mode) :
    1 - ∑ i : Fin 4, frequency i k * frequency i k = (q k : ℂ) := by
  have hf (i : Fin 4) :
      frequency i k * frequency i k = -((k i : ℂ) ^ 2) := by
    change (Complex.I * (k i : ℂ)) * (Complex.I * (k i : ℂ)) = _
    calc
      _ = Complex.I ^ 2 * (k i : ℂ) ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq, neg_one_mul]
  simp only [hf, Finset.sum_neg_distrib, sub_neg_eq_add]
  push_cast
  rfl

private theorem smooth_product_direction {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : Phys → ℝ} {b : Phys → V} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (i : Fin 4) (x : Phys) :
    fderiv ℝ (fun y => a y • b y) x (dir i) =
      a x • fderiv ℝ b x (dir i) + fderiv ℝ a x (dir i) • b x := by
  have h := (ha.differentiable (by simp) x).hasFDerivAt.smul
    (hb.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (a • b) x (dir i) = _
  rw [h.fderiv]
  rfl

private theorem smooth_product_second {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : Phys → ℝ} {b : Phys → V} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (i j : Fin 4) (x : Phys) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => a z • b z) y (dir j)) x (dir i) =
      a x • fderiv ℝ (fun y => fderiv ℝ b y (dir j)) x (dir i) +
        (fderiv ℝ a x (dir i) • fderiv ℝ b x (dir j) +
          fderiv ℝ a x (dir j) • fderiv ℝ b x (dir i) +
          fderiv ℝ (fun y => fderiv ℝ a y (dir j)) x (dir i) • b x) := by
  have hfun := funext (smooth_product_direction ha hb j)
  rw [hfun]
  let b1 := fun y => fderiv ℝ b y (dir j)
  let a1 := fun y => fderiv ℝ a y (dir j)
  have h1 := (ha.smul (direction_smooth b hb j)).differentiable (by simp) x
  have h2 := ((direction_smooth a ha j).smul hb).differentiable (by simp) x
  change fderiv ℝ ((a • b1) + (a1 • b)) x (dir i) = _
  rw [fderiv_add h1 h2, add_apply]
  change fderiv ℝ (fun y => a y • b1 y) x (dir i) +
    fderiv ℝ (fun y => a1 y • b y) x (dir i) = _
  rw [smooth_product_direction ha (direction_smooth b hb j),
    smooth_product_direction (direction_smooth a ha j) hb]
  abel

private theorem cutoff_commutes {r : ℕ} (M B : VectorLp r →L[ℝ] VectorLp r)
    (a : Torus → ℝ) (b : Torus → Color r →L[ℝ] Color r)
    (hM : ∀ f, ∀ᵐ z ∂torusVolume, M f z = a z • f z)
    (hB : ∀ f, ∀ᵐ z ∂torusVolume, B f z = b z (f z)) :
    B * M = M * B := by
  ext f : 1
  apply Lp.ext
  filter_upwards [hM f, hB f, hM (B f), hB (M f)] with z hm hb hmb hbm
  change B (M f) z = M (B f) z
  rw [hbm, hm, hmb, hb, map_smul]

private theorem compact_sum {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Finset ι) (F : ι → V →L[ℝ] V) (h : ∀ i ∈ s, IsCompactOperator (F i)) :
    IsCompactOperator (∑ i ∈ s, F i : V →L[ℝ] V) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, FunLike.coe_zero] using isCompactOperator_zero (M₁ := V) (M₂ := V)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

run_cmd recordBoundary "PHYSICAL_PERIODIC_JET_AND_COMPACT_OPERATOR_HELPERS"

set_option linter.unusedTactic false in
theorem same_body_cutoff_preserves_all_jets_and_has_both_exact_compact_commutators :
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
  ∀ (J : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
    (∀ (f : H) s k, F.repr (coeff s (J f)) k = ((q k : ℂ)⁻¹) * F.repr (coeff s f) k) →
    (∀ (f : H) s i k,
      F.repr (coeff s (D i f)) k = (Complex.I * (k i : ℂ)) * F.repr (coeff s (J f)) k) →
    (∀ (f : H) s i j k, F.repr (coeff s (T i j f)) k =
      (Complex.I * (k i : ℂ)) * (Complex.I * (k j : ℂ)) * F.repr (coeff s (J f)) k) →
    let I := ContinuousLinearMap.id ℝ H;
    J - (∑ i : Fin 4, T i i) = I → IsCompactOperator J → (∀ i, IsCompactOperator (D i)) →
    ∀ (chi : E → ℝ), ContDiff ℝ ∞ chi →
    (∀ (n : Fin 4 → ℤ) x, chi (x + lattice n) = chi x) →
    let chi1 := fun (i : Fin 4) x => fderiv ℝ chi x (dir i);
    let chi2 := fun (i j : Fin 4) x => fderiv ℝ (chi1 j) x (dir i);
    ∀ (M : H →L[ℝ] H) (M1 : Fin 4 → H →L[ℝ] H) (M2 : Fin 4 → Fin 4 → H →L[ℝ] H),
      (∀ f : H, (fun z : A => M f z) =ᵐ[μ] fun z => chi (physRead z) • f z) →
      (∀ (f : H) i, (fun z : A => M1 i f z) =ᵐ[μ] fun z => chi1 i (physRead z) • f z) →
      (∀ (f : H) i j, (fun z : A => M2 i j f z) =ᵐ[μ] fun z => chi2 i j (physRead z) • f z) →
      let S := M - 2 • (∑ i : Fin 4, (M1 i).comp (D i)) - (∑ i : Fin 4, (M2 i i).comp J);
      let Ct := fun i j => (M1 i).comp (D j) + (M1 j).comp (D i) + (M2 i j).comp J;
      J.comp S = M.comp J ∧
      (∀ i, (D i).comp S = M.comp (D i) + (M1 i).comp J) ∧
      (∀ i j, (T i j).comp S = M.comp (T i j) + Ct i j) ∧
      ∀ (a : Fin 4 → Fin 4 → E → ℝ) (b : Fin 4 → E → (C →L[ℝ] C)) (c : E → (C →L[ℝ] C))
        (Au : Fin 4 → Fin 4 → H →L[ℝ] H) (Bu : Fin 4 → H →L[ℝ] H) (Cu : H →L[ℝ] H),
        (∀ (f : H) i j, (fun z : A => Au i j f z) =ᵐ[μ] fun z => a i j (physRead z) • f z) →
        (∀ (f : H) i, (fun z : A => Bu i f z) =ᵐ[μ] fun z => b i (physRead z) (f z)) →
        (∀ f : H, (fun z : A => Cu f z) =ᵐ[μ] fun z => c (physRead z) (f z)) →
        let P := (-(∑ i : Fin 4, T i i)) + (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
          (∑ i : Fin 4, (Bu i).comp (D i)) + Cu.comp J;
        let W := (∑ i : Fin 4, ∑ j : Fin 4, (Au i j - (if i = j then I else 0)).comp (Ct i j)) +
          (∑ i : Fin 4, (Bu i).comp ((M1 i).comp J));
        P.comp S = M.comp P + W ∧ IsCompactOperator W ∧
        ∀ R : H →L[ℝ] H,
          IsCompactOperator (I - R.comp P) → IsCompactOperator (I - P.comp R) →
          S.comp R - R.comp M = (I - R.comp P).comp (S.comp R) +
            R.comp (W.comp R) - R.comp (M.comp (I - P.comp R)) ∧
          IsCompactOperator (S.comp R - R.comp M : H →L[ℝ] H)

:= by
  classical
  intro r
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  intro J D T hJ hD hT hFlat hJcompact hDcompact chi hChi hPeriod M M1 M2 hM hM1 hM2
  let H := VectorLp r
  let S : H →L[ℝ] H := M - 2 • (∑ i, (M1 i).comp (D i)) - (∑ i, (M2 i i).comp J)
  let Ct (i j : Fin 4) : H →L[ℝ] H := (M1 i).comp (D j) + (M1 j).comp (D i) + (M2 i j).comp J
  let I := ContinuousLinearMap.id ℝ H
  have hFlatApp (f : H) : J f - ∑ i, T i i f = f := by
    have he := congrArg (fun A : H →L[ℝ] H => A f) hFlat
    change (J - ∑ i, T i i) f = f at he
    simpa only [sub_apply, sum_apply] using he
  have hJets (f : H) :
      J (S f) = M (J f) ∧
      (∀ i, D i (S f) = M (D i f) + M1 i (J f)) ∧
      (∀ i j, T i j (S f) = M (T i j f) + Ct i j f) := by
    obtain ⟨v, U, U1, U2, hv, hU, hU1, hU2, _, hlim, hlim1, hlim2⟩ :=
      OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores.the_same_real_periodic_H2_resolvent_has_an_actual_smooth_physical_core
        r J D T hJ hD hT f
    let w (n : ℕ) (x : Phys) := chi x • v n x
    have hw (n : ℕ) : ContDiff ℝ ∞ (w n) := hChi.smul (hv n).1
    have hwper (n : ℕ) (k : Mode) (x : Phys) : w n (x + lattice k) = w n x := by
      dsimp only [w]
      rw [hPeriod k x, (hv n).2 k x]
    let V (n : ℕ) : H := M (U n)
    let V1 (i : Fin 4) (n : ℕ) : H := M (U1 i n) + M1 i (U n)
    let V2 (i j : Fin 4) (n : ℕ) : H :=
      M (U2 i j n) + (M1 i (U1 j n) + M1 j (U1 i n) + M2 i j (U n))
    have hv0 (n : ℕ) : ∀ᵐ z ∂torusVolume, V n z = w n (physicalRead z) := by
      filter_upwards [hM (U n), hU n] with z ha hb
      change M (U n) z = chi (physicalRead z) • v n (physicalRead z)
      rw [ha, hb]
    have hv1 (i : Fin 4) (n : ℕ) : ∀ᵐ z ∂torusVolume,
        V1 i n z = fderiv ℝ (w n) (physicalRead z) (dir i) := by
      filter_upwards [Lp.coeFn_add (M (U1 i n)) (M1 i (U n)), hM (U1 i n), hM1 (U n) i,
        hU1 i n, hU n] with z ha hb hc hd he
      change (M (U1 i n) + M1 i (U n)) z = _
      rw [ha]
      change M (U1 i n) z + M1 i (U n) z = _
      rw [hb, hc, hd, he]
      exact (smooth_product_direction hChi (hv n).1 i (physicalRead z)).symm
    have hv2 (i j : Fin 4) (n : ℕ) : ∀ᵐ z ∂torusVolume, V2 i j n z =
        fderiv ℝ (fun x => fderiv ℝ (w n) x (dir j)) (physicalRead z) (dir i) := by
      filter_upwards [Lp.coeFn_add (M (U2 i j n)) (M1 i (U1 j n) + M1 j (U1 i n) + M2 i j (U n)),
        Lp.coeFn_add (M1 i (U1 j n) + M1 j (U1 i n)) (M2 i j (U n)),
        Lp.coeFn_add (M1 i (U1 j n)) (M1 j (U1 i n)),
        hM (U2 i j n), hM1 (U1 j n) i, hM1 (U1 i n) j, hM2 (U n) i j,
        hU2 i j n, hU1 j n, hU1 i n, hU n] with z ha hb hc hd he hff hg hh hi hj hk
      change (M (U2 i j n) + (M1 i (U1 j n) + M1 j (U1 i n) + M2 i j (U n))) z = _
      rw [ha]
      change M (U2 i j n) z + (M1 i (U1 j n) + M1 j (U1 i n) + M2 i j (U n)) z = _
      rw [hb]
      change M (U2 i j n) z +
        ((M1 i (U1 j n) + M1 j (U1 i n)) z + M2 i j (U n) z) = _
      rw [hc]
      change M (U2 i j n) z + (M1 i (U1 j n) z + M1 j (U1 i n) z + M2 i j (U n) z) = _
      rw [hd, he, hff, hg, hh, hi, hj, hk]
      exact (smooth_product_second hChi (hv n).1 i j (physicalRead z)).symm
    let g (n : ℕ) : H := V n - ∑ i, V2 i i n
    have hFirst (n : ℕ) (i : Fin 4) (s : Fin r) (k : Mode) :
        readCoeff s k (V1 i n) = frequency i k * readCoeff s k (V n) :=
      read_direction (w n) (hw n) (hwper n) i (V n) (V1 i n) (hv0 n) (hv1 i n) s k
    have hSecond (n : ℕ) (i j : Fin 4) (s : Fin r) (k : Mode) :
        readCoeff s k (V2 i j n) = frequency i k * frequency j k * readCoeff s k (V n) := by
      rw [read_direction (fun x => fderiv ℝ (w n) x (dir j)) (direction_smooth _ (hw n) j)
        (direction_periodic _ (hw n) (hwper n) j) i (V1 j n) (V2 i j n)
        (hv1 j n) (hv2 i j n) s k, hFirst]
      exact (mul_assoc _ _ _).symm
    have hVal (n : ℕ) : J (g n) = V n := by
      apply read_injective
      intro s k
      have hcoef : readCoeff s k (g n) = (q k : ℂ) * readCoeff s k (V n) := by
        dsimp only [g]
        rw [map_sub, map_sum]
        simp only [hSecond]
        rw [← Finset.sum_mul, ← mode_weight, sub_mul, one_mul]
      simp only [read_represented] at *
      rw [hJ, hcoef, ← mul_assoc, inv_mul_cancel₀ (q_ne_zero k), one_mul]
    have hOne (i : Fin 4) (n : ℕ) : D i (g n) = V1 i n := by
      apply read_injective
      intro s k
      rw [hFirst, read_represented, read_represented, hD, hVal]
    have hTwo (i j : Fin 4) (n : ℕ) : T i j (g n) = V2 i j n := by
      apply read_injective
      intro s k
      rw [hSecond, read_represented, read_represented, hT, hVal]
    have hvLim : Tendsto V atTop (𝓝 (M (J f))) := (M.continuous.tendsto _).comp hlim
    have hvLim1 (i : Fin 4) : Tendsto (V1 i) atTop (𝓝 (M (D i f) + M1 i (J f))) :=
      ((M.continuous.tendsto _).comp (hlim1 i)).add (((M1 i).continuous.tendsto _).comp hlim)
    have hvLim2 (i j : Fin 4) : Tendsto (V2 i j) atTop (𝓝 (M (T i j f) + Ct i j f)) := by
      change Tendsto (V2 i j) atTop
        (𝓝 (M (T i j f) + (M1 i (D j f) + M1 j (D i f) + M2 i j (J f))))
      exact ((M.continuous.tendsto _).comp (hlim2 i j)).add
        ((((M1 i).continuous.tendsto _).comp (hlim1 j)).add
          (((M1 j).continuous.tendsto _).comp (hlim1 i)) |>.add
            (((M2 i j).continuous.tendsto _).comp hlim))
    have hSum : (∑ i, (M (T i i f) + Ct i i f)) =
        M (∑ i, T i i f) + ((∑ i, M1 i (D i f)) + (∑ i, M1 i (D i f)) + ∑ i, M2 i i (J f)) := by
      simp only [Ct, add_apply, ContinuousLinearMap.comp_apply,
        Finset.sum_add_distrib, map_sum]
    have hNormal : M (J f) - (∑ i, (M (T i i f) + Ct i i f)) = S f := by
      rw [hSum]
      have hflat := congrArg M (hFlatApp f)
      rw [map_sub] at hflat
      simp only [S, two_nsmul, sub_apply, add_apply, sum_apply, ContinuousLinearMap.comp_apply]
      rw [← hflat]
      abel
    have hgLim : Tendsto g atTop (𝓝 (S f)) := by
      rw [← hNormal]
      exact hvLim.sub (tendsto_finsetSum Finset.univ fun i _ => hvLim2 i i)
    exact ⟨tendsto_nhds_unique_of_forall ((J.continuous.tendsto _).comp hgLim) hvLim hVal,
      fun i => tendsto_nhds_unique_of_forall (((D i).continuous.tendsto _).comp hgLim) (hvLim1 i) (hOne i),
      fun i j => tendsto_nhds_unique_of_forall (((T i j).continuous.tendsto _).comp hgLim) (hvLim2 i j) (hTwo i j)⟩
  have hJet0 : J.comp S = M.comp J := ContinuousLinearMap.ext fun f => (hJets f).1
  have hJet1 (i : Fin 4) : (D i).comp S = M.comp (D i) + (M1 i).comp J :=
    ContinuousLinearMap.ext fun f => (hJets f).2.1 i
  have hJet2 (i j : Fin 4) : (T i j).comp S = M.comp (T i j) + Ct i j :=
    ContinuousLinearMap.ext fun f => (hJets f).2.2 i j
  run_tac liftM (recordBoundary "SAME_STRONG_GRAPH_PRODUCTS")
  refine ⟨hJet0, hJet1, hJet2, ?_⟩
  intro a b c Au Bu Cu hAu hBu hCu
  let P : H →L[ℝ] H := (-(∑ i, T i i)) + (∑ i, ∑ j, (Au i j).comp (T i j)) +
    (∑ i, (Bu i).comp (D i)) + Cu.comp J
  let K (i j : Fin 4) := Au i j - (if i = j then I else 0)
  let W : H →L[ℝ] H := (∑ i, ∑ j, (K i j).comp (Ct i j)) +
    (∑ i, (Bu i).comp ((M1 i).comp J))
  have hAM (i j : Fin 4) : Au i j * M = M * Au i j :=
    cutoff_commutes M (Au i j) (chi ∘ physicalRead)
      (fun z => a i j (physicalRead z) • ContinuousLinearMap.id ℝ (Color r)) hM
      (fun f => by
        filter_upwards [hAu f i j] with z hz
        change Au i j f z = a i j (physicalRead z) • f z
        exact hz)
  have hBM (i : Fin 4) : Bu i * M = M * Bu i :=
    cutoff_commutes M (Bu i) (chi ∘ physicalRead) (b i ∘ physicalRead) hM (fun f => hBu f i)
  have hCM : Cu * M = M * Cu :=
    cutoff_commutes M Cu (chi ∘ physicalRead) (c ∘ physicalRead) hM hCu
  have hKM (i j : Fin 4) : K i j * M = M * K i j := by
    change (Au i j - (if i = j then (1 : H →L[ℝ] H) else 0)) * M =
      M * (Au i j - (if i = j then 1 else 0))
    by_cases he : i = j <;> simp [he, sub_mul, mul_sub, hAM]
  have hDiag : (∑ i : Fin 4, ∑ j : Fin 4, (if i = j then I else 0) * T i j) =
      ∑ i, T i i := by
    have hselect (i j : Fin 4) : (if i = j then I else 0) * T i j =
        if j = i then T i j else 0 := by
      by_cases h : i = j
      · subst j
        change (if i = i then (1 : H →L[ℝ] H) else 0) * T i i = _
        simp
      · simp [h, Ne.symm h]
    simp [hselect]
  have hPform : P = (∑ i, ∑ j, K i j * T i j) + (∑ i, Bu i * D i) + Cu * J := by
    simp only [P, K, ← ContinuousLinearMap.mul_def, sub_mul, Finset.sum_sub_distrib, hDiag]
    abel
  have hTerm (i j : Fin 4) :
      K i j * (T i j * S) = M * (K i j * T i j) + K i j * Ct i j := by
    rw [ContinuousLinearMap.mul_def (T i j) S, hJet2, ← ContinuousLinearMap.mul_def,
      mul_add, ← mul_assoc (K i j) M, hKM, mul_assoc]
  have hTerm1 (i : Fin 4) :
      Bu i * (D i * S) = M * (Bu i * D i) + Bu i * (M1 i * J) := by
    rw [ContinuousLinearMap.mul_def (D i) S, hJet1, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def, mul_add, ← mul_assoc (Bu i) M, hBM, mul_assoc]
  have hTerm0 : Cu * (J * S) = M * (Cu * J) := by
    rw [ContinuousLinearMap.mul_def J S, hJet0, ← ContinuousLinearMap.mul_def,
      ← mul_assoc, hCM, mul_assoc]
  have hComm : P * S = M * P + W := by
    simp only [hPform, W, ← ContinuousLinearMap.mul_def, add_mul, Finset.sum_mul, mul_assoc,
      hTerm, hTerm1, hTerm0, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    abel
  have hCt (i j : Fin 4) : IsCompactOperator (Ct i j) :=
    (((hDcompact j).clm_comp (M1 i)).add ((hDcompact i).clm_comp (M1 j))).add
      (hJcompact.clm_comp (M2 i j))
  have hW : IsCompactOperator W :=
    (compact_sum Finset.univ _ fun i _ =>
      compact_sum Finset.univ _ fun j _ => (hCt i j).clm_comp (K i j)).add
      (compact_sum Finset.univ _ fun i _ => (hJcompact.clm_comp (M1 i)).clm_comp (Bu i))
  refine ⟨hComm, hW, ?_⟩
  intro R hL hR
  change IsCompactOperator (I - R.comp P) at hL
  change IsCompactOperator (I - P.comp R) at hR
  have hWform : W = P * S - M * P := by
    rw [hComm]
    abel
  have hSecondComm : S * R - R * M =
      (1 - R * P) * (S * R) + R * (W * R) - R * (M * (1 - P * R)) := by
    rw [hWform]
    simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]
    abel
  refine ⟨hSecondComm, ?_⟩
  change IsCompactOperator (S * R - R * M)
  rw [hSecondComm]
  exact ((hL.comp_clm (S.comp R)).add ((hW.comp_clm R).clm_comp R)).sub
    ((hR.clm_comp M).clm_comp R)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyCutoffHasItsActualJetProductAndCompactCommutators
