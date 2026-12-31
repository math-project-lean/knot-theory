import KnotHolonomy.ProofExecution20261113.S4OrientedRoundBasis
import KnotHolonomy.ProofExecution20261113.S4NativeRoundHodgeTwo
import KnotHolonomy.ProofExecution20261113.S4NativeGaugeCurvatureBivector
import KnotHolonomy.ProofExecution20261113.S4PositiveDiracSquareRoundASD
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.OriginalIntrinsicWedgeDensityReadsInEveryNativeFrame

noncomputable section
open Set Filter Function Bundle Manifold KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 MeasureTheory Module
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators Bundle InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 8500000

namespace KnotHolonomy.ProofExecution20261113.OriginalRoundASDCurvatureHasItsPhysicalEnergy

universe u

private abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℂ

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B925:{label}:NOT_PASS {← IO.monoMsNow}"
  let out ← IO.getStderr
  out.putStrLn message
  out.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_43cbab8247b3_B925_BOUNDARIES.log" .append fun log => do
      log.putStrLn message
      log.flush

run_cmd recordBoundary "BEGIN"

private theorem pair_swap {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : (⋀[ℝ]^2 V) →ₗ[ℝ] Matrix2) (v w : V) :
    T (exteriorPower.ιMulti ℝ 2 ![v,w]) = -T (exteriorPower.ιMulti ℝ 2 ![w,v]) := by
  let F := T.compAlternatingMap (exteriorPower.ιMulti ℝ 2)
  change F ![v,w] = -F ![w,v]
  have h : (![w,v] : Fin 2 → V) ∘ Equiv.swap (0 : Fin 2) 1 = ![v,w] := by
    funext i
    fin_cases i <;> rfl
  exact h ▸ F.map_swap ![w,v] (by decide : (0 : Fin 2) ≠ 1)

private theorem actual_pairs_cover :
    ∀ i j : Fin 4, i ≠ j →
      (∃ k : Fin 6, ASDGeometry.pairFirst k = i ∧ ASDGeometry.pairSecond k = j) ∨
      (∃ k : Fin 6, ASDGeometry.pairFirst k = j ∧ ASDGeometry.pairSecond k = i) := by decide

private theorem vanish_on_all_pairs {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : (⋀[ℝ]^2 V) →ₗ[ℝ] Matrix2) (b : Basis (Fin 4) ℝ V)
    (h : ∀ k : Fin 6, T (exteriorPower.ιMulti ℝ 2
      ![b (ASDGeometry.pairFirst k),b (ASDGeometry.pairSecond k)]) = 0) :
    ∀ v w : V, T (exteriorPower.ιMulti ℝ 2 ![v,w]) = 0 := by
  let F := T.compAlternatingMap (exteriorPower.ιMulti ℝ 2)
  have hF : F = 0 := by
    apply b.ext_alternating
    intro l hl
    have h02 : l 0 ≠ l 1 := fun hEq => (by decide : (0 : Fin 2) ≠ 1) (hl hEq)
    have hVec : (fun i => b (l i)) = ![b (l 0),b (l 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [hVec]
    change T (exteriorPower.ιMulti ℝ 2 ![b (l 0),b (l 1)]) = 0
    rcases actual_pairs_cover _ _ h02 with ⟨k,h₀,h₁⟩ | ⟨k,h₀,h₁⟩
    · simpa only [h₀,h₁] using h k
    · rw [pair_swap]
      rw [show T (exteriorPower.ιMulti ℝ 2 ![b (l 1),b (l 0)]) = 0 by
        simpa only [h₀,h₁] using h k, neg_zero]
  intro v w
  change F ![v,w] = 0
  rw [hF]
  rfl

private theorem sum_six {V : Type*} [AddCommMonoid V] (f : Fin 6 → V) :
    (∑ j, f j) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private theorem signed_wedge_eq_six_squares (C : Fin 6 → Matrix2)
    (h₃ : C 3 = -C 0) (h₄ : C 4 = -C 1) (h₅ : C 5 = -C 2) :
    (2 : ℂ) * Matrix.trace (C 0 * C 3 - C 1 * (-C 4) + C 2 * C 5) =
      ∑ j : Fin 6, -(Matrix.trace (C j * C j)) := by
  rw [sum_six]
  simp only [h₃,h₄,h₅,neg_neg,mul_neg,neg_mul,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_neg]
  ring

run_cmd recordBoundary "ORIGINAL_ORIENTED_SIX_COMPONENTS_AND_EXTERIOR_ZERO"

private def entriesSq (M : Matrix2) : ℝ := ∑ r : Fin 2, ∑ s : Fin 2, ‖M r s‖ ^ 2

private theorem entriesSq_nonneg (M : Matrix2) : 0 ≤ entriesSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem trace_adjoint_mul (M : Matrix2) :
    Matrix.trace (M.conjTranspose * M) = (entriesSq M : ℂ) := by
  have hEntry (r s : Fin 2) : star (M r s) * M r s = ((‖M r s‖ ^ 2 : ℝ) : ℂ) :=
    by simpa only [starRingEnd_apply, Complex.ofReal_pow] using Complex.conj_mul' (M r s)
  change (∑ s : Fin 2, (M.conjTranspose * M) s s) = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hEntry]
  rw [Finset.sum_comm]
  unfold entriesSq
  calc
    (∑ r : Fin 2, ∑ s : Fin 2, (((‖M r s‖ ^ 2) : ℝ) : ℂ)) =
        ∑ r : Fin 2, ((∑ s : Fin 2, ‖M r s‖ ^ 2 : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro r _
      exact (map_sum Complex.ofRealCLM (fun s : Fin 2 => ‖M r s‖ ^ 2) Finset.univ).symm
    _ = _ := (map_sum Complex.ofRealCLM (fun r : Fin 2 => ∑ s : Fin 2, ‖M r s‖ ^ 2) Finset.univ).symm

private theorem negative_trace_skew (M : Matrix2) (h : M.conjTranspose = -M) :
    -(Matrix.trace (M * M)) = (entriesSq M : ℂ) := by
  rw [← trace_adjoint_mul, h, neg_mul, Matrix.trace_neg]

private theorem entriesSq_all_zero {C : Fin 6 → Matrix2}
    (h : (∑ j, entriesSq (C j)) = 0) (j : Fin 6) : C j = 0 := by
  have hJ := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => entriesSq_nonneg (C i))).mp h j (Finset.mem_univ _)
  apply Matrix.ext
  intro r s
  have hR := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun k _ => sq_nonneg ‖C j i k‖)).mp hJ r (Finset.mem_univ _)
  have hS := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖C j r i‖)).mp hR s (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hS)

run_cmd recordBoundary "PHYSICAL_SKEW_TRACE_EQUALS_THE_SQUARED_MATRIX_ENTRIES"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_actual_round_asd_curvature_has_its_original_exterior_energy :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
let S4 := S4StereographicMetric.S4;
let V := fun p : S4 => TangentSpace (𝓡 4) p;
let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : V p) =>
  S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
    (exteriorPower.ιMulti ℝ 2 ![v,w]);
let wedge := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p) =>
  (2 : ℂ) * Matrix.trace
    (K a p hp (e 0) (e 1) * K a p hp (e 2) (e 3) -
      K a p hp (e 0) (e 2) * K a p hp (e 1) (e 3) +
      K a p hp (e 0) (e 3) * K a p hp (e 1) (e 2));
∀ (wedgeForm : (p : S4) → AlternatingMap ℝ (V p) ℂ (Fin 4)) (density : S4 → ℂ),
  (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p), wedgeForm p e = wedge a p hp e) →
  (∀ (p : S4) (e : Fin 4 → V p),
    wedgeForm p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * density p) →
let E4 := S4StereographicMetric.E4;
let Mat := Matrix (Fin 2) (Fin 2) ℂ;
let b := S4StereographicMetric.basis;
let σ := S4StereographicMetric.sphereMap;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S4 := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;
let M := Matrix (Fin 2) (Fin 2) ℂ;
let Pos := fun (p : S4) (b : Basis (Fin 4) ℝ (V p)) =>
  b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
  ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0;
let F := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v z : V p) =>
  S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
    (exteriorPower.ιMulti ℝ 2 ![v,z]);
let component := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (b : Basis (Fin 4) ℝ (V p)) (j : Fin 6) =>
  F a p hp (b (ASDGeometry.pairFirst j)) (b (ASDGeometry.pairSecond j));
let skewAt := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) =>
  ∀ v z : V p, (F a p hp v z).conjTranspose = -F a p hp v z;
(∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
  S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt E A hA hC a p hp = 0) →
(∀ p : S4, ∃ (a : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet), skewAt a p hp) →
let traceSq := fun a : M => -(Matrix.trace (a * a)).re / 2;
let hermitianSq := fun a : M => (Matrix.trace (a.conjTranspose * a)).re / 2;
∃ energy : S4 → ℝ,
  Continuous energy ∧ Integrable energy μ ∧
  (∀ p, 0 ≤ energy p ∧ density p = ((2 * energy p : ℝ) : ℂ)) ∧
  (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
      (b : Basis (Fin 4) ℝ (V p)), Pos p b →
    energy p = ∑ j : Fin 6, traceSq (component a p hp b j)) ∧
  (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
      (b : Basis (Fin 4) ℝ (V p)), Pos p b → skewAt a p hp →
    energy p = (∑ j : Fin 6, hermitianSq (component a p hp b j)) ∧
    energy p = (1 / 2 : ℝ) *
      (∑ j : Fin 6, ∑ r : Fin 2, ∑ s : Fin 2, ‖component a p hp b j r s‖ ^ 2) ∧
    (energy p = 0 ↔ ∀ v z : V p, F a p hp v z = 0)) ∧
  let coverCharge := (∫ p, density p ∂μ) / (8 * (Real.pi : ℂ) ^ 2);
  let coverEnergy := ∫ p, energy p ∂μ;
  coverEnergy = (4 * Real.pi ^ 2) * coverCharge.re ∧
  (coverEnergy = 0 ↔ ∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
    skewAt a p hp → ∀ v z : V p, F a p hp v z = 0) ∧
  ∀ ν : ℕ, 0 < ν →
    coverEnergy / (ν : ℝ) = (4 * Real.pi ^ 2) * (coverCharge.re / (ν : ℝ))
:= by
  intro E A hA hC S4 V K wedge wedgeForm density hWedge hDensity E4 Mat b σ μ M Pos F component skewAt
    hASD hSkew traceSq hermitianSq
  have hDensityRegular :=
    OriginalIntrinsicWedgeDensityReadsInEveryNativeFrame.the_original_intrinsic_wedge_density_reads_in_every_native_frame
      E A hA hC wedgeForm density hWedge hDensity
  let energy := fun p : S4 => (density p).re / 2
  have hEnergyContinuous : Continuous energy := (Complex.continuous_re.comp hDensityRegular.1.continuous).div_const 2
  let _ : Measure.IsOpenPosMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.2
  have hEnergyIntegrable : Integrable energy μ := hDensityRegular.2.1.re.div_const 2
  have hDensitySum (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
      (c : Basis (Fin 4) ℝ (V p)) (hc : Pos p c) :
      density p = ∑ j : Fin 6, -(Matrix.trace (component a p hp c j * component a p hp c j)) := by
    let T := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
    let C := component a p hp c
    have hComplement (j : Fin 6) : C (ASDGeometry.complementaryPair j) = -C j := by
      let u := exteriorPower.ιMulti ℝ 2 ![c (ASDGeometry.pairFirst j),c (ASDGeometry.pairSecond j)]
      have h0 := LinearMap.congr_fun (hASD a p hp) u
      change (1 / 2 : ℝ) • (T u + T (S4NativeRoundHodgeTwo.roundHodgeTwo p u)) = 0 at h0
      have hPair := (S4NativeRoundHodgeTwo.roundHodgeTwo_exact p).2 c hc.1 hc.2 j
      change S4NativeRoundHodgeTwo.roundHodgeTwo p u =
        exteriorPower.ιMulti ℝ 2 ![c (ASDGeometry.pairFirst (ASDGeometry.complementaryPair j)),
          c (ASDGeometry.pairSecond (ASDGeometry.complementaryPair j))] at hPair
      rw [hPair] at h0
      have h := (smul_eq_zero.mp h0).resolve_left (by norm_num : (1 / 2 : ℝ) ≠ 0)
      change C j + C (ASDGeometry.complementaryPair j) = 0 at h
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
    have h₃ : C 3 = -C 0 := hComplement 0
    have h₄ : C 4 = -C 1 := hComplement 1
    have h₅ : C 5 = -C 2 := hComplement 2
    have h13 : F a p hp (c 1) (c 3) = -C 4 := pair_swap T _ _
    have hVolume : S4OutwardRoundVolume.outwardRoundVolume p c = 1 := by
      change (S4OutwardRoundVolume.outwardRoundVolume p).toAlternatingMap c = 1
      rw [(S4OutwardRoundVolume.outwardRoundVolume_exact p).2 c hc.1 hc.2, c.det_self]
    have hw : wedgeForm p c = density p := by
      simpa only [hVolume, Complex.ofReal_one, one_mul] using hDensity p c
    have hValue : density p = wedge a p hp c := hw.symm.trans (hWedge a p hp c)
    change density p = (2 : ℂ) * Matrix.trace
      (C 0 * C 3 - C 1 * F a p hp (c 1) (c 3) + C 2 * C 5) at hValue
    rw [h13] at hValue
    exact hValue.trans (signed_wedge_eq_six_squares C h₃ h₄ h₅)
  run_tac liftM (recordBoundary "B211_ASD_AND_B209_HODGE_GIVE_THE_SAME_COMPLEX_DENSITY_SUM")
  have hEnergyTrace (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
      (c : Basis (Fin 4) ℝ (V p)) (hc : Pos p c) :
      energy p = ∑ j : Fin 6, traceSq (component a p hp c j) := by
    let C := component a p hp c
    have hRe : (density p).re = ∑ j : Fin 6, -(Matrix.trace (C j * C j)).re := by
      rw [hDensitySum a p hp c hc]
      simpa only [Complex.reCLM_apply, Complex.neg_re] using
        map_sum Complex.reCLM (fun j : Fin 6 => -(Matrix.trace (C j * C j))) Finset.univ
    change (density p).re / 2 = ∑ j : Fin 6, -(Matrix.trace (C j * C j)).re / 2
    rw [hRe]
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have hPhysical (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
      (c : Basis (Fin 4) ℝ (V p)) (hc : Pos p c) (hskew : skewAt a p hp) :
      energy p = (∑ j : Fin 6, hermitianSq (component a p hp c j)) ∧
      energy p = (1 / 2 : ℝ) * (∑ j : Fin 6, entriesSq (component a p hp c j)) ∧
      (energy p = 0 ↔ ∀ v z : V p, F a p hp v z = 0) := by
    let C := component a p hp c
    have hAdj (j : Fin 6) : (C j).conjTranspose = -C j := hskew _ _
    have hHerm (j : Fin 6) : traceSq (C j) = hermitianSq (C j) := by
      change -(Matrix.trace (C j * C j)).re / 2 =
        (Matrix.trace ((C j).conjTranspose * C j)).re / 2
      rw [hAdj, neg_mul, Matrix.trace_neg, Complex.neg_re]
    have hHEnergy : energy p = ∑ j : Fin 6, hermitianSq (C j) :=
      (hEnergyTrace a p hp c hc).trans (Finset.sum_congr rfl fun j _ => hHerm j)
    have hSquared : energy p = (1 / 2 : ℝ) * (∑ j : Fin 6, entriesSq (C j)) := by
      rw [hHEnergy, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change (Matrix.trace ((C j).conjTranspose * C j)).re / 2 = (1 / 2 : ℝ) * entriesSq (C j)
      rw [trace_adjoint_mul, Complex.ofReal_re]
      ring
    refine ⟨hHEnergy, hSquared, ?_⟩
    constructor
    · intro hzero
      have hSumZero : (∑ j : Fin 6, entriesSq (C j)) = 0 := by
        rw [hSquared] at hzero
        exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)
      have hComponentZero (j : Fin 6) : C j = 0 := entriesSq_all_zero hSumZero j
      exact vanish_on_all_pairs
        (S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp) c hComponentZero
    · intro hzero
      have hComponentZero (j : Fin 6) : C j = 0 := hzero _ _
      rw [hSquared]
      simp [hComponentZero, entriesSq]
  have hPoint (p : S4) : 0 ≤ energy p ∧ density p = ((2 * energy p : ℝ) : ℂ) := by
    obtain ⟨a,hp,hskew⟩ := hSkew p
    obtain ⟨c,hc⟩ := S4OrientedRoundBasis.oriented_round_orthonormal_basis_exists p
    let C := component a p hp c
    have hNeg (j : Fin 6) : -(Matrix.trace (C j * C j)) = (entriesSq (C j) : ℂ) :=
      negative_trace_skew (C j) (hskew _ _)
    have hReal : density p = ((∑ j : Fin 6, entriesSq (C j)) : ℝ) := by
      rw [hDensitySum a p hp c hc]
      calc
        _ = ∑ j : Fin 6, (entriesSq (C j) : ℂ) := Finset.sum_congr rfl (fun j _ => hNeg j)
        _ = _ := (map_sum Complex.ofRealCLM _ _).symm
    have hRe := congrArg Complex.re hReal
    rw [Complex.ofReal_re] at hRe
    refine ⟨?_, ?_⟩
    · change 0 ≤ (density p).re / 2
      rw [hRe]
      exact div_nonneg (Finset.sum_nonneg fun j _ => entriesSq_nonneg (C j)) (by norm_num)
    · change density p = ((2 * ((density p).re / 2) : ℝ) : ℂ)
      rw [show (2 * ((density p).re / 2) : ℝ) = (density p).re by ring, hRe]
      exact hReal
  run_tac liftM (recordBoundary "PHYSICAL_ENERGY_NONNEGATIVE_AND_ZERO_EXACTLY_FOR_THE_ORIGINAL_CURVATURE")
  refine ⟨energy, hEnergyContinuous, hEnergyIntegrable, hPoint, hEnergyTrace, hPhysical, ?_⟩
  intro coverCharge coverEnergy
  have hInt : (∫ p, density p ∂μ) = ((2 * coverEnergy : ℝ) : ℂ) := by
    calc
      _ = ∫ p, ((2 * energy p : ℝ) : ℂ) ∂μ := integral_congr_ae (Eventually.of_forall fun p => (hPoint p).2)
      _ = ((∫ p, 2 * energy p ∂μ : ℝ) : ℂ) :=
        @integral_complex_ofReal S4 S4RoundVolume.borelMeasurableSpace μ
          (fun p : S4 => 2 * energy p)
      _ = _ := congrArg Complex.ofReal (integral_const_mul (μ := μ) (2 : ℝ) energy)
  have hCharge : coverCharge.re = (2 * coverEnergy) / (8 * Real.pi ^ 2) := by
    have hDen : (8 * (Real.pi : ℂ) ^ 2) = ((8 * Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    change ((∫ p, density p ∂μ) / (8 * (Real.pi : ℂ) ^ 2)).re = _
    rw [hInt, hDen, ← Complex.ofReal_div, Complex.ofReal_re]
  have hNormalized : coverEnergy = (4 * Real.pi ^ 2) * coverCharge.re := by
    rw [hCharge]
    field_simp [Real.pi_ne_zero]
    ring
  have hFlat : coverEnergy = 0 ↔ ∀ (a p : S4)
      (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
      skewAt a p hp → ∀ v z : V p, F a p hp v z = 0 := by
    constructor
    · intro hz a p hp hskew
      have hAlmost := (integral_eq_zero_iff_of_nonneg (fun p => (hPoint p).1) hEnergyIntegrable).mp hz
      have hEvery : energy = 0 := Measure.eq_of_ae_eq hAlmost hEnergyContinuous continuous_const
      obtain ⟨c,hc⟩ := S4OrientedRoundBasis.oriented_round_orthonormal_basis_exists p
      exact ((hPhysical a p hp c hc hskew).2.2).mp (congrFun hEvery p)
    · intro hz
      have hEvery (p : S4) : energy p = 0 := by
        obtain ⟨a,hp,hskew⟩ := hSkew p
        obtain ⟨c,hc⟩ := S4OrientedRoundBasis.oriented_round_orthonormal_basis_exists p
        exact ((hPhysical a p hp c hc hskew).2.2).mpr (hz a p hp hskew)
      change (∫ p, energy p ∂μ) = 0
      simp only [hEvery, integral_zero]
  run_tac liftM (recordBoundary "B212_FULL_SUPPORT_AND_EXACT_4_PI_SQUARED_NORMALIZATION")
  refine ⟨hNormalized, hFlat, ?_⟩
  intro ν _
  rw [hNormalized, mul_div_assoc]


run_cmd recordBoundary "ORIGINAL_ASD_ENERGY_ZERO_AND_COVER_NORMALIZATION_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalRoundASDCurvatureHasItsPhysicalEnergy
