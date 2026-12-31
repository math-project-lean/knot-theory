import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseTestsOnItsCompactWeakTimeAngularGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseReadsItsActualAngularSquareAndMixedJets
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarCylinderHasCompactLocalizedFirstTimeJets

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace BigOperators ENNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 23000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsActualCutoffOppositeDriftGreenFormula

universe u

private abbrev TimeLp (V : Type u) [NormedAddCommGroup V] :=
  Lp (α := ℝ) V 2 (volume : Measure ℝ)

private abbrev WeakTime {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x y : TimeLp V) : Prop :=
  ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
    (∫ t : ℝ, η t • y t) = -(∫ t : ℝ, deriv η t • x t)


private lemma smooth_deriv {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (deriv χ) := by
  exact (contDiff_succ_iff_deriv.1 (show ContDiff ℝ ((∞ : ℕ∞ω) + 1) χ by simpa using hχ)).2.2

section TimeTests

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private lemma fourier_operator_unique (b : HilbertBasis ℕ ℂ V)
    {A C : TimeLp V →L[ℂ] TimeLp V} {m : ℝ × ℕ → ℂ}
    (hA : ∀ f : TimeLp V, (fun a => scalarFourierModes b (A f) a) =ᵐ[ScalarModeMeasure]
      fun a => m a * scalarFourierModes b f a)
    (hC : ∀ f : TimeLp V, (fun a => scalarFourierModes b (C f) a) =ᵐ[ScalarModeMeasure]
      fun a => m a * scalarFourierModes b f a) :
    A = C := by
  ext f : 1
  exact (scalarFourierModes b).injective (Lp.ext ((hA f).trans (hC f).symm))

omit [CompleteSpace V] in
private lemma integrable_test_smul (x : TimeLp V) {η : ℝ → ℝ}
    (hη : Continuous η) (hc : HasCompactSupport η) :
    Integrable (fun t : ℝ => η t • x t) := by
  have hmem : MemLp η 2 (volume : Measure ℝ) := hη.memLp_of_hasCompactSupport hc
  exact memLp_one_iff_integrable.mp (hmem.smul (Lp.memLp x))

private lemma weak_of_mode_tests (b : HilbertBasis ℕ ℂ V) {x y : TimeLp V}
    (hm : ∀ (j : ℕ) (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      (∫ t : ℝ, b.repr (y t) j * (η t : ℂ)) =
        -(∫ t : ℝ, b.repr (x t) j * ((deriv η t : ℝ) : ℂ))) :
    WeakTime x y := by
  intro η hη hc
  have hy := integrable_test_smul y hη.continuous hc
  have hx := integrable_test_smul x (smooth_deriv hη).continuous hc.deriv
  apply b.repr.injective
  ext j
  let P := (innerSL ℂ (b j)).restrictScalars ℝ
  simp only [HilbertBasis.repr_apply_apply]
  change P (∫ t : ℝ, η t • y t) = P (-(∫ t : ℝ, deriv η t • x t))
  rw [map_neg, ← P.integral_comp_comm hy, ← P.integral_comp_comm hx]
  have hmode (v : V) : P v = b.repr v j := by
    change inner ℂ (b j) v = b.repr v j
    rw [HilbertBasis.repr_apply_apply]
  simp_rw [map_smul, hmode, Complex.real_smul]
  simpa only [mul_comm] using hm j η hη hc

private abbrev CutoffValues (M : TimeLp V →L[ℂ] TimeLp V) (χ : ℝ → ℝ) : Prop :=
  ∀ f : TimeLp V, (fun t : ℝ => M f t) =ᵐ[volume] fun t => (χ t : ℂ) • f t

omit [CompleteSpace V] in
private lemma cutoff_real_values {M : TimeLp V →L[ℂ] TimeLp V} {χ : ℝ → ℝ}
    (hM : CutoffValues M χ) (f : TimeLp V) :
    (fun t : ℝ => M f t) =ᵐ[volume] fun t => χ t • f t := by
  filter_upwards [hM f] with t ht
  rwa [RCLike.real_smul_eq_coe_smul (K := ℂ)]

omit [CompleteSpace V] in
private lemma weak_add {x y z w : TimeLp V}
    (hxy : WeakTime x y) (hzw : WeakTime z w) : WeakTime (x + z) (y + w) := by
  intro η hη hc
  have hη' := (smooth_deriv hη).continuous
  have hc' := hc.deriv
  have hInt {v v' : TimeLp V} {φ : ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
      (∫ t : ℝ, φ t • (v + v') t) =
        (∫ t : ℝ, φ t • v t) + ∫ t : ℝ, φ t • v' t := by
    calc
      _ = ∫ t : ℝ, φ t • v t + φ t • v' t := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add v v'] with t ht
        rw [ht, Pi.add_apply, smul_add]
      _ = _ := integral_add (integrable_test_smul v hφ hφc) (integrable_test_smul v' hφ hφc)
  rw [hInt hη.continuous hc, hInt hη' hc', hxy η hη hc, hzw η hη hc]
  abel

omit [CompleteSpace V] in
private lemma weak_cutoff {x y : TimeLp V} (hxy : WeakTime x y)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {M N : TimeLp V →L[ℂ] TimeLp V}
    (hM : CutoffValues M χ) (hN : CutoffValues N (deriv χ)) :
    WeakTime (M x) (M y + N x) := by
  intro η hη hηc
  have hη' := (smooth_deriv hη).continuous
  have hχ' := (smooth_deriv hχ).continuous
  have hd (t : ℝ) :
      deriv (η * χ) t = deriv η t * χ t + η t * deriv χ t := by
    exact (((hη.differentiable (by simp) t).hasDerivAt).mul
      ((hχ.differentiable (by simp) t).hasDerivAt)).deriv
  have hInt1 := integrable_test_smul y (hη.continuous.mul hχ.continuous)
    ((hηc.mul_right (f' := χ)))
  have hInt2 := integrable_test_smul x (hη.continuous.mul hχ') ((hηc.mul_right (f' := deriv χ)))
  have hInt3 := integrable_test_smul x (hη'.mul hχ.continuous) ((hηc.deriv.mul_right (f' := χ)))
  have hPair := hxy (η * χ) (hη.mul hχ) ((hηc.mul_right (f' := χ)))
  have hDerivIntegral :
      (∫ t : ℝ, deriv (η * χ) t • x t) =
        (∫ t : ℝ, (deriv η t * χ t) • x t) + ∫ t : ℝ, (η t * deriv χ t) • x t := by
    calc
      _ = ∫ t : ℝ, (deriv η t * χ t) • x t + (η t * deriv χ t) • x t :=
        integral_congr_ae (.of_forall fun t => by rw [hd, add_smul])
      _ = _ := integral_add hInt3 hInt2
  calc
    (∫ t : ℝ, η t • (M y + N x) t) =
        ∫ t : ℝ, (η t * χ t) • y t + (η t * deriv χ t) • x t := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add (M y) (N x), cutoff_real_values hM y,
        cutoff_real_values hN x] with t ha hm hn
      rw [ha, Pi.add_apply, hm, hn, smul_add, mul_smul, mul_smul]
    _ = (∫ t : ℝ, (η t * χ t) • y t) + ∫ t : ℝ, (η t * deriv χ t) • x t :=
      integral_add hInt1 hInt2
    _ = -(∫ t : ℝ, (deriv η t * χ t) • x t) := by
      change (∫ t : ℝ, (η t * χ t) • y t) = -(∫ t : ℝ, deriv (η * χ) t • x t) at hPair
      rw [hPair, hDerivIntegral]
      abel
    _ = -(∫ t : ℝ, deriv η t • M x t) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [cutoff_real_values hM x] with t ht
      rw [ht, mul_smul]

end TimeTests


private lemma value_zero_outside_support {χ : ℝ → ℝ} {t : ℝ} (h : t ∉ tsupport χ) :
    χ t = 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds

private lemma opposite_symbol (δ : ℝ) (freq : Bool → ℕ → ℝ)
    (e : Bool) (a : ℝ × ℕ) :
    let κ := normalShift δ e
    let τ := normalTimeFrequency a
    normalSymbol (-δ) freq e a =
      (freq e a.2 : ℂ)^2 - (-((τ : ℂ)^2)) +
        ((2 * κ : ℝ) : ℂ) * (Complex.I * (τ : ℂ)) - ((κ^2 : ℝ) : ℂ) := by
  intro κ τ
  have hShift : normalShift (-δ) e = -κ := by
    cases e <;> simp [normalShift, κ]
  change (freq e a.2 : ℂ)^2 - ((normalShift (-δ) e : ℂ) + Complex.I * (τ : ℂ))^2 = _
  rw [hShift]
  push_cast
  ring_nf
  norm_num [Complex.I_sq]

run_cmd IO.println "AGY36_WEAK_TEST_PRODUCT_RULE_AND_OPPOSITE_SYMBOL"

set_option linter.unusedTactic false in
/-- Cut the actual normal inverse into the four weak Green test slots. -/
theorem same_actual_normal_inverse_has_cutoff_Green_identity_with_opposite_drift_and_compact_defect :
∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
  ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ) (e : Bool)
    (TB : V →ₗ.[ℂ] V),
    (∀ x y, (x,y) ∈ TB.graph ↔
      ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
    (∀ j : ℕ, 0 ≤ freq e j) →
    (∀ R : ℝ, Set.Finite {j : ℕ | freq e j ≤ R}) →
    let dt := (volume : Measure ℝ);
    let L := Lp (α := ℝ) V 2 dt;
    let F := scalarFourierModes b;
    let q := normalWeight freq e;
    let τ := normalTimeFrequency;
    let ang := fun a : ℝ × ℕ => freq e a.2;
    ∀ (δ : ℝ) (T0 Tt Ttt Tww B : L →L[ℂ] L),
      (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
        fun a => (q a : ℂ)⁻¹ * F f a) →
      (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
        fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (B f) a) =ᵐ[ScalarModeMeasure]
        fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
      let κ := normalShift δ e;
      let Bo := Tww - Ttt + ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T0;
      let Weak := fun (x y : L) =>
        ∀ eta : ℝ → ℝ, ContDiff ℝ ∞ eta → HasCompactSupport eta →
          (∫ t : ℝ, eta t • y t ∂dt) = -(∫ t : ℝ, deriv eta t • x t ∂dt);
      (∀ g : L, (fun a => F (Bo g) a) =ᵐ[ScalarModeMeasure]
        fun a => (normalSymbol (-δ) freq e a / (q a : ℂ)) * F g a) ∧
      ∀ chi : ℝ → ℝ, ContDiff ℝ ∞ chi → HasCompactSupport chi →
        ∃ (M0 M1 M2 : L →L[ℂ] L),
          (∀ f : L, (fun t : ℝ => M0 f t) =ᵐ[dt] fun t => (chi t : ℂ) • f t) ∧
          (∀ f : L, (fun t : ℝ => M1 f t) =ᵐ[dt] fun t => ((deriv chi t : ℝ) : ℂ) • f t) ∧
          (∀ f : L, (fun t : ℝ => M2 f t) =ᵐ[dt] fun t => ((deriv (deriv chi) t : ℝ) : ℂ) • f t) ∧
          let X := M0.comp T0;
          let Xt := M0.comp Tt + M1.comp T0;
          let Xtt := M0.comp Ttt + (2 : ℂ) • M1.comp Tt + M2.comp T0;
          let Xw := M0.comp Tww;
          let Comm := -((2 : ℂ) • M1.comp Tt) + ((2 * κ : ℝ) : ℂ) • M1.comp T0 - M2.comp T0;
          IsCompactOperator Comm ∧
          Xw - Xtt + ((2 * κ : ℝ) : ℂ) • Xt - ((κ ^ 2 : ℝ) : ℂ) • X =
            M0.comp Bo + Comm ∧
          (∃ lo hi : ℝ, lo < hi ∧ ∀ g : L,
            Weak (X g) (Xt g) ∧ Weak (Xt g) (Xtt g) ∧
            (∀ᵐ t ∂dt, (X g t, Xw g t) ∈ TB.graph) ∧
            (∀ᵐ t ∂dt, t ∉ Set.Icc lo hi →
              X g t = 0 ∧ Xt g t = 0 ∧ Xtt g t = 0 ∧ Xw g t = 0)) ∧
          ∀ f g : L,
            Integrable (fun t => inner ℂ (B f t) (X g t)) dt ∧
            Integrable (fun t => inner ℂ (T0 f t) ((M0.comp Bo + Comm) g t)) dt ∧
            (∫ t : ℝ, inner ℂ (B f t) (X g t) ∂dt) =
              ∫ t : ℝ, inner ℂ (T0 f t) ((M0.comp Bo + Comm) g t) ∂dt
:= by

  intro V _ _ _ b freq e TB hTB hFreq hFinite dt L F q τ ang δ T0 Tt Ttt Tww B h0 ht htt hww hB κ Bo Weak
  refine ⟨?_, ?_⟩
  · intro g
    let c : ℂ := ((2 * κ : ℝ) : ℂ)
    let d : ℂ := ((κ ^ 2 : ℝ) : ℂ)
    let A := F (Tww g)
    let C := F (Ttt g)
    let D := F (Tt g)
    let E := F (T0 g)
    have hFBo : F (Bo g) = A - C + c • D - d • E := by
      simp only [Bo, A, C, D, E, c, d, sub_apply,
        add_apply, smul_apply, map_sub, map_add, map_smul]
    rw [hFBo]
    filter_upwards [Lp.coeFn_sub (A - C + c • D) (d • E), Lp.coeFn_add (A - C) (c • D),
      Lp.coeFn_sub A C, Lp.coeFn_smul c D, Lp.coeFn_smul d E,
      hww g, htt g, ht g, h0 g] with a hsub hadd hdiff hc hd ha hb htime hzero
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsub hadd hdiff hc hd
    rw [hsub, hadd, hdiff, hc, hd]
    dsimp only [A, C, D, E]
    rw [ha, hb, htime, hzero, opposite_symbol]
    simp only [div_eq_mul_inv, c, d, κ, ang, τ]
    ring
  · have hJets := KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseReadsItsActualAngularSquareAndMixedJets.the_same_normal_inverse_source_has_exact_angular_square_and_mixed_time_jets
        V b freq e TB hTB hFreq T0 h0
    obtain ⟨Dt, Dtt, _, _, Dww, _, _, _, _, _, hDt, hDtt, _, _, hDww,
      hGraph, hTests, _⟩ := hJets
    have heT := fourier_operator_unique b ht hDt
    have heTT := fourier_operator_unique b htt hDtt
    have heWW := fourier_operator_unique b hww hDww
    subst Dt
    subst Dtt
    subst Dww
    have hw1 (g : L) : WeakTime (T0 g) (Tt g) :=
      weak_of_mode_tests b (fun j η hη hc => (hTests g j η hη hc).1)
    have hw2 (g : L) : WeakTime (Tt g) (Ttt g) :=
      weak_of_mode_tests b (fun j η hη hc => (hTests g j η hη hc).2.1)
    run_tac liftM (IO.println "AGY36_ACTUAL_TIME_AND_ANGULAR_JETS")
    obtain ⟨D0, D1, _, _, hD0, hD1, _, hCut⟩ :=
      KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarCylinderHasCompactLocalizedFirstTimeJets.the_same_modal_normal_domain_has_compact_localized_order_zero_and_one_time_jets V b freq e hFinite
    have he0 := fourier_operator_unique b h0 hD0
    have he1 := fourier_operator_unique b ht hD1
    subst D0
    subst D1
    intro chi hchi hchic
    have hchi1 := smooth_deriv hchi
    obtain ⟨M0, hM0, _, _⟩ := hCut chi hchi hchic
    obtain ⟨M1, hM1, hM10, hM1t⟩ := hCut (deriv chi) hchi1 hchic.deriv
    obtain ⟨M2, hM2, hM20, _⟩ := hCut (deriv (deriv chi)) (smooth_deriv hchi1) hchic.deriv.deriv
    refine ⟨M0, M1, M2, hM0, hM1, hM2, ?_⟩
    intro X Xt Xtt Xw Comm
    have hCompact : IsCompactOperator Comm := by
      exact (((hM1t.smul (2 : ℂ)).neg).add (hM10.smul ((2 * κ : ℝ) : ℂ))).sub hM20
    have hComm :
        Xw - Xtt + ((2 * κ : ℝ) : ℂ) • Xt - ((κ ^ 2 : ℝ) : ℂ) • X =
          M0.comp Bo + Comm := by
      ext g : 1
      simp only [Xw, Xtt, Xt, X, Comm, Bo, add_apply,
        sub_apply, neg_apply,
        smul_apply, ContinuousLinearMap.comp_apply,
        map_add, map_sub, map_smul]
      rw [smul_add]
      abel
    run_tac liftM (IO.println "AGY36_OPPOSITE_SYMBOL_AND_COMPACT_COMMUTATOR")
    have hCutJets : ∃ lo hi : ℝ, lo < hi ∧ ∀ g : L,
        Weak (X g) (Xt g) ∧ Weak (Xt g) (Xtt g) ∧
        (∀ᵐ t ∂dt, (X g t, Xw g t) ∈ TB.graph) ∧
        (∀ᵐ t ∂dt, t ∉ Set.Icc lo hi →
          X g t = 0 ∧ Xt g t = 0 ∧ Xtt g t = 0 ∧ Xw g t = 0) := by
      obtain ⟨lower, hLower⟩ := hchic.bddBelow
      obtain ⟨upper, hUpper⟩ := hchic.bddAbove
      let lo := min lower upper - 1
      let hi := max lower upper + 1
      have hle : min lower upper ≤ max lower upper := (min_le_left _ _).trans (le_max_left _ _)
      have hIcc : tsupport chi ⊆ Icc lo hi := by
        intro t h
        exact ⟨by dsimp [lo]; linarith [min_le_left lower upper, hLower h],
          by dsimp [hi]; linarith [le_max_right lower upper, hUpper h]⟩
      have hIcc1 : tsupport (deriv chi) ⊆ Icc lo hi := tsupport_deriv_subset.trans hIcc
      have hIcc2 : tsupport (deriv (deriv chi)) ⊆ Icc lo hi := tsupport_deriv_subset.trans hIcc1
      refine ⟨lo, hi, by dsimp [lo, hi]; linarith, fun g => ⟨?_, ?_, ?_, ?_⟩⟩
      · exact weak_cutoff (hw1 g) hchi hM0 hM1
      · have hh := weak_add (weak_cutoff (hw2 g) hchi hM0 hM1)
          (weak_cutoff (hw1 g) hchi1 hM1 hM2)
        change WeakTime (M0 (Tt g) + M1 (T0 g))
          (M0 (Ttt g) + (2 : ℂ) • M1 (Tt g) + M2 (T0 g))
        have he :
            M0 (Ttt g) + M1 (Tt g) + (M1 (Tt g) + M2 (T0 g)) =
              M0 (Ttt g) + (2 : ℂ) • M1 (Tt g) + M2 (T0 g) := by
          rw [two_smul]
          abel
        rwa [he] at hh
      · filter_upwards [hM0 (T0 g), hM0 (Tww g), hGraph g] with t hX hXw hg
        change (M0 (T0 g) t, M0 (Tww g) t) ∈ TB.graph
        rw [hX, hXw]
        exact TB.graph.smul_mem (chi t : ℂ) hg.1
      · let z0 := M0 (T0 g)
        let zt := M0 (Tt g)
        let z1 := M1 (T0 g)
        let ztt := M0 (Ttt g)
        let z1t := M1 (Tt g)
        let z2 := M2 (T0 g)
        let zw := M0 (Tww g)
        change ∀ᵐ t ∂dt, t ∉ Icc lo hi →
          z0 t = 0 ∧ (zt + z1) t = 0 ∧ (ztt + (2 : ℂ) • z1t + z2) t = 0 ∧ zw t = 0
        filter_upwards [hM0 (T0 g), hM0 (Tt g), hM1 (T0 g), hM0 (Ttt g), hM1 (Tt g),
          hM2 (T0 g), hM0 (Tww g), Lp.coeFn_add zt z1,
          Lp.coeFn_add (ztt + (2 : ℂ) • z1t) z2, Lp.coeFn_add ztt ((2 : ℂ) • z1t),
          Lp.coeFn_smul (2 : ℂ) z1t] with t h0t htt0 h10 h0tt h1t h20 hww0 ha hb hc hd ho
        have hχ0 := value_zero_outside_support (fun h => ho (hIcc h))
        have hχ1 := value_zero_outside_support (fun h => ho (hIcc1 h))
        have hχ2 := value_zero_outside_support (fun h => ho (hIcc2 h))
        simp only [Pi.add_apply, Pi.smul_apply] at ha hb hc hd
        rw [ha, hb, hc, hd]
        change M0 (T0 g) t = 0 ∧ M0 (Tt g) t + M1 (T0 g) t = 0 ∧
          M0 (Ttt g) t + (2 : ℂ) • M1 (Tt g) t + M2 (T0 g) t = 0 ∧ M0 (Tww g) t = 0
        simp [h0t, htt0, h10, h0tt, h1t, h20, hww0, hχ0, hχ1, hχ2]
    refine ⟨hCompact, hComm, hCutJets, ?_⟩
    obtain ⟨lo, hi, hlohi, hSlots⟩ := hCutJets
    intro f g
    obtain ⟨hwt, hwtt, hwg, hSupp⟩ := hSlots g
    have hGreen :=
      (KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseTestsOnItsCompactWeakTimeAngularGraph.same_weighted_normal_inverse_tests_on_the_compact_weak_time_angular_graph
        V b freq e TB hTB hFreq δ T0 Tt Ttt Tww B h0 ht htt hww hB lo hi hlohi
        (X g) (Xt g) (Xtt g) (Xw g) hwt hwtt hwg hSupp).2 f
    have he : Xw g - Xtt g + ((2 * κ : ℝ) : ℂ) • Xt g - ((κ ^ 2 : ℝ) : ℂ) • X g =
        (M0.comp Bo + Comm) g := congrArg (fun A : L →L[ℂ] L => A g) hComm
    change Xw g - Xtt g + ((2 * normalShift δ e : ℝ) : ℂ) • Xt g -
      ((normalShift δ e ^ 2 : ℝ) : ℂ) • X g = (M0.comp Bo + Comm) g at he
    rw [he] at hGreen
    exact hGreen

run_cmd IO.println "AGY36_SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsActualCutoffOppositeDriftGreenFormula
