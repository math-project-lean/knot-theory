import KnotHolonomy.ProofExecution20261113.OriginalASDLocallyTransportedEndJetsHaveOneGlobalL2Representative
import KnotHolonomy.ProofExecution20261113.OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSameSpectralColorsHaveRealEndJetsOnEveryTimePlateau
import KnotHolonomy.ProofExecution20261113.OriginalASDEndChartMetricControlsTheSameOffAxisTransition

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOneArclengthProfilePastesItsActualFourPhysicalWeakJets

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1314:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4f5a010f337e_B1314_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open scoped InnerProductSpace

private abbrev Space := Model 4

private theorem restrict_test_inner {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {O : Set Space} (v f : Space → F)
    (hv : tsupport v ⊆ O) (μ : Measure Space) :
    (∫ x, inner ℝ (f x) (v x) ∂μ.restrict O) = ∫ x, inner ℝ (f x) (v x) ∂μ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : v x = 0 := notMem_support.mp fun hs => hx (hv (subset_closure hs))
  rw [hz,inner_zero_right]

private theorem restrict_test_derivative_inner {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {O : Set Space} (v f : Space → F) (w : Space)
    (hv : tsupport v ⊆ O) (μ : Measure Space) :
    (∫ x, inner ℝ (f x) (fderiv ℝ v x w) ∂μ.restrict O) =
      ∫ x, inner ℝ (f x) (fderiv ℝ v x w) ∂μ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : fderiv ℝ v x = 0 := notMem_support.mp fun hs =>
    hx (hv (support_fderiv_subset ℝ hs))
  rw [hz,zero_apply,inner_zero_right]

private theorem moving_product_jet_energy {F G : Type u}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A B : F →L[ℝ] G) (v : F) (g : Fin 4 → F) (c : Space)
    (D M : ℝ) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ D) (hc : ‖c‖ ≤ M) :
    ‖B v + A (∑ j : Fin 4, c.ofLp j • g j)‖ ^ 2 ≤
      (2 * D^2 + 8 * M^2) * (‖v‖ ^ 2 + ∑ j : Fin 4, ‖g j‖ ^ 2) := by
  let q : F := ∑ j : Fin 4, c.ofLp j • g j
  let S : ℝ := ∑ j : Fin 4, ‖g j‖
  let Q : ℝ := ∑ j : Fin 4, ‖g j‖ ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCS : S ^ 2 ≤ 4 * Q := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
      (fun j => ‖g j‖) (fun _ => (1 : ℝ))
    simpa [S,Q,mul_comm] using h
  have hCoeff (j : Fin 4) : ‖c.ofLp j‖ ≤ M :=
    (PiLp.norm_apply_le c j).trans hc
  have hq : ‖q‖ ≤ M * S := by
    calc
      ‖q‖ ≤ ∑ j : Fin 4, ‖c.ofLp j • g j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin 4, M * ‖g j‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hCoeff j) (norm_nonneg _)
      _ = M * S := (Finset.mul_sum ..).symm
  have hAv : ‖A q‖ ≤ M * S := by
    refine (A.le_opNorm q).trans ?_
    exact (mul_le_mul_of_nonneg_right hA (norm_nonneg q)).trans (by simpa only [one_mul] using hq)
  have hBv : ‖B v‖ ≤ D * ‖v‖ := (B.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hB (norm_nonneg v))
  have hTri : ‖B v + A q‖ ≤ D * ‖v‖ + M * S :=
    (norm_add_le _ _).trans (add_le_add hBv hAv)
  calc
    ‖B v + A q‖ ^ 2 ≤ (D * ‖v‖ + M * S)^2 := pow_le_pow_left₀ (norm_nonneg _) hTri 2
    _ ≤ 2 * (D * ‖v‖)^2 + 2 * (M * S)^2 := by
      nlinarith [sq_nonneg (D * ‖v‖ - M * S)]
    _ = 2 * D^2 * ‖v‖^2 + (2 * M^2) * S^2 := by ring
    _ ≤ 2 * D^2 * ‖v‖^2 + (2 * M^2) * (4 * Q) :=
      add_le_add (le_refl (2 * D^2 * ‖v‖^2))
        (mul_le_mul_of_nonneg_left hCS (show 0 ≤ 2 * M^2 from mul_nonneg (by norm_num) (sq_nonneg M)))
    _ ≤ (2 * D^2 + 8 * M^2) * (‖v‖^2 + Q) := by
      have hp := mul_nonneg (sq_nonneg D) hQ
      have hq := mul_nonneg (sq_nonneg M) (sq_nonneg ‖v‖)
      nlinarith only [hp,hq]

run_cmd recordBoundary "ORIGINAL_TEST_RESTRICTION_AND_FINITE_SQUARE_ENERGY"

set_option backward.isDefEq.respectTransparency false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.unusedTactic false in
theorem uniform_actual_branch_transports_of_one_profile_give_four_full_axis_jets :
let V := Model 4;
let AX : Set V := {x | ASDGeometry.normalProjection x = 0};
let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
let dv := (volume : Measure V);
∀ (F G : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G],
  let TestF := fun (O : Set V) (v : V → F) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let TestG := fun (O : Set V) (v : V → G) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let H := Lp F 2 dv;
  ∀ (U : Set V), IsOpen U →
    ∀ (O P : ℕ → Set V) (e : ℕ → OpenPartialHomeomorph V V)
      (A : ℕ → V → F →L[ℝ] G),
      (⋃ k, O k) = U \ AX → (⋃ k, P k) = U \ AX →
      (∀ k j, k ≠ j → Disjoint (P k) (P j)) →
      (∀ k, IsOpen (O k) ∧ IsCompact (closure (O k)) ∧
        closure (O k) ⊆ (e k).source ∩ (U \ AX) ∧
        ContDiffOn ℝ ∞ (e k) (e k).source ∧
        ContDiffOn ℝ ∞ (e k).symm (e k).target ∧ ContDiffOn ℝ ∞ (A k) (e k).source ∧
        MeasurableSet (P k) ∧ P k ⊆ O k) →
      let J := fun k x =>
        ENNReal.ofReal |LinearMap.det (fderiv ℝ (fun z : V => e k z) x).toLinearMap|;
      (∀ k, MeasurePreserving ((P k).indicator (fun z : V => e k z))
        ((dv.restrict (P k)).withDensity (J k))
        (dv.restrict ((e k : V → V) '' P k))) →
      ∀ (lo M D : ℝ) (N : ℝ≥0∞), 0 < lo → 0 ≤ M → 0 ≤ D → N ≠ ⊤ →
        (∀ k x, x ∈ O k →
          ENNReal.ofReal lo ≤ J k x ∧ ‖A k x‖ ≤ 1 ∧ ‖fderiv ℝ (A k) x‖ ≤ D ∧
            ‖fderiv ℝ (fun z : V => e k z) x‖ ≤ M) →
        Measure.sum (fun k => dv.restrict ((e k : V → V) '' P k)) ≤ N • dv →
        ∀ (uArc : H) (duArc : Fin 4 → H),
          (∀ i v, TestF univ v →
            (∫ y : V, inner ℝ (duArc i y) (v y) ∂dv) =
              -(∫ y : V, inner ℝ (uArc y) (fderiv ℝ v y (d i)) ∂dv)) →
          ∀ u : V → G, MemLp u 2 (dv.restrict U) →
            (∀ k, u =ᵐ[dv.restrict (O k)] fun x => A k x (uArc (e k x))) →
            let loc := fun k i (x : V) =>
              fderiv ℝ (A k) x (d i) (uArc (e k x)) +
                A k x (∑ j : Fin 4,
                  (fderiv ℝ (fun z : V => e k z) x (d i)).ofLp j • duArc j (e k x));
            let energy := fun y : V =>
              ENNReal.ofReal (‖uArc y‖ ^ 2 + ∑ j : Fin 4, ‖duArc j y‖ ^ 2);
            ∃ du : Fin 4 → V → G,
              (∀ k i, du i =ᵐ[dv.restrict (O k)] loc k i) ∧
              (∀ i, MemLp (du i) 2 (dv.restrict U)) ∧
              (∀ i v, TestG U v →
                (∫ x : V, inner ℝ (du i x) (v x) ∂dv.restrict U) =
                  -(∫ x : V, inner ℝ (u x) (fderiv ℝ v x (d i)) ∂dv.restrict U)) ∧
              ∀ i, (∫⁻ x, ENNReal.ofReal (‖du i x‖ ^ 2) ∂dv.restrict U) ≤
                (ENNReal.ofReal lo)⁻¹ * ENNReal.ofReal (2 * D^2 + 8 * M^2) * N *
                  (∫⁻ y, energy y ∂dv)

:= by
  classical
  intro V AX d dv F G _ _ _ _ _ _ TestF TestG H U hU O P e A hOcover hPcover
  intro hDisjoint hData J hMeasure lo M D N hlo hM hD hN hNorm hOverlap
  intro uArc duArc hWeak u hu hSame loc energy
  have hUnit (i : Fin 4) : ‖d i‖ = 1 := by
    change ‖PiLp.single 2 (β := fun _ : Fin 4 => ℝ) i (1 : ℝ)‖ = 1
    rw [PiLp.norm_single,norm_one]
  have hSource (k : ℕ) : O k ⊆ (e k).source :=
    fun x hx => ((hData k).2.2.1 (subset_closure hx)).1
  have hInU (k : ℕ) : O k ⊆ U \ AX :=
    fun x hx => ((hData k).2.2.1 (subset_closure hx)).2
  have hP (k : ℕ) : MeasurableSet (P k) ∧ P k ⊆ O k := (hData k).2.2.2.2.2.2
  have hMem (f : H) : MemLp (f : V → F) 2 dv := Lp.memLp f
  have hLoc (k : ℕ) :
      (∀ i, MemLp (loc k i) 2 (dv.restrict (O k))) ∧
      (∀ i v, TestG (O k) v →
        (∫ x : V, inner ℝ (loc k i x) (v x) ∂dv.restrict (O k)) =
          -(∫ x : V, inner ℝ (u x) (fderiv ℝ v x (d i)) ∂dv.restrict (O k))) ∧
      AEMeasurable (J k) (dv.restrict (P k)) := by
    have hk := hData k
    obtain ⟨_,hJac,_,_,_,_,_,hTransport⟩ :=
      OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets.the_actual_nonlinear_chart_and_frame_transport_the_same_four_weak_jets
        F G (e k) (O k) hk.1 hk.2.1 (fun _ hx => (hk.2.2.1 hx).1)
        hk.2.2.2.1 hk.2.2.2.2.1 (A k) hk.2.2.2.2.2.1
    let W : Set V := (e k : V → V) '' (O k)
    have hW (i : Fin 4) (v : V → F) (hv : TestF W v) :
        (∫ y : V, inner ℝ (duArc i y) (v y) ∂dv.restrict W) =
          -(∫ y : V, inner ℝ (uArc y) (fderiv ℝ v y (d i)) ∂dv.restrict W) := by
      rw [restrict_test_inner v (duArc i : V → F) hv.2.2 dv,
        restrict_test_derivative_inner v (uArc : V → F) (d i) hv.2.2 dv]
      exact hWeak i v ⟨hv.1,hv.2.1,subset_univ _⟩
    obtain ⟨_,hLp,_,hJet⟩ := hTransport (uArc : V → F)
      (fun i => (duArc i : V → F)) ((hMem uArc).restrict W)
      (fun i => (hMem (duArc i)).restrict W) hW
    refine ⟨hLp,?_,?_⟩
    · intro i v hv
      have hEq :
          (∫ x : V, inner ℝ (A k x (uArc (e k x))) (fderiv ℝ v x (d i)) ∂dv.restrict (O k)) =
            ∫ x : V, inner ℝ (u x) (fderiv ℝ v x (d i)) ∂dv.restrict (O k) := by
        apply integral_congr_ae
        filter_upwards [hSame k] with x hx
        rw [hx]
      exact (hJet i v hv).2.2.trans (congrArg Neg.neg hEq)
    · have hOn := ENNReal.continuous_ofReal.comp_continuousOn
        (hJac.continuousOn.mono ((hP k).2.trans (hSource k)))
      exact hOn.aemeasurable (hP k).1
  run_tac liftM (recordBoundary "ACTUAL_LOCAL_CHAIN_RULE_AND_SAME_AE_PHYSICAL_VALUE")
  have hSq (f : H) : Integrable (fun x : V => ‖f x‖ ^ 2) dv :=
    (hMem f).integrable_norm_pow (p := 2) (by norm_num)
  have hEpos (x : V) : 0 ≤ ‖uArc x‖^2 + ∑ j : Fin 4, ‖duArc j x‖^2 := by
    positivity
  have hEint : Integrable (fun x : V => ‖uArc x‖^2 + ∑ j : Fin 4, ‖duArc j x‖^2) dv :=
    (hSq uArc).add (integrable_finsetSum Finset.univ fun j _ => hSq (duArc j))
  have hEMeas : Measurable energy := by
    apply ENNReal.continuous_ofReal.measurable.comp
    refine ((Lp.stronglyMeasurable uArc).norm.measurable.pow_const 2).add
      (Finset.measurable_sum Finset.univ fun j _ => ?_)
    exact (Lp.stronglyMeasurable (duArc j)).norm.measurable.pow_const 2
  have hEfin : (∫⁻ y, energy y ∂dv) < ⊤ := by
    change (∫⁻ y, ENNReal.ofReal (‖uArc y‖^2 + ∑ j : Fin 4, ‖duArc j y‖^2) ∂dv) < ⊤
    rw [← ofReal_integral_eq_lintegral_ofReal hEint (Eventually.of_forall hEpos)]
    exact ENNReal.ofReal_lt_top
  let C : ℝ≥0∞ := ENNReal.ofReal (2 * D^2 + 8 * M^2)
  have hEN (k : ℕ) (i : Fin 4) : ∀ᵐ x ∂dv.restrict (P k),
      ENNReal.ofReal (‖loc k i x‖^2) ≤ C * energy (e k x) := by
    filter_upwards [ae_restrict_mem (hP k).1] with x hx
    have hn := hNorm k x ((hP k).2 hx)
    have hdA : ‖fderiv ℝ (A k) x (d i)‖ ≤ D := by
      simpa only [hUnit i,mul_one] using
        ((fderiv ℝ (A k) x).le_opNorm (d i)).trans
          (mul_le_mul_of_nonneg_right hn.2.2.1 (norm_nonneg (d i)))
    have hdE : ‖fderiv ℝ (fun z : V => e k z) x (d i)‖ ≤ M := by
      simpa only [hUnit i,mul_one] using
        ((fderiv ℝ (fun z : V => e k z) x).le_opNorm (d i)).trans
          (mul_le_mul_of_nonneg_right hn.2.2.2 (norm_nonneg (d i)))
    change ENNReal.ofReal (‖loc k i x‖^2) ≤
      ENNReal.ofReal (2 * D^2 + 8 * M^2) *
      ENNReal.ofReal (‖uArc (e k x)‖^2 + ∑ j : Fin 4, ‖duArc j (e k x)‖^2)
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * D^2 + 8 * M^2)]
    exact ENNReal.ofReal_le_ofReal
      (moving_product_jet_energy (A k x) (fderiv ℝ (A k) x (d i)) (uArc (e k x))
        (fun j => duArc j (e k x)) (fderiv ℝ (fun z : V => e k z) x (d i))
        D M hn.2.1 hdA hdE)
  have hLower (k : ℕ) : ∀ᵐ x ∂dv.restrict (P k), ENNReal.ofReal lo ≤ J k x := by
    filter_upwards [ae_restrict_mem (hP k).1] with x hx
    exact (hNorm k x ((hP k).2 hx)).1
  run_tac liftM (recordBoundary "ONE_COMMON_FINITE_ENERGY_AND_EXACT_LOWER_JACOBIAN")
  exact
    OriginalASDLocallyTransportedEndJetsHaveOneGlobalL2Representative.the_same_local_end_jets_have_a_global_full_axis_weak_jet_and_bounded_mass
      G U hU u hu O loc (fun k => ⟨(hData k).1,hInU k⟩) hOcover (fun k => (hLoc k).1)
      (fun k => (hLoc k).2.1) P (fun k x => e k x) J hP hDisjoint hPcover
      (fun k => (hLoc k).2.2) hMeasure (ENNReal.ofReal lo) N C
      (ENNReal.ofReal_pos.mpr hlo) ENNReal.ofReal_ne_top hN ENNReal.ofReal_ne_top
      hLower hOverlap energy hEMeas hEfin hEN

run_cmd recordBoundary "DECLARATION_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDOneArclengthProfilePastesItsActualFourPhysicalWeakJets
