import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualContinuousWeakPairing
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport

/-!
A smooth local limit of the original finite-cut gradients is identified by
their physical test pairings on the same original patched cone frame.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 450000

open Set Function Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport GaugeGeometry HolonomyPerturbation SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open CobordismPerturbations FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualContinuousWeakPairing
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryFiniteGradientLimitsAreTheirActualGradient

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

def ExpectedWholeB2554 : Prop :=
  ∀ (K : Representative) (ν : ℕ), (ν : ℝ) ≠ 0 →
    ∀ (P : WeightedFamily K), SeriesAnalyticGoal P →
    ∀ (V : SmoothGradientOutput ν P) (A : SmoothConnection K) (pi : Perturbation)
      (cut : ℕ → Perturbation),
      (∀ n i : ℕ, cut n i = if i < n then pi i else 0) →
      ∀ (O : Set (Complement K)), IsOpen O → ∀ G : SmoothConnection K,
        (∀ (C : Set (Complement K)), IsCompact C → C ⊆ O → ∀ i : Fin 3,
          TendstoUniformlyOn
            (fun n p => (V.gradient (cut n) A).val p (patchedConeFrame K (ν : ℝ) 1 p i))
            (fun p => G.val p (patchedConeFrame K (ν : ℝ) 1 p i)) atTop C) →
        (∀ (B : SmoothConnection K), HasCompactSupport (testNormSquare ν B) →
          tsupport (testNormSquare ν B) ⊆ O →
          Tendsto
            (fun n => ∫ p, tracePairingDensity ν (V.gradient (cut n) A) B p
              ∂patchedConeMeasure K (ν : ℝ))
            atTop (𝓝 (∫ p, tracePairingDensity ν G B p ∂patchedConeMeasure K (ν : ℝ)))) ∧
        ∀ p ∈ O, ∀ u : TangentSpace (𝓡 3) p, G.val p u = (V.gradient pi A).val p u

open private eval_eq_zero_of_testNormSquare_eq_zero from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport
open private affineLine_eval tracePairingIntegral tracePairingIntegral_affineLine from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity

private theorem continuous_frame_read {K : Representative} {ν : ℕ}
    (hν : (ν : ℝ) ≠ 0) (B : SmoothConnection K) (i : Fin 3) :
    Continuous (fun p => B.val p (patchedConeFrame K (ν : ℝ) 1 p i)) :=
  (B.property.2.comp (patchedConeFrame_contMDiff K hν 1 i)).continuous

private theorem continuous_tracePairingDensity {K : Representative} {ν : ℕ}
    (hν : (ν : ℝ) ≠ 0) (F B : SmoothConnection K) :
    Continuous (tracePairingDensity ν F B) := by
  unfold tracePairingDensity
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro i _
  apply Complex.continuous_re.comp
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply continuous_finsetSum
  intro j _
  apply continuous_finsetSum
  intro k _
  exact ((continuous_apply k).comp ((continuous_apply j).comp (continuous_frame_read hν F i))).mul
    ((continuous_apply j).comp ((continuous_apply k).comp (continuous_frame_read hν B i)))

private theorem tracePairingDensity_zero_off_testSupport {K : Representative} {ν : ℕ}
    (hν : (ν : ℝ) ≠ 0) (F B : SmoothConnection K) (p : Complement K)
    (hp : p ∉ tsupport (testNormSquare ν B)) : tracePairingDensity ν F B p = 0 := by
  have hB0 : testNormSquare ν B p = 0 := image_eq_zero_of_notMem_tsupport hp
  have hB (i : Fin 3) : B.val p (patchedConeFrame K (ν : ℝ) 1 p i) = 0 :=
    eval_eq_zero_of_testNormSquare_eq_zero hν B p _ hB0
  simp only [tracePairingDensity, hB, mul_zero, Matrix.trace_zero, Complex.zero_re,
    Finset.sum_const_zero]

private theorem tracePairingDensity_integrable {K : Representative} {ν : ℕ}
    (hν : (ν : ℝ) ≠ 0) (F B : SmoothConnection K) (hB : HasCompactSupport (testNormSquare ν B)) :
    Integrable (tracePairingDensity ν F B) (patchedConeMeasure K (ν : ℝ)) := by
  let _ : IsFiniteMeasure (patchedConeMeasure K (ν : ℝ)) :=
    patchedConeMeasure_isFinite K (lt_of_le_of_ne (Nat.cast_nonneg ν) (Ne.symm hν))
  apply (continuous_tracePairingDensity hν F B).integrable_of_hasCompactSupport
  apply hB.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_contra h
  exact hp (tracePairingDensity_zero_off_testSupport hν F B p h)

private theorem norm_re_trace_mul_le (X Y : Matrix2) :
    ‖(Matrix.trace (X * Y)).re‖ ≤ 4 * (‖X‖ * ‖Y‖) := by
  calc
    _ ≤ ‖Matrix.trace (X * Y)‖ := Complex.abs_re_le_norm _
    _ = ‖∑ j : Fin 2, ∑ k : Fin 2, X j k * Y k j‖ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    _ ≤ ∑ j : Fin 2, ‖∑ k : Fin 2, X j k * Y k j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 2, ∑ _ : Fin 2, ‖X‖ * ‖Y‖ := by
      apply Finset.sum_le_sum
      intro j _
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm X)
        (Matrix.norm_entry_le_entrywise_sup_norm Y) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

private theorem tracePairingDensity_sub_bound {K : Representative} (ν : ℕ)
    (F G B : SmoothConnection K) (p : Complement K) (δ M : ℝ)
    (hδ : 0 ≤ δ)
    (hA : ∀ i : Fin 3,
      ‖F.val p (patchedConeFrame K (ν : ℝ) 1 p i) -
        G.val p (patchedConeFrame K (ν : ℝ) 1 p i)‖ ≤ δ)
    (hB : ∀ i : Fin 3, ‖B.val p (patchedConeFrame K (ν : ℝ) 1 p i)‖ ≤ M) :
    ‖tracePairingDensity ν F B p - tracePairingDensity ν G B p‖ ≤ 6 * δ * M := by
  let e := patchedConeFrame K (ν : ℝ) 1 p
  let f (i : Fin 3) := (Matrix.trace ((F.val p (e i) - G.val p (e i)) * B.val p (e i))).re
  have hDiff : tracePairingDensity ν F B p - tracePairingDensity ν G B p =
      -(1 / 2 : ℝ) * ∑ i : Fin 3, f i := by
    simp only [tracePairingDensity, f, e, sub_mul, Matrix.trace_sub, Complex.sub_re,
      Finset.sum_sub_distrib, mul_sub]
  rw [hDiff, norm_mul]
  have hHalf : ‖-(1 / 2 : ℝ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hHalf]
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ i : Fin 3, ‖f i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∑ _ : Fin 3, 4 * (δ * M) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro i _
      exact (norm_re_trace_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul (hA i) (hB i) (norm_nonneg _) hδ) (by norm_num))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

private theorem fixed_test_frame_bounded {K : Representative} {ν : ℕ}
    (hν : (ν : ℝ) ≠ 0) (B : SmoothConnection K) {C : Set (Complement K)} (hC : IsCompact C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ C, ∀ i : Fin 3, ‖B.val p (patchedConeFrame K (ν : ℝ) 1 p i)‖ ≤ M := by
  let f (p : Complement K) : ℝ := ∑ i : Fin 3, ‖B.val p (patchedConeFrame K (ν : ℝ) 1 p i)‖
  have hCont : Continuous f := continuous_finsetSum _ (fun i _ => (continuous_frame_read hν B i).norm)
  obtain ⟨L, hL⟩ := hC.exists_bound_of_continuousOn hCont.continuousOn
  refine ⟨max L 0, le_max_right _ _, ?_⟩
  intro p hp i
  calc
    _ ≤ f p := Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    _ ≤ ‖f p‖ := le_abs_self _
    _ ≤ L := hL p hp
    _ ≤ _ := le_max_left _ _

private theorem pairing_tendsto_of_uniform_frames {K : Representative} {ν : ℕ}
    (hν : (ν : ℝ) ≠ 0) (F : ℕ → SmoothConnection K) (G B : SmoothConnection K)
    (hB : HasCompactSupport (testNormSquare ν B))
    (hFrame : ∀ i : Fin 3,
      TendstoUniformlyOn
        (fun n p => (F n).val p (patchedConeFrame K (ν : ℝ) 1 p i))
        (fun p => G.val p (patchedConeFrame K (ν : ℝ) 1 p i))
        atTop (tsupport (testNormSquare ν B))) :
    Tendsto (fun n => ∫ p, tracePairingDensity ν (F n) B p ∂patchedConeMeasure K (ν : ℝ))
      atTop (𝓝 (∫ p, tracePairingDensity ν G B p ∂patchedConeMeasure K (ν : ℝ))) := by
  let μ := patchedConeMeasure K (ν : ℝ)
  let S := tsupport (testNormSquare ν B)
  let _ : IsFiniteMeasure μ :=
    patchedConeMeasure_isFinite K (lt_of_le_of_ne (Nat.cast_nonneg ν) (Ne.symm hν))
  have hSmeasure : μ S < ⊤ := measure_lt_top μ S
  have hFIn (n : ℕ) := tracePairingDensity_integrable hν (F n) B hB
  have hGIn := tracePairingDensity_integrable hν G B hB
  have hOut (n : ℕ) (p : Complement K) (hp : p ∉ S) :
      tracePairingDensity ν (F n) B p - tracePairingDensity ν G B p = 0 := by
    rw [tracePairingDensity_zero_off_testSupport hν (F n) B p hp,
      tracePairingDensity_zero_off_testSupport hν G B p hp, sub_self]
  obtain ⟨M, hM0, hM⟩ := fixed_test_frame_bounded hν B hB
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let T := 6 * M * μ.real S
  have hT : 0 ≤ T := by
    dsimp [T]
    positivity
  let δ := ε / (T + 1)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos hε (by linarith)
  have hClose :
      ∀ᶠ n in atTop, ∀ (i : Fin 3) (p : Complement K), p ∈ S →
        ‖(F n).val p (patchedConeFrame K (ν : ℝ) 1 p i) -
          G.val p (patchedConeFrame K (ν : ℝ) 1 p i)‖ ≤ δ := by
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hFrame i)) δ hδ] with n hn p hp
    rw [← dist_eq_norm, dist_comm]
    exact (hn p hp).le
  filter_upwards [hClose] with n hn
  rw [dist_eq_norm, ← integral_sub (hFIn n) hGIn,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (hOut n)]
  calc
    _ ≤ (6 * δ * M) * μ.real S := norm_setIntegral_le_of_norm_le_const hSmeasure fun p hp =>
      tracePairingDensity_sub_bound ν (F n) G B p δ M hδ.le (fun i => hn i p hp) (hM p hp)
    _ = δ * T := by dsimp [T]; ring
    _ < δ * (T + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
    _ = ε := div_mul_cancel₀ ε (by linarith)

theorem the_same_boundary_finite_gradient_limits_are_their_actual_gradient :
    ExpectedWholeB2554 := by
  intro K ν hν P hP V A pi cut hCut O hO G hFrame
  have hLimit (B : SmoothConnection K) (hB : HasCompactSupport (testNormSquare ν B))
      (hSub : tsupport (testNormSquare ν B) ⊆ O) :
      Tendsto
        (fun n => ∫ p, tracePairingDensity ν (V.gradient (cut n) A) B p
          ∂patchedConeMeasure K (ν : ℝ))
        atTop (𝓝 (∫ p, tracePairingDensity ν G B p ∂patchedConeMeasure K (ν : ℝ))) :=
    pairing_tendsto_of_uniform_frames hν (fun n => V.gradient (cut n) A) G B hB
      (hFrame _ hB hSub)
  refine ⟨hLimit, ?_⟩
  let H := V.gradient pi A
  let R := affineLine G H (-1)
  have hTests (B : SmoothConnection K) (hB : HasCompactSupport (testNormSquare ν B))
      (hSub : tsupport (testNormSquare ν B) ⊆ O) :
      tracePairingIntegral ν R B = 0 := by
    obtain ⟨_, _, _, _, _, hWeakCut, _⟩ :=
      actualGradientHasItsContinuousWeakPairing P hP hν V A B hB
    have hEq : tracePairingIntegral ν G B = tracePairingIntegral ν H B :=
      tendsto_nhds_unique (hLimit B hB hSub) (hWeakCut pi cut hCut)
    change tracePairingIntegral ν (affineLine G H (-1)) B = 0
    rw [(tracePairingIntegral_affineLine ν G H B (-1)
      (tracePairingDensity_integrable hν G B hB) (V.integrable pi A B hB)).2, hEq]
    ring
  intro p hp u
  have hZero := smoothForm_eval_zero_of_compact_tracePairings (ν := ν) hν R O hO hTests p hp u
  change G.val p u = H.val p u
  apply sub_eq_zero.mp
  simpa only [R, affineLine_eval, neg_smul, one_smul, sub_eq_add_neg] using hZero

/-- Read the original fixed part of a normalized slice from the locally identified form. -/
theorem normalizedGradient_reads_local_fixed_candidate {K : Representative} (D : Data K) {ν : ℕ}
    (V : ∀ side, SmoothGradientOutput ν (D.family side)) (side : Bool) (r : ℝ)
    (A G : SmoothConnection (ASDGeometry.endKnot (K := K) side))
    {O : Set (Complement (ASDGeometry.endKnot (K := K) side))}
    (hG : ∀ p ∈ O, ∀ u : TangentSpace (𝓡 3) p,
      G.val p u = ((V side).gradient (D.fixed side) A).val p u) :
    ∀ p ∈ O, ∀ u : TangentSpace (𝓡 3) p,
      D.normalizedGradient ν V side r A p u =
        (2 * Real.pi ^ 2) • (D.cutoff side r • G.val p u) +
        (2 * Real.pi ^ 2) • (D.bump side r • ((V side).gradient (D.transition side) A).val p u) := by
  intro p hp u
  unfold Data.normalizedGradient
  rw [hG p hp u]

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryFiniteGradientLimitsAreTheirActualGradient
