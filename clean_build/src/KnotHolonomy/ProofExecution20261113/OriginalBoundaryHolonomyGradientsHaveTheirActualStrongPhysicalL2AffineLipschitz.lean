import KnotHolonomy.ProofExecution20261113.B2828NativeSU2SelfTraceControlsPhysicalEntryNorm

noncomputable section
open Set Topology Filter Function MeasureTheory Manifold Bundle Matrix KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.Dots.Development.FlatCorrespondence KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.FullContracts20261013.FloerPerturbations KnotHolonomy.FullContracts20261013.CobordismPerturbations KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation KnotHolonomy.ProofExecution20261113.B2825ActualDiskDirectionMassPhysicalL2 KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian KnotHolonomy.ProofExecution20261113.B2828NativeSU2SelfTraceControlsPhysicalEntryNorm KnotHolonomy.ProofExecution20261113.B2825ActualAtomTraceHessianIdentification KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport
open scoped Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise ENNReal NNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientsHaveTheirActualStrongPhysicalL2AffineLipschitz

open private affineLine_eval tracePairingIntegral tracePairingIntegral_affineLine from KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity
open private testNormSquare_support_of_zero_off from KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients

private theorem native_difference_preserves_actual_common_compact_support {K : Representative} (ν : ℕ)
    (G D : SmoothConnection K) {S : Set (Complement K)} (hS : IsCompact S)
    (hG : ∀ p ∉ S, ∀ u : TangentSpace (𝓡 3) p, G.val p u = 0)
    (hD : ∀ p ∉ S, ∀ u : TangentSpace (𝓡 3) p, D.val p u = 0) :
    HasCompactSupport (testNormSquare ν (affineLine G D (-1))) := by
  apply (testNormSquare_support_of_zero_off ν (affineLine G D (-1)) hS ?_).1
  intro p hp u
  rw [affineLine_eval,hG p hp u,hD p hp u]
  simp

private theorem actual_self_test_upgrades_the_same_native_physical_L2_difference {K : Representative}
    (ν : ℕ) (hν : 0 < (ν:ℝ)) (G D : SmoothConnection K) (B : ℝ) (hB : 0 ≤ B) :
    let W := affineLine G D (-1)
    HasCompactSupport (testNormSquare ν W) →
    Integrable (tracePairingDensity ν G W) (patchedConeMeasure K (ν:ℝ)) →
    Integrable (tracePairingDensity ν D W) (patchedConeMeasure K (ν:ℝ)) →
    |tracePairingIntegral ν G W - tracePairingIntegral ν D W| ≤ B * actualPhysicalTestL2 ν W →
    actualPhysicalTestL2 ν W ≤ B := by
  intro W hW hG hD hPair
  let μ := patchedConeMeasure K (ν:ℝ)
  let f := physicalOriginalTestMagnitude ν W
  have hf : MemLp f 2 μ := physical_testMagnitude_memLp ν hν W hW
  have hInt : Integrable (testNormSquare ν W) μ := by
    apply (hf.integrable_mul hf).congr
    apply Filter.Eventually.of_forall
    intro p
    change f p * f p = testNormSquare ν W p
    rw [← pow_two]
    apply Real.sq_sqrt
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have ⟨hTraceI,hTrace⟩ := tracePairingIntegral_affineLine ν G D W (-1) hG hD
  have hLow : (actualPhysicalTestL2 ν W)^2 ≤ tracePairingIntegral ν W W := by
    rw [the_same_original_physical_test_L2_square_is_its_native_integral K ν hν W hW]
    exact integral_mono hInt hTraceI (the_actual_physical_self_trace_pairing_dominates_its_same_native_test_square K ν W)
  have hTraceDiff : tracePairingIntegral ν W W =
      tracePairingIntegral ν G W - tracePairingIntegral ν D W := by
    simpa only [W,neg_mul,one_mul,sub_eq_add_neg] using hTrace
  rw [hTraceDiff] at hLow
  have hN : 0 ≤ actualPhysicalTestL2 ν W := ENNReal.toReal_nonneg
  by_cases h0 : actualPhysicalTestL2 ν W = 0
  · simpa only [h0] using hB
  · by_contra! hFalse
    have hPos : 0 < actualPhysicalTestL2 ν W := lt_of_le_of_ne hN (Ne.symm h0)
    have hUpper : actualPhysicalTestL2 ν W * actualPhysicalTestL2 ν W ≤ B * actualPhysicalTestL2 ν W := by
      rw [← pow_two]
      exact hLow.trans ((le_abs_self _).trans hPair)
    exact (not_lt_of_ge hUpper) (mul_lt_mul_of_pos_right hFalse hPos)

private theorem native_affine_one_parameter_base_read {K : Representative}
    (A H : SmoothConnection K) (s : ℝ) :
    affineConnection A ![H] (fun _ : Fin 1 => s) = affineLine A H s := by
  apply Subtype.ext
  funext p
  apply ContinuousLinearMap.ext
  intro u
  rw [affineLine_eval]
  change affineTangentForm (𝓡 3) A.val (fun i => (![H] i).val) (fun _ : Fin 1 => s) p u = _
  simp [affineTangentForm_apply]

private theorem native_actual_affine_axis_add {K : Representative}
    (A H : SmoothConnection K) (s t : ℝ) :
    affineLine (affineLine A H s) H t = affineLine A H (s+t) := by
  apply Subtype.ext
  funext p
  apply ContinuousLinearMap.ext
  intro u
  simp only [affineLine_eval,add_smul,add_assoc]

private def nativeActualPairedRow {K : Representative} (ν : ℕ) {P : WeightedFamily K}
    (V : SmoothGradientOutput ν P) (pi : Perturbation)
    (A H W : SmoothConnection K) (s : ℝ) : ℝ :=
  tracePairingIntegral ν (V.gradient pi (affineLine A H s)) W

private theorem original_native_atom_rows_have_their_uniform_actual_scalar_secants
    (K : Representative) (ν : ℕ) (hν : 0 < (ν:ℝ)) (P : WeightedFamily K)
    (V : SmoothGradientOutput ν P) (A H : SmoothConnection K)
    (hH : HasCompactSupport (testNormSquare ν H)) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ W : SmoothConnection K, HasCompactSupport (testNormSquare ν W) →
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        let a : Perturbation := lp.single 1 i (P.weight i)
        |nativeActualPairedRow ν V a A H W t - nativeActualPairedRow ν V a A H W s| ≤
          C * actualPhysicalTestL2 ν H * actualPhysicalTestL2 ν W * |t-s| := by
  obtain ⟨C,hC,hPrimary⟩ :=
    the_same_original_physical_boundary_atom_has_its_actual_symmetric_L2_mixed_hessian
      K ν hν P i V 1 A ![H] 0 1 zero_le_one
  refine ⟨C,hC,?_⟩
  intro W hW s hs t ht a
  let f := nativeActualPairedRow ν V a A H W
  let b := C * actualPhysicalTestL2 ν H * actualPhysicalTestL2 ν W
  have hDer (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      ∃ k, HasDerivAt f k x ∧ ‖k‖ ≤ b := by
    have hxB : (fun _ : Fin 1 => x) ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1 := by
      rw [Metric.mem_closedBall,dist_zero_right]
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).2
      intro j
      exact abs_le.2 ⟨by linarith [hx.1], hx.2⟩
    have h := hPrimary (fun _ : Fin 1 => x) hxB H W hH hW
    dsimp only at h
    rw [native_affine_one_parameter_base_read A H x] at h
    obtain ⟨_,_,hD,_,hEst⟩ := h
    let k : ℝ := fderiv ℝ (fun u => fderiv ℝ
      (fun v => intrinsicValue (P.generator i) (affineConnection (affineLine A H x) ![H,W] v))
      u secondCoordinate) 0 firstCoordinate
    have h0 : HasDerivAt (fun τ => f (x+τ)) k 0 := by
      simpa only [f,nativeActualPairedRow,tracePairingIntegral,native_actual_affine_axis_add A H x] using hD
    have hSub : HasDerivAt (fun τ : ℝ => τ-x) 1 x := by
      simpa only [id_eq] using (hasDerivAt_id x).sub_const x
    have hComp := HasDerivAt.comp_of_eq x h0 hSub (sub_self x).symm
    have hRewrite : ((fun τ => f (x+τ)) ∘ fun τ : ℝ => τ-x) = f := by
      funext τ
      change f (x+(τ-x)) = f τ
      exact congrArg f (by ring : x+(τ-x)=τ)
    rw [hRewrite,mul_one] at hComp
    exact ⟨k,hComp,by simpa only [Real.norm_eq_abs,b] using hEst⟩
  have hAt (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivWithinAt f (deriv f x) (Icc 0 1) x := by
    obtain ⟨k,hk,_⟩ := hDer x hx
    simpa only [hk.deriv] using hk.hasDerivWithinAt
  have hn (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ‖deriv f x‖ ≤ b := by
    obtain ⟨k,hk,hb⟩ := hDer x hx
    simpa only [hk.deriv] using hb
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hAt hn (convex_Icc (0:ℝ) 1) hs ht
  simpa only [Real.norm_eq_abs,f,b] using hMVT

private theorem actual_finite_gradient_native_pairing_is_its_actual_weighted_sum
    (K : Representative) (ν : ℕ) (hν : (ν:ℝ) ≠ 0) (P : WeightedFamily K) (hP : SeriesAnalyticGoal P)
    (V : SmoothGradientOutput ν P) (m : ℕ) (pi : Perturbation) (hTail : ∀ i : ℕ, m ≤ i → pi i = 0)
    (A H W : SmoothConnection K) (hW : HasCompactSupport (testNormSquare ν W)) (s : ℝ) :
    nativeActualPairedRow ν V pi A H W s =
      ∑ i ∈ Finset.range m, coefficient P pi i *
        nativeActualPairedRow ν V (lp.single 1 i (P.weight i)) A H W s := by
  classical
  let G := V.gradient pi (affineLine A H s)
  let g (i : ℕ) := V.gradient (lp.single 1 i (P.weight i)) (affineLine A H s)
  let c := coefficient P pi
  obtain ⟨_,_,_,_,hSum,_,_,_⟩ :=
    (OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients.the_same_boundary_holonomy_atoms_keep_their_actual_physical_gradients
      K ν hν (affineLine A H s)).2.2 P hP V m pi hTail
  have hPoint (p : Complement K) :
      tracePairingDensity ν G W p =
        ∑ i ∈ Finset.range m, c i * tracePairingDensity ν (g i) W p := by
    let u (j : Fin 3) := patchedConeFrame K (ν:ℝ) 1 p j
    let coeffTrace (j : Fin 3) : Matrix2 →ₗ[ℝ] ℝ :=
      { toFun := fun a => (Matrix.trace (a * W.val p (u j))).re
        map_add' := by intro a b; simp only [add_mul,Matrix.trace_add,Complex.add_re]
        map_smul' := by
          intro a b
          simp only [smul_mul_assoc,Matrix.trace_smul,Complex.smul_re]
          rfl }
    have hG (j : Fin 3) : G.val p (u j) =
        ∑ i ∈ Finset.range m, c i • (g i).val p (u j) := by
      have hz := congrArg (fun F => F p (u j)) hSum
      simpa only [Finset.sum_apply,Pi.smul_apply,ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply] using hz
    change -(1/2:ℝ) * (∑ j : Fin 3, coeffTrace j (G.val p (u j))) =
      ∑ i ∈ Finset.range m, c i * (-(1/2:ℝ) * ∑ j : Fin 3, coeffTrace j ((g i).val p (u j)))
    simp only [hG,map_sum,map_smul,smul_eq_mul]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.mul_sum]
    ring
  change (∫ p, tracePairingDensity ν G W p ∂patchedConeMeasure K (ν:ℝ)) =
    ∑ i ∈ Finset.range m, c i * (∫ p, tracePairingDensity ν (g i) W p ∂patchedConeMeasure K (ν:ℝ))
  rw [show (fun p => tracePairingDensity ν G W p) =
    (fun p => ∑ i ∈ Finset.range m, c i * tracePairingDensity ν (g i) W p) from funext hPoint]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    exact integral_const_mul _ _
  · intro i hi
    exact (V.integrable (lp.single 1 i (P.weight i)) (affineLine A H s) W hW).const_mul _

theorem the_same_native_boundary_holonomy_atom_and_finite_gradient_are_strongly_L2_Lipschitz_on_their_affine_line :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν:ℝ) →
    ∀ (P : WeightedFamily K) (V : SmoothGradientOutput ν P) (A H : SmoothConnection K),
      HasCompactSupport (testNormSquare ν H) →
      ∃ L : ℕ → ℝ, (∀ i, 0 ≤ L i) ∧
        (∀ (i : ℕ) (s : ℝ), s ∈ Icc (0:ℝ) 1 → ∀ (t : ℝ), t ∈ Icc (0:ℝ) 1 →
          let a : Perturbation := lp.single 1 i (P.weight i)
          let D := affineLine (V.gradient a (affineLine A H t)) (V.gradient a (affineLine A H s)) (-1)
          HasCompactSupport (testNormSquare ν D) ∧
          actualPhysicalTestL2 ν D ≤ L i * actualPhysicalTestL2 ν H * |t-s|) ∧
        (SeriesAnalyticGoal P → ∀ (m : ℕ) (pi : Perturbation),
          (∀ i : ℕ, m ≤ i → pi i = 0) →
          ∀ (s : ℝ), s ∈ Icc (0:ℝ) 1 → ∀ (t : ℝ), t ∈ Icc (0:ℝ) 1 →
          let D := affineLine (V.gradient pi (affineLine A H t)) (V.gradient pi (affineLine A H s)) (-1)
          HasCompactSupport (testNormSquare ν D) ∧
          actualPhysicalTestL2 ν D ≤
            (∑ i ∈ Finset.range m, |coefficient P pi i| * L i) * actualPhysicalTestL2 ν H * |t-s|) := by
  classical
  intro K ν hν P V A H hH
  choose L hL hLip using fun i => original_native_atom_rows_have_their_uniform_actual_scalar_secants K ν hν P V A H hH i
  refine ⟨L,hL,?_,?_⟩
  · intro i s hs t ht a D
    let Gt := V.gradient a (affineLine A H t)
    let Gs := V.gradient a (affineLine A H s)
    obtain ⟨_,_,_,hS,hGt,_,_⟩ :=
      (OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients.the_same_boundary_holonomy_atoms_keep_their_actual_physical_gradients
        K ν hν.ne' (affineLine A H t)).1 P i V
    obtain ⟨_,_,_,_,hGs,_,_⟩ :=
      (OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients.the_same_boundary_holonomy_atoms_keep_their_actual_physical_gradients
        K ν hν.ne' (affineLine A H s)).1 P i V
    have hD : HasCompactSupport (testNormSquare ν D) :=
      native_difference_preserves_actual_common_compact_support ν Gt Gs hS hGt hGs
    refine ⟨hD,?_⟩
    let B := L i * actualPhysicalTestL2 ν H * |t-s|
    have hB : 0 ≤ B := mul_nonneg (mul_nonneg (hL i) ENNReal.toReal_nonneg) (abs_nonneg _)
    apply actual_self_test_upgrades_the_same_native_physical_L2_difference ν hν Gt Gs B hB hD
      (V.integrable a (affineLine A H t) D hD) (V.integrable a (affineLine A H s) D hD)
    have hTest := hLip i D hD s hs t ht
    have hSc : L i * actualPhysicalTestL2 ν H * actualPhysicalTestL2 ν D * |t-s| =
        B * actualPhysicalTestL2 ν D := by dsimp [B]; ring
    rw [hSc] at hTest
    exact hTest
  · intro hP m pi hTail s hs t ht D
    let Gt := V.gradient pi (affineLine A H t)
    let Gs := V.gradient pi (affineLine A H s)
    obtain ⟨_,hS,_,_,_,hGt,_,_⟩ :=
      (OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients.the_same_boundary_holonomy_atoms_keep_their_actual_physical_gradients
        K ν hν.ne' (affineLine A H t)).2.2 P hP V m pi hTail
    obtain ⟨_,_,_,_,_,hGs,_,_⟩ :=
      (OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients.the_same_boundary_holonomy_atoms_keep_their_actual_physical_gradients
        K ν hν.ne' (affineLine A H s)).2.2 P hP V m pi hTail
    have hD : HasCompactSupport (testNormSquare ν D) :=
      native_difference_preserves_actual_common_compact_support ν Gt Gs hS hGt hGs
    refine ⟨hD,?_⟩
    let B := (∑ i ∈ Finset.range m, |coefficient P pi i| * L i) * actualPhysicalTestL2 ν H * |t-s|
    have hB : 0 ≤ B :=
      mul_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hL i))
        ENNReal.toReal_nonneg) (abs_nonneg _)
    apply actual_self_test_upgrades_the_same_native_physical_L2_difference ν hν Gt Gs B hB hD
      (V.integrable pi (affineLine A H t) D hD) (V.integrable pi (affineLine A H s) D hD)
    let f (i : ℕ) := nativeActualPairedRow ν V (lp.single 1 i (P.weight i)) A H D
    let c := coefficient P pi
    change |nativeActualPairedRow ν V pi A H D t - nativeActualPairedRow ν V pi A H D s| ≤
      B * actualPhysicalTestL2 ν D
    rw [actual_finite_gradient_native_pairing_is_its_actual_weighted_sum K ν hν.ne' P hP V m pi hTail A H D hD t,
      actual_finite_gradient_native_pairing_is_its_actual_weighted_sum K ν hν.ne' P hP V m pi hTail A H D hD s,
      ← Finset.sum_sub_distrib]
    change |(∑ i ∈ Finset.range m, (c i * f i t - c i * f i s))| ≤ _
    have hsum : (∑ i ∈ Finset.range m, (c i * f i t - c i * f i s)) =
        ∑ i ∈ Finset.range m, (c i * (f i t - f i s)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hsum]
    calc
      _ ≤ ∑ i ∈ Finset.range m, |c i| * |f i t - f i s| := by
        rw [← Real.norm_eq_abs]
        simpa only [Real.norm_eq_abs,abs_mul] using
          (norm_sum_le (Finset.range m) fun i => c i * (f i t - f i s))
      _ ≤ ∑ i ∈ Finset.range m, |c i| * (L i * actualPhysicalTestL2 ν H * actualPhysicalTestL2 ν D * |t-s|) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hLip i D hD s hs t ht) (abs_nonneg _)
      _ = _ := by
        dsimp only [B,c]
        rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring

open Lean Elab Command in
run_cmd
  let env ← getEnv
  let rows : List (String × Name × Name × Nat) := [
    ("ORIGINAL_B2825_SAME_HESSIAN_AFFINE_BASE", ``original_native_atom_rows_have_their_uniform_actual_scalar_secants, ``KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian.the_same_original_physical_boundary_atom_has_its_actual_symmetric_L2_mixed_hessian, 12),
    ("ORIGINAL_B2552_TRUE_FINITE_PHYSICAL_GRADIENT", ``actual_finite_gradient_native_pairing_is_its_actual_weighted_sum, ``KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients.the_same_boundary_holonomy_atoms_keep_their_actual_physical_gradients, 4),
    ("ORIGINAL_B2552_TRUE_COMPACT_ATOM_AND_FINITE_SUPPORT", ``the_same_native_boundary_holonomy_atom_and_finite_gradient_are_strongly_L2_Lipschitz_on_their_affine_line, ``KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients.the_same_boundary_holonomy_atoms_keep_their_actual_physical_gradients, 4),
    ("ORIGINAL_B2537_SAME_SELFTEST_MINUS_BRANCH", ``actual_self_test_upgrades_the_same_native_physical_L2_difference, ``tracePairingIntegral_affineLine, 8),
    ("ACTUAL_NATIVE_L2_SQ_INTEGRAL", ``actual_self_test_upgrades_the_same_native_physical_L2_difference, ``KnotHolonomy.ProofExecution20261113.B2828NativeSU2SelfTraceControlsPhysicalEntryNorm.the_same_original_physical_test_L2_square_is_its_native_integral, 5),
    ("ACTUAL_POINTWISE_SU2_TRACE_LOWER", ``actual_self_test_upgrades_the_same_native_physical_L2_difference, ``KnotHolonomy.ProofExecution20261113.B2828NativeSU2SelfTraceControlsPhysicalEntryNorm.the_actual_physical_self_trace_pairing_dominates_its_same_native_test_square, 3),
    ("WHOLE_ACTUAL_SELFTEST_TO_STRONG_NORM", ``the_same_native_boundary_holonomy_atom_and_finite_gradient_are_strongly_L2_Lipschitz_on_their_affine_line, ``actual_self_test_upgrades_the_same_native_physical_L2_difference, 11)]
  for (role, t, p, argc) in rows do
    let some (.thmInfo th) := env.find? t | throwError m!"B2828 exact checked theorem missing: {t}"
    let some use := th.value.find? (fun e => e.isApp && e.getAppFn.isConstOf p && e.getAppNumArgs == argc)
      | throwError m!"B2828 missing real kernel application {role}: {t} to {p} with argc={argc}"
    logInfo m!"B2828_ORIGINAL_STRONG_PHYSICAL_AST|{role}|{p}|argc={use.getAppNumArgs}"


end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientsHaveTheirActualStrongPhysicalL2AffineLipschitz
