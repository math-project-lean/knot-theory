import KnotHolonomy.ProofExecution20261113.OriginalASDDensityWeightedWeakAdjointExtendsAcrossItsActualAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSecondOrderChartHasItsExactDensityGreenPairing

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1283:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e758d0edd816_B1283_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


private abbrev V4 := Model 4
private abbrev measureOn (U : Set V4) : Measure V4 := volume.restrict U
private abbrev direction (i : Fin 4) : V4 := EuclideanSpace.single i (1 : ℝ)

private abbrev supported {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Set V4) (v : V4 → F) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ K

private abbrev diff {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (v : V4 → F) (x : V4) : F := fderiv ℝ v x (direction i)

private theorem support_of_zero_off {F : Type u} [Zero F] (f : V4 → F)
    {K : Set V4} (hK : IsClosed K) (hZero : ∀ x ∉ K, f x = 0) : tsupport f ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra h
  exact hx (hZero x h)

private theorem test_apply {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U K : Set V4} (hU : IsOpen U) (hKU : K ⊆ U)
    {D : V4 → F →L[ℝ] F} (hD : ContDiffOn ℝ ∞ D U)
    {v : V4 → F} (hv : supported K v) :
    supported K (fun x => D x (v x)) := by
  have hs : tsupport (fun x => D x (v x)) ⊆ tsupport v :=
    support_of_zero_off _ (isClosed_tsupport v) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, map_zero]
  refine ⟨?_, hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hv.2.2⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact ((hD x hx).contDiffAt (hU.mem_nhds hx)).clm_apply hv.1.contDiffAt
  · have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hKU (hv.2.2 h)))
    apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    change v y = 0 at hy
    rw [hy, map_zero]

private theorem test_smul {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U K : Set V4} (hU : IsOpen U) (hKU : K ⊆ U)
    {r : V4 → ℝ} (hr : ContDiffOn ℝ ∞ r U) {v : V4 → F} (hv : supported K v) :
    supported K (fun x => r x • v x) :=
  test_apply hU hKU
    (D := fun x => r x • ContinuousLinearMap.id ℝ F) (hr.smul contDiffOn_const) hv

private theorem test_diff {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set V4} {v : V4 → F} (hv : supported K v) (i : Fin 4) :
    supported K (diff i v) :=
  ⟨(hv.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hv.2.1.fderiv_apply ℝ (direction i), (tsupport_fderiv_apply_subset ℝ (direction i)).trans hv.2.2⟩

private theorem test_add {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set V4} {v w : V4 → F} (hv : supported K v) (hw : supported K w) :
    supported K (v + w) :=
  ⟨hv.1.add hw.1, hv.2.1.add hw.2.1, (tsupport_add _ _).trans (union_subset hv.2.2 hw.2.2)⟩

private theorem test_neg {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set V4} (hK : IsCompact K) {v : V4 → F} (hv : supported K v) :
    supported K (fun x => -v x) := by
  have hs : tsupport (fun x => -v x) ⊆ K :=
    support_of_zero_off _ hK.isClosed fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hv.2.2 h)), neg_zero]
  exact ⟨hv.1.neg, hK.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩

private theorem test_sum {I : Type*} [Fintype I] {F : Type u}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set V4} (hK : IsCompact K) {v : I → V4 → F} (hv : ∀ i, supported K (v i)) :
    supported K (fun x => ∑ i, v i x) := by
  have hs : tsupport (fun x => ∑ i, v i x) ⊆ K :=
    support_of_zero_off _ hK.isClosed fun x hx =>
      Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport (fun h => hx ((hv i).2.2 h))
  exact ⟨ContDiff.sum (fun i _ => (hv i).1), hK.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩

private theorem pair_integrable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K J : Set V4} {f v : V4 → F} (hf : supported K f) (hv : supported J v) :
    Integrable (fun x => inner ℝ (f x) (v x)) (volume : Measure V4) := by
  apply (hf.1.continuous.inner hv.1.continuous).integrable_of_hasCompactSupport
  apply hf.2.1.of_isClosed_subset (isClosed_tsupport _)
  exact support_of_zero_off _ (isClosed_tsupport f) fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left]

private theorem pair_restrict {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {U : Set V4} {f v : V4 → F} (hf : tsupport f ⊆ U) :
    (∫ x, inner ℝ (f x) (v x) ∂measureOn U) = ∫ x, inner ℝ (f x) (v x) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hf h)), inner_zero_left]

private theorem directional_green {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {U : Set V4} {f v : V4 → F} (hf : supported U f) (hv : supported U v) (i : Fin 4) :
    (∫ x, inner ℝ (diff i f x) (v x) ∂measureOn U) =
      -(∫ x, inner ℝ (f x) (diff i v x) ∂measureOn U) := by
  have h :
      (∫ x, inner ℝ (f x) (diff i v x)) = -(∫ x, inner ℝ (diff i f x) (v x)) :=
    integral_bilinear_fderiv_right_eq_neg_left_of_integrable
      (μ := (volume : Measure V4)) (B := innerSL ℝ) (v := direction i)
      (pair_integrable (test_diff hf i) hv) (pair_integrable hf (test_diff hv i))
      (pair_integrable hf hv)
      (fun x _ => (hf.1.differentiable (by simp)).differentiableAt)
      (fun x _ => (hv.1.differentiable (by simp)).differentiableAt)
  rw [pair_restrict (test_diff hf i).2.2, pair_restrict hf.2.2]
  linarith only [h]

run_cmd recordBoundary "GLOBAL_SMOOTH_SUPPORTED_COEFFICIENTS_AND_DIRECTIONAL_GREEN_CHECKED"
private theorem measure_pairing {U : Set V4} (hU : IsOpen U) {ρ : V4 → ℝ}
    (hρ : ContinuousOn ρ U) (hp : ∀ x ∈ U, 0 < ρ x) {a b : V4 → ℝ}
    (he : ∀ x ∈ U, ρ x * a x = b x) (hb : Integrable b (measureOn U)) :
    Integrable a ((measureOn U).withDensity (fun x => ENNReal.ofReal (ρ x))) ∧
      (∫ x, a x ∂(measureOn U).withDensity (fun x => ENNReal.ofReal (ρ x))) =
      ∫ x, b x ∂measureOn U := by
  have hm := (hρ.aemeasurable hU.measurableSet (μ := (volume : Measure V4))).ennreal_ofReal
  have hfin : ∀ᵐ x ∂measureOn U, ENNReal.ofReal (ρ x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hAE : (fun x => (ENNReal.ofReal (ρ x)).toReal • a x) =ᵐ[measureOn U] b := by
    filter_upwards [ae_restrict_mem hU.measurableSet (μ := (volume : Measure V4))] with x hx
    rw [ENNReal.toReal_ofReal (hp x hx).le, smul_eq_mul]
    exact he x hx
  refine ⟨(integrable_withDensity_iff_integrable_smul₀' hm hfin).mpr (hb.congr hAE.symm), ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm hfin]
  exact integral_congr_ae hAE

private abbrev threeTerms (p : Fin 4 → Fin 4 → V4 → ℝ) (q : Fin 4 → V4 → ℝ)
    (r : V4 → ℝ) (x : V4) : ℝ :=
  (∑ j : Fin 4, ∑ i : Fin 4, p i j x) + (∑ i : Fin 4, q i x) + r x

private theorem integrate_three_terms (μ : Measure V4)
    (p : Fin 4 → Fin 4 → V4 → ℝ) (q : Fin 4 → V4 → ℝ) (r : V4 → ℝ)
    (hp : ∀ i j, Integrable (p i j) μ) (hq : ∀ i, Integrable (q i) μ) (hr : Integrable r μ) :
    Integrable (threeTerms p q r) μ ∧
      (∫ x, threeTerms p q r x ∂μ) =
        (∑ j : Fin 4, ∑ i : Fin 4, ∫ x, p i j x ∂μ) +
          (∑ i : Fin 4, ∫ x, q i x ∂μ) + ∫ x, r x ∂μ := by
  have hP (j : Fin 4) : Integrable (fun x => ∑ i : Fin 4, p i j x) μ :=
    integrable_finsetSum Finset.univ fun i _ => hp i j
  have hP' : Integrable (fun x => ∑ j : Fin 4, ∑ i : Fin 4, p i j x) μ :=
    integrable_finsetSum Finset.univ fun j _ => hP j
  have hQ : Integrable (fun x => ∑ i : Fin 4, q i x) μ :=
    integrable_finsetSum Finset.univ fun i _ => hq i
  have hPQ : Integrable (fun x => (∑ j : Fin 4, ∑ i : Fin 4, p i j x) + (∑ i : Fin 4, q i x)) μ :=
    hP'.add hQ
  refine ⟨hPQ.add hr, ?_⟩
  change (∫ x, ((∑ j : Fin 4, ∑ i : Fin 4, p i j x) + (∑ i : Fin 4, q i x)) + r x ∂μ) = _
  rw [integral_add hPQ hr, integral_add hP' hQ,
    integral_finsetSum _ (fun j _ => hP j), integral_finsetSum _ (fun i _ => hq i)]
  have hInner (j : Fin 4) : (∫ x, ∑ i : Fin 4, p i j x ∂μ) = ∑ i : Fin 4, ∫ x, p i j x ∂μ :=
    integral_finsetSum _ (fun i _ => hp i j)
  simp_rw [hInner]

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_second_order_green_pairing_is_the_exact_density_formal_adjoint :
let V := Model 4;
let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F],
  let δ := fun (i : Fin 4) (v : V → F) x => fderiv ℝ v x (d i);
  ∀ (U : Set V), IsOpen U →
    let flat := (volume : Measure V).restrict U;
    let Test := fun (v : V → F) =>
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U;
    ∀ (ρ : V → ℝ) (a : Fin 4 → Fin 4 → V → ℝ)
      (b : Fin 4 → V → F →L[ℝ] F) (c : V → F →L[ℝ] F),
      ContDiffOn ℝ ∞ ρ U → (∀ x ∈ U, 0 < ρ x) →
      (∀ i j, ContDiffOn ℝ ∞ (a i j) U) →
      (∀ i, ContDiffOn ℝ ∞ (b i) U) → ContDiffOn ℝ ∞ c U →
      let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
      let A := fun (i j : Fin 4) (v : V → F) x => (ρ x * a i j x) • v x;
      let B := fun (i : Fin 4) (v : V → F) x => (ρ x) • (b i x).adjoint (v x);
      let C := fun (v : V → F) x => (ρ x) • (c x).adjoint (v x);
      let adj := fun (v : V → F) x =>
        -(∑ j : Fin 4, ∑ i : Fin 4, δ j (δ i (A i j v)) x) -
          (∑ i : Fin 4, δ i (B i v) x) + C v x;
      let Q := fun (v : V → F) x => (ρ x)⁻¹ • adj v x;
      let P := fun (f : V → F) x =>
        -(∑ i : Fin 4, ∑ j : Fin 4, (a i j x) • δ i (δ j f) x) +
          (∑ i : Fin 4, b i x (δ i f x)) + c x (f x);
      ∀ (f v : V → F), Test f → Test v →
        ContinuousOn (P f) U ∧ ContinuousOn (Q v) U ∧
        tsupport (P f) ⊆ tsupport f ∧ tsupport (Q v) ⊆ tsupport v ∧
        Integrable (fun x : V => inner ℝ (P f x) (v x)) phys ∧
        Integrable (fun x : V => inner ℝ (f x) (Q v x)) phys ∧
        (∫ x : V, inner ℝ (P f x) (v x) ∂phys) =
          (∫ x : V, inner ℝ (f x) (Q v x) ∂phys) ∧
        (∫ x : V, inner ℝ (P f x) ((ρ x) • v x) ∂flat) =
          (∫ x : V, inner ℝ (f x) (adj v x) ∂flat)
:= by

  classical
  intro V d F _ _ _ δ U hU flat Test ρ a b c hρ hρPos ha hb hc phys A B C adj Q P f v hf hv
  let Kf := tsupport f
  let Kv := tsupport v
  have hF : supported Kf f := ⟨hf.1,hf.2.1,Subset.rfl⟩
  have hV : supported Kv v := ⟨hv.1,hv.2.1,Subset.rfl⟩
  let adjCLM : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := F)).toContinuousLinearEquiv.toContinuousLinearMap
  have hPFPrincipal (i j : Fin 4) :
      supported Kf (fun x => (a i j x) • δ i (δ j f) x) :=
    test_smul hU hf.2.2 (ha i j) (test_diff (test_diff hF j) i)
  have hPFLower (i : Fin 4) : supported Kf (fun x => b i x (δ i f x)) :=
    test_apply hU hf.2.2 (hb i) (test_diff hF i)
  have hPFZero : supported Kf (fun x => c x (f x)) := test_apply hU hf.2.2 hc hF
  have hP : supported Kf (P f) :=
    test_add (test_add (test_neg hf.2.1 (test_sum hf.2.1 (fun i => test_sum hf.2.1 (hPFPrincipal i))))
      (test_sum hf.2.1 hPFLower)) hPFZero

  have hA (i j : Fin 4) : supported Kv (A i j v) :=
    test_smul hU hv.2.2 (hρ.mul (ha i j)) hV
  have hB (i : Fin 4) : supported Kv (B i v) :=
    test_smul hU hv.2.2 hρ
      (test_apply hU hv.2.2 (adjCLM.contDiff.comp_contDiffOn (hb i)) hV)
  have hC : supported Kv (C v) :=
    test_smul hU hv.2.2 hρ
      (test_apply hU hv.2.2 (adjCLM.contDiff.comp_contDiffOn hc) hV)
  have hAdjPrincipal (j : Fin 4) :
      supported Kv (fun x => ∑ i : Fin 4, δ j (δ i (A i j v)) x) :=
    test_sum hv.2.1 (fun i => test_diff (test_diff (hA i j) i) j)
  have hAdjLower : supported Kv (fun x => ∑ i : Fin 4, δ i (B i v) x) :=
    test_sum hv.2.1 (fun i => test_diff (hB i) i)
  have hAdj : supported Kv (adj v) := by
    refine test_add ?_ hC
    have hPrin := test_neg hv.2.1 (test_sum hv.2.1 hAdjPrincipal)
    exact ⟨hPrin.1.sub hAdjLower.1, hPrin.2.1.sub hAdjLower.2.1,
      (tsupport_sub _ _).trans (union_subset hPrin.2.2 hAdjLower.2.2)⟩
  have hQ : supported Kv (Q v) := test_smul hU hv.2.2
    (hρ.inv (fun x hx => (hρPos x hx).ne')) hAdj
  have hρv : supported Kv (fun x => ρ x • v x) := test_smul hU hv.2.2 hρ hV
  run_tac liftM (recordBoundary "SAME_PRINCIPAL_LOWER_ZERO_AND_ADJOINT_SUPPORTED_JETS")

  let pL (i j : Fin 4) (x : V) := -inner ℝ (δ i (δ j f) x) (A i j v x)
  let pR (i j : Fin 4) (x : V) := -inner ℝ (f x) (δ j (δ i (A i j v)) x)
  let qL (i : Fin 4) (x : V) := inner ℝ (δ i f x) (B i v x)
  let qR (i : Fin 4) (x : V) := -inner ℝ (f x) (δ i (B i v) x)
  let r (x : V) := inner ℝ (f x) (C v x)
  have hpL (i j : Fin 4) : Integrable (pL i j) flat :=
    ((pair_integrable (test_diff (test_diff hF j) i) (hA i j)).neg).integrableOn
  have hpR (i j : Fin 4) : Integrable (pR i j) flat :=
    ((pair_integrable hF (test_diff (test_diff (hA i j) i) j)).neg).integrableOn
  have hqL (i : Fin 4) : Integrable (qL i) flat :=
    (pair_integrable (test_diff hF i) (hB i)).integrableOn
  have hqR (i : Fin 4) : Integrable (qR i) flat :=
    ((pair_integrable hF (test_diff (hB i) i)).neg).integrableOn
  have hr : Integrable r flat := (pair_integrable hF hC).integrableOn
  have hAU (i j : Fin 4) : supported U (A i j v) :=
    ⟨(hA i j).1,(hA i j).2.1,(hA i j).2.2.trans hv.2.2⟩
  have hBU (i : Fin 4) : supported U (B i v) :=
    ⟨(hB i).1,(hB i).2.1,(hB i).2.2.trans hv.2.2⟩
  have hpEqual (i j : Fin 4) : (∫ x, pL i j x ∂flat) = ∫ x, pR i j x ∂flat := by
    have ht₁ := directional_green (test_diff (show supported U f from hf) j) (hAU i j) i
    have ht₂ := directional_green (show supported U f from hf) (test_diff (hAU i j) i) j
    change (∫ x, -inner ℝ (diff i (diff j f) x) (A i j v x) ∂measureOn U) =
      ∫ x, -inner ℝ (f x) (diff j (diff i (A i j v)) x) ∂measureOn U
    rw [integral_neg, integral_neg]
    linarith only [ht₁, ht₂]
  have hqEqual (i : Fin 4) : (∫ x, qL i x ∂flat) = ∫ x, qR i x ∂flat := by
    change (∫ x, inner ℝ (diff i f x) (B i v x) ∂measureOn U) =
      ∫ x, -inner ℝ (f x) (diff i (B i v) x) ∂measureOn U
    rw [integral_neg]
    exact directional_green hf (hBU i) i
  have hLeftTerms := integrate_three_terms flat pL qL r hpL hqL hr
  have hRightTerms := integrate_three_terms flat pR qR r hpR hqR hr
  have hGreenTerms : (∫ x, threeTerms pL qL r x ∂flat) = ∫ x, threeTerms pR qR r x ∂flat := by
    have hPrincipalSum :
        (∑ j : Fin 4, ∑ i : Fin 4, ∫ x, pL i j x ∂flat) =
          ∑ j : Fin 4, ∑ i : Fin 4, ∫ x, pR i j x ∂flat :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hpEqual i j
    have hLowerSum :
        (∑ i : Fin 4, ∫ x, qL i x ∂flat) = ∑ i : Fin 4, ∫ x, qR i x ∂flat :=
      Finset.sum_congr rfl fun i _ => hqEqual i
    exact hLeftTerms.2.trans
      ((congrArg₂ (fun p q : ℝ => p + q + ∫ x, r x ∂flat) hPrincipalSum hLowerSum).trans
        hRightTerms.2.symm)
  run_tac liftM (recordBoundary "TWO_PRINCIPAL_INTEGRATIONS_AND_ONE_LOWER_INTEGRATION_CHECKED")

  have hLeft (x : V) : inner ℝ (P f x) (ρ x • v x) = threeTerms pL qL r x := by
    have hp (i j : Fin 4) :
        inner ℝ (a i j x • δ i (δ j f) x) (ρ x • v x) =
          inner ℝ (δ i (δ j f) x) (A i j v x) := by
      dsimp only [A]
      simp only [real_inner_smul_left, real_inner_smul_right]
      ring
    have hq (i : Fin 4) :
        inner ℝ (b i x (δ i f x)) (ρ x • v x) = inner ℝ (δ i f x) (B i v x) := by
      simp only [B, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
    have hz : inner ℝ (c x (f x)) (ρ x • v x) = inner ℝ (f x) (C v x) := by
      simp only [C, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
    dsimp only [P, threeTerms, pL, qL, r]
    simp only [inner_add_left, inner_neg_left, sum_inner, Finset.sum_neg_distrib]
    simp_rw [hp,hq,hz]
    rw [Finset.sum_comm]
  have hRight (x : V) : inner ℝ (f x) (adj v x) = threeTerms pR qR r x := by
    dsimp only [adj, threeTerms, pR, qR, r]
    simp only [inner_add_right, inner_neg_right, inner_sum,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  have hGreenFlat :
      (∫ x, inner ℝ (P f x) (ρ x • v x) ∂flat) = ∫ x, inner ℝ (f x) (adj v x) ∂flat :=
    (integral_congr_ae (Eventually.of_forall hLeft)).trans
      (hGreenTerms.trans (integral_congr_ae (Eventually.of_forall hRight)).symm)
  run_tac liftM (recordBoundary "EXACT_FLAT_GREEN_PAIRING_WITH_ORIGINAL_FORMAL_ADJOINT")

  have hFlatLeft : Integrable (fun x => inner ℝ (P f x) (ρ x • v x)) flat :=
    (pair_integrable hP hρv).integrableOn
  have hFlatRight : Integrable (fun x => inner ℝ (f x) (adj v x)) flat :=
    (pair_integrable hF hAdj).integrableOn
  have hPhysLeft := measure_pairing hU hρ.continuousOn hρPos
    (a := fun x => inner ℝ (P f x) (v x))
    (b := fun x => inner ℝ (P f x) (ρ x • v x))
    (fun x _ => (real_inner_smul_right (P f x) (v x) (ρ x)).symm) hFlatLeft
  have hPhysRight := measure_pairing hU hρ.continuousOn hρPos
    (a := fun x => inner ℝ (f x) (Q v x))
    (b := fun x => inner ℝ (f x) (adj v x))
    (fun x hx => by
      change ρ x * inner ℝ (f x) ((ρ x)⁻¹ • adj v x) = _
      rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (hρPos x hx).ne', one_mul])
    hFlatRight
  exact ⟨hP.1.continuous.continuousOn,hQ.1.continuous.continuousOn,hP.2.2,hQ.2.2,
    hPhysLeft.1,hPhysRight.1,hPhysLeft.2.trans (hGreenFlat.trans hPhysRight.2.symm),hGreenFlat⟩

run_cmd recordBoundary "EXACT_DENSITY_WEIGHTED_SECOND_ORDER_GREEN_PAIRING_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSecondOrderChartHasItsExactDensityGreenPairing
