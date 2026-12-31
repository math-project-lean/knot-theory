import KnotHolonomy.ProofExecution20261113.FourCoordinateLocalWeakL6Cutoff
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakL6ProductRule
import KnotHolonomy.ProofExecution20261113.FourCoordinateFlatWeakEquationSecondL6Derivative

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateFlatNonlinearCutoffSecondWeakDerivatives

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter Function
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators Matrix

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B485:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5eab3fa5f044_B485_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B485" then
    IO.FS.withFile "B485_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev μ₀ : Measure E4 := volume

private abbrev directional (φ : E4 → ℝ) (j : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ φ x (basis j)

private abbrev weakTest (ν : Measure E4) (O : Set E4) (j : Fin 4) (u g : E4 → ℝ) : Prop :=
  ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    Integrable (fun x : E4 => g x * φ x) ν ∧
    Integrable (fun x : E4 => u x * directional φ j x) ν ∧
    (∫ x : E4, g x * φ x ∂ν) = -(∫ x : E4, u x * directional φ j x ∂ν)

private theorem supported_integral_from_restrict {K : Set E4} (hK : MeasurableSet K)
    {f : E4 → ℝ} (hSupp : Function.support f ⊆ K) (hf : Integrable f (μ₀.restrict K)) :
    Integrable f μ₀ ∧ (∫ x, f x ∂μ₀) = ∫ x, f x ∂(μ₀.restrict K) := by
  have hIndicator : K.indicator f = f := Set.indicator_eq_self.2 hSupp
  have hInt : Integrable (K.indicator f) μ₀ := (integrable_indicator_iff hK).2 hf
  rw [hIndicator] at hInt
  refine ⟨hInt, ?_⟩
  rw [← integral_indicator hK, hIndicator]

private theorem weakTest_from_restrict {K O : Set E4} (hK : MeasurableSet K) (hOK : O ⊆ K)
    {j : Fin 4} {u g : E4 → ℝ} (hWeak : weakTest (μ₀.restrict K) O j u g) :
    weakTest μ₀ O j u g := by
  intro φ hφ hφc hφO
  obtain ⟨hGi, hUi, hEq⟩ := hWeak φ hφ hφc hφO
  have hφK : tsupport φ ⊆ K := hφO.trans hOK
  have hDerivativeK : tsupport (directional φ j) ⊆ K :=
    (tsupport_fderiv_apply_subset ℝ (basis j)).trans hφK
  have hGS : Function.support (fun x => g x * φ x) ⊆ K :=
    Function.support_subset_iff'.2 fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hp => hx (hφK hp)), mul_zero]
  have hUS : Function.support (fun x => u x * directional φ j x) ⊆ K :=
    Function.support_subset_iff'.2 fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hp => hx (hDerivativeK hp)), mul_zero]
  obtain ⟨hG, hGIntegral⟩ := supported_integral_from_restrict hK hGS hGi
  obtain ⟨hU, hUIntegral⟩ := supported_integral_from_restrict hK hUS hUi
  exact ⟨hG, hU, hGIntegral.trans (hEq.trans (congrArg Neg.neg hUIntegral.symm))⟩

private abbrev GlobalWD (j : Fin 4) (f fD : E4 → ℝ) : Prop :=
  ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x => fD x * φ x) μ₀ ∧
    Integrable (fun x => f x * directional φ j x) μ₀ ∧
    (∫ x, fD x * φ x ∂μ₀) = -(∫ x, f x * directional φ j x ∂μ₀)

private theorem cutoff_top {K : Set E4} (hK : MeasurableSet K)
    {ρ u : E4 → ℝ} (hρ : MemLp ρ ⊤ μ₀) (hρK : tsupport ρ ⊆ K)
    (hU : MemLp u ⊤ (μ₀.restrict K)) : MemLp (fun x => ρ x * u x) ⊤ μ₀ := by
  have hInd : MemLp (K.indicator u) ⊤ μ₀ := (memLp_indicator_iff_restrict hK).2 hU
  have hForm : (fun x => ρ x * K.indicator u x) = (fun x => ρ x * u x) := by
    funext x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
    · have hρx : ρ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hρK h))
      simp only [hρx, zero_mul]
  rw [← hForm]
  exact hρ.fun_mul hInd

run_cmd recordBoundary "ACTUAL_RESTRICTED_TEST_TRANSFER_AND_COMPACT_L_INFINITY_READY"

private structure SupportedWeakDerivative (K : Set E4) (k : Fin 4) (f fD : E4 → ℝ) : Prop where
  valueLp : MemLp f 6 μ₀
  derivLp : MemLp fD 6 μ₀
  valueSupport : support f ⊆ K
  derivSupport : support fD ⊆ K
  tested : GlobalWD k f fD

private theorem supported_zero (K : Set E4) (k : Fin 4) :
    SupportedWeakDerivative K k 0 0 := by
  refine ⟨MemLp.zero, MemLp.zero, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro φ _ _
    simp

private theorem supported_add {K : Set E4} {k : Fin 4} {f fD g gD : E4 → ℝ}
    (hf : SupportedWeakDerivative K k f fD) (hg : SupportedWeakDerivative K k g gD) :
    SupportedWeakDerivative K k (f + g) (fD + gD) := by
  refine ⟨hf.valueLp.add hg.valueLp, hf.derivLp.add hg.derivLp, ?_, ?_, ?_⟩
  · apply Function.support_subset_iff'.2
    intro x hx
    simp only [Pi.add_apply, Function.support_subset_iff'.1 hf.valueSupport x hx,
      Function.support_subset_iff'.1 hg.valueSupport x hx, add_zero]
  · apply Function.support_subset_iff'.2
    intro x hx
    simp only [Pi.add_apply, Function.support_subset_iff'.1 hf.derivSupport x hx,
      Function.support_subset_iff'.1 hg.derivSupport x hx, add_zero]
  · intro φ hφ hφC
    obtain ⟨hfL, hfR, hfEq⟩ := hf.tested φ hφ hφC
    obtain ⟨hgL, hgR, hgEq⟩ := hg.tested φ hφ hφC
    refine ⟨?_, ?_, ?_⟩
    · apply (hfL.add hgL).congr
      exact Eventually.of_forall fun x => by
        change fD x * φ x + gD x * φ x = (fD x + gD x) * φ x
        exact (add_mul _ _ _).symm
    · apply (hfR.add hgR).congr
      exact Eventually.of_forall fun x => by
        change f x * directional φ k x + g x * directional φ k x =
          (f x + g x) * directional φ k x
        exact (add_mul _ _ _).symm
    · simp only [Pi.add_apply, add_mul, integral_add hfL hgL, integral_add hfR hgR, hfEq, hgEq, neg_add]

private theorem supported_const_mul {K : Set E4} {k : Fin 4} {f fD : E4 → ℝ}
    (a : ℝ) (hf : SupportedWeakDerivative K k f fD) :
    SupportedWeakDerivative K k (fun x => a * f x) (fun x => a * fD x) := by
  refine ⟨hf.valueLp.const_mul a, hf.derivLp.const_mul a, ?_, ?_, ?_⟩
  · apply Function.support_subset_iff'.2
    intro x hx
    simp only [Function.support_subset_iff'.1 hf.valueSupport x hx, mul_zero]
  · apply Function.support_subset_iff'.2
    intro x hx
    simp only [Function.support_subset_iff'.1 hf.derivSupport x hx, mul_zero]
  · intro φ hφ hφC
    obtain ⟨hL, hR, hEq⟩ := hf.tested φ hφ hφC
    refine ⟨?_, ?_, ?_⟩
    · simpa only [mul_assoc] using hL.const_mul a
    · simpa only [mul_assoc] using hR.const_mul a
    · simp only [mul_assoc, integral_const_mul, hEq, mul_neg]

private theorem supported_neg {K : Set E4} {k : Fin 4} {f fD : E4 → ℝ}
    (hf : SupportedWeakDerivative K k f fD) :
    SupportedWeakDerivative K k (-f) (-fD) := by
  have h := supported_const_mul (-1) hf
  have hF : (fun x => (-1 : ℝ) * f x) = -f := funext fun x => neg_one_mul (f x)
  have hD : (fun x => (-1 : ℝ) * fD x) = -fD := funext fun x => neg_one_mul (fD x)
  rw [hF, hD] at h
  exact h

private theorem supported_sum {ι : Type} {K : Set E4} {k : Fin 4} (s : Finset ι)
    (f fD : ι → E4 → ℝ) (h : ∀ a ∈ s, SupportedWeakDerivative K k (f a) (fD a)) :
    SupportedWeakDerivative K k (fun x => ∑ a ∈ s, f a x) (fun x => ∑ a ∈ s, fD a x) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp only [Finset.sum_empty]
      change SupportedWeakDerivative K k 0 0
      exact supported_zero K k
  | @insert a s ha ih =>
      intro h
      simp only [Finset.sum_insert ha]
      exact supported_add (h a (Finset.mem_insert_self a s))
        (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

private theorem supported_univ_sum {ι : Type} [Fintype ι] {K : Set E4} {k : Fin 4}
    {f fD : ι → E4 → ℝ} (h : ∀ a, SupportedWeakDerivative K k (f a) (fD a)) :
    SupportedWeakDerivative K k (fun x => ∑ a, f a x) (fun x => ∑ a, fD a x) :=
  supported_sum Finset.univ f fD (fun a _ => h a)

private theorem supported_mul {K : Set E4} (hK : IsCompact K) {k : Fin 4} {f fD g gD : E4 → ℝ}
    (hf : SupportedWeakDerivative K k f fD) (hfTop : MemLp f ⊤ μ₀)
    (hg : SupportedWeakDerivative K k g gD) (hgTop : MemLp g ⊤ μ₀) :
    SupportedWeakDerivative K k (fun x => f x * g x) (fun x => fD x * g x + f x * gD x) := by
  obtain ⟨hVal, hDer, hVS, hDS, hTest⟩ :=
    FourCoordinateWeakL6ProductRule.original_compact_bounded_weak_l6_scalar_product_rule
      K hK k f g fD gD hf.valueLp hg.valueLp hf.derivLp hg.derivLp hfTop hgTop
      hf.valueSupport hg.valueSupport hf.derivSupport hg.derivSupport hf.tested hg.tested
  exact ⟨hVal, hDer, hVS, hDS, hTest⟩

private theorem directional_smooth {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 4) :
    ContDiff ℝ ∞ (directional f j) :=
  (hf.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem smooth_weakDerivative {f : E4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (j : Fin 4) : GlobalWD j f (directional f j) := by
  intro φ hφ hφC
  have hLeft : Integrable (fun x => directional f j x * φ x) μ₀ :=
    ((directional_smooth hf j).continuous.mul hφ.continuous).integrable_of_hasCompactSupport
      hφC.mul_left
  have hRight : Integrable (fun x => f x * directional φ j x) μ₀ :=
    (hf.continuous.mul (directional_smooth hφ j).continuous).integrable_of_hasCompactSupport
      (hφC.fderiv_apply ℝ (basis j)).mul_left
  have hOther : Integrable (fun x => f x * φ x) μ₀ :=
    (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφC.mul_left
  have hParts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ₀)
      (f := f) (g := φ) (v := basis j) hLeft hRight hOther
      (fun x _ => hf.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)
  refine ⟨hLeft, hRight, ?_⟩
  simpa only [neg_neg] using (congrArg (fun t : ℝ => -t) hParts.symm)

private theorem smooth_supported {K : Set E4} {f : E4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) (hfK : tsupport f ⊆ K) (k : Fin 4) :
    SupportedWeakDerivative K k f (directional f k) :=
  ⟨hf.continuous.memLp_of_hasCompactSupport hfC,
    (directional_smooth hf k).continuous.memLp_of_hasCompactSupport (hfC.fderiv_apply ℝ (basis k)),
    (subset_tsupport f).trans hfK,
    (subset_tsupport (directional f k)).trans ((tsupport_fderiv_apply_subset ℝ (basis k)).trans hfK),
    smooth_weakDerivative hf k⟩

run_cmd recordBoundary "ORIGINAL_WEAK_PRODUCT_RULE_AND_FINITE_SIGNED_SUMS_READY"

theorem original_same_flat_nonlinear_weak_limit_cutoff_has_second_derivatives :
  let μ : Measure E4 := volume;
  let S := fun (ξ : Fin 4 → ℝ) =>
    (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
       -ξ 1,  ξ 0, -ξ 3,  ξ 2;
       -ξ 2,  ξ 3,  ξ 0, -ξ 1;
       -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
  let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
  let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
  let WD := fun (ν : Measure E4) (O : Set E4) (j : Fin 4) (u v : E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x : E4 => v x * φ x) ν ∧
      Integrable (fun x : E4 => u x * D φ j x) ν ∧
      (∫ x : E4, v x * φ x ∂ν) = -(∫ x : E4, u x * D φ j x ∂ν);
  ∀ (K O : Set E4), IsCompact K → IsOpen O → O ⊆ K →
  let ν := μ.restrict K;
  ∀ χ ρ : E4 → ℝ,
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
    ContDiff ℝ ∞ ρ → HasCompactSupport ρ → tsupport ρ ⊆ O →
    (∀ x ∈ tsupport χ, ρ x = 1 ∧ ∀ j : Fin 4, D ρ j x = 0) →
  ∀ (m : ℕ) (q : Fin m → Fin 4 → Fin m → Fin 4 → Fin m → Fin 4 → ℝ)
    (u : Fin m → Fin 4 → E4 → ℝ) (J : Fin m → Fin 4 → Fin 4 → E4 → ℝ),
    (∀ c i, MemLp (u c i) 6 ν ∧ MemLp (u c i) ⊤ ν) →
    (∀ c j i, MemLp (J c j i) 6 ν ∧ WD ν O j (u c i) (J c j i)) →
    (∀ᵐ x ∂(μ.restrict O), ∀ c a,
      (∑ j : Fin 4, ∑ i : Fin 4, A j a i * J c j i x) =
        -(∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
          q c a d j e i * u d j x * u e i x)) →
    let w := fun c i (x : E4) => χ x * u c i x;
    let G := fun c j i (x : E4) => χ x * J c j i x + D χ j x * u c i x;
    (∀ c i, MemLp (w c i) 6 μ ∧ Function.support (w c i) ⊆ K) ∧
    (∀ c j i, MemLp (G c j i) 6 μ ∧ Function.support (G c j i) ⊆ K ∧
      WD μ Set.univ j (w c i) (G c j i)) ∧
    ∃ T : Fin m → Fin 4 → Fin 4 → Fin 4 → E4 → ℝ,
      ∀ c k j i, MemLp (T c k j i) 6 μ ∧ Function.support (T c k j i) ⊆ K ∧
        WD μ Set.univ j (G c k i) (T c k j i) ∧
        WD μ Set.univ k (G c j i) (T c k j i) := by
  classical
  intro μ S A D WD K O hK hO hOK ν χ ρ hχ hχC hχO hρ hρC hρO hPlateau m q u J hU hJ hEq w G
  have hχK : tsupport χ ⊆ K := hχO.trans hOK
  have hρK : tsupport ρ ⊆ K := hρO.trans hOK
  have hRestrict : μ.restrict O ≤ ν := Measure.restrict_mono_set μ hOK
  have hInputU (c : Fin m) (i : Fin 4) : MemLp (u c i) 6 (μ.restrict O) :=
    (hU c i).1.mono_measure hRestrict
  have hInputJ (c : Fin m) (i j : Fin 4) :
      MemLp (J c j i) 6 (μ.restrict O) ∧ weakTest μ O j (u c i) (J c j i) :=
    ⟨(hJ c j i).1.mono_measure hRestrict, weakTest_from_restrict hK.measurableSet hOK (hJ c j i).2⟩
  obtain ⟨_, _, hInner⟩ :=
    FourCoordinateLocalWeakL6Cutoff.original_local_w16_real_cutoff_with_exact_derivative
      O hO χ hχ hχC hχO
  obtain ⟨_, _, hOuter⟩ :=
    FourCoordinateLocalWeakL6Cutoff.original_local_w16_real_cutoff_with_exact_derivative
      O hO ρ hρ hρC hρO
  have hW (c : Fin m) (i : Fin 4) : MemLp (w c i) 6 μ ∧ support (w c i) ⊆ K := by
    have h := hInner (u c i) (fun j => J c j i) (hInputU c i) (hInputJ c i)
    exact ⟨h.1, h.2.1.trans hχK⟩
  have hG (c : Fin m) (j i : Fin 4) :
      MemLp (G c j i) 6 μ ∧ support (G c j i) ⊆ K ∧ WD μ Set.univ j (w c i) (G c j i) := by
    have h := (hInner (u c i) (fun j => J c j i) (hInputU c i) (hInputJ c i)).2.2.1 j
    exact ⟨h.1, h.2.1.trans hχK, h.2.2⟩
  refine ⟨hW, hG, ?_⟩
  let V (c : Fin m) (i : Fin 4) (x : E4) := ρ x * u c i x
  let DV (c : Fin m) (k i : Fin 4) (x : E4) := ρ x * J c k i x + D ρ k x * u c i x
  have hVPair (c : Fin m) (k i : Fin 4) : SupportedWeakDerivative K k (V c i) (DV c k i) := by
    have h := hOuter (u c i) (fun j => J c j i) (hInputU c i) (hInputJ c i)
    have hk := h.2.2.1 k
    exact ⟨h.1, hk.1, h.2.1.trans hρK, hk.2.1.trans hρK,
      fun φ hφ hφC => hk.2.2 φ hφ hφC (subset_univ _)⟩
  have hρTop : MemLp ρ ⊤ μ := hρ.continuous.memLp_of_hasCompactSupport hρC
  have hVTop (c : Fin m) (i : Fin 4) : MemLp (V c i) ⊤ μ :=
    cutoff_top hK.measurableSet hρTop hρK (hU c i).2
  have hχTop : MemLp χ ⊤ μ := hχ.continuous.memLp_of_hasCompactSupport hχC
  let Q (c : Fin m) (a : Fin 4) (x : E4) :=
    ∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
      q c a d j e i * (V d j x * V e i x)
  let DQ (c : Fin m) (a k : Fin 4) (x : E4) :=
    ∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
      q c a d j e i * (DV d k j x * V e i x + V d j x * DV e k i x)
  have hQPair (c : Fin m) (a k : Fin 4) : SupportedWeakDerivative K k (Q c a) (DQ c a k) := by
    dsimp only [Q, DQ]
    apply supported_univ_sum
    intro d
    apply supported_univ_sum
    intro j
    apply supported_univ_sum
    intro e
    apply supported_univ_sum
    intro i
    exact supported_const_mul (q c a d j e i)
      (supported_mul hK (hVPair d k j) (hVTop d j) (hVPair e k i) (hVTop e i))
  have hQTop (c : Fin m) (a : Fin 4) : MemLp (Q c a) ⊤ μ := by
    dsimp only [Q]
    apply memLp_finsetSum
    intro d _
    apply memLp_finsetSum
    intro j _
    apply memLp_finsetSum
    intro e _
    apply memLp_finsetSum
    intro i _
    exact ((hVTop d j).fun_mul (hVTop e i)).const_mul (q c a d j e i)
  let C (c : Fin m) (a : Fin 4) (x : E4) :=
    ∑ j : Fin 4, ∑ i : Fin 4, A j a i * (D χ j x * V c i x)
  let DC (c : Fin m) (a k : Fin 4) (x : E4) :=
    ∑ j : Fin 4, ∑ i : Fin 4,
      A j a i * (D (D χ j) k x * V c i x + D χ j x * DV c k i x)
  have hCPair (c : Fin m) (a k : Fin 4) : SupportedWeakDerivative K k (C c a) (DC c a k) := by
    dsimp only [C, DC]
    apply supported_univ_sum
    intro j
    apply supported_univ_sum
    intro i
    have hDj := directional_smooth hχ j
    have hDjC := hχC.fderiv_apply ℝ (basis j)
    have hDjK : tsupport (D χ j) ⊆ K := (tsupport_fderiv_apply_subset ℝ (basis j)).trans hχK
    have hDjTop : MemLp (D χ j) ⊤ μ := hDj.continuous.memLp_of_hasCompactSupport hDjC
    exact supported_const_mul (A j a i)
      (supported_mul hK (smooth_supported hDj hDjC hDjK k) hDjTop (hVPair c k i) (hVTop c i))
  let f (c : Fin m) (a : Fin 4) (x : E4) := -(χ x * Q c a x) + C c a x
  let fD (c : Fin m) (a k : Fin 4) (x : E4) :=
    -(D χ k x * Q c a x + χ x * DQ c a k x) + DC c a k x
  have hForcePair (c : Fin m) (a k : Fin 4) : SupportedWeakDerivative K k (f c a) (fD c a k) :=
    supported_add (supported_neg (supported_mul hK (smooth_supported hχ hχC hχK k) hχTop
      (hQPair c a k) (hQTop c a))) (hCPair c a k)
  have hExpand (c : Fin m) (a : Fin 4) (x : E4) :
      (∑ j : Fin 4, ∑ i : Fin 4, A j a i * G c j i x) =
        χ x * (∑ j : Fin 4, ∑ i : Fin 4, A j a i * J c j i x) +
          (∑ j : Fin 4, ∑ i : Fin 4, A j a i * (D χ j x * u c i x)) := by
    calc
      _ = ∑ j : Fin 4, ∑ i : Fin 4,
          (χ x * (A j a i * J c j i x) + A j a i * (D χ j x * u c i x)) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [G]
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hForceEq (c : Fin m) (a : Fin 4) :
      (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * G c j i x) =ᵐ[μ] f c a := by
    filter_upwards [(ae_restrict_iff' hO.measurableSet).1 hEq] with x hx
    rw [hExpand]
    by_cases hχx : x ∈ tsupport χ
    · have hLocal := hx (hχO hχx) c a
      have hV (d : Fin m) (i : Fin 4) : V d i x = u d i x := by
        simp only [V, (hPlateau x hχx).1, one_mul]
      rw [hLocal]
      simp only [f, Q, C, hV, mul_neg, mul_assoc]
    · have hZero : χ x = 0 := image_eq_zero_of_notMem_tsupport hχx
      have hDZero (j : Fin 4) : D χ j x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hχx ((tsupport_fderiv_apply_subset ℝ (basis j)) h))
      simp only [f, C, hZero, hDZero, zero_mul, mul_zero, neg_zero, Finset.sum_const_zero, add_zero]
  have hSecond (c : Fin m) (k : Fin 4) : ∃ T : Fin 4 → Fin 4 → E4 → ℝ,
      ∀ j i, MemLp (T j i) 6 μ ∧ support (T j i) ⊆ K ∧
        WD μ Set.univ j (G c k i) (T j i) ∧ WD μ Set.univ k (G c j i) (T j i) := by
    obtain ⟨T, hT⟩ :=
      FourCoordinateFlatWeakEquationSecondL6Derivative.original_flat_coulomb_same_second_weak_l6_derivatives
        K hK k (w c) (G c) (f c) (fun a => fD c a k) (hW c)
        (fun j i => ⟨(hG c j i).1, (hG c j i).2.1,
          fun φ hφ hφC => (hG c j i).2.2 φ hφ hφC (subset_univ _)⟩)
        (fun a => ⟨(hForcePair c a k).valueLp, (hForcePair c a k).derivLp,
          (hForcePair c a k).valueSupport, (hForcePair c a k).derivSupport, (hForcePair c a k).tested⟩)
        (hForceEq c)
    refine ⟨T, fun j i => ?_⟩
    obtain ⟨hLp, hSupp, hFirst, hOther⟩ := hT j i
    exact ⟨hLp, hSupp, fun φ hφ hφC _ => hFirst φ hφ hφC,
      fun φ hφ hφC _ => hOther φ hφ hφC⟩
  choose T hT using hSecond
  exact ⟨T, hT⟩

run_cmd recordBoundary "ACTUAL_SAME_CUTOFF_FIELD_AND_BOTH_MIXED_SECOND_WEAK_ORDERS_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateFlatNonlinearCutoffSecondWeakDerivatives
