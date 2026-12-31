import KnotHolonomy.ProofExecution20261113.FourCoordinateLocalWeakL6Cutoff
import KnotHolonomy.ProofExecution20261113.FourCoordinateFlatWeakCoulombGradientL6
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Filter

local instance KnotHolonomy.ProofExecution20261113.FourCoordinateFlatCutoffStrongDerivativeLimit.b461ExponentSix :
    Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateFlatCutoffStrongDerivativeLimit

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators Matrix

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B461:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_cfdb2a879ee7_B461_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B461" then
    IO.FS.withFile "B461_RESIDENT_BOUNDARIES.log" .append fun out => do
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

run_cmd recordBoundary "EXACT_RESTRICTED_WEAK_TESTS_TRANSFERRED_TO_VOLUME"

private theorem cutoff_memLp_of_le {p : ENNReal} {χ f : E4 → ℝ}
    (hχ : HasCompactSupport χ) (hSupp : Function.support f ⊆ tsupport χ)
    (hf : MemLp f 6 μ₀) (hp : p ≤ 6) : MemLp f p μ₀ :=
  hf.mono_exponent_of_measure_support_ne_top (Function.support_subset_iff'.1 hSupp)
    (show IsCompact (tsupport χ) from hχ).measure_lt_top.ne hp

private theorem contraction_memLp {p : ENNReal} (A : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (J : Fin 4 → Fin 4 → E4 → ℝ) (hJ : ∀ j i, MemLp (J j i) p μ₀) (a : Fin 4) :
    MemLp (fun x => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * J j i x) p μ₀ :=
  memLp_finsetSum Finset.univ fun j _ =>
    memLp_finsetSum Finset.univ fun i _ => (hJ j i).const_mul (A j a i)

run_cmd recordBoundary "COMPACT_CUTOFF_LOWER_EXPONENTS_AND_CONTRACTION_READY"

theorem original_flat_coulomb_cutoff_same_strong_weak_derivative_limit :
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
  ∀ (m : ℕ) (K O : Set E4), IsCompact K → IsOpen O → O ⊆ K →
    ∀ χ : E4 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
    ∀ (u : Option ℕ → Fin m → Fin 4 → E4 → ℝ)
      (J : Option ℕ → Fin m → Fin 4 → Fin 4 → E4 → ℝ),
      (∀ n c i, MemLp (u n c i) 6 (μ.restrict K)) →
      (∀ n c j i, MemLp (J n c j i) 6 (μ.restrict K) ∧ WD (μ.restrict K) O j (u n c i) (J n c j i)) →
      let v := fun n c i x => χ x * u n c i x;
      let G := fun n c j i x => χ x * J n c j i x + D χ j x * u n c i x;
      let Q := fun n c a (x : E4) => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * G n c j i x;
      (∀ c a, Tendsto
        (fun n : ℕ => eLpNorm (fun x : E4 => Q (some n) c a x - Q none c a x) 6 μ)
        Filter.atTop (nhds 0)) →
      (∀ n c i, MemLp (v n c i) 6 μ ∧ Function.support (v n c i) ⊆ tsupport χ) ∧
      (∀ n c j i, MemLp (G n c j i) 6 μ ∧ Function.support (G n c j i) ⊆ tsupport χ ∧
        WD μ Set.univ j (v n c i) (G n c j i)) ∧
      ∀ c j i, Tendsto
        (fun n : ℕ => eLpNorm (fun x : E4 => G (some n) c j i x - G none c j i x) 6 μ)
        Filter.atTop (nhds 0) := by
  intro μ S A D WD m K O hK hO hOK χ hχ hχc hχO u J hU hJ v G Q hQ
  obtain ⟨_, _, hCut⟩ :=
    FourCoordinateLocalWeakL6Cutoff.original_local_w16_real_cutoff_with_exact_derivative
      O hO χ hχ hχc hχO
  have hMeasure : μ₀.restrict O ≤ μ₀.restrict K := Measure.restrict_mono_set μ₀ hOK
  have hCutAll (n : Option ℕ) (c : Fin m) (i : Fin 4) :
      (MemLp (v n c i) 6 μ₀ ∧ Function.support (v n c i) ⊆ tsupport χ) ∧
      ∀ j, MemLp (G n c j i) 6 μ₀ ∧ Function.support (G n c j i) ⊆ tsupport χ ∧
        weakTest μ₀ Set.univ j (v n c i) (G n c j i) := by
    have h := hCut (u n c i) (fun j => J n c j i) ((hU n c i).mono_measure hMeasure)
      (fun j => ⟨(hJ n c j i).1.mono_measure hMeasure,
        weakTest_from_restrict hK.measurableSet hOK (hJ n c j i).2⟩)
    exact ⟨⟨h.1, h.2.1⟩, h.2.2.1⟩
  refine ⟨(fun n c i => (hCutAll n c i).1), (fun n c j i => (hCutAll n c i).2 j), ?_⟩
  have hV4 (n : Option ℕ) (c : Fin m) (i : Fin 4) : MemLp (v n c i) 4 μ₀ :=
    cutoff_memLp_of_le hχc (hCutAll n c i).1.2 (hCutAll n c i).1.1 (by norm_num)
  have hG2 (n : Option ℕ) (c : Fin m) (j i : Fin 4) : MemLp (G n c j i) 2 μ₀ :=
    cutoff_memLp_of_le hχc ((hCutAll n c i).2 j).2.1 ((hCutAll n c i).2 j).1 (by norm_num)
  have hQ2 (n : Option ℕ) (c : Fin m) (a : Fin 4) : MemLp (Q n c a) 2 μ₀ :=
    contraction_memLp A (G n c) (hG2 n c) a
  have hQ6 (n : Option ℕ) (c : Fin m) (a : Fin 4) : MemLp (Q n c a) 6 μ₀ :=
    contraction_memLp A (G n c) (fun j i => ((hCutAll n c i).2 j).1) a
  obtain ⟨T, _, _, _, hT⟩ :=
    FourCoordinateFlatWeakCoulombGradientL6.original_flat_coulomb_actual_weak_gradient_by_l6_inverse
  let fLp (n : Option ℕ) (c : Fin m) : Fin 4 → Lp ℝ 6 μ₀ :=
    fun a => (hQ6 n c a).toLp (Q n c a)
  have hReadout (n : Option ℕ) (c : Fin m) (j i : Fin 4) :
      (fun x : E4 => T (fLp n c) j i x) =ᵐ[μ₀] G n c j i := by
    have hGlobal (j i : Fin 4) :
        MemLp (G n c j i) 2 μ₀ ∧
        (∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x : E4 => G n c j i x * φ x) μ₀ ∧
          Integrable (fun x : E4 => v n c i x * directional φ j x) μ₀ ∧
          (∫ x : E4, G n c j i x * φ x ∂μ₀) =
            -(∫ x : E4, v n c i x * directional φ j x ∂μ₀)) :=
      ⟨hG2 n c j i, fun φ hφ hφc => ((hCutAll n c i).2 j).2.2 φ hφ hφc (subset_univ _)⟩
    exact (hT (v n c) (G n c) (Q n c) (hV4 n c) hGlobal (hQ2 n c) (hQ6 n c)
      (fun _ => ae_eq_rfl)).1 j i
  have hInput (c : Fin m) :
      Tendsto (fun n : ℕ => fLp (some n) c) atTop (nhds (fLp none c)) := by
    apply tendsto_pi_nhds.2
    intro a
    apply tendsto_iff_edist_tendsto_0.2
    have hInputDistance (n : ℕ) :
        edist (fLp (some n) c a) (fLp none c a) =
          eLpNorm (fun x : E4 => Q (some n) c a x - Q none c a x) 6 μ := by
      calc
        _ = eLpNorm (Q (some n) c a - Q none c a) 6 μ₀ :=
          Lp.edist_toLp_toLp _ _ (hQ6 (some n) c a) (hQ6 none c a)
        _ = _ := by congr 1
    change Tendsto (fun n : ℕ => edist (fLp (some n) c a) (fLp none c a)) atTop (nhds 0)
    simpa only [hInputDistance] using hQ c a
  intro c j i
  have hOutput : Tendsto (fun n : ℕ => T (fLp (some n) c)) atTop (nhds (T (fLp none c))) :=
    (T.continuous.tendsto (fLp none c)).comp (hInput c)
  have hEntry : Tendsto (fun n : ℕ => T (fLp (some n) c) j i) atTop (nhds (T (fLp none c) j i)) :=
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hOutput j)) i
  have hDistance (n : ℕ) :
      edist (T (fLp (some n) c) j i) (T (fLp none c) j i) =
        eLpNorm (fun x : E4 => G (some n) c j i x - G none c j i x) 6 μ₀ := by
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((hReadout (some n) c j i).sub (hReadout none c j i))
  simpa only [hDistance] using tendsto_iff_edist_tendsto_0.1 hEntry

run_cmd recordBoundary "ONE_ACTUAL_L6_OPERATOR_GIVES_SAME_CUTOFF_STRONG_DERIVATIVE_LIMIT"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateFlatCutoffStrongDerivativeLimit
