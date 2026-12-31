import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevGraph
import KnotHolonomy.ProofExecution20261113.FourCoordinateOriginalWeakCoulombLpImprovement
import KnotHolonomy.ProofExecution20261113.FourCoordinateOriginalWeakCoulombGradientImprovement
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombLocalizedHigherForcing
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombQuantitativeP3
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombQuantitativeP6
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombCutoffPhysicalCoefficient
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCutoffForceBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section
open scoped _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1700000

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalQuantitativeLocalBootstrap

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open scoped Topology
open scoped MeasureTheory
open scoped ContDiff
open scoped ENNReal
open scoped BigOperators
open scoped Matrix
open Filter

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B413:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a1aa180f6a17_B413_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B413" then
    IO.FS.withFile "B413_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem fderiv_zero_on_open_const_one {U : Set E4} (hU : IsOpen U)
    {χ : E4 → ℝ} (hχ : ∀ x ∈ U, χ x = 1) {x : E4} (hx : x ∈ U) :
    fderiv ℝ χ x = 0 := by
  have heq : χ =ᶠ[𝓝 x] (fun _ : E4 => (1 : ℝ)) :=
    Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => hχ y hy)
  exact (heq.fderiv_eq (𝕜 := ℝ)).trans (fderiv_const_apply (𝕜 := ℝ) (1 : ℝ))

private theorem cutoff_value_on_open {μ : Measure E4} {U : Set E4} (hU : IsOpen U)
    {χ f g : E4 → ℝ} (hχ : ∀ x ∈ U, χ x = 1)
    (h : f =ᵐ[μ] (fun x => χ x * g x)) :
    f =ᵐ[μ.restrict U] g := by
  filter_upwards [ae_restrict_of_ae (s := U) h, ae_restrict_mem hU.measurableSet] with x hf hx
  simpa only [hχ x hx, one_mul] using hf

private theorem cutoff_jet_on_open {μ : Measure E4} {U : Set E4} (hU : IsOpen U)
    {χ f g w : E4 → ℝ} (hχ : ∀ x ∈ U, χ x = 1) (j : Fin 4)
    (h : f =ᵐ[μ] (fun x => χ x * g x + fderiv ℝ χ x (basis j) * w x)) :
    f =ᵐ[μ.restrict U] g := by
  filter_upwards [ae_restrict_of_ae (s := U) h, ae_restrict_mem hU.measurableSet] with x hf hx
  simpa only [hχ x hx, one_mul, fderiv_zero_on_open_const_one hU hχ hx,
    zero_apply, zero_mul, add_zero] using hf

private theorem memLp_of_local_representative {μ : Measure E4} {U : Set E4} {p : ENNReal}
    (f : Lp ℝ p μ) {g : E4 → ℝ}
    (h : (fun x => f x) =ᵐ[μ.restrict U] g) : MemLp g p (μ.restrict U) :=
  ((Lp.memLp f).mono_measure Measure.restrict_le_self).ae_eq h

private theorem restrict_supported_weak_test {μ : Measure E4} {U O : Set E4}
    (hO : MeasurableSet O) (hUO : U ⊆ O) {u J φ : E4 → ℝ}
    (j : Fin 4) (hφ : tsupport φ ⊆ U)
    (hJ : Integrable (fun x => J x * φ x) (μ.restrict O))
    (hu : Integrable (fun x => u x * fderiv ℝ φ x (basis j)) (μ.restrict O))
    (hWeak : (∫ x, J x * φ x ∂(μ.restrict O)) =
      -(∫ x, u x * fderiv ℝ φ x (basis j) ∂(μ.restrict O))) :
    Integrable (fun x => J x * φ x) (μ.restrict U) ∧
      Integrable (fun x => u x * fderiv ℝ φ x (basis j)) (μ.restrict U) ∧
      (∫ x, J x * φ x ∂(μ.restrict U)) =
        -(∫ x, u x * fderiv ℝ φ x (basis j) ∂(μ.restrict U)) := by
  have hμ : μ.restrict U ≤ μ.restrict O := Measure.restrict_mono_set _ hUO
  have hValue : (∫ x, J x * φ x ∂(μ.restrict O)) =
      (∫ x, J x * φ x ∂(μ.restrict U)) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hO hUO
    intro x hx
    have hzero : φ x = 0 := by
      by_contra h
      exact hx.2 (hφ (subset_closure h))
    rw [hzero, mul_zero]
  have hJet : (∫ x, u x * fderiv ℝ φ x (basis j) ∂(μ.restrict O)) =
      (∫ x, u x * fderiv ℝ φ x (basis j) ∂(μ.restrict U)) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hO hUO
    intro x hx
    have hzero := fderiv_of_notMem_tsupport ℝ (fun hy => hx.2 (hφ hy))
    rw [hzero, zero_apply, mul_zero]
  exact ⟨hJ.mono_measure hμ, hu.mono_measure hμ, hValue.symm.trans (hWeak.trans (congrArg Neg.neg hJet))⟩

run_cmd recordBoundary "SUPPORTED_TEST_RESTRICTION_END"

private theorem norm_of_local_representative {μ ν : Measure E4} {p : ENNReal}
    (hν : ν ≤ μ) (f : Lp ℝ p μ) {g : E4 → ℝ} (hg : MemLp g p ν)
    (hEq : (fun x => f x) =ᵐ[ν] g) :
    ‖hg.toLp g‖ ≤ ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def, ← eLpNorm_congr_ae hEq]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_mono_measure _ hν)

private theorem norm_toLp_mono_measure {μ ν : Measure E4} {p : ENNReal} (hν : ν ≤ μ)
    {g : E4 → ℝ} (hg : MemLp g p μ) :
    ‖(hg.mono_measure hν).toLp g‖ ≤ ‖hg.toLp g‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_measure _ hν)

private def sectionFactor (μ : Measure E4) (K : Set E4) : ℝ :=
  1 + ((μ.restrict K) Set.univ ^ (1 / (6 : ENNReal).toReal - 1 / (12 : ENNReal).toReal)).toReal

private theorem sectionFactor_pos (μ : Measure E4) (K : Set E4) : 0 < sectionFactor μ K :=
  add_pos_of_pos_of_nonneg zero_lt_one ENNReal.toReal_nonneg

private theorem restrict_section_six {μ : Measure E4} {U V K : Set E4}
    (hK : IsCompact K) [IsLocallyFiniteMeasure μ]
    (hUV : U ⊆ V) (hUK : U ⊆ K) {u : E4 → ℝ} {B : ℝ}
    (hu : MemLp u 12 (μ.restrict V)) (hBound : ‖hu.toLp u‖ ≤ B) :
    ∃ h : MemLp u 6 (μ.restrict U), ‖h.toLp u‖ ≤ sectionFactor μ K * B := by
  letI : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hμUK := Measure.restrict_mono_set μ hUK
  letI : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_of_le (μ.restrict K) hμUK
  have hμUV := Measure.restrict_mono_set μ hUV
  have huU := hu.mono_measure hμUV
  have hpq : (6 : ENNReal) ≤ 12 := by norm_num
  let a : ℝ := 1 / (6 : ENNReal).toReal - 1 / (12 : ENNReal).toReal
  have ha : 0 ≤ a := by norm_num [a]
  let b := (μ.restrict K) Set.univ ^ a
  have hb : b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ha (measure_ne_top _ _)
  have hCalc : eLpNorm u 6 (μ.restrict U) ≤ eLpNorm u 12 (μ.restrict V) * b := by
    calc
      _ ≤ eLpNorm u 12 (μ.restrict U) * (μ.restrict U) Set.univ ^ a :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq huU.aestronglyMeasurable
      _ ≤ _ := mul_le_mul'
        (eLpNorm_mono_measure u hμUV) (ENNReal.rpow_le_rpow (hμUK _) ha)
  refine ⟨huU.mono_exponent hpq, ?_⟩
  rw [Lp.norm_toLp] at hBound ⊢
  have hB : 0 ≤ B := ENNReal.toReal_nonneg.trans hBound
  calc
    _ ≤ (eLpNorm u 12 (μ.restrict V) * b).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_ne_top hb) hCalc
    _ = (eLpNorm u 12 (μ.restrict V)).toReal * b.toReal := ENNReal.toReal_mul
    _ ≤ B * b.toReal := mul_le_mul_of_nonneg_right hBound ENNReal.toReal_nonneg
    _ ≤ _ := by
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_right (by change b.toReal ≤ 1 + b.toReal; linarith) hB

set_option linter.unusedVariables false in
theorem original_physical_local_weak_coulomb_uniform_bootstrap :
    let μ : Measure E4 := volume;
      let S := fun (ξ : Fin 4 → ℝ) =>
        (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
           -ξ 1,  ξ 0, -ξ 3,  ξ 2;
           -ξ 2,  ξ 3,  ξ 0, -ξ 1;
           -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
      let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
      let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
      ∀ (p₂' p₃' r₄' r₁₂' p₆' : ENNReal)
        [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (4 : ENNReal))]
        [Fact (1 ≤ (6 : ENNReal))] [Fact (1 ≤ (12 : ENNReal))]
        [Fact (1 ≤ (⊤ : ENNReal))]
        [Fact (1 ≤ p₂')] [Fact (1 ≤ p₃')] [Fact (1 ≤ r₄')]
        [Fact (1 ≤ r₁₂')] [Fact (1 ≤ p₆')]
        [ENNReal.HolderConjugate 2 p₂'] [ENNReal.HolderConjugate 3 p₃']
        [ENNReal.HolderConjugate 4 r₄'] [ENNReal.HolderConjugate 12 r₁₂']
        [ENNReal.HolderConjugate 6 p₆']
        [ENNReal.HolderTriple ⊤ 2 2] [ENNReal.HolderTriple ⊤ 3 3]
        [ENNReal.HolderTriple ⊤ 4 4] [ENNReal.HolderTriple ⊤ 6 6]
        [ENNReal.HolderTriple ⊤ 12 12] [ENNReal.HolderTriple 4 4 2]
        [ENNReal.HolderTriple 4 12 3] [ENNReal.HolderTriple 12 12 6],
      let X₃ := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 3 p₃' 12 r₁₂';
      let X₆ := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 6 p₆' 6 p₆';
      ∀ (m : ℕ), ∃ T : ℝ, 0 < T ∧
        ∀ (O O₁ O₂ K K₁ K_E : Set E4),
          IsOpen O → IsOpen O₁ → IsOpen O₂ → IsCompact K → IsCompact K₁ → IsCompact K_E →
          K ⊆ O → K₁ ⊆ O₁ → O₁ ⊆ K → O₂ ⊆ O₁ → K ⊆ K_E →
        ∀ (χ₀ ρ χ₁ : E4 → ℝ),
          ContDiff ℝ ∞ χ₀ → ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ χ₁ →
          tsupport χ₀ ⊆ K → tsupport ρ ⊆ K → tsupport χ₁ ⊆ K₁ →
          (∀ x : E4, 0 ≤ ρ x ∧ ρ x ≤ 1) →
          (∀ x : E4, χ₀ x ≠ 0 → ρ x = 1) →
          (∀ x ∈ O₁, χ₀ x = 1) → (∀ x ∈ O₂, χ₁ x = 1) →
        ∃ C₃ C₆ C_sec : ℝ, 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
        ∀ (E : Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → Lp ℝ ⊤ μ)
          (Z : Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ ⊤ μ)
          (q : Fin m → Fin 4 → Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ ⊤ μ)
          (ζ u : Fin m → Fin 4 → E4 → ℝ)
          (J : Fin m → Fin 4 → Fin 4 → E4 → ℝ) (M_E M_Z M_q M_ζ M_u : ℝ),
          0 ≤ M_E → 0 ≤ M_Z → 0 ≤ M_q → 0 ≤ M_ζ → 0 ≤ M_u →
          (∀ c a d j i, ‖E c a d j i‖ ≤ M_E) →
          (∀ c a d j i, (fun x : E4 => E c a d j i x) =ᵐ[μ.restrict K_Eᶜ] (0 : E4 → ℝ)) →
          (∀ c a d i, ‖Z c a d i‖ ≤ M_Z) →
          (∀ c a d j e i, ‖q c a d j e i‖ ≤ M_q) →
          ∀ (hζ : ∀ c a, MemLp (ζ c a) ⊤ (μ.restrict O)),
          (∀ c a, ‖(hζ c a).toLp (ζ c a)‖ ≤ M_ζ) →
          ∀ h_u : ∀ c i, MemLp (u c i) 4 (μ.restrict O),
          (∀ c i, ‖(h_u c i).toLp (u c i)‖ ≤ M_u) →
          (∀ c j i, MemLp (J c j i) 2 (μ.restrict O)) →
          (∀ (c : Fin m) (i j : Fin 4) (φ : E4 → ℝ),
            ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
              Integrable (fun x : E4 => J c j i x * φ x) (μ.restrict O) ∧
              Integrable (fun x : E4 => u c i x * D φ j x) (μ.restrict O) ∧
              (∫ x : E4, J c j i x * φ x ∂(μ.restrict O)) =
                -(∫ x : E4, u c i x * D φ j x ∂(μ.restrict O))) →
          (∀ c a, (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * J c j i x) =ᵐ[μ.restrict O]
            (fun x : E4 => ζ c a x +
              (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, E c a d j i x * J d j i x) +
              (∑ d : Fin m, ∑ i : Fin 4, Z c a d i x * u d i x) -
              (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4, q c a d j e i x * u d j x * u e i x))) →
          let M_B := ((4 * m : ℕ) : ℝ) * (M_q * M_u);
          T * ((m : ℝ) * (16 * M_E + 4 * M_B)) ≤ (1 / 2 : ℝ) →
          let R₃ := C₃ * (M_ζ + (1 + M_E + M_Z) * M_u);
          let R₆ := C₆ * (M_ζ + (1 + M_E + M_Z) * R₃ + M_q * R₃ ^ 2);
          ∃ (hu₁ : ∀ c i, MemLp (u c i) 12 (μ.restrict O₁))
            (hJ₁ : ∀ c j i, MemLp (J c j i) 3 (μ.restrict O₁))
            (hu₂ : ∀ c i, MemLp (u c i) 6 (μ.restrict O₂))
            (hJ₂ : ∀ c j i, MemLp (J c j i) 6 (μ.restrict O₂)),
            (∀ c i, ‖(hu₁ c i).toLp (u c i)‖ ≤ R₃) ∧
            (∀ c j i, ‖(hJ₁ c j i).toLp (J c j i)‖ ≤ R₃) ∧
            (∀ c i, ‖(hu₂ c i).toLp (u c i)‖ ≤ C_sec * R₃) ∧
            (∀ c j i, ‖(hJ₂ c j i).toLp (J c j i)‖ ≤ R₆) ∧
            ∃ (v₃ : Fin m → X₃) (v₆ : Fin m → X₆),
              ‖v₃‖ ≤ R₃ ∧
              (∀ c i, (fun x : E4 => (WithLp.ofLp (v₃ c).1).1 i x) =ᵐ[μ.restrict O₁] u c i) ∧
              (∀ c j i, (fun x : E4 => (WithLp.ofLp (v₃ c).1).2 j i x) =ᵐ[μ.restrict O₁] J c j i) ∧
              (∀ c i, (fun x : E4 => (WithLp.ofLp (v₆ c).1).1 i x) =ᵐ[μ.restrict O₂] u c i) ∧
              (∀ c j i, (fun x : E4 => (WithLp.ofLp (v₆ c).1).2 j i x) =ᵐ[μ.restrict O₂] J c j i) := by
  intro μ S A D p₂' p₃' r₄' r₁₂' p₆' h3 h4 h6 h12 hTop hp₂' hp₃' hr₄' hr₁₂' hp₆'
    hc2 hc3 hc4 hc12 hc6 hT2 hT3 hT4 hT6 hT12 h442 h4123 h12126 X₃ X₆ m
  obtain ⟨C₂, C₃a, hC₂, hC₃a, improve₂₃⟩ :=
    FourCoordinateOriginalWeakCoulombLpImprovement.original_weak_coulomb_improves_from_two_to_three
      p₂' p₃' r₄' r₁₂' m
  obtain ⟨C₃b, C₆b, hC₃b, hC₆b, improve₃₆⟩ :=
    FourCoordinateOriginalWeakCoulombGradientImprovement.original_weak_coulomb_improves_from_three_to_six
      p₂' p₃' r₄' r₁₂' p₆' m
  obtain ⟨C₃q, hC₃q, quantify₃⟩ :=
    FourCoordinateWeakCoulombQuantitativeP3.original_weak_coulomb_p3_uniform_graph_bound
      p₂' p₃' r₄' r₁₂' m
  obtain ⟨C₃g, C₆g, hC₃g, hC₆g, quantify₆⟩ :=
    FourCoordinateWeakCoulombQuantitativeP6.original_weak_coulomb_same_p6_gradient_uniform_bound
      p₂' p₃' r₄' r₁₂' m
  let T := 1 + C₂ + C₃a + max C₃b C₃g + C₆b + C₃q + C₆g
  have hmax : 0 < max C₃b C₃g := lt_of_lt_of_le hC₃b (le_max_left _ _)
  have hT : 0 < T := by dsimp [T]; positivity
  have hT₂ : C₂ ≤ T := by dsimp [T]; linarith
  have hT₃a : C₃a ≤ T := by dsimp [T]; linarith
  have hT₃b : C₃b ≤ T := by
    have hb : C₃b ≤ max C₃b C₃g := le_max_left _ _
    dsimp [T]
    linarith
  have hT₆b : C₆b ≤ T := by dsimp [T]; linarith
  have hT₃q : C₃q ≤ T := by dsimp [T]; linarith
  have hT₃g : C₃g ≤ T := by
    have hg : C₃g ≤ max C₃b C₃g := le_max_right _ _
    dsimp [T]
    linarith
  have hT₆g : C₆g ≤ T := by dsimp [T]; linarith
  refine ⟨T, hT, ?_⟩
  intro O O₁ O₂ K K₁ K_E hO hO₁ hO₂ hK hK₁ hK_E hKO hK₁O₁ hO₁K hO₂O₁ hKK_E
    χ₀ ρ χ₁ hχ₀ hρ hχ₁ hχ₀K hρK hχ₁K₁ hρBounds hρOne hχ₀One hχ₁One
  obtain ⟨F₃, hF₃, boundF₃⟩ :=
    FourCoordinatePhysicalCutoffForceBounds.original_cutoff_force_lp3_uniform_bound
      m K O hK hO hKO χ₀ hχ₀ hχ₀K
  obtain ⟨F₆, hF₆, boundF₆⟩ :=
    FourCoordinatePhysicalCutoffForceBounds.original_cutoff_force_lp6_uniform_bound
      m K₁ O₁ hK₁ hO₁ hK₁O₁ χ₁ hχ₁ hχ₁K₁
  let C₃ := 2 * C₃q * F₃
  let C₆ := 2 * C₆g * F₆
  let C_sec := sectionFactor μ K
  refine ⟨C₃, C₆, C_sec, by dsimp [C₃]; positivity, by dsimp [C₆]; positivity,
    sectionFactor_pos μ K, ?_⟩
  intro E Z q ζ u J M_E M_Z M_q M_ζ M_u hME hMZ hMq hMζ hMu hEbound hEsupp hZbound hq
    hζ hζNorm hu huNorm hJ hWeak hOriginal M_B hSmall R₃ R₆
  have hMB : 0 ≤ M_B := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hMq hMu)
  have hMlarge : 0 ≤ (m : ℝ) * (16 * M_E + 4 * M_B) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (by norm_num) hME) (mul_nonneg (by norm_num) hMB))
  have hMcompare : (m : ℝ) * (16 * M_E) ≤ (m : ℝ) * (16 * M_E + 4 * M_B) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (by norm_num) hMB)) (Nat.cast_nonneg _)
  have hLarge (c : ℝ) (hc : c ≤ T) : c * ((m : ℝ) * (16 * M_E + 4 * M_B)) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hc hMlarge).trans hSmall
  have hOnlyE (c : ℝ) (hcn : 0 ≤ c) (hc : c ≤ T) : c * ((m : ℝ) * (16 * M_E)) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hMcompare hcn).trans (hLarge c hc)
  have hHalf : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨w₂, B, f₂, f₃, hw₂, hw₂J, hB, hF, hw₂Eq⟩ :=
    FourCoordinateWeakCoulombCutoffPhysicalCoefficient.original_weak_coulomb_cutoff_local_forcing_with_unrestricted_principal
      p₂' r₄' m O K hO hK hKO χ₀ ρ hχ₀ hρ hχ₀K hρK hρBounds hρOne
      E Z q ζ u J M_q M_u hMq hMu hq hζ hu huNorm hJ hWeak hOriginal
  have hF₂₃ (c : Fin m) (a : Fin 4) :
      (fun x : E4 => f₂ c a x) =ᵐ[μ] (fun x : E4 => f₃ c a x) :=
    (hF c a).1.trans (hF c a).2.1.symm
  have hOutside : K_Eᶜ ⊆ Kᶜ := compl_subset_compl.mpr hKK_E
  have hBOutside (c : Fin m) (a : Fin 4) (d : Fin m) (i : Fin 4) :
      (fun x : E4 => B c a d i x) =ᵐ[μ.restrict K_Eᶜ] (0 : E4 → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset hOutside (hB c a d i).2
  have hF₃Outside (c : Fin m) (a : Fin 4) :
      (fun x : E4 => f₃ c a x) =ᵐ[μ.restrict K_Eᶜ] (0 : E4 → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset hOutside (hF c a).2.2
  have improve₃ := improve₂₃ K_E hK_E E B M_E M_B hME hMB hEbound
    (fun c a d i => (hB c a d i).1) hEsupp hBOutside
    ((hLarge C₂ hT₂).trans_lt hHalf) ((hLarge C₃a hT₃a).trans_lt hHalf) f₂ f₃ hF₂₃ hF₃Outside w₂
  obtain ⟨v₃, hv₃, hv₃J, hv₃Eq, _⟩ := improve₃ (by
    intro c a
    simpa only [add_sub_assoc] using hw₂Eq c a)
  have hQuant₃ : ‖v₃‖ ≤ 2 * C₃q * ‖f₃‖ :=
    quantify₃ K_E hK_E E B M_E M_B hME hMB hEbound (fun c a d i => (hB c a d i).1)
      hEsupp hBOutside (hLarge C₃q hT₃q) f₃ v₃ (by
        intro c a
        simpa only [add_sub_assoc] using hv₃Eq c a)
  have hF₃Norm : ‖f₃‖ ≤ F₃ * (M_ζ + (1 + M_E + M_Z) * M_u) :=
    boundF₃ E Z q ζ u M_E M_Z M_q M_ζ M_u hME hMZ hMq hMζ hMu hEbound hZbound hq
      hζ hu hζNorm huNorm f₃ (fun c a => (hF c a).2.1)
  have hv₃Norm : ‖v₃‖ ≤ R₃ := by
    have h := hQuant₃.trans (mul_le_mul_of_nonneg_left hF₃Norm (by positivity : 0 ≤ 2 * C₃q))
    simpa only [R₃, C₃, mul_assoc] using h
  have hv₃Here (c : Fin m) (i : Fin 4) :
      (fun x : E4 => (WithLp.ofLp (v₃ c).1).1 i x) =ᵐ[μ.restrict O₁] u c i :=
    cutoff_value_on_open hO₁ hχ₀One ((hv₃ c i).symm.trans (hw₂ c i))
  have hv₃JHere (c : Fin m) (j i : Fin 4) :
      (fun x : E4 => (WithLp.ofLp (v₃ c).1).2 j i x) =ᵐ[μ.restrict O₁] J c j i :=
    cutoff_jet_on_open hO₁ hχ₀One j ((hv₃J c j i).symm.trans (hw₂J c j i))
  have hu₁ (c : Fin m) (i : Fin 4) : MemLp (u c i) 12 (μ.restrict O₁) :=
    memLp_of_local_representative ((WithLp.ofLp (v₃ c).1).1 i) (hv₃Here c i)
  have hJ₁ (c : Fin m) (j i : Fin 4) : MemLp (J c j i) 3 (μ.restrict O₁) :=
    memLp_of_local_representative ((WithLp.ofLp (v₃ c).1).2 j i) (hv₃JHere c j i)
  have hu₁Norm (c : Fin m) (i : Fin 4) : ‖(hu₁ c i).toLp (u c i)‖ ≤ R₃ := by
    calc
      _ ≤ ‖(WithLp.ofLp (v₃ c).1).1 i‖ := norm_of_local_representative Measure.restrict_le_self
        ((WithLp.ofLp (v₃ c).1).1 i) (hu₁ c i) (hv₃Here c i)
      _ ≤ ‖(WithLp.ofLp (v₃ c).1).1‖ := norm_le_pi_norm _ i
      _ ≤ ‖v₃ c‖ := WithLp.norm_fst_le _ (v₃ c).1
      _ ≤ ‖v₃‖ := norm_le_pi_norm _ c
      _ ≤ _ := hv₃Norm
  have hJ₁Norm (c : Fin m) (j i : Fin 4) : ‖(hJ₁ c j i).toLp (J c j i)‖ ≤ R₃ := by
    calc
      _ ≤ ‖(WithLp.ofLp (v₃ c).1).2 j i‖ := norm_of_local_representative Measure.restrict_le_self
        ((WithLp.ofLp (v₃ c).1).2 j i) (hJ₁ c j i) (hv₃JHere c j i)
      _ ≤ ‖(WithLp.ofLp (v₃ c).1).2 j‖ := norm_le_pi_norm _ i
      _ ≤ ‖(WithLp.ofLp (v₃ c).1).2‖ := norm_le_pi_norm _ j
      _ ≤ ‖v₃ c‖ := WithLp.norm_snd_le _ (v₃ c).1
      _ ≤ ‖v₃‖ := norm_le_pi_norm _ c
      _ ≤ _ := hv₃Norm
  run_tac do
    let _ ← recordBoundary "ACTUAL_SAME_P3_GRAPH_NORM_AND_REPRESENTATIVES"
    pure ()
  have hO₁O := hO₁K.trans hKO
  have hζ₁ (c : Fin m) (a : Fin 4) : MemLp (ζ c a) ⊤ (μ.restrict O₁) :=
    (hζ c a).mono_measure (Measure.restrict_mono_set _ hO₁O)
  have hζ₁Norm (c : Fin m) (a : Fin 4) : ‖(hζ₁ c a).toLp (ζ c a)‖ ≤ M_ζ :=
    (norm_toLp_mono_measure (Measure.restrict_mono_set _ hO₁O) (hζ c a)).trans (hζNorm c a)
  have hWeak₁ (c : Fin m) (i j : Fin 4) (φ : E4 → ℝ)
      (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ O₁) :
      Integrable (fun x : E4 => J c j i x * φ x) (μ.restrict O₁) ∧
      Integrable (fun x : E4 => u c i x * D φ j x) (μ.restrict O₁) ∧
      (∫ x : E4, J c j i x * φ x ∂(μ.restrict O₁)) =
        -(∫ x : E4, u c i x * D φ j x ∂(μ.restrict O₁)) := by
    obtain ⟨hTestJ, hTestu, hTestWeak⟩ := hWeak c i j φ hφ hc (hs.trans hO₁O)
    exact restrict_supported_weak_test hO.measurableSet hO₁O j hs hTestJ hTestu hTestWeak
  obtain ⟨w₃, g₃, g₆, hw₃, hw₃J, hG, hw₃Eq⟩ :=
    FourCoordinateWeakCoulombLocalizedHigherForcing.original_weak_coulomb_localized_three_six_forcing
      p₃' r₁₂' m O₁ K₁ hO₁ hK₁ hK₁O₁ χ₁ hχ₁ hχ₁K₁ E Z q ζ u J hζ₁ hu₁ hJ₁ hWeak₁
      (fun c a => ae_restrict_of_ae_restrict_of_subset hO₁O (hOriginal c a))
  have hG₃₆ (c : Fin m) (a : Fin 4) :
      (fun x : E4 => g₃ c a x) =ᵐ[μ] (fun x : E4 => g₆ c a x) :=
    (hG c a).1.trans (hG c a).2.1.symm
  have hG₆Supp (c : Fin m) (a : Fin 4) :
      (fun x : E4 => g₆ c a x) =ᵐ[μ.restrict K_Eᶜ] (0 : E4 → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset
      (compl_subset_compl.mpr ((hK₁O₁.trans hO₁K).trans hKK_E)) (hG c a).2.2
  have hR₃ : 0 ≤ R₃ := (norm_nonneg _).trans hv₃Norm
  have hG₆Norm : ‖g₆‖ ≤ F₆ * (M_ζ + (1 + M_E + M_Z) * R₃ + M_q * R₃ ^ 2) :=
    boundF₆ E Z q ζ u M_E M_Z M_q M_ζ R₃ hME hMZ hMq hMζ hR₃ hEbound hZbound hq
      hζ₁ hu₁ hζ₁Norm hu₁Norm g₆ (fun c a => (hG c a).2.1)
  obtain ⟨W₆, hW₆Rep, hW₆Bound⟩ :=
    quantify₆ K_E hK_E E M_E hME hEbound hEsupp
      ((hOnlyE C₃g hC₃g.le hT₃g).trans_lt hHalf) (hOnlyE C₆g hC₆g.le hT₆g)
      g₃ g₆ hG₃₆ hG₆Supp w₃ hw₃Eq
  have hW₆Norm : ‖W₆‖ ≤ R₆ := by
    have h := hW₆Bound.trans (mul_le_mul_of_nonneg_left hG₆Norm (by positivity : 0 ≤ 2 * C₆g))
    simpa only [R₆, C₆, mul_assoc] using h
  obtain ⟨v₆, hv₆, hv₆J, _, _⟩ :=
    improve₃₆ K_E hK_E E M_E hME hEbound hEsupp
      ((hOnlyE C₃b hC₃b.le hT₃b).trans_lt hHalf) ((hOnlyE C₆b hC₆b.le hT₆b).trans_lt hHalf)
      g₃ g₆ hG₃₆ hG₆Supp w₃ hw₃Eq
  have hV₆Eq (c : Fin m) (j i : Fin 4) : (WithLp.ofLp (v₆ c).1).2 j i = W₆ c j i :=
    Lp.ext ((hv₆J c j i).symm.trans (hW₆Rep c j i))
  have hv₆Here (c : Fin m) (i : Fin 4) :
      (fun x : E4 => (WithLp.ofLp (v₆ c).1).1 i x) =ᵐ[μ.restrict O₂] u c i :=
    cutoff_value_on_open hO₂ hχ₁One ((hv₆ c i).symm.trans (hw₃ c i))
  have hv₆JHere (c : Fin m) (j i : Fin 4) :
      (fun x : E4 => (WithLp.ofLp (v₆ c).1).2 j i x) =ᵐ[μ.restrict O₂] J c j i :=
    cutoff_jet_on_open hO₂ hχ₁One j ((hv₆J c j i).symm.trans (hw₃J c j i))
  have hJ₂ (c : Fin m) (j i : Fin 4) : MemLp (J c j i) 6 (μ.restrict O₂) :=
    memLp_of_local_representative ((WithLp.ofLp (v₆ c).1).2 j i) (hv₆JHere c j i)
  have hJ₂Norm (c : Fin m) (j i : Fin 4) : ‖(hJ₂ c j i).toLp (J c j i)‖ ≤ R₆ := by
    calc
      _ ≤ ‖(WithLp.ofLp (v₆ c).1).2 j i‖ := norm_of_local_representative Measure.restrict_le_self
        ((WithLp.ofLp (v₆ c).1).2 j i) (hJ₂ c j i) (hv₆JHere c j i)
      _ = ‖W₆ c j i‖ := by rw [hV₆Eq]
      _ ≤ ‖W₆ c j‖ := norm_le_pi_norm _ i
      _ ≤ ‖W₆ c‖ := norm_le_pi_norm _ j
      _ ≤ ‖W₆‖ := norm_le_pi_norm _ c
      _ ≤ _ := hW₆Norm
  have hU₂ (c : Fin m) (i : Fin 4) :
      ∃ h : MemLp (u c i) 6 (μ.restrict O₂), ‖h.toLp (u c i)‖ ≤ C_sec * R₃ :=
    restrict_section_six hK hO₂O₁ (hO₂O₁.trans hO₁K) (hu₁ c i) (hu₁Norm c i)
  choose hu₂ hu₂Norm using hU₂
  exact ⟨hu₁, hJ₁, hu₂, hJ₂, hu₁Norm, hJ₁Norm, hu₂Norm, hJ₂Norm,
    v₃, v₆, hv₃Norm, hv₃Here, hv₃JHere, hv₆Here, hv₆JHere⟩
run_cmd recordBoundary "ACTUAL_SAME_P6_JET_AND_SECTION_BOUNDS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalQuantitativeLocalBootstrap

set_option linter.unusedVariables false
