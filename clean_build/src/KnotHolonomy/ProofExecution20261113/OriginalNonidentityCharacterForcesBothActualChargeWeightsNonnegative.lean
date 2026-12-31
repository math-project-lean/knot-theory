import KnotHolonomy.ProofExecution20261113.OriginalOddCyclicWeightsGiveTheExactSineCharacter
import KnotHolonomy.ProofExecution20261113.OriginalCyclicCharacterAverageIsItsActualWeightMultiplicity

noncomputable section
open Set Module
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNonidentityCharacterForcesBothActualChargeWeightsNonnegative

universe u

open Multiplicative

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B832:{label}:NOT_PASS {← IO.monoMsNow}"
  let err ← IO.getStderr
  err.putStrLn message
  err.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a2619c7c786e_B832_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev spectrumSum {n : ℕ} (ζ : ℂ) (s : Finset (ZMod n)) (r : ℕ) : ℂ :=
  ∑ q ∈ s, ζ ^ (r * q.val)

private abbrev spectrumMixture {n : ℕ} (ζ : ℂ) (full band : Finset (ZMod n))
    (k m : ℤ) (r : ℕ) : ℂ :=
  (k : ℂ) * spectrumSum ζ full r + (m : ℂ) * spectrumSum ζ band r

private abbrev traceAt {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rep : Representation ℂ (Multiplicative (ZMod n)) V) (r : ℕ) : ℂ :=
  LinearMap.trace ℂ V (rep (ofAdd (r : ZMod n)))

private theorem spectrum_translate {n ν : ℕ} {ζ : ℂ} (hhalf : ζ ^ ν = -1)
    (s : Finset (ZMod n)) (hodd : ∀ q ∈ s, Odd q.val) (r : ℕ) :
    spectrumSum ζ s (r + ν) = -spectrumSum ζ s r := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Nat.add_mul, pow_add, pow_mul ζ ν q.val, hhalf, (hodd q hq).neg_one_pow, mul_neg_one]

private theorem trace_translate (ν : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rep : Representation ℂ (Multiplicative (ZMod (2 * ν))) V)
    (hhalf : rep (ofAdd (ν : ZMod (2 * ν))) = -(LinearMap.id : V →ₗ[ℂ] V))
    (r : ℕ) :
    traceAt rep (r + ν) = -traceAt rep r := by
  unfold traceAt
  rw [Nat.cast_add, ofAdd_add, map_mul, hhalf, ← Module.End.one_eq_id,
    mul_neg, mul_one, map_neg]

/-- Extend the same trace from its original first-half representatives using
the two half-turn identities and the parity of the original support. -/
private theorem trace_on_all_residues (ν : ℕ) [NeZero (2 * ν)]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rep : Representation ℂ (Multiplicative (ZMod (2 * ν))) V)
    (hRep : rep (ofAdd (ν : ZMod (2 * ν))) = -(LinearMap.id : V →ₗ[ℂ] V))
    (ζ : ℂ) (hhalf : ζ ^ ν = -1) (full band : Finset (ZMod (2 * ν))) (k m : ℤ)
    (hodd : ∀ q ∈ full, Odd q.val) (hsub : band ⊆ full)
    (hLow : ∀ r : ℕ, r < ν → traceAt rep r = spectrumMixture ζ full band k m r)
    (q : ZMod (2 * ν)) :
    LinearMap.trace ℂ V (rep (ofAdd q)) = spectrumMixture ζ full band k m q.val := by
  calc
    _ = traceAt rep q.val := congrArg (fun a : ZMod (2 * ν) =>
      LinearMap.trace ℂ V (rep (ofAdd a))) (ZMod.natCast_zmod_val q).symm
    _ = _ := by
      by_cases hq : q.val < ν
      · exact hLow q.val hq
      · have hval : q.val < 2 * ν := q.val_lt
        let r := q.val - ν
        have hr : r < ν := by dsimp [r]; omega
        have hSplit : q.val = r + ν := by dsimp [r]; omega
        have hbOdd (s : ZMod (2 * ν)) (hs : s ∈ band) : Odd s.val := hodd s (hsub hs)
        rw [hSplit, trace_translate ν rep hRep, hLow r hr]
        unfold spectrumMixture
        rw [spectrum_translate hhalf full hodd, spectrum_translate hhalf band hbOdd]
        ring

run_cmd recordBoundary "ORIGINAL_HALF_TURN_EXTENDS_TRACE_TO_EVERY_RESIDUE"

private abbrev orthogonality (n : ℕ) [NeZero n] (ζ : ℂ) : Prop :=
  ∀ q s : ZMod n, (n : ℂ)⁻¹ * ∑ r : ZMod n,
    (ζ ^ (r.val * q.val))⁻¹ * ζ ^ (r.val * s.val) = if q = s then 1 else 0

private theorem average_of_spectrum {n : ℕ} [NeZero n] {ζ : ℂ} (hOrth : orthogonality n ζ)
    (s : Finset (ZMod n)) (q : ZMod n) :
    (n : ℂ)⁻¹ * ∑ r : ZMod n, (ζ ^ (r.val * q.val))⁻¹ * spectrumSum ζ s r.val =
      if q ∈ s then 1 else 0 := by
  calc
    _ = (n : ℂ)⁻¹ * ∑ r : ZMod n, ∑ a ∈ s,
        (ζ ^ (r.val * q.val))⁻¹ * ζ ^ (r.val * a.val) := by
      simp only [spectrumSum, Finset.mul_sum]
    _ = ∑ a ∈ s, (n : ℂ)⁻¹ * ∑ r : ZMod n,
        (ζ ^ (r.val * q.val))⁻¹ * ζ ^ (r.val * a.val) := by
      rw [Finset.sum_comm, Finset.mul_sum]
    _ = _ := by simp [hOrth]

private theorem average_of_mixture {n : ℕ} [NeZero n] {ζ : ℂ} (hOrth : orthogonality n ζ)
    (full band : Finset (ZMod n)) (k m : ℤ) (q : ZMod n) :
    (n : ℂ)⁻¹ * ∑ r : ZMod n, (ζ ^ (r.val * q.val))⁻¹ *
      spectrumMixture ζ full band k m r.val =
      (k : ℂ) * (if q ∈ full then 1 else 0) + (m : ℂ) * (if q ∈ band then 1 else 0) := by
  let test := fun r : ZMod n => (ζ ^ (r.val * q.val))⁻¹
  have expand (r : ZMod n) :
      test r * spectrumMixture ζ full band k m r.val =
        (k : ℂ) * (test r * spectrumSum ζ full r.val) +
          (m : ℂ) * (test r * spectrumSum ζ band r.val) := by
    unfold spectrumMixture
    ring
  change (n : ℂ)⁻¹ * (∑ r : ZMod n, test r * spectrumMixture ζ full band k m r.val) = _
  simp_rw [expand, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    _ = (k : ℂ) * ((n : ℂ)⁻¹ * ∑ r : ZMod n, test r * spectrumSum ζ full r.val) +
        (m : ℂ) * ((n : ℂ)⁻¹ * ∑ r : ZMod n, test r * spectrumSum ζ band r.val) := by ring
    _ = _ := by
      dsimp [test]
      rw [average_of_spectrum hOrth full q, average_of_spectrum hOrth band q]

run_cmd recordBoundary "B829_ORTHOGONALITY_EXTRACTS_EXACT_SPECTRAL_COEFFICIENTS"

private theorem charge_floor (ν ell : ℕ) (hell : 0 < 2 * ell) (hbound : 2 * ell < ν)
    (k m : ℤ) (hk : 0 ≤ k) (hkm : 0 ≤ k + m) (hpos : 0 < k ∨ 0 < k + m) :
    let w := (ell : ℝ) / (ν : ℝ)
    min (1 - 2 * w) (2 * w) ≤ (k : ℝ) + 2 * w * (m : ℝ) := by
  intro w
  let a := 1 - 2 * w
  let b := 2 * w
  have hν : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (show 0 < ν by omega)
  have hboundR : (2 : ℝ) * (ell : ℝ) < (ν : ℝ) := by exact_mod_cast hbound
  have hb : 0 ≤ b := mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) hν.le)
  have hbUpper : b ≤ 1 := by
    change (2 : ℝ) * ((ell : ℝ) / (ν : ℝ)) ≤ 1
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hν).mpr (by simpa using hboundR.le)
  have ha : 0 ≤ a := sub_nonneg.mpr hbUpper
  have hkR : 0 ≤ (k : ℝ) := by exact_mod_cast hk
  have hkmR : 0 ≤ ((k + m : ℤ) : ℝ) := by exact_mod_cast hkm
  have hInteger : (1 : ℤ) ≤ k + (k + m) := by omega
  have hReal : (1 : ℝ) ≤ (k : ℝ) + ((k + m : ℤ) : ℝ) := by exact_mod_cast hInteger
  change min a b ≤ _
  calc
    min a b = min a b * 1 := by simp
    _ ≤ min a b * ((k : ℝ) + ((k + m : ℤ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hReal (le_min ha hb)
    _ = min a b * (k : ℝ) + min a b * ((k + m : ℤ) : ℝ) := by rw [mul_add]
    _ ≤ a * (k : ℝ) + b * ((k + m : ℤ) : ℝ) := add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left a b) hkR)
      (mul_le_mul_of_nonneg_right (min_le_right a b) hkmR)
    _ = _ := by dsimp [a, b]; push_cast; ring

run_cmd recordBoundary "DISCRETE_NONNEGATIVE_CHARGE_FLOOR"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.unusedTactic false in
theorem the_original_nonidentity_character_forces_both_actual_charge_weights_nonnegative :
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let n := 2 * ν;
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ));
  let band : Finset (ZMod n) :=
    (Finset.range (2 * ell)).image (fun j : ℕ =>
      (((-(2 * ell : ℤ) + 1 + 2 * (j : ℤ)) : ℤ) : ZMod n));
  ∀ (k m : ℤ) (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (rep : Representation ℂ (Multiplicative (ZMod n)) V),
    (finrank ℂ V : ℤ) = (ν : ℤ) * k + (2 * ell : ℤ) * m →
    rep (Multiplicative.ofAdd (ν : ZMod n)) = -(LinearMap.id : V →ₗ[ℂ] V) →
    (∀ r : ℕ, 0 < r → r < ν →
      let θ := 2 * Real.pi * (r : ℝ) / (ν : ℝ);
      LinearMap.trace ℂ V (rep (Multiplicative.ofAdd (r : ZMod n))) =
        (m : ℂ) * ((Real.sin ((ell : ℝ) * θ) : ℂ) / (Real.sin (θ / 2) : ℂ))) →
    (∀ q : ZMod n,
      let T := rep (Multiplicative.ofAdd (1 : ZMod n));
      let W := LinearMap.ker (T - (ζ ^ q.val) • (LinearMap.id : V →ₗ[ℂ] V));
      (finrank ℂ W : ℤ) = if q ∈ band then k + m else if Odd q.val then k else 0) ∧
    0 ≤ k ∧ 0 ≤ k + m ∧
    (0 < finrank ℂ V →
      let w := (ell : ℝ) / (ν : ℝ);
      min (1 - 2 * w) (2 * w) ≤ (k : ℝ) + 2 * w * (m : ℝ))
:= by
  intro ν ell hell hbound n ζ band k m V _ _ _ rep hdim hrep hTrace
  let full : Finset (ZMod n) := (Finset.range ν).image (fun j : ℕ => ((2 * j + 1 : ℕ) : ZMod n))
  have hn : 0 < n := by dsimp [n]; omega
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨hprim, hhalf, hOdd, hSub, _, _, hBand, hOff, hSums⟩ :=
    OriginalOddCyclicWeightsGiveTheExactSineCharacter.the_original_odd_cyclic_weights_give_the_exact_sine_character
      ν ell hell hbound
  have hLow (r : ℕ) (hr : r < ν) :
      traceAt rep r = spectrumMixture ζ full band k m r := by
    let θ := 2 * Real.pi * (r : ℝ) / (ν : ℝ)
    have factor_order (p : Finset (ZMod n)) : spectrumSum ζ p r = ∑ q ∈ p, ζ ^ (q.val * r) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [Nat.mul_comm r q.val]
    have hF : spectrumSum ζ full r = (if r = 0 then (ν : ℂ) else 0) := (factor_order full).trans (hSums r hr).1
    have hB : spectrumSum ζ band r =
        (if r = 0 then (2 * ell : ℂ) else
          (Real.sin ((ell : ℝ) * θ) : ℂ) / (Real.sin (θ / 2) : ℂ)) := (factor_order band).trans (hSums r hr).2
    unfold spectrumMixture
    rw [hF, hB]
    by_cases hr0 : r = 0
    · subst r
      rw [ite_eq_left rfl, ite_eq_left rfl]
      calc
        traceAt rep 0 = (finrank ℂ V : ℂ) := by simp [traceAt, LinearMap.trace_one]
        _ = (ν : ℂ) * (k : ℂ) + (2 * ell : ℂ) * (m : ℂ) := by exact_mod_cast hdim
        _ = _ := by ring
    · rw [ite_eq_right hr0, ite_eq_right hr0, mul_zero, zero_add]
      exact hTrace r (Nat.pos_of_ne_zero hr0) hr
  have hAll := trace_on_all_residues ν rep hrep ζ hhalf full band k m
    (fun q hq => (hOdd q).mp hq) hSub hLow
  run_tac do liftM (recordBoundary "ACTUAL_B828_SINE_TRACE_MATCHES_ON_ALL_RESIDUES")
  obtain ⟨hOrth, hAvg⟩ :=
    OriginalCyclicCharacterAverageIsItsActualWeightMultiplicity.the_original_cyclic_character_average_is_its_actual_weight_multiplicity
      n hn ζ hprim
  have hWeight (q : ZMod n) :
      let T := rep (Multiplicative.ofAdd (1 : ZMod n))
      let W := LinearMap.ker (T - (ζ ^ q.val) • (LinearMap.id : V →ₗ[ℂ] V))
      (finrank ℂ W : ℤ) = if q ∈ band then k + m else if Odd q.val then k else 0 := by
    intro T W
    have hc :
        (finrank ℂ W : ℂ) =
          (k : ℂ) * (if q ∈ full then 1 else 0) + (m : ℂ) * (if q ∈ band then 1 else 0) := by
      calc
        _ = (n : ℂ)⁻¹ * ∑ r : ZMod n, (ζ ^ (r.val * q.val))⁻¹ *
            LinearMap.trace ℂ V (rep (ofAdd r)) := hAvg V rep q
        _ = (n : ℂ)⁻¹ * ∑ r : ZMod n, (ζ ^ (r.val * q.val))⁻¹ *
            spectrumMixture ζ full band k m r.val := by
          apply congrArg (fun a : ℂ => (n : ℂ)⁻¹ * a)
          apply Finset.sum_congr rfl
          intro r _
          exact congrArg (fun a : ℂ => (ζ ^ (r.val * q.val))⁻¹ * a) (hAll r)
        _ = _ := average_of_mixture hOrth full band k m q
    by_cases hq : q ∈ band
    · have hf : q ∈ full := hSub hq
      rw [ite_eq_left hq]
      have hc' : (finrank ℂ W : ℂ) = (k : ℂ) + (m : ℂ) := by simpa [hq, hf] using hc
      exact_mod_cast hc'
    · rw [ite_eq_right hq]
      by_cases hf : q ∈ full
      · have ho := (hOdd q).mp hf
        rw [ite_eq_left ho]
        have hc' : (finrank ℂ W : ℂ) = (k : ℂ) := by simpa [hq, hf] using hc
        exact_mod_cast hc'
      · have ho : ¬Odd q.val := fun hh => hf ((hOdd q).mpr hh)
        rw [ite_eq_right ho]
        have hc' : (finrank ℂ W : ℂ) = 0 := by simpa [hq, hf] using hc
        exact_mod_cast hc'
  run_tac do liftM (recordBoundary "ACTUAL_B829_DIMENSIONS_OF_THE_SAME_GENERATOR")
  obtain ⟨qb, hqb⟩ := (show band.Nonempty from hBand)
  obtain ⟨qo, hqo⟩ := (show (full \ band).Nonempty from hOff)
  have hbo : qo ∉ band := (Finset.mem_sdiff.mp hqo).2
  have hoo : Odd qo.val := (hOdd qo).mp (Finset.mem_sdiff.mp hqo).1
  have hk : 0 ≤ k := by
    have h := hWeight qo
    simp only [ite_eq_right hbo, ite_eq_left hoo] at h
    omega
  have hkm : 0 ≤ k + m := by
    have h := hWeight qb
    simp only [ite_eq_left hqb] at h
    omega
  refine ⟨hWeight, hk, hkm, ?_⟩
  intro hPositive
  have hpos : 0 < k ∨ 0 < k + m := by
    by_contra! h
    have hk0 : k = 0 := by omega
    have hm0 : m = 0 := by omega
    have hs : 0 < (finrank ℂ V : ℤ) := by exact_mod_cast hPositive
    rw [hdim, hk0, hm0] at hs
    simp at hs
  exact charge_floor ν ell hell hbound k m hk hkm hpos


run_cmd recordBoundary "ORIGINAL_WEIGHT_DIMENSIONS_AND_CHARGE_FLOOR_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalNonidentityCharacterForcesBothActualChargeWeightsNonnegative
