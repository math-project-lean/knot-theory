import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

noncomputable section
open Set Complex
open scoped BigOperators _root_.Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalOddCyclicWeightsGiveTheExactSineCharacter

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B828:{stage}:NOT_PASS {stamp}"
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_128c75a0ea9d_B828_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def fullLabel (ν j : ℕ) : ZMod (2 * ν) := ((2 * j + 1 : ℕ) : ZMod (2 * ν))

private def bandExponent (ell j : ℕ) : ℤ := -(2 * ell : ℤ) + 1 + 2 * (j : ℤ)

private def bandLabel (ν ell j : ℕ) : ZMod (2 * ν) := bandExponent ell j

private theorem fullLabel_val (ν : ℕ) {j : ℕ} (h : j < ν) :
    (fullLabel ν j).val = 2 * j + 1 :=
  ZMod.val_natCast_of_lt (by omega)

private theorem fullLabel_injOn (ν : ℕ) :
    Set.InjOn (fullLabel ν) (↑(Finset.range ν) : Set ℕ) := by
  intro a ha b hb h
  have ha' : a < ν := Finset.mem_range.mp ha
  have hb' : b < ν := Finset.mem_range.mp hb
  have hv := congrArg ZMod.val h
  rw [fullLabel_val ν ha', fullLabel_val ν hb'] at hv
  omega

private theorem mem_full_iff (ν : ℕ) [NeZero (2 * ν)] (q : ZMod (2 * ν)) :
    q ∈ (Finset.range ν).image (fullLabel ν) ↔ Odd q.val := by
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    rw [fullLabel_val ν (Finset.mem_range.mp hj)]
    exact ⟨j, by omega⟩
  · rintro ⟨j, hj⟩
    have ht := q.val_lt
    have hν : j < ν := by omega
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hν, ?_⟩
    change ((2 * j + 1 : ℕ) : ZMod (2 * ν)) = q
    rw [← show q.val = 2 * j + 1 by omega, ZMod.natCast_zmod_val]

private theorem bandLabel_injOn (ν ell : ℕ) (h : 2 * ell < ν) :
    Set.InjOn (bandLabel ν ell) (↑(Finset.range (2 * ell)) : Set ℕ) := by
  intro a ha b hb hab
  have ha' : a < 2 * ell := Finset.mem_range.mp ha
  have hb' : b < 2 * ell := Finset.mem_range.mp hb
  have hd : ((2 * ν : ℕ) : ℤ) ∣ bandExponent ell b - bandExponent ell a :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hab
  have hlt : |bandExponent ell b - bandExponent ell a| < ((2 * ν : ℕ) : ℤ) := by
    rw [abs_lt]
    unfold bandExponent
    omega
  have he := Int.eq_zero_of_abs_lt_dvd hd hlt
  unfold bandExponent at he
  omega

private theorem bandLabel_odd (ν ell j : ℕ) [NeZero (2 * ν)] :
    Odd (bandLabel ν ell j).val := by
  rw [Nat.odd_iff]
  have hd : (2 : ℤ) ∣ ((2 * ν : ℕ) : ℤ) := by
    exact_mod_cast (dvd_mul_right 2 ν : 2 ∣ 2 * ν)
  have hp : (((bandLabel ν ell j).val : ℤ) % 2) = 1 := by
    change (((((bandExponent ell j : ℤ) : ZMod (2 * ν)).val : ℤ)) % 2) = 1
    rw [ZMod.val_intCast, Int.emod_emod_of_dvd _ hd]
    unfold bandExponent
    omega
  exact_mod_cast hp

run_cmd recordBoundary "LITERAL_ODD_RESIDUES_AND_SIGNED_BAND"

private theorem residue_power (n : ℕ) [NeZero n] (a : ℂ) (ha : a ≠ 0)
    (hperiod : a ^ n = 1) (k : ℤ) :
    a ^ (k : ZMod n).val = a ^ k := by
  let v := (k : ZMod n).val
  have hcast : ((v : ℤ) : ZMod n) = (k : ZMod n) := by
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val (k : ZMod n)
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (v : ℤ) k n).mp hcast
  have hk : k = (v : ℤ) + (n : ℤ) * q := by omega
  calc
    a ^ v = a ^ ((v : ℤ) + (n : ℤ) * q) := by
      rw [zpow_add₀ ha, zpow_mul, zpow_natCast, zpow_natCast, hperiod, one_zpow, mul_one]
    _ = a ^ k := congrArg (fun e : ℤ => a ^ e) hk.symm

private theorem complex_geometric_zero (a : ℂ) (m : ℕ) (ha : a ≠ 1) (hm : a ^ m = 1) :
    (∑ j ∈ Finset.range m, a ^ j) = 0 := by
  have h := geom_sum_mul a m
  rw [hm, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ha)

private theorem difference_sum (f : ℕ → ℂ) (m : ℕ) :
    (∑ j ∈ Finset.range m, (f (j + 1) - f j)) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring

private theorem band_telescopes (a : ℂ) (ha : a ≠ 0) (ell : ℕ) :
    (∑ j ∈ Finset.range (2 * ell), a ^ bandExponent ell j) * (a - a⁻¹) =
      a ^ (2 * ell : ℕ) - a ^ (-(2 * ell : ℤ)) := by
  let f := fun j : ℕ => a ^ (-(2 * ell : ℤ) + 2 * (j : ℤ))
  have hterm (j : ℕ) : a ^ bandExponent ell j * (a - a⁻¹) = f (j + 1) - f j := by
    rw [mul_sub]
    congr 1
    · calc
        a ^ bandExponent ell j * a = a ^ (bandExponent ell j + 1) := by
          rw [zpow_add₀ ha, zpow_one]
        _ = f (j + 1) := by
          unfold f bandExponent
          congr 1
          push_cast
          ring
    · calc
        a ^ bandExponent ell j * a⁻¹ = a ^ (bandExponent ell j + -1) := by
          rw [zpow_add₀ ha, zpow_neg, zpow_one]
        _ = f j := by
          unfold f bandExponent
          congr 1
          ring
  rw [Finset.sum_mul]
  calc
    (∑ j ∈ Finset.range (2 * ell), a ^ bandExponent ell j * (a - a⁻¹)) =
        ∑ j ∈ Finset.range (2 * ell), (f (j + 1) - f j) :=
      Finset.sum_congr rfl (fun j _ => hterm j)
    _ = f (2 * ell) - f 0 := difference_sum f _
    _ = _ := by
      unfold f
      have h : -(2 * ell : ℤ) + 2 * (((2 * ell : ℕ) : ℤ)) = ((2 * ell : ℕ) : ℤ) := by
        push_cast
        ring
      rw [h, zpow_natCast]
      simp

run_cmd recordBoundary "INTEGER_RESIDUE_PERIODICITY_AND_SIGNED_TELESCOPE"

private theorem exp_difference_sine (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) - (Complex.exp ((x : ℂ) * Complex.I))⁻¹ =
      2 * Complex.I * (Real.sin x : ℂ) := by
  rw [← Complex.exp_neg, Complex.ofReal_sin, Complex.sin, neg_mul]
  let p := Complex.exp ((x : ℂ) * Complex.I)
  let q := Complex.exp (-((x : ℂ) * Complex.I))
  change p - q = 2 * Complex.I * ((q - p) * Complex.I / 2)
  calc
    p - q = (q - p) * (-1) := by ring
    _ = (q - p) * Complex.I ^ 2 := by rw [Complex.I_sq]
    _ = _ := by ring

private theorem exp_power (x : ℝ) (m : ℕ) :
    Complex.exp ((x : ℂ) * Complex.I) ^ m =
      Complex.exp ((((m : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]
  push_cast
  ring

private theorem band_sine (ell : ℕ) (θ : ℝ) (a : ℂ)
    (ha : a = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) (ha2 : a ^ 2 ≠ 1) :
    (∑ j ∈ Finset.range (2 * ell), a ^ bandExponent ell j) =
      (Real.sin ((ell : ℝ) * θ) : ℂ) / (Real.sin (θ / 2) : ℂ) := by
  have ha₀ : a ≠ 0 := ha.symm ▸ Complex.exp_ne_zero _
  have hDen : a - a⁻¹ = 2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [ha]
    exact exp_difference_sine (θ / 2)
  have hPow : a ^ (2 * ell : ℕ) = Complex.exp ((((ell : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [ha, exp_power]
    congr 2
    push_cast
    ring
  have hNum : a ^ (2 * ell : ℕ) - a ^ (-(2 * ell : ℤ)) =
      2 * Complex.I * (Real.sin ((ell : ℝ) * θ) : ℂ) := by
    have hcast : ((2 * ell : ℕ) : ℤ) = (2 * ell : ℤ) := by
      push_cast
      rfl
    rw [← hcast, zpow_neg, zpow_natCast, hPow]
    exact exp_difference_sine ((ell : ℝ) * θ)
  have hdiff : a - a⁻¹ ≠ 0 := by
    intro hz
    apply ha2
    calc
      a ^ 2 = a * a := pow_two _
      _ = a * a⁻¹ := congrArg (fun z => a * z) (sub_eq_zero.mp hz)
      _ = 1 := mul_inv_cancel₀ ha₀
  have hsin : (Real.sin (θ / 2) : ℂ) ≠ 0 := by
    intro hz
    apply hdiff
    rw [hDen, hz, mul_zero]
  apply (eq_div_iff hsin).2
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) Complex.I_ne_zero)
  calc
    _ = (∑ j ∈ Finset.range (2 * ell), a ^ bandExponent ell j) *
        (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by ring
    _ = _ := by rw [← hDen, band_telescopes a ha₀ ell, hNum]

run_cmd recordBoundary "LITERAL_COMPLEX_EULER_SINE_RATIO"

theorem the_original_odd_cyclic_weights_give_the_exact_sine_character :
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let n := 2 * ν;
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ));
  let full : Finset (ZMod n) :=
    (Finset.range ν).image (fun j : ℕ => ((2 * j + 1 : ℕ) : ZMod n));
  let band : Finset (ZMod n) :=
    (Finset.range (2 * ell)).image (fun j : ℕ =>
      (((-(2 * ell : ℤ) + 1 + 2 * (j : ℤ)) : ℤ) : ZMod n));
  IsPrimitiveRoot ζ n ∧ ζ ^ ν = -1 ∧
  (∀ q : ZMod n, q ∈ full ↔ Odd q.val) ∧
  band ⊆ full ∧ full.card = ν ∧ band.card = 2 * ell ∧
  band.Nonempty ∧ (full \ band).Nonempty ∧
  ∀ r : ℕ, r < ν →
    let θ := 2 * Real.pi * (r : ℝ) / (ν : ℝ);
    (∑ q ∈ full, ζ ^ (q.val * r)) = (if r = 0 then (ν : ℂ) else 0) ∧
    (∑ q ∈ band, ζ ^ (q.val * r)) =
      (if r = 0 then (2 * ell : ℂ)
       else (Real.sin ((ell : ℝ) * θ) : ℂ) / (Real.sin (θ / 2) : ℂ))
:= by
  intro ν ell hell hbound n ζ full band
  have hn : n ≠ 0 := by dsimp [n]; omega
  let _ : NeZero n := ⟨hn⟩
  have hνC : (ν : ℂ) ≠ 0 := by exact_mod_cast (show ν ≠ 0 by omega)
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  have hhalf : ζ ^ ν = -1 := by
    change Complex.exp _ ^ ν = _
    rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
    congr 1
    dsimp [n]
    push_cast
    field_simp [hνC]
  have hm (q : ZMod n) : q ∈ full ↔ Odd q.val := mem_full_iff ν q
  have hSubset : band ⊆ full := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact (hm _).mpr (bandLabel_odd ν ell j)
  have hFullCard : full.card = ν := by
    change ((Finset.range ν).image (fullLabel ν)).card = _
    rw [Finset.card_image_of_injOn (fullLabel_injOn ν), Finset.card_range]
  have hBandCard : band.card = 2 * ell := by
    change ((Finset.range (2 * ell)).image (bandLabel ν ell)).card = _
    rw [Finset.card_image_of_injOn (bandLabel_injOn ν ell hbound), Finset.card_range]
  refine ⟨hprim, hhalf, hm, hSubset, hFullCard, hBandCard,
    Finset.card_pos.mp (hBandCard.symm ▸ hell), Finset.card_pos.mp ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hSubset, hFullCard, hBandCard]
    omega
  · intro r hr θ
    by_cases hzero : r = 0
    · subst r
      simp [hFullCard, hBandCard]
    · rw [ite_eq_right hzero, ite_eq_right hzero]
      let a := ζ ^ r
      have ha : a ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
      have hperiod : a ^ n = 1 := by
        dsimp [a]
        rw [← pow_mul, Nat.mul_comm r n, pow_mul, hprim.pow_eq_one, one_pow]
      have ha2 : a ^ 2 ≠ 1 := by
        intro h
        have hd := (hprim.pow_eq_one_iff_dvd (r * 2)).mp (by rw [pow_mul]; exact h)
        have hle := Nat.le_of_dvd (show 0 < r * 2 by omega) hd
        dsimp [n] at hle
        omega
      have hturn : (a ^ 2) ^ ν = 1 := by rw [← pow_mul]; exact hperiod
      have hFreq (q : ZMod n) : ζ ^ (q.val * r) = a ^ q.val := by
        rw [Nat.mul_comm, pow_mul]
      constructor
      · change (∑ q ∈ (Finset.range ν).image (fullLabel ν), ζ ^ (q.val * r)) = 0
        rw [Finset.sum_image (fullLabel_injOn ν)]
        calc
          (∑ j ∈ Finset.range ν, ζ ^ ((fullLabel ν j).val * r)) =
              ∑ j ∈ Finset.range ν, a * (a ^ 2) ^ j := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [hFreq, fullLabel_val ν (Finset.mem_range.mp hj), pow_add, pow_mul, pow_one, mul_comm]
          _ = 0 := by rw [← Finset.mul_sum, complex_geometric_zero (a ^ 2) ν ha2 hturn, mul_zero]
      · change (∑ q ∈ (Finset.range (2 * ell)).image (bandLabel ν ell), ζ ^ (q.val * r)) = _
        rw [Finset.sum_image (bandLabel_injOn ν ell hbound)]
        have hx : a = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
          change Complex.exp _ ^ r = _
          rw [← Complex.exp_nat_mul]
          congr 1
          dsimp [θ, n]
          push_cast
          field_simp [hνC]
        calc
          (∑ j ∈ Finset.range (2 * ell), ζ ^ ((bandLabel ν ell j).val * r)) =
              ∑ j ∈ Finset.range (2 * ell), a ^ bandExponent ell j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hFreq]
            exact residue_power n a ha hperiod (bandExponent ell j)
          _ = _ := band_sine ell θ a hx ha2

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalOddCyclicWeightsGiveTheExactSineCharacter
