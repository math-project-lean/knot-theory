import Mathlib.Analysis.Complex.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.ZMod.Basic

noncomputable section
open Set Module
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalCyclicCharacterAverageIsItsActualWeightMultiplicity

universe u

open Multiplicative

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B829:{label}:NOT_PASS {← IO.monoMsNow}"
  let err ← IO.getStderr
  err.putStrLn message
  err.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d12aafa91b5a_B829_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private theorem weight_pow_order {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (a : ℕ) :
    (ζ ^ a) ^ n = 1 := by
  rw [← pow_mul, Nat.mul_comm a n, pow_mul, hζ.pow_eq_one, one_pow]

/-- The scalar character uses the ordinary nonnegative representatives of the
same residues as the statement. -/
private def weightCharacter {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (q : ZMod n) : Multiplicative (ZMod n) →* ℂ where
  toFun g := ζ ^ (g.toAdd.val * q.val)
  map_one' := by
    change ζ ^ ((0 : ZMod n).val * q.val) = 1
    simp
  map_mul' x y := by
    have hp (a : ℕ) : ζ ^ (a * q.val) = (ζ ^ q.val) ^ a := by
      rw [Nat.mul_comm a q.val, pow_mul]
    change ζ ^ ((x.toAdd + y.toAdd).val * q.val) =
      ζ ^ (x.toAdd.val * q.val) * ζ ^ (y.toAdd.val * q.val)
    rw [hp, hp, hp, ZMod.val_add, ← pow_eq_pow_mod _ (weight_pow_order hζ q.val), pow_add]

private theorem weight_character_generator {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (q : ZMod n) :
    weightCharacter hζ q (ofAdd (1 : ZMod n)) = ζ ^ q.val := by
  change ζ ^ ((1 : ZMod n).val * q.val) = ζ ^ q.val
  by_cases h : n = 1
  · have hq : q.val = 0 := by have := q.val_lt; omega
    simp [hq]
  · rw [ZMod.val_one'' h, one_mul]

private def scalarRep {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (q : ZMod n) : Representation ℂ (Multiplicative (ZMod n)) ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp (weightCharacter hζ q)

private theorem scalar_rep_apply {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (q : ZMod n) (g : Multiplicative (ZMod n)) (z : ℂ) :
    scalarRep hζ q g z = weightCharacter hζ q g * z := by
  change (algebraMap ℂ (Module.End ℂ ℂ) (weightCharacter hζ q g)) z = _
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

private theorem scalar_character {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (q : ZMod n) (g : Multiplicative (ZMod n)) :
    (scalarRep hζ q).character g = weightCharacter hζ q g := by
  change LinearMap.trace ℂ ℂ (algebraMap ℂ (Module.End ℂ ℂ) (weightCharacter hζ q g)) = _
  simp [Algebra.algebraMap_eq_smul_one, LinearMap.trace_one]

private theorem weight_character_inv {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (q : ZMod n) (g : Multiplicative (ZMod n)) :
    weightCharacter hζ q g⁻¹ = (weightCharacter hζ q g)⁻¹ := by
  let χ := weightCharacter hζ q
  have hnz : χ g ≠ 0 := pow_ne_zero _ (hζ.ne_zero (NeZero.ne n))
  change χ g⁻¹ = (χ g)⁻¹
  calc
    _ = χ g⁻¹ * (χ g * (χ g)⁻¹) := by rw [mul_inv_cancel₀ hnz, mul_one]
    _ = _ := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

run_cmd recordBoundary "SCALAR_CHARACTER_AND_INVERSE_ON_ORIGINAL_ZMOD"

private theorem residue_geometric_sum {n : ℕ} [NeZero n] (z : ℂ) :
    (∑ r : ZMod n, z ^ r.val) = ∑ k ∈ Finset.range n, z ^ k := by
  let enum : ZMod n ≃ Fin n :=
    { toFun := fun r => ⟨r.val, r.val_lt⟩
      invFun := fun k => (k.val : ZMod n)
      left_inv := ZMod.natCast_zmod_val
      right_inv := fun k => Fin.ext (ZMod.val_natCast_of_lt k.isLt) }
  calc
    _ = ∑ k : Fin n, z ^ k.val := Fintype.sum_equiv enum _ _ (fun _ => rfl)
    _ = _ := Fin.sum_univ_eq_sum_range (fun k => z ^ k) n

private theorem original_weight_orthogonality {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (q s : ZMod n) :
    (n : ℂ)⁻¹ * ∑ r : ZMod n, (ζ ^ (r.val * q.val))⁻¹ * ζ ^ (r.val * s.val) =
      if q = s then 1 else 0 := by
  have hnz : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hζnz := hζ.ne_zero (NeZero.ne n)
  by_cases hqs : q = s
  · subst s
    rw [ite_eq_left rfl]
    have hterm (r : ZMod n) : (ζ ^ (r.val * q.val))⁻¹ * ζ ^ (r.val * q.val) = 1 :=
      inv_mul_cancel₀ (pow_ne_zero _ hζnz)
    simp [hterm, ZMod.card, hnz]
  · rw [ite_eq_right hqs]
    let z := (ζ ^ q.val)⁻¹ * ζ ^ s.val
    have hzpow : z ^ n = 1 := by
      simp [z, mul_pow, inv_pow, weight_pow_order hζ]
    have hzne : z ≠ 1 := by
      intro h
      have hs : ζ ^ s.val = ζ ^ q.val := by
        calc
          _ = ζ ^ q.val * z := by
            dsimp [z]
            rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hζnz), one_mul]
          _ = _ := by rw [h, mul_one]
      exact hqs (ZMod.val_injective n (hζ.pow_inj q.val_lt s.val_lt hs.symm))
    have hterm (r : ZMod n) :
        (ζ ^ (r.val * q.val))⁻¹ * ζ ^ (r.val * s.val) = z ^ r.val := by
      simp only [z, mul_pow, inv_pow, ← pow_mul, Nat.mul_comm r.val q.val, Nat.mul_comm r.val s.val]
    simp_rw [hterm]
    have hsum : (∑ k ∈ Finset.range n, z ^ k) = 0 := by
      have h := geom_sum_mul z n
      rw [hzpow, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hzne)
    rw [residue_geometric_sum, hsum, mul_zero]

run_cmd recordBoundary "FINITE_GEOMETRIC_ORTHOGONALITY_IN_LITERAL_RESIDUES"

section WeightSpace

variable {n : ℕ} {ζ : ℂ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private abbrev weightSpace (rep : Representation ℂ (Multiplicative (ZMod n)) V) (a : ℂ) :=
  LinearMap.ker (rep (ofAdd (1 : ZMod n)) - a • (LinearMap.id : V →ₗ[ℂ] V))

private theorem mem_weight_space (rep : Representation ℂ (Multiplicative (ZMod n)) V)
    (a : ℂ) (v : V) :
    v ∈ weightSpace rep a ↔ rep (ofAdd (1 : ZMod n)) v = a • v := by
  rw [LinearMap.mem_ker]
  exact sub_eq_zero

private theorem power_on_weight (L : V →ₗ[ℂ] V) (a : ℂ) (v : V) (h : L v = a • v)
    (k : ℕ) : (L ^ k) v = a ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]

variable [NeZero n]

private theorem all_weights (rep : Representation ℂ (Multiplicative (ZMod n)) V)
    (hζ : IsPrimitiveRoot ζ n) (q : ZMod n) {v : V}
    (hv : v ∈ weightSpace rep (ζ ^ q.val)) (g : Multiplicative (ZMod n)) :
    rep g v = weightCharacter hζ q g • v := by
  have hg : ofAdd (1 : ZMod n) ^ g.toAdd.val = g := by
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    rfl
  calc
    rep g v = (rep (ofAdd (1 : ZMod n)) ^ g.toAdd.val) v := by
      rw [← map_pow, hg]
    _ = (ζ ^ q.val) ^ g.toAdd.val • v :=
      power_on_weight _ _ v ((mem_weight_space rep _ v).mp hv) _
    _ = _ := by
      change (ζ ^ q.val) ^ g.toAdd.val • v = ζ ^ (g.toAdd.val * q.val) • v
      rw [← pow_mul, Nat.mul_comm q.val g.toAdd.val]

/-- Evaluation at one identifies the scalar-to-actual intertwiners with the
literal kernel of the generator minus its specified eigenvalue. -/
private def weightEval (rep : Representation ℂ (Multiplicative (ZMod n)) V)
    (hζ : IsPrimitiveRoot ζ n) (q : ZMod n) :
    Representation.IntertwiningMap (scalarRep hζ q) rep ≃ₗ[ℂ] weightSpace rep (ζ ^ q.val) := by
  let lift := fun v : weightSpace rep (ζ ^ q.val) =>
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (v : V)).intertwiningMap_of_isIntertwiningMap
      (scalarRep hζ q) rep (by
        intro g c
        change scalarRep hζ q g c • (v : V) = rep g (c • (v : V))
        rw [scalar_rep_apply, map_smul, all_weights rep hζ q v.property, smul_smul, mul_comm])
  have eval_mem (f : Representation.IntertwiningMap (scalarRep hζ q) rep) :
      f 1 ∈ weightSpace rep (ζ ^ q.val) := by
    apply (mem_weight_space rep _ _).2
    calc
      rep (ofAdd (1 : ZMod n)) (f 1) = f (scalarRep hζ q (ofAdd (1 : ZMod n)) 1) :=
        (Representation.IntertwiningMap.isIntertwining (scalarRep hζ q) rep f (ofAdd (1 : ZMod n)) 1).symm
      _ = (ζ ^ q.val) • f 1 := by
        rw [scalar_rep_apply, weight_character_generator, mul_one]
        simpa only [smul_eq_mul, mul_one] using map_smul f (ζ ^ q.val) (1 : ℂ)
  refine
    { toFun := fun f => ⟨f 1, eval_mem f⟩
      invFun := lift
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_ }
  · intro f g
    apply Subtype.ext
    rfl
  · intro c f
    apply Subtype.ext
    rfl
  · intro f
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    change c • f 1 = f c
    simpa only [smul_eq_mul, mul_one] using (map_smul f c (1 : ℂ)).symm
  · intro v
    apply Subtype.ext
    change (1 : ℂ) • (v : V) = (v : V)
    exact one_smul ℂ _

run_cmd recordBoundary "EVALUATION_IDENTIFIES_ACTUAL_GENERATOR_KERNEL"

private theorem original_weight_trace [FiniteDimensional ℂ V]
    (rep : Representation ℂ (Multiplicative (ZMod n)) V)
    (hζ : IsPrimitiveRoot ζ n) (q : ZMod n) :
    (finrank ℂ (weightSpace rep (ζ ^ q.val)) : ℂ) = (n : ℂ)⁻¹ * ∑ r : ZMod n,
      (ζ ^ (r.val * q.val))⁻¹ * LinearMap.trace ℂ V (rep (ofAdd r)) := by
  have hcard : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n),
      Nat.card_eq_fintype_card, ZMod.card]
  have hnz : (Nat.card (Multiplicative (ZMod n)) : ℂ) ≠ 0 := by
    rw [hcard]
    exact_mod_cast NeZero.ne n
  let _ := invertibleOfNonzero hnz
  have htrace := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (scalarRep hζ q) rep
  rw [(weightEval rep hζ q).finrank_eq, hcard] at htrace
  refine htrace.symm.trans (congrArg (fun z : ℂ => (n : ℂ)⁻¹ * z) ?_)
  apply Fintype.sum_equiv (Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n)
  intro g
  rw [scalar_character, weight_character_inv, mul_comm]
  rfl

end WeightSpace

run_cmd recordBoundary "FIXED_CHARACTER_THEOREM_FOR_THE_SAME_ACTION"


run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem the_original_cyclic_character_average_is_its_actual_weight_multiplicity :
∀ (n : ℕ) (hn : 0 < n) (ζ : ℂ), IsPrimitiveRoot ζ n →
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩;
  (∀ q s : ZMod n, (n : ℂ)⁻¹ * ∑ r : ZMod n,
    (ζ ^ (r.val * q.val))⁻¹ * ζ ^ (r.val * s.val) =
      if q = s then 1 else 0) ∧
  ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (rep : Representation ℂ (Multiplicative (ZMod n)) V) (q : ZMod n),
    let T := rep (Multiplicative.ofAdd (1 : ZMod n));
    let W := LinearMap.ker (T - (ζ ^ q.val) • (LinearMap.id : V →ₗ[ℂ] V));
    (finrank ℂ W : ℂ) = (n : ℂ)⁻¹ * ∑ r : ZMod n,
      (ζ ^ (r.val * q.val))⁻¹ * LinearMap.trace ℂ V (rep (Multiplicative.ofAdd r))
:= by
  intro n hn ζ hζ
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  refine ⟨original_weight_orthogonality hζ, ?_⟩
  intro V _ _ _ rep q T W
  exact original_weight_trace rep hζ q


run_cmd recordBoundary "ORIGINAL_TRACE_DIMENSION_AND_ORTHOGONALITY_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalCyclicCharacterAverageIsItsActualWeightMultiplicity
