import I07OriginalCoverJetBridge
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open scoped ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalDeckAction

open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

def coordinateRotation (c : Circle) : Model 4 →L[ℝ] Model 4 :=
  tangentialProjection + normalInclusion.comp
    ((normalRotation c).toContinuousLinearMap.comp normalProjection)

theorem normal_tangential (z : Model 4) : normalProjection (tangentialProjection z) = 0 := by
  ext i
  fin_cases i <;> simp [normalProjection, tangentialProjection,
    EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_apply]

theorem tangential_tangential (z : Model 4) :
    tangentialProjection (tangentialProjection z) = tangentialProjection z := by
  ext i
  fin_cases i <;> simp [tangentialProjection,
    EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_apply]

theorem normal_inclusion (v : E2) : normalProjection (normalInclusion v) = v := by
  ext i
  fin_cases i <;> simp [normalProjection, normalInclusion,
    EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_apply]

theorem tangential_inclusion (v : E2) : tangentialProjection (normalInclusion v) = 0 := by
  ext i
  fin_cases i <;> simp [tangentialProjection, normalInclusion,
    EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_apply]

theorem coordinate_split (z : Model 4) :
    tangentialProjection z + normalInclusion (normalProjection z) = z := by
  ext i
  fin_cases i <;> simp [tangentialProjection, normalInclusion, normalProjection,
    EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_apply]

theorem coordinateRotation_one (z : Model 4) : coordinateRotation 1 z = z := by
  change tangentialProjection z + normalInclusion (normalRotation 1 (normalProjection z)) = z
  rw [normalRotation_one, coordinate_split]

theorem coordinateRotation_mul (c d : Circle) (z : Model 4) :
    coordinateRotation (c*d) z = coordinateRotation c (coordinateRotation d z) := by
  change tangentialProjection z + normalInclusion (normalRotation (c*d) (normalProjection z)) =
    tangentialProjection (tangentialProjection z + normalInclusion (normalRotation d (normalProjection z))) +
      normalInclusion (normalRotation c
        (normalProjection (tangentialProjection z + normalInclusion (normalRotation d (normalProjection z)))))
  simp only [map_add, tangential_tangential, tangential_inclusion, normal_tangential,
    normal_inclusion, add_zero, zero_add, normalRotation_mul]

theorem deckCircle_nat (n k : ℕ) : deckCircle n (k : ℤ) = (deckCircle n 1)^k := by
  unfold deckCircle
  rw [← Circle.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem deckCircle_order (n : ℕ) (hn : 0<n) : (deckCircle n 1)^n = 1 := by
  rw [← deckCircle_nat]
  unfold deckCircle
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have e : 2 * Real.pi * ((n : ℤ) : ℝ) / (n : ℝ) = 2 * Real.pi := by
    norm_cast
    field_simp
  rw [e, Circle.exp_two_pi]

theorem deckCircle_mod (n : ℕ) (hn : 0<n) (k : ℕ) :
    deckCircle n ((k % n : ℕ) : ℤ) = deckCircle n (k : ℤ) := by
  rw [deckCircle_nat, deckCircle_nat]
  conv_rhs => rw [← Nat.mod_add_div k n]
  rw [pow_add, pow_mul, deckCircle_order n hn, one_pow, mul_one]

theorem deckCircle_zmod_add (n : ℕ) (hn : 0<n) (a b : ZMod n) :
    deckCircle n ((a+b).val : ℤ) = deckCircle n (a.val : ℤ) * deckCircle n (b.val : ℤ) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [ZMod.val_add, deckCircle_mod n hn, deckCircle_nat, deckCircle_nat, deckCircle_nat, pow_add]

def originalDeck (n : ℕ) (a : ZMod n) : Model 4 →L[ℝ] Model 4 :=
  coordinateRotation (deckCircle n (a.val : ℤ))

theorem originalDeck_apply (n : ℕ) (a : ZMod n) (z : Model 4) :
    originalDeck n a z = deckCoordinates n (a.val : ℤ) z := rfl

theorem originalDeck_zero (n : ℕ) (z : Model 4) : originalDeck n 0 z = z := by
  unfold originalDeck
  simp only [ZMod.val_zero, Nat.cast_zero, deckCircle, Int.cast_zero, mul_zero, zero_div,
    Circle.exp_zero, coordinateRotation_one]

theorem originalDeck_add (n : ℕ) (hn : 0<n) (a b : ZMod n) (z : Model 4) :
    originalDeck n (a+b) z = originalDeck n a (originalDeck n b z) := by
  unfold originalDeck
  rw [deckCircle_zmod_add n hn, coordinateRotation_mul]

def originalDeckEquiv (n : ℕ) (hn : 0<n) (a : ZMod n) : Model 4 ≃L[ℝ] Model 4 :=
  { (originalDeck n a).toLinearMap with
    invFun := originalDeck n (-a)
    left_inv := fun z => by
      change originalDeck n (-a) (originalDeck n a z) = z
      rw [← originalDeck_add n hn, neg_add_cancel, originalDeck_zero]
    right_inv := fun z => by
      change originalDeck n a (originalDeck n (-a) z) = z
      rw [← originalDeck_add n hn, add_neg_cancel, originalDeck_zero]
    continuous_toFun := (originalDeck n a).continuous
    continuous_invFun := (originalDeck n (-a)).continuous }

theorem originalDeckEquiv_apply (n : ℕ) (hn : 0<n) (a : ZMod n) (z : Model 4) :
    originalDeckEquiv n hn a z = deckCoordinates n (a.val : ℤ) z := rfl

theorem originalDeck_smooth (n : ℕ) (a : ZMod n) : ContDiff ℝ ∞ (originalDeck n a) :=
  (originalDeck n a).contDiff

theorem originalDeck_hasFDerivAt (n : ℕ) (a : ZMod n) (z : Model 4) :
    HasFDerivAt (originalDeck n a) (originalDeck n a) z := (originalDeck n a).hasFDerivAt

theorem deckCircle_coe_generator (n : ℕ) :
    (deckCircle n 1 : ℂ) = Complex.exp (2 * Real.pi * Complex.I / n) := by
  unfold deckCircle
  rw [Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem circle_root_eq_deck (n : ℕ) (hn : 0<n) (c : Circle) (hc : c^n=1) :
    ∃ a : ZMod n, c = deckCircle n (a.val : ℤ) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hc' : (c : ℂ)^n = 1 := by
    simpa using congrArg (fun z : Circle => (z : ℂ)) hc
  obtain ⟨k,hk,hpow⟩ := (Complex.isPrimitiveRoot_exp n hn.ne').eq_pow_of_pow_eq_one hc'
  refine ⟨(k : ZMod n), ?_⟩
  have hval : (k : ZMod n).val = k := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  rw [hval, deckCircle_nat]
  apply Subtype.ext
  change (c : ℂ) = ((deckCircle n 1 : Circle) : ℂ)^k
  rw [deckCircle_coe_generator]
  exact hpow.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalDeckAction
