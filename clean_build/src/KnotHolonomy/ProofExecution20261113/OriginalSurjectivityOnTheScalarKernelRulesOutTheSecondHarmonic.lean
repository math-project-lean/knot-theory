import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Quaternion

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalSurjectivityOnTheScalarKernelRulesOutTheSecondHarmonic

universe u

section

variable {X Y Z : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup Z] [Module ℝ Z]

-- Lift the square-fixed vector before averaging. No action on the quotient is needed.
private theorem lift_fixed
    (R : X →L[ℝ] X) (T : X →L[ℝ] Y) (Λ : Y →L[ℝ] ℝ)
    (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z)
    (hi : Function.Injective ι)
    (hfour : ∀ x, R (R (R (R x))) = x)
    (hfix : ∀ x, R (R x) = x → R x = x)
    (hrange : T.range = Λ.ker)
    (ht : ∀ x, ι (T (R x)) = U (ι (T x)))
    (y : Y) (hy : Λ y = 0) (hsq : U (U (ι y)) = ι y) :
    U (ι y) = ι y := by
  have hmem : y ∈ T.range := by
    rw [hrange]
    exact hy
  obtain ⟨x, hx⟩ := hmem
  change T x = y at hx
  have hx' : T (R (R x)) = y := by
    apply hi
    rw [ht, ht, hx, hsq]
  let p := (1 / 2 : ℝ) • (x + R (R x))
  have hp : R p = p := by
    apply hfix
    dsimp only [p]
    rw [map_smul, map_add, map_smul, map_add, hfour, add_comm]
  have htp : T p = y := by
    dsimp only [p]
    rw [map_smul, map_add, hx, hx']
    (module)
  rw [← htp, ← ht, hp]

private theorem split_source
    (R : X →L[ℝ] X) (hfour : ∀ x, R (R (R (R x))) = x)
    (hfix : ∀ x, R (R x) = x → R x = x) (x : X) :
    let v := (1 / 2 : ℝ) • (x - R (R x));
    R (R v) = -v ∧ R (x - v) = x - v := by
  intro v
  have hv : R (R v) = -v := by
    dsimp only [v]
    rw [map_smul, map_sub, map_smul, map_sub, hfour]
    (module)
  refine ⟨hv, hfix _ ?_⟩
  rw [map_sub, map_sub, hv]
  dsimp only [v]
  (module)

-- Every pairing of two moving vectors is square-fixed in the image.
private theorem moving_pair
    (R : X →L[ℝ] X) (B : X →L[ℝ] X →L[ℝ] Y)
    (Λ : Y →L[ℝ] ℝ) (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z)
    (hi : Function.Injective ι)
    (hker : ∀ x z, Λ (B x z) = 0)
    (hb : ∀ x z, ι (B (R x) (R z)) = U (ι (B x z)))
    (hfixed : ∀ y, Λ y = 0 → U (U (ι y)) = ι y → U (ι y) = ι y)
    (v w : X) (hv : R (R v) = -v) (hw : R (R w) = -w) :
    B (R v) (R w) = B v w := by
  apply hi
  rw [hb]
  apply hfixed _ (hker v w)
  rw [← hb, ← hb, hv, hw, map_neg B v, _root_.neg_apply,
    map_neg (B v) w, neg_neg]

private theorem moving_diagonal
    (R : X →L[ℝ] X) (B : X →L[ℝ] X →L[ℝ] Y)
    (hsym : ∀ x z, B x z = B z x)
    (hinv : ∀ v w, R (R v) = -v → R (R w) = -w → B (R v) (R w) = B v w)
    (v : X) (hv : R (R v) = -v) :
    B (R v) (R v) = B v v ∧ B v (R v) = 0 := by
  have hw : R (R (R v)) = -R v := by rw [hv, map_neg]
  have h := hinv v (R v) hv hw
  rw [hv, map_neg, hsym (R v) v] at h
  refine ⟨hinv v v hv hv, ?_⟩
  calc
    B v (R v) = (1 / 2 : ℝ) • (B v (R v) + B v (R v)) := by (module)
    _ = (1 / 2 : ℝ) • (-B v (R v) + B v (R v)) := by rw [h]
    _ = 0 := by rw [neg_add_cancel, smul_zero]

-- Evaluate the projection only on the two summands under consideration.
private theorem read_rotation
    (U : Z →ₗ[ℝ] Z) (f m : Z) (hf : U f = f) (hm : U (U m) = -m)
    (c s : ℝ) :
    let Q := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U);
    let K := U.comp Q;
    f + m - Q (f + m) + c • Q (f + m) + s • K (f + m) =
      f + c • m + s • U m := by
  intro Q K
  have hq : Q (f + m) = m := by
    change (1 / 2 : ℝ) • ((f + m) - U (U (f + m))) = m
    rw [map_add, map_add, hf, hf, hm]
    (module)
  have hk : K (f + m) = U m := congrArg U hq
  rw [hq, hk, add_sub_cancel_right]

private theorem linear_rotation
    (R : X →L[ℝ] X) (T : X →L[ℝ] Y)
    (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z)
    (ht : ∀ x, ι (T (R x)) = U (ι (T x)))
    (p v : X) (hp : R p = p) (hv : R (R v) = -v)
    (c s : ℝ) :
    let Q := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U);
    let K := U.comp Q;
    let y := ι (T (p + v));
    ι (T (p + c • v + s • R v)) = y - Q y + c • Q y + s • K y := by
  intro Q K y
  have hf : U (ι (T p)) = ι (T p) := by rw [← ht, hp]
  have hm : U (U (ι (T v))) = -ι (T v) := by
    rw [← ht, ← ht, hv, map_neg, map_neg]
  have hy : y = ι (T p) + ι (T v) := by
    dsimp only [y]
    rw [map_add, map_add]
  rw [hy]
  exact (show ι (T (p + c • v + s • R v)) =
      ι (T p) + c • ι (T v) + s • U (ι (T v)) by
    simp only [map_add, map_smul, ht]).trans
      (read_rotation U _ _ hf hm c s).symm

private theorem expand_square
    (B : X →L[ℝ] X →L[ℝ] Y) (hsym : ∀ x z, B x z = B z x)
    (p v : X) :
    B (p + v) (p + v) = B p p + B v v + (B p v + B p v) := by
  rw [map_add B p v, _root_.add_apply, map_add, map_add, hsym v p]
  abel

private theorem moving_norm
    (B : X →L[ℝ] X →L[ℝ] Y) (hsym : ∀ x z, B x z = B z x)
    (v w : X) (hdiag : B w w = B v v) (hcross : B v w = 0)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    B (c • v + s • w) (c • v + s • w) = B v v := by
  rw [expand_square B hsym]
  simp only [map_smul, _root_.smul_apply, hdiag, hcross,
    smul_zero, add_zero, smul_smul]
  rw [← add_smul, ← sq, ← sq, hcs, one_smul]

private theorem rotate_square
    (B : X →L[ℝ] X →L[ℝ] Y) (hsym : ∀ x z, B x z = B z x)
    (p v w : X) (hdiag : B w w = B v v) (hcross : B v w = 0)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    B (p + c • v + s • w) (p + c • v + s • w) =
      B p p + B v v + c • (B p v + B p v) + s • (B p w + B p w) := by
  rw [add_assoc p, expand_square B hsym, moving_norm B hsym v w hdiag hcross c s hcs,
    map_add, map_smul, map_smul, smul_add, smul_add]
  abel

private theorem quadratic_rotation
    (R : X →L[ℝ] X) (B : X →L[ℝ] X →L[ℝ] Y)
    (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z)
    (hsym : ∀ x z, B x z = B z x)
    (hb : ∀ x z, ι (B (R x) (R z)) = U (ι (B x z)))
    (p v : X) (hp : R p = p) (hv : R (R v) = -v)
    (hdiag : B (R v) (R v) = B v v) (hcross : B v (R v) = 0)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    let Q := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U);
    let K := U.comp Q;
    let y := ι (B (p + v) (p + v));
    let a := p + c • v + s • R v;
    ι (B a a) = y - Q y + c • Q y + s • K y := by
  intro Q K y a
  let f := ι (B p p) + ι (B v v)
  let m := ι (B p v) + ι (B p v)
  have hf : U f = f := by
    dsimp only [f]
    rw [map_add, ← hb, ← hb, hp, hdiag]
  have hmix : U (ι (B p v)) = ι (B p (R v)) := by
    rw [← hb, hp]
  have hm : U (U m) = -m := by
    have hsq : U (U (ι (B p v))) = -ι (B p v) := by
      rw [hmix, ← hb, hp, hv, map_neg, map_neg]
    dsimp only [m]
    rw [map_add, map_add, hsq]
    abel
  have hy : y = f + m := by
    dsimp only [y, f, m]
    rw [expand_square B hsym]
    simp only [map_add]
  have ha : ι (B a a) = f + c • m + s • U m := by
    dsimp only [a, f, m]
    rw [rotate_square B hsym p v (R v) hdiag hcross c s hcs]
    simp only [map_add, map_smul, hmix]
  rw [hy]
  exact ha.trans (read_rotation U f m hf hm c s).symm

end

theorem surjectivity_on_the_scalar_kernel_rules_out_the_second_harmonic :
∀ (X Y Z : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (R : X →L[ℝ] X) (T : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (Λ : Y →L[ℝ] ℝ) (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
  Function.Injective ι →
  (∀ x, R (R (R (R x))) = x) →
  (∀ x, R (R x) = x → R x = x) →
  T.range = Λ.ker →
  (∀ x z, Λ (B x z) = 0) →
  (∀ x z, B x z = B z x) →
  (∀ x, ι (T (R x)) = U (ι (T x))) →
  (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) →
  let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R);
  let J := R.comp P;
  let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U);
  let K := U.comp Q;
  (∀ y, Λ y = 0 → U (U (ι y)) = ι y → U (ι y) = ι y) ∧
  (∀ x, B (J x) (J x) = B (P x) (P x) ∧ B (P x) (J x) = 0) ∧
  ∀ (x : X) (c s : ℝ), c ^ 2 + s ^ 2 = 1 →
    let a := x - P x + c • P x + s • J x;
    let rot := fun z : Z => z - Q z + c • Q z + s • K z;
    ι (T a) = rot (ι (T x)) ∧ ι (B a a) = rot (ι (B x x)) := by
  intro X Y Z _ _ _ _ _ _ R T B Λ ι U hi hfour hfix hrange hker hsym ht hb
    P J Q K
  have hfixed := lift_fixed R T Λ ι U hi hfour hfix hrange ht
  have hpair := moving_pair R B Λ ι U hi hker hb hfixed
  have hsplit (x : X) : R (R (P x)) = -P x ∧ R (x - P x) = x - P x :=
    split_source R hfour hfix x
  have hdiag (x : X) : B (J x) (J x) = B (P x) (P x) ∧ B (P x) (J x) = 0 :=
    moving_diagonal R B hsym hpair (P x) (hsplit x).1
  refine ⟨hfixed, hdiag, ?_⟩
  intro x c s hcs a rot
  obtain ⟨hv, hp⟩ := hsplit x
  obtain ⟨hd, hz⟩ := hdiag x
  have hsum : x - P x + P x = x := sub_add_cancel _ _
  constructor
  · have h : ι (T a) = rot (ι (T (x - P x + P x))) :=
      linear_rotation R T ι U ht (x - P x) (P x) hp hv c s
    rw [hsum] at h
    exact h
  · have h : ι (B a a) = rot (ι (B (x - P x + P x) (x - P x + P x))) :=
      quadratic_rotation R B ι U hsym hb (x - P x) (P x) hp hv hd hz c s hcs
    rw [hsum] at h
    exact h

private theorem checkedExpected :
  ∀ (X Y Z : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (R : X →L[ℝ] X) (T : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (Λ : Y →L[ℝ] ℝ) (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
  Function.Injective ι →
  (∀ x, R (R (R (R x))) = x) →
  (∀ x, R (R x) = x → R x = x) →
  T.range = Λ.ker →
  (∀ x z, Λ (B x z) = 0) →
  (∀ x z, B x z = B z x) →
  (∀ x, ι (T (R x)) = U (ι (T x))) →
  (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) →
  let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R);
  let J := R.comp P;
  let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U);
  let K := U.comp Q;
  (∀ y, Λ y = 0 → U (U (ι y)) = ι y → U (ι y) = ι y) ∧
  (∀ x, B (J x) (J x) = B (P x) (P x) ∧ B (P x) (J x) = 0) ∧
  ∀ (x : X) (c s : ℝ), c ^ 2 + s ^ 2 = 1 →
    let a := x - P x + c • P x + s • J x;
    let rot := fun z : Z => z - Q z + c • Q z + s • K z;
    ι (T a) = rot (ι (T x)) ∧ ι (B a a) = rot (ι (B x x)) := surjectivity_on_the_scalar_kernel_rules_out_the_second_harmonic.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSurjectivityOnTheScalarKernelRulesOutTheSecondHarmonic
