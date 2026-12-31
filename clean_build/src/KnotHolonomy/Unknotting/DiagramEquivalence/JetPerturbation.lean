import KnotHolonomy.Unknotting.DiagramEquivalence.FinitePerturbation
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Simultaneous finite jets of circle perturbations

The parameter space has 24 complex coefficients per real component. The
explicit Hermite construction below matches four normalized Taylor coefficients
at up to six distinct circle nodes, using existing Lagrange, Taylor, and monic
remainder APIs. The operator iX(d/dX) is proved to compute actual iterated real
angular derivatives. An explicit triangular inverse then yields simultaneous
real and spatial angular jets, as continuous real linear maps on the fixed
coefficient space. No interpolation or genericity conclusion is an input premise.
-/

noncomputable section
open scoped Manifold ContDiff BigOperators
open Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.JetPerturbation

abbrev CoeffJet := Fin 24 → ℂ
abbrev VectorCoeffJet := Fin 3 → CoeffJet
abbrev TaylorData := Fin 4 → ℂ

theorem coeffJet_finrank : Module.finrank ℝ CoeffJet = 48 := by
  simp [CoeffJet, Module.finrank_pi_fintype]

theorem vectorCoeffJet_finrank : Module.finrank ℝ VectorCoeffJet = 144 := by
  simp [VectorCoeffJet, CoeffJet, Module.finrank_pi_fintype]

/-- The order-four local modulus at an actual circle point. -/
def jetModulus (p : Circle) : Polynomial ℂ := (X - C (p : ℂ)) ^ 4

/-- The local degree-three polynomial having the specified normalized Taylor data. -/
def localJet (p : Circle) (v : TaylorData) : Polynomial ℂ := by
  classical
  exact taylor (-(p : ℂ)) (Polynomial.ofFn 4 v)

/-- The fourth power of the existing complex Lagrange basis. -/
def basisPower (S : Finset Circle) (p : Circle) : Polynomial ℂ := by
  classical
  exact (Lagrange.basis S (fun z : Circle => (z : ℂ)) p) ^ 4

/-- Truncated geometric inverse around the value one. -/
def inverseCorrection (S : Finset Circle) (p : Circle) : Polynomial ℂ :=
  1 - (basisPower S p - 1) + (basisPower S p - 1)^2 - (basisPower S p - 1)^3

/-- Keep only the degree-three local remainder before multiplying by the basis power. -/
def localRemainder (S : Finset Circle) (v : Circle → TaylorData) (p : Circle) : Polynomial ℂ :=
  (inverseCorrection S p * localJet p (v p)) %ₘ jetModulus p

def hermiteTerm (S : Finset Circle) (v : Circle → TaylorData) (p : Circle) : Polynomial ℂ :=
  basisPower S p * localRemainder S v p

/-- The concrete Hermite interpolating polynomial. -/
def hermite (S : Finset Circle) (v : Circle → TaylorData) : Polynomial ℂ :=
  ∑ p ∈ S, hermiteTerm S v p

@[simp] theorem jetModulus_monic (p : Circle) : (jetModulus p).Monic :=
  (monic_X_sub_C (p : ℂ)).pow 4

@[simp] theorem jetModulus_natDegree (p : Circle) : (jetModulus p).natDegree = 4 := by
  simp [jetModulus, natDegree_pow]

@[simp] theorem taylor_localJet (p : Circle) (v : TaylorData) :
    taylor (p : ℂ) (localJet p v) = Polynomial.ofFn 4 v := by
  classical
  simp only [localJet, taylor_taylor, add_neg_cancel, taylor_zero]

/-- Root divisibility of the basis at every other actual node. -/
theorem modulus_dvd_basisPower {S : Finset Circle} {p q : Circle}
    (hpq : p ≠ q) (hq : q ∈ S) : jetModulus q ∣ basisPower S p := by
  classical
  apply pow_dvd_pow_of_dvd
  apply Polynomial.dvd_iff_isRoot.mpr
  exact Lagrange.eval_basis_of_ne (v := fun z : Circle => (z : ℂ)) hpq hq

/-- The inverse correction is an actual inverse modulo the order-four local modulus. -/
theorem modulus_dvd_inverse_error {S : Finset Circle} {p : Circle} (hp : p ∈ S) :
    jetModulus p ∣ basisPower S p * inverseCorrection S p - 1 := by
  classical
  have he : (basisPower S p).eval (p : ℂ) = 1 := by
    simp only [basisPower, eval_pow,
      Lagrange.eval_basis_self (fun _ _ _ _ h => Circle.ext h) hp, one_pow]
  have hd : X - C (p : ℂ) ∣ basisPower S p - 1 := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp [Polynomial.IsRoot, he]
  have hpow : jetModulus p ∣ (basisPower S p - 1)^4 := pow_dvd_pow_of_dvd hd 4
  have hid : basisPower S p * inverseCorrection S p - 1 = -(basisPower S p - 1)^4 := by
    unfold inverseCorrection
    ring
  rw [hid]
  exact dvd_neg.mpr hpow

/-- Each own-node term has exactly the desired local jet modulo `(X-p)^4`. -/
theorem modulus_dvd_term_error {S : Finset Circle} (v : Circle → TaylorData)
    {p : Circle} (hp : p ∈ S) :
    jetModulus p ∣ hermiteTerm S v p - localJet p (v p) := by
  have hr : jetModulus p ∣ localRemainder S v p - inverseCorrection S p * localJet p (v p) :=
    dvd_modByMonic_sub _ _
  have h₁ := hr.mul_left (basisPower S p)
  have h₂ := (modulus_dvd_inverse_error hp).mul_right (localJet p (v p))
  convert dvd_add h₁ h₂ using 1
  dsimp only [hermiteTerm]
  ring

/-- Every other term vanishes to order four at the chosen node. -/
theorem modulus_dvd_other_term {S : Finset Circle} (v : Circle → TaylorData)
    {p q : Circle} (hpq : p ≠ q) (hq : q ∈ S) :
    jetModulus q ∣ hermiteTerm S v p :=
  (modulus_dvd_basisPower hpq hq).mul_right _

/-- The actual Hermite polynomial matches all four local Taylor coefficients. -/
theorem modulus_dvd_hermite_error (S : Finset Circle) (v : Circle → TaylorData)
    {p : Circle} (hp : p ∈ S) :
    jetModulus p ∣ hermite S v - localJet p (v p) := by
  classical
  have hs : jetModulus p ∣ ∑ q ∈ S,
      (hermiteTerm S v q - if q = p then localJet p (v p) else 0) := by
    apply Finset.dvd_sum
    intro q hq
    by_cases hqp : q = p
    · subst q
      simpa using modulus_dvd_term_error v hp
    · simpa [hqp] using modulus_dvd_other_term v hqp hp
  simpa [Finset.sum_sub_distrib, hp, hermite] using hs

/-- Divisibility by the local order-four modulus forces equality of the first four Taylor coefficients. -/
theorem taylor_coeff_eq_of_modulus_dvd {p : Circle} {P Q : Polynomial ℂ}
    (h : jetModulus p ∣ P - Q) (k : Fin 4) :
    (taylor (p : ℂ) P).coeff k.val = (taylor (p : ℂ) Q).coeff k.val := by
  have hd : X^4 ∣ taylor (p : ℂ) (P - Q) := Polynomial.X_sub_C_pow_dvd_iff.mp h
  have hc := Polynomial.X_pow_dvd_iff.mp hd k.val k.isLt
  apply sub_eq_zero.mp
  simpa only [map_sub, coeff_sub] using hc

/-- Exact normalized Taylor data of the explicit interpolant. -/
theorem hermite_taylor_coeff (S : Finset Circle) (v : Circle → TaylorData)
    {p : Circle} (hp : p ∈ S) (k : Fin 4) :
    (taylor (p : ℂ) (hermite S v)).coeff k.val = v p k := by
  classical
  rw [taylor_coeff_eq_of_modulus_dvd (modulus_dvd_hermite_error S v hp) k, taylor_localJet]
  exact Polynomial.ofFn_coeff_eq_val_of_lt (v p) k.isLt

theorem localRemainder_natDegree_lt (S : Finset Circle) (v : Circle → TaylorData) (p : Circle) :
    (localRemainder S v p).natDegree < 4 := by
  have hn : jetModulus p ≠ 1 := by
    intro h
    have hh := congrArg Polynomial.natDegree h
    simp at hh
  simpa only [localRemainder, jetModulus_natDegree] using
    Polynomial.natDegree_modByMonic_lt _ (jetModulus_monic p) hn

/-- A term has degree at most four times the other-node count plus three. -/
theorem hermiteTerm_natDegree_lt {S : Finset Circle} (hS : S.card ≤ 6)
    (v : Circle → TaylorData) {p : Circle} (hp : p ∈ S) :
    (hermiteTerm S v p).natDegree < 24 := by
  classical
  have hb : (basisPower S p).natDegree = 4 * (S.card - 1) := by
    rw [basisPower, natDegree_pow,
      Lagrange.natDegree_basis (fun _ _ _ _ h => Circle.ext h) hp]
  have hr := localRemainder_natDegree_lt S v p
  have hd : (hermiteTerm S v p).natDegree ≤
      (basisPower S p).natDegree + (localRemainder S v p).natDegree := natDegree_mul_le
  rw [hb] at hd
  omega

/-- The interpolant fits the fixed 24-complex-coefficient parameter space. -/
theorem hermite_natDegree_lt {S : Finset Circle} (hS : S.card ≤ 6)
    (v : Circle → TaylorData) : (hermite S v).natDegree < 24 := by
  apply Nat.lt_succ_of_le
  exact Polynomial.natDegree_sum_le_of_forall_le S _
    (fun p hp => Nat.le_of_lt_succ (hermiteTerm_natDegree_lt hS v hp))

/-- Fixed coefficient encoding, reusing Mathlib's existing coefficient-vector polynomial map. -/
def polynomial (a : CoeffJet) : Polynomial ℂ := by
  classical
  exact Polynomial.ofFn 24 a

/-- Any simultaneous normalized Taylor jets through order three at at most six nodes
are attained by the fixed finite-dimensional coefficient space. -/
theorem exists_coeffJet_taylor (S : Finset Circle) (hS : S.card ≤ 6)
    (v : Circle → TaylorData) :
    ∃ a : CoeffJet, ∀ p ∈ S, ∀ k : Fin 4,
      (taylor (p : ℂ) (polynomial a)).coeff k.val = v p k := by
  classical
  refine ⟨Polynomial.toFn 24 (hermite S v), ?_⟩
  intro p hp k
  have he : polynomial (Polynomial.toFn 24 (hermite S v)) = hermite S v :=
    Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (hermite_natDegree_lt hS v)
  rw [he]
  exact hermite_taylor_coeff S v hp k

/-- Simultaneous complex Taylor evaluation, expressed through existing polynomial linear maps. -/
def taylorJetLinear (S : Finset Circle) : CoeffJet →ₗ[ℂ] (S → TaylorData) := by
  classical
  exact LinearMap.pi (fun p => (Polynomial.toFn 4).comp
    ((Polynomial.taylor (p.val : ℂ)).comp (Polynomial.ofFn 24)))

/-- Finite-dimensionality supplies continuity of the explicit Taylor jet linear map. -/
def taylorJetCLM (S : Finset Circle) : CoeffJet →L[ℂ] (S → TaylorData) :=
  (taylorJetLinear S).toContinuousLinearMap

/-- The fixed coefficient Taylor-jet map is genuinely surjective at up to six nodes. -/
theorem taylorJetCLM_surjective (S : Finset Circle) (hS : S.card ≤ 6) :
    Function.Surjective (taylorJetCLM S) := by
  classical
  intro v
  let w : Circle → TaylorData := fun p => if hp : p ∈ S then v ⟨p, hp⟩ else 0
  obtain ⟨a, ha⟩ := exists_coeffJet_taylor S hS w
  refine ⟨a, ?_⟩
  ext p k
  simpa [taylorJetCLM, taylorJetLinear, polynomial, Polynomial.toFn, w, p.property] using
    ha p.val p.property k

/-- The formal angular derivative operator `i X d/dX`, as an actual complex linear map. -/
def angularOp : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ where
  toFun P := C Complex.I * X * P.derivative
  map_add' P Q := by simp only [map_add, mul_add]
  map_smul' c P := by
    simp only [RingHom.id_apply, smul_eq_C_mul, derivative_mul, derivative_C, zero_mul, zero_add]
    ring

@[simp] theorem angularOp_apply (P : Polynomial ℂ) :
    angularOp P = C Complex.I * X * P.derivative := rfl

/-- Iterated formal angular differentiation remains complex linear. -/
def angularIter (n : ℕ) : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ := angularOp ^ n

@[simp] theorem angularIter_zero (P : Polynomial ℂ) : angularIter 0 P = P := rfl

theorem angularIter_succ (n : ℕ) (P : Polynomial ℂ) :
    angularIter (n + 1) P = angularOp (angularIter n P) := by
  simp only [angularIter, pow_succ', Module.End.mul_apply]

/-- The real-valued actual angular curve of an ordinary complex polynomial. -/
def realCurve (P : Polynomial ℂ) (p : Circle) (t : ℝ) : ℝ :=
  (P.eval ((p : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).re

/-- Formal angular differentiation computes the genuine real derivative. -/
theorem hasDerivAt_realCurve (P : Polynomial ℂ) (p : Circle) (t : ℝ) :
    HasDerivAt (realCurve P p) (realCurve (angularOp P) p t) t := by
  have he : HasDerivAt (fun w : ℂ => (p : ℂ) * Complex.exp (w * Complex.I))
      ((p : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I) (t : ℂ) := by
    convert! (((hasDerivAt_id (t : ℂ)).mul_const Complex.I).cexp.const_mul (p : ℂ)) using 1
    simp only [one_mul, id_eq]
    ring
  have hd := (P.hasDerivAt ((p : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).comp (t : ℂ) he
  have hc : HasDerivAt (fun w : ℂ => P.eval ((p : ℂ) * Complex.exp (w * Complex.I)))
      ((angularOp P).eval ((p : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) (t : ℂ) := by
    convert! hd using 1
    simp only [angularOp_apply, eval_mul, eval_C, eval_X]
    ring
  simpa only [realCurve] using! hc.real_of_complex

/-- All iterated real derivatives agree with powers of `i X d/dX`. -/
theorem iteratedDeriv_realCurve (n : ℕ) (P : Polynomial ℂ) (p : Circle) :
    iteratedDeriv n (realCurve P p) = realCurve (angularIter n P) p := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, angularIter_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, angularIter_succ]
    exact funext (fun t => (hasDerivAt_realCurve (angularIter n P) p t).deriv)

/-- The scalar perturbation represented by the fixed coefficient vector. -/
def eval (a : CoeffJet) (p : Circle) : ℝ := ((polynomial a).eval (p : ℂ)).re

/-- The formal jet is the actual order-n derivative of the local circle curve. -/
theorem iteratedDeriv_eval_angular (a : CoeffJet) (p : Circle) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => eval a (p * Circle.exp t)) 0 =
      ((angularIter n (polynomial a)).eval (p : ℂ)).re := by
  have he : (fun t : ℝ => eval a (p * Circle.exp t)) = realCurve (polynomial a) p := by
    funext t
    simp only [eval, realCurve, Circle.coe_mul, Circle.coe_exp]
  rw [he, iteratedDeriv_realCurve]
  simp [realCurve]

/-- Angular differentiation reduces order of vanishing by at most one. -/
theorem pow_dvd_angularIter {P Q : Polynomial ℂ} (h : Q^4 ∣ P) (n : ℕ) :
    Q^(4 - n) ∣ angularIter n P := by
  induction n with
  | zero => simpa only [Nat.sub_zero, angularIter_zero] using h
  | succ n ih =>
    rw [Nat.sub_succ, angularIter_succ, angularOp_apply]
    exact (Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd ih).mul_left _

/-- Local order-four congruence preserves the actual formal angular jets of orders zero through three. -/
theorem angularIter_eval_eq_of_modulus_dvd {p : Circle} {P Q : Polynomial ℂ}
    (h : jetModulus p ∣ P - Q) (k : Fin 4) :
    (angularIter k.val P).eval (p : ℂ) = (angularIter k.val Q).eval (p : ℂ) := by
  have hd : (X - C (p : ℂ))^(4 - k.val) ∣ angularIter k.val (P - Q) :=
    pow_dvd_angularIter h k.val
  have hr : X - C (p : ℂ) ∣ angularIter k.val (P - Q) :=
    (dvd_pow_self _ (by omega)).trans hd
  have he := Polynomial.dvd_iff_isRoot.mp hr
  apply sub_eq_zero.mp
  simpa only [Polynomial.IsRoot, map_sub, eval_sub] using he

/-- The four normalized Taylor coefficients as an ordinary centered cubic. -/
theorem localJet_eq_four (p : Circle) (v : TaylorData) :
    localJet p v = C (v 0) + C (v 1) * (X - C (p : ℂ)) +
      C (v 2) * (X - C (p : ℂ))^2 + C (v 3) * (X - C (p : ℂ))^3 := by
  classical
  simp [localJet, Polynomial.ofFn_eq_sum_monomial, taylor_monomial,
    Fin.sum_univ_succ, sub_eq_add_neg]
  ring

/-- The actual complex angular jets expressed in normalized Taylor coefficients. -/
def angularOfTaylor (p : Circle) (v : TaylorData) : Fin 4 → ℂ :=
  ![v 0,
    Complex.I * (p : ℂ) * v 1,
    -(p : ℂ) * v 1 - 2 * (p : ℂ)^2 * v 2,
    -Complex.I * (p : ℂ) * v 1 - 6 * Complex.I * (p : ℂ)^2 * v 2 -
      6 * Complex.I * (p : ℂ)^3 * v 3]

/-- The triangular angular formulas are derived from the actual polynomial operator. -/
theorem angularIter_localJet (p : Circle) (v : TaylorData) (k : Fin 4) :
    (angularIter k.val (localJet p v)).eval (p : ℂ) = angularOfTaylor p v k := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  fin_cases k <;>
    simp [angularIter_succ, angularOp_apply, localJet_eq_four, angularOfTaylor,
      derivative_mul, derivative_pow] <;> ring_nf <;> simp [Complex.I_sq, hI3] <;> ring

/-- Explicit inverse of the triangular Taylor-to-angular conversion; all denominators are nonzero. -/
def taylorOfAngular (p : Circle) (w : Fin 4 → ℂ) : TaylorData :=
  let b := w 1 / (Complex.I * (p : ℂ))
  let c := (-w 2 - (p : ℂ) * b) / (2 * (p : ℂ)^2)
  let d := (-w 3 - Complex.I * (p : ℂ) * b - 6 * Complex.I * (p : ℂ)^2 * c) /
    (6 * Complex.I * (p : ℂ)^3)
  ![w 0, b, c, d]

@[simp] theorem angularOfTaylor_taylorOfAngular (p : Circle) (w : Fin 4 → ℂ) :
    angularOfTaylor p (taylorOfAngular p w) = w := by
  funext k
  fin_cases k <;> simp [angularOfTaylor, taylorOfAngular]
  all_goals field_simp [p.coe_ne_zero, Complex.I_ne_zero] <;> ring

/-- Simultaneous formal angular evaluation through order three, linear in the fixed coefficients. -/
def angularJetLinear (S : Finset Circle) : CoeffJet →ₗ[ℂ] (S → Fin 4 → ℂ) := by
  classical
  exact LinearMap.pi (fun p => LinearMap.pi (fun k => (Polynomial.leval (p.val : ℂ)).comp
    ((angularIter k.val).comp (Polynomial.ofFn 24))))

def angularJetCLM (S : Finset Circle) : CoeffJet →L[ℂ] (S → Fin 4 → ℂ) :=
  (angularJetLinear S).toContinuousLinearMap

/-- Arbitrary simultaneous angular jets, including all mixed node/order choices, are attained. -/
theorem angularJetCLM_surjective (S : Finset Circle) (hS : S.card ≤ 6) :
    Function.Surjective (angularJetCLM S) := by
  classical
  intro w
  let v : Circle → TaylorData := fun p =>
    if hp : p ∈ S then taylorOfAngular p (w ⟨p, hp⟩) else 0
  let P := hermite S v
  let a : CoeffJet := Polynomial.toFn 24 P
  have he : polynomial a = P :=
    Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (hermite_natDegree_lt hS v)
  refine ⟨a, ?_⟩
  ext p k
  change (angularIter k.val (polynomial a)).eval (p.val : ℂ) = w p k
  rw [he, angularIter_eval_eq_of_modulus_dvd (modulus_dvd_hermite_error S v p.property) k,
    angularIter_localJet]
  simp only [v, dite_eq_left p.property, angularOfTaylor_taylorOfAngular]

/-- A single actual real angular jet evaluation as an explicit continuous real linear map. -/
def pointRealJetCLM (p : Circle) (k : Fin 4) : CoeffJet →L[ℝ] ℝ := by
  classical
  let L : CoeffJet →ₗ[ℂ] ℂ := (Polynomial.leval (p : ℂ)).comp
    ((angularIter k.val).comp (Polynomial.ofFn 24))
  exact Complex.reCLM.comp (L.toContinuousLinearMap.restrictScalars ℝ)

/-- This CLM computes the genuine iterated derivative, not just a formal jet label. -/
theorem pointRealJetCLM_apply (p : Circle) (k : Fin 4) (a : CoeffJet) :
    pointRealJetCLM p k a = iteratedDeriv k.val (fun t : ℝ => eval a (p * Circle.exp t)) 0 := by
  rw [iteratedDeriv_eval_angular]
  rfl

/-- All real node/order jet evaluations simultaneously, linear in the fixed parameters. -/
def realAngularJetCLM (S : Finset Circle) : CoeffJet →L[ℝ] (S → Fin 4 → ℝ) :=
  ContinuousLinearMap.pi (fun p => ContinuousLinearMap.pi (fun k => pointRealJetCLM p.val k))

theorem realAngularJetCLM_apply (S : Finset Circle) (a : CoeffJet) (p : S) (k : Fin 4) :
    realAngularJetCLM S a p k =
      iteratedDeriv k.val (fun t : ℝ => eval a (p.val * Circle.exp t)) 0 :=
  pointRealJetCLM_apply p.val k a

/-- Actual real angular jets of orders zero through three at up to six nodes are jointly surjective. -/
theorem realAngularJetCLM_surjective (S : Finset Circle) (hS : S.card ≤ 6) :
    Function.Surjective (realAngularJetCLM S) := by
  intro v
  obtain ⟨a, ha⟩ := angularJetCLM_surjective S hS (fun p k => (v p k : ℂ))
  refine ⟨a, ?_⟩
  ext p k
  change ((angularJetCLM S a) p k).re = v p k
  rw [ha]
  rfl

/-- Explicit simultaneous prescription of every actual scalar angular derivative of order at most three. -/
theorem exists_coeffJet_angular (S : Finset Circle) (hS : S.card ≤ 6)
    (v : Circle → Fin 4 → ℝ) :
    ∃ a : CoeffJet, ∀ p ∈ S, ∀ k : Fin 4,
      iteratedDeriv k.val (fun t : ℝ => eval a (p * Circle.exp t)) 0 = v p k := by
  obtain ⟨a, ha⟩ := realAngularJetCLM_surjective S hS (fun p k => v p.val k)
  refine ⟨a, fun p hp k => ?_⟩
  have he := congrFun (congrFun ha ⟨p, hp⟩) k
  simpa only [realAngularJetCLM_apply] using he

/-- The actual spatial perturbation represented by 144 real coefficients. -/
def vectorEval (a : VectorCoeffJet) (p : Circle) : Fin 3 → ℝ := fun i => eval (a i) p

/-- The vector-valued iterated derivative is computed by the same angular operator on each coordinate. -/
theorem iteratedDeriv_vectorCurve (P : Fin 3 → Polynomial ℂ) (p : Circle) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => fun i : Fin 3 => realCurve (P i) p t) =
      (fun t : ℝ => fun i : Fin 3 => realCurve (angularIter n (P i)) p t) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, angularIter_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    simp only [angularIter_succ]
    exact (hasDerivAt_pi.mpr (fun i => hasDerivAt_realCurve (angularIter n (P i)) p t)).deriv

theorem iteratedDeriv_vectorEval_angular (a : VectorCoeffJet) (p : Circle) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => vectorEval a (p * Circle.exp t)) 0 =
      (fun i : Fin 3 => ((angularIter n (polynomial (a i))).eval (p : ℂ)).re) := by
  have he : (fun t : ℝ => vectorEval a (p * Circle.exp t)) =
      (fun t : ℝ => fun i : Fin 3 => realCurve (polynomial (a i)) p t) := by
    funext t i
    simp only [vectorEval, eval, realCurve, Circle.coe_mul, Circle.coe_exp]
  rw [he, iteratedDeriv_vectorCurve]
  simp [realCurve]

/-- Actual spatial jets at all nodes and orders as a continuous real linear map. -/
def vectorAngularJetCLM (S : Finset Circle) :
    VectorCoeffJet →L[ℝ] (S → Fin 4 → Fin 3 → ℝ) :=
  ContinuousLinearMap.pi (fun p => ContinuousLinearMap.pi (fun k =>
    ContinuousLinearMap.pi (fun i => (pointRealJetCLM p.val k).comp (ContinuousLinearMap.proj i))))

/-- The vector jet CLM is the literal iterated real derivative of the spatial angular curve. -/
theorem vectorAngularJetCLM_apply (S : Finset Circle) (a : VectorCoeffJet) (p : S) (k : Fin 4) :
    vectorAngularJetCLM S a p k =
      iteratedDeriv k.val (fun t : ℝ => vectorEval a (p.val * Circle.exp t)) 0 := by
  rw [iteratedDeriv_vectorEval_angular]
  rfl

/-- All spatial mixed node/order jets are independently prescribable at up to six distinct nodes. -/
theorem vectorAngularJetCLM_surjective (S : Finset Circle) (hS : S.card ≤ 6) :
    Function.Surjective (vectorAngularJetCLM S) := by
  intro v
  choose a ha using fun i : Fin 3 => realAngularJetCLM_surjective S hS (fun p k => v p k i)
  refine ⟨a, ?_⟩
  ext p k i
  exact congrFun (congrFun (ha i) p) k

/-- The exact actual R³ jet prescription theorem for fixed finite-dimensional perturbations. -/
theorem exists_vectorCoeffJet_angular (S : Finset Circle) (hS : S.card ≤ 6)
    (v : Circle → Fin 4 → Fin 3 → ℝ) :
    ∃ a : VectorCoeffJet, ∀ p ∈ S, ∀ k : Fin 4,
      iteratedDeriv k.val (fun t : ℝ => vectorEval a (p * Circle.exp t)) 0 = v p k := by
  obtain ⟨a, ha⟩ := vectorAngularJetCLM_surjective S hS (fun p k => v p.val k)
  refine ⟨a, fun p hp k => ?_⟩
  have he := congrFun (congrFun ha ⟨p, hp⟩) k
  simpa only [vectorAngularJetCLM_apply] using he

/-- Polynomial evaluation is jointly smooth in coefficients and the actual circle point. -/
theorem eval_contMDiff :
    ContMDiff (𝓘(ℝ, CoeffJet).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : CoeffJet × Circle => eval q.1 q.2) := by
  classical
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  have he (a : CoeffJet) (p : Circle) :
      eval a p = (∑ i : Fin 24, a i * (p : ℂ)^i.val).re := by
    simp [eval, polynomial, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
  have hc : ContDiff ℝ ∞ (fun q : CoeffJet × ℂ => ∑ i : Fin 24, q.1 i * q.2^i.val) := by
    apply ContDiff.sum
    intro i hi
    exact ((ContinuousLinearMap.proj i : CoeffJet →L[ℝ] ℂ).contDiff.comp contDiff_fst).mul
      (contDiff_snd.pow i.val)
  have hp : ContMDiff (𝓘(ℝ, CoeffJet).prod (𝓡 1)) 𝓘(ℝ, CoeffJet × ℂ) ∞
      (fun q : CoeffJet × Circle => (q.1, (q.2 : ℂ))) :=
    contMDiff_fst.prodMk_space ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_snd)
  simpa only [he, Function.comp_def, Complex.reCLM_apply] using!
    (Complex.reCLM.contDiff.comp hc).contMDiff.comp hp

theorem vectorEval_contMDiff :
    ContMDiff (𝓘(ℝ, VectorCoeffJet).prod (𝓡 1)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun q : VectorCoeffJet × Circle => vectorEval q.1 q.2) := by
  apply contMDiff_pi_space.mpr
  intro i
  have hp : ContMDiff (𝓘(ℝ, VectorCoeffJet).prod (𝓡 1))
      (𝓘(ℝ, CoeffJet).prod (𝓡 1)) ∞ (fun q : VectorCoeffJet × Circle => (q.1 i, q.2)) :=
    ((ContinuousLinearMap.proj i : VectorCoeffJet →L[ℝ] CoeffJet).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd
  have hh := eval_contMDiff.comp hp
  simpa only [Function.comp_def, vectorEval] using hh

/-- Ordered-node real spatial jet evaluation, with no set-to-index conversion hidden in the API. -/
def indexedVectorAngularJetCLM {n : ℕ} (nodes : Fin n → Circle) :
    VectorCoeffJet →L[ℝ] (Fin n → Fin 4 → Fin 3 → ℝ) :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.pi (fun k =>
    ContinuousLinearMap.pi (fun i => (pointRealJetCLM (nodes j) k).comp (ContinuousLinearMap.proj i))))

theorem indexedVectorAngularJetCLM_apply {n : ℕ} (nodes : Fin n → Circle)
    (a : VectorCoeffJet) (j : Fin n) (k : Fin 4) :
    indexedVectorAngularJetCLM nodes a j k =
      iteratedDeriv k.val (fun t : ℝ => vectorEval a (nodes j * Circle.exp t)) 0 := by
  rw [iteratedDeriv_vectorEval_angular]
  rfl

/-- For any at most six distinct ordered nodes, every spatial jet order zero through three
can be prescribed simultaneously by one fixed 144-real-dimensional perturbation. -/
theorem indexedVectorAngularJetCLM_surjective {n : ℕ} (nodes : Fin n → Circle)
    (hn : n ≤ 6) (hi : Function.Injective nodes) :
    Function.Surjective (indexedVectorAngularJetCLM nodes) := by
  classical
  intro v
  let S := Finset.univ.image nodes
  have hS : S.card ≤ 6 := (Finset.card_image_le).trans (by simpa using hn)
  obtain ⟨a, ha⟩ := exists_vectorCoeffJet_angular S hS
    (Function.extend nodes v (fun _ => 0))
  refine ⟨a, ?_⟩
  ext j k i
  have he := ha (nodes j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) k
  rw [hi.extend_apply v (fun _ => 0) j] at he
  exact congrFun ((indexedVectorAngularJetCLM_apply nodes a j k).trans he) i

end KnotHolonomy.Unknotting.DiagramEquivalence.JetPerturbation



