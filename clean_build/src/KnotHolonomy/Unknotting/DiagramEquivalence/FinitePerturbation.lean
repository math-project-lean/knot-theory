import KnotHolonomy.Unknotting.DiagramEquivalence.HeightInterpolation
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-!
# A finite-dimensional space of smooth circle perturbations

Four complex coefficients give an eight-dimensional real space of real-valued
circle functions. Complex Lagrange interpolation proves surjectivity of values
at any at most four distinct nodes. A separate explicit degree-one coefficient
controls the actual angular derivative at every circle point. Three independent
copies give actual perturbations of three-dimensional space curves.

These are finite-dimensional algebraic and differential facts. No genericity,
transversality, generic projection, or Sard conclusion is assumed or inferred.
-/

noncomputable section
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.FinitePerturbation

abbrev Coeff := Fin 4 → ℂ
abbrev Space := Fin 3 → ℝ
abbrev VectorCoeff := Fin 3 → Coeff

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

/-- Complex coefficient parameters are finite-dimensional over the reals. -/
theorem coeff_finrank : Module.finrank ℝ Coeff = 8 := by
  simp [Coeff, Module.finrank_pi_fintype]

/-- Three independent real perturbation components have 24 real parameters. -/
theorem vectorCoeff_finrank : Module.finrank ℝ VectorCoeff = 24 := by
  simp [VectorCoeff, Coeff, Module.finrank_pi_fintype]

/-- Real part of a complex linear weighted coefficient evaluation, as a real CLM. -/
def weightedEvalCLM (w : Fin 4 → ℂ) : Coeff →L[ℝ] ℝ :=
  Complex.reCLM.comp
    ((∑ i : Fin 4, (ContinuousLinearMap.proj i : Coeff →L[ℂ] ℂ).smulRight (w i)).restrictScalars ℝ)

@[simp] theorem weightedEvalCLM_apply (w : Fin 4 → ℂ) (a : Coeff) :
    weightedEvalCLM w a = (∑ i : Fin 4, a i * w i).re := by
  simp [weightedEvalCLM, smul_eq_mul]

/-- Evaluation at a circle point is an explicit continuous real linear map. -/
def evalCLM (z : Circle) : Coeff →L[ℝ] ℝ :=
  weightedEvalCLM (fun i => (z : ℂ) ^ i.val)

/-- The scalar perturbation represented by four complex coefficients. -/
def eval (a : Coeff) (z : Circle) : ℝ := evalCLM z a

@[simp] theorem eval_eq_sum (a : Coeff) (z : Circle) :
    eval a z = (∑ i : Fin 4, a i * (z : ℂ) ^ i.val).re :=
  weightedEvalCLM_apply _ _

/-- The actual perturbation is jointly smooth in its real parameters and circle point. -/
theorem eval_contMDiff :
    ContMDiff (𝓘(ℝ, Coeff).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : Coeff × Circle => eval p.1 p.2) := by
  have hc : ContDiff ℝ ∞
      (fun p : Coeff × ℂ => ∑ i : Fin 4, p.1 i * p.2 ^ i.val) := by
    apply ContDiff.sum
    intro i hi
    exact ((ContinuousLinearMap.proj i : Coeff →L[ℝ] ℂ).contDiff.comp contDiff_fst).mul
      (contDiff_snd.pow i.val)
  have hp : ContMDiff (𝓘(ℝ, Coeff).prod (𝓡 1)) 𝓘(ℝ, Coeff × ℂ) ∞
      (fun p : Coeff × Circle => (p.1, (p.2 : ℂ))) :=
    contMDiff_fst.prodMk_space
      ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_snd)
  simpa only [Function.comp_def, Complex.reCLM_apply, eval_eq_sum] using!
    (Complex.reCLM.contDiff.comp hc).contMDiff.comp hp

theorem eval_slice_contMDiff (a : Coeff) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z : Circle => eval a z) := by
  have hp : ContMDiff (𝓡 1) (𝓘(ℝ, Coeff).prod (𝓡 1)) ∞
      (fun z : Circle => (a, z)) := contMDiff_const.prodMk contMDiff_id
  have hh := eval_contMDiff.comp hp
  simpa only [Function.comp_def, eval_eq_sum] using hh
/-- Reuse Mathlib's conversion from a vector of coefficients to a polynomial. -/
def polynomial (a : Coeff) : Polynomial ℂ := by
  classical
  exact Polynomial.ofFn 4 a

theorem eval_eq_polynomial (a : Coeff) (z : Circle) :
    eval a z = ((polynomial a).eval (z : ℂ)).re := by
  classical
  simp [eval_eq_sum, polynomial, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]

/-- Bounded-degree coefficient reconstruction is Mathlib's existing `ofFn/toFn` result. -/
theorem polynomial_toFn {P : Polynomial ℂ} (hP : P.natDegree < 4) :
    polynomial (Polynomial.toFn 4 P) = P := by
  classical
  exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hP

/-- Arbitrary real values at at most four distinct circle points are attained. -/
theorem exists_coeff_interpolate (S : Finset Circle) (hS : S.card ≤ 4)
    (v : Circle → ℝ) : ∃ a : Coeff, ∀ z ∈ S, eval a z = v z := by
  classical
  let P := Lagrange.interpolate S (fun z : Circle => (z : ℂ)) (fun z => (v z : ℂ))
  have hdeg : P.natDegree < 4 := by
    by_cases hP : P = 0
    · simp [hP]
    · apply (Polynomial.natDegree_lt_iff_degree_lt hP).mpr
      apply lt_of_lt_of_le (Lagrange.degree_interpolate_lt
        (fun z => (v z : ℂ)) (fun _ _ _ _ h => Circle.ext h))
      exact_mod_cast hS
  refine ⟨Polynomial.toFn 4 P, fun z hz => ?_⟩
  rw [eval_eq_polynomial, polynomial_toFn hdeg]
  change (P.eval (z : ℂ)).re = v z
  rw [Lagrange.eval_interpolate_at_node (fun z => (v z : ℂ))
    (fun _ _ _ _ h => Circle.ext h) hz]
  rfl

/-- Simultaneous finite-node evaluation is a continuous real linear map. -/
def nodeEvalCLM (S : Finset Circle) : Coeff →L[ℝ] (S → ℝ) :=
  ContinuousLinearMap.pi (fun z => evalCLM z.val)

/-- The actual linear evaluation map onto all node values is surjective. -/
theorem nodeEvalCLM_surjective (S : Finset Circle) (hS : S.card ≤ 4) :
    Function.Surjective (nodeEvalCLM S) := by
  classical
  intro v
  let w : Circle → ℝ := fun z => if hz : z ∈ S then v ⟨z, hz⟩ else 0
  obtain ⟨a, ha⟩ := exists_coeff_interpolate S hS w
  refine ⟨a, ?_⟩
  funext z
  simpa [nodeEvalCLM, eval, w, z.property] using ha z.val z.property

/-- The angular derivative is also an explicit continuous real linear map. -/
def angularDerivativeCLM (z : Circle) : Coeff →L[ℝ] ℝ :=
  weightedEvalCLM (fun i => (i.val : ℂ) * Complex.I * (z : ℂ) ^ i.val)

/-- An actual derivative of the angular circle curve, for use in the polynomial proof. -/
private theorem hasDerivAt_circle_mul_exp (z : Circle) :
    HasDerivAt (fun t : ℝ => ((z * Circle.exp t : Circle) : ℂ))
      ((z : ℂ) * Complex.I) 0 := by
  have hr : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using! (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  simpa [Circle.coe_mul, Circle.coe_exp] using ((hr.mul_const Complex.I).cexp.const_mul (z : ℂ))

/-- The coefficient-linear angular derivative equals the actual derivative. -/
theorem hasDerivAt_eval_angular (a : Coeff) (z : Circle) :
    HasDerivAt (fun t : ℝ => eval a (z * Circle.exp t)) (angularDerivativeCLM z a) 0 := by
  have hterm (i : Fin 4) : HasDerivAt
      (fun t : ℝ => a i * ((z * Circle.exp t : Circle) : ℂ) ^ i.val)
      (a i * ((i.val : ℂ) * Complex.I * (z : ℂ) ^ i.val)) 0 := by
    convert! ((hasDerivAt_circle_mul_exp z).pow i.val).const_mul (a i) using 1
    fin_cases i <;> simp <;> ring_nf <;> simp
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hs
  simpa only [eval_eq_sum, angularDerivativeCLM, weightedEvalCLM_apply,
    Function.comp_def, Complex.reCLM_apply] using! hr

@[simp] theorem deriv_eval_angular (a : Coeff) (z : Circle) :
    deriv (fun t : ℝ => eval a (z * Circle.exp t)) 0 = angularDerivativeCLM z a :=
  (hasDerivAt_eval_angular a z).deriv

/-- A degree-one explicit right inverse for angular derivative evaluation. -/
def angularCoefficient (z : Circle) (r : ℝ) : Coeff :=
  Pi.single 1 ((r : ℂ) / (Complex.I * (z : ℂ)))

@[simp] theorem angularDerivative_angularCoefficient (z : Circle) (r : ℝ) :
    angularDerivativeCLM z (angularCoefficient z r) = r := by
  simp [angularDerivativeCLM, angularCoefficient, Fin.sum_univ_succ,
    div_mul_cancel₀ _ (mul_ne_zero Complex.I_ne_zero z.coe_ne_zero)]

/-- Actual angular derivatives can take every real value at every circle point. -/
theorem angularDerivativeCLM_surjective (z : Circle) :
    Function.Surjective (angularDerivativeCLM z) :=
  fun r => ⟨angularCoefficient z r, angularDerivative_angularCoefficient z r⟩

/-- Coordinatewise real three-dimensional perturbation evaluation. -/
def vectorEval (a : VectorCoeff) (z : Circle) : Space := fun i => eval (a i) z

/-- Three-dimensional evaluation is an explicit continuous real linear map. -/
def vectorEvalCLM (z : Circle) : VectorCoeff →L[ℝ] Space :=
  ContinuousLinearMap.pi (fun i => (evalCLM z).comp (ContinuousLinearMap.proj i))

@[simp] theorem vectorEvalCLM_apply (z : Circle) (a : VectorCoeff) :
    vectorEvalCLM z a = vectorEval a z := rfl

/-- The finite-dimensional three-dimensional perturbation family is jointly smooth. -/
theorem vectorEval_contMDiff :
    ContMDiff (𝓘(ℝ, VectorCoeff).prod (𝓡 1)) 𝓘(ℝ, Space) ∞
      (fun p : VectorCoeff × Circle => vectorEval p.1 p.2) := by
  apply contMDiff_pi_space.mpr
  intro i
  have hp : ContMDiff (𝓘(ℝ, VectorCoeff).prod (𝓡 1))
      (𝓘(ℝ, Coeff).prod (𝓡 1)) ∞
      (fun p : VectorCoeff × Circle => (p.1 i, p.2)) :=
    ((ContinuousLinearMap.proj i : VectorCoeff →L[ℝ] Coeff).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd
  have hh := eval_contMDiff.comp hp
  simpa only [Function.comp_def, vectorEval, eval_eq_sum] using hh
/-- All three components can be prescribed independently at up to four nodes. -/
theorem exists_vectorCoeff_interpolate (S : Finset Circle) (hS : S.card ≤ 4)
    (v : Circle → Space) : ∃ a : VectorCoeff, ∀ z ∈ S, vectorEval a z = v z := by
  classical
  choose a ha using fun i : Fin 3 => exists_coeff_interpolate S hS (fun z => v z i)
  refine ⟨a, fun z hz => ?_⟩
  funext i
  exact ha i z hz

/-- The actual angular derivative of the spatial perturbation, coefficient-linear. -/
def vectorAngularDerivativeCLM (z : Circle) : VectorCoeff →L[ℝ] Space :=
  ContinuousLinearMap.pi (fun i => (angularDerivativeCLM z).comp (ContinuousLinearMap.proj i))

/-- The spatial derivative CLM computes the actual angular derivative. -/
theorem hasDerivAt_vectorEval_angular (a : VectorCoeff) (z : Circle) :
    HasDerivAt (fun t : ℝ => vectorEval a (z * Circle.exp t))
      (vectorAngularDerivativeCLM z a) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  exact hasDerivAt_eval_angular (a i) z

/-- Arbitrary spatial angular velocities are attained by the coefficient parameters. -/
theorem vectorAngularDerivativeCLM_surjective (z : Circle) :
    Function.Surjective (vectorAngularDerivativeCLM z) := by
  intro v
  refine ⟨fun i => angularCoefficient z (v i), ?_⟩
  funext i
  exact angularDerivative_angularCoefficient z (v i)

/-- Evaluation at a fixed ordered list of nodes, as a real CLM. -/
def indexedEvalCLM {n : ℕ} (nodes : Fin n → Circle) : Coeff →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun i => evalCLM (nodes i))

/-- Distinct indexed nodes have independently prescribable scalar values. -/
theorem indexedEvalCLM_surjective {n : ℕ} (nodes : Fin n → Circle)
    (hn : n ≤ 4) (hi : Function.Injective nodes) :
    Function.Surjective (indexedEvalCLM nodes) := by
  classical
  intro v
  let S := Finset.univ.image nodes
  have hS : S.card ≤ 4 := (Finset.card_image_le).trans (by simpa using hn)
  obtain ⟨a, ha⟩ := exists_coeff_interpolate S hS
    (Function.extend nodes v (fun _ => 0))
  refine ⟨a, ?_⟩
  funext i
  change eval a (nodes i) = v i
  rw [ha _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)]
  exact hi.extend_apply v (fun _ => 0) i

/-- A scalar difference at two distinct points has arbitrary coefficient variation. -/
def pairDifferenceCLM (x y : Circle) : Coeff →L[ℝ] ℝ := evalCLM x - evalCLM y

theorem pairDifferenceCLM_surjective {x y : Circle} (hxy : x ≠ y) :
    Function.Surjective (pairDifferenceCLM x y) := by
  have hi : Function.Injective (![x, y] : Fin 2 → Circle) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  intro r
  obtain ⟨a, ha⟩ := indexedEvalCLM_surjective ![x, y] (by decide) hi ![r, 0]
  have hx : eval a x = r := congrFun ha 0
  have hy : eval a y = 0 := congrFun ha 1
  refine ⟨a, ?_⟩
  change eval a x - eval a y = r
  rw [hx, hy, sub_zero]

/-- Indexed spatial values are an explicit continuous real linear map. -/
def indexedVectorEvalCLM {n : ℕ} (nodes : Fin n → Circle) :
    VectorCoeff →L[ℝ] (Fin n → Space) :=
  ContinuousLinearMap.pi (fun i => vectorEvalCLM (nodes i))

/-- Distinct indexed nodes have independently prescribable spatial values. -/
theorem indexedVectorEvalCLM_surjective {n : ℕ} (nodes : Fin n → Circle)
    (hn : n ≤ 4) (hi : Function.Injective nodes) :
    Function.Surjective (indexedVectorEvalCLM nodes) := by
  intro v
  choose a ha using fun j : Fin 3 =>
    indexedEvalCLM_surjective nodes hn hi (fun i => v i j)
  refine ⟨a, ?_⟩
  ext i j
  exact congrFun (ha j) i

/-- Actual spatial pair difference as a coefficient-linear map. -/
def vectorPairDifferenceCLM (x y : Circle) : VectorCoeff →L[ℝ] Space :=
  vectorEvalCLM x - vectorEvalCLM y

theorem vectorPairDifferenceCLM_surjective {x y : Circle} (hxy : x ≠ y) :
    Function.Surjective (vectorPairDifferenceCLM x y) := by
  have hi : Function.Injective (![x, y] : Fin 2 → Circle) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  intro v
  obtain ⟨a, ha⟩ := indexedVectorEvalCLM_surjective ![x, y] (by decide) hi ![v, 0]
  have hx : vectorEval a x = v := congrFun ha 0
  have hy : vectorEval a y = 0 := congrFun ha 1
  refine ⟨a, ?_⟩
  change vectorEval a x - vectorEval a y = v
  rw [hx, hy, sub_zero]

/-- Two spatial differences sharing one point, detecting a potential triple point. -/
def tripleDifferenceCLM (nodes : Fin 3 → Circle) : VectorCoeff →L[ℝ] (Space × Space) :=
  (vectorEvalCLM (nodes 0) - vectorEvalCLM (nodes 1)).prod
    (vectorEvalCLM (nodes 0) - vectorEvalCLM (nodes 2))

theorem tripleDifferenceCLM_surjective (nodes : Fin 3 → Circle)
    (hi : Function.Injective nodes) : Function.Surjective (tripleDifferenceCLM nodes) := by
  intro v
  obtain ⟨a, ha⟩ := indexedVectorEvalCLM_surjective nodes (by decide) hi ![0, -v.1, -v.2]
  have h0 : vectorEval a (nodes 0) = 0 := congrFun ha 0
  have h1 : vectorEval a (nodes 1) = -v.1 := congrFun ha 1
  have h2 : vectorEval a (nodes 2) = -v.2 := congrFun ha 2
  refine ⟨a, ?_⟩
  change (vectorEval a (nodes 0) - vectorEval a (nodes 1),
    vectorEval a (nodes 0) - vectorEval a (nodes 2)) = v
  simp [h0, h1, h2]

/-- Two spatial pair differences involving four distinct source points. -/
def doublePairDifferenceCLM (nodes : Fin 4 → Circle) :
    VectorCoeff →L[ℝ] (Space × Space) :=
  (vectorEvalCLM (nodes 0) - vectorEvalCLM (nodes 1)).prod
    (vectorEvalCLM (nodes 2) - vectorEvalCLM (nodes 3))

theorem doublePairDifferenceCLM_surjective (nodes : Fin 4 → Circle)
    (hi : Function.Injective nodes) : Function.Surjective (doublePairDifferenceCLM nodes) := by
  intro v
  obtain ⟨a, ha⟩ := indexedVectorEvalCLM_surjective nodes (by decide) hi ![v.1, 0, v.2, 0]
  have h0 : vectorEval a (nodes 0) = v.1 := congrFun ha 0
  have h1 : vectorEval a (nodes 1) = 0 := congrFun ha 1
  have h2 : vectorEval a (nodes 2) = v.2 := congrFun ha 2
  have h3 : vectorEval a (nodes 3) = 0 := congrFun ha 3
  refine ⟨a, ?_⟩
  change (vectorEval a (nodes 0) - vectorEval a (nodes 1),
    vectorEval a (nodes 2) - vectorEval a (nodes 3)) = v
  simp [h0, h1, h2, h3]

end KnotHolonomy.Unknotting.DiagramEquivalence.FinitePerturbation



