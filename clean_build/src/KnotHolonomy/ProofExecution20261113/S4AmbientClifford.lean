import KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

open scoped BigOperators Matrix ComplexConjugate
namespace KnotHolonomy.ProofExecution20261113.S4AmbientClifford

abbrev E5 := EuclideanSpace ℝ (Fin 5)
abbrev S4 := Metric.sphere (0 : E5) 1
abbrev I4 := Fin 2 ⊕ Fin 2
abbrev M := Matrix I4 I4 ℂ

def A : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
def B : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
def C : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; -Complex.I, 0]
def gam : Fin 5 → M :=
  ![Matrix.fromBlocks 1 0 0 (-1), Matrix.fromBlocks 0 1 1 0,
    Matrix.fromBlocks 0 A (-A) 0, Matrix.fromBlocks 0 B (-B) 0,
    Matrix.fromBlocks 0 C (-C) 0]
def G : E5 → M := fun x => ∑ a : Fin 5, (x a : ℂ) • gam a
noncomputable def Pplus : S4 → M := fun p => (1 / 2 : ℂ) • (1 + G p.1)
noncomputable def Pminus : S4 → M := fun p => (1 / 2 : ℂ) • (1 - G p.1)
noncomputable def U : ℝ → M := fun θ => (Real.cos (θ / 2) : ℂ) • (1 : M) -
  (Real.sin (θ / 2) : ℂ) • (gam 3 * gam 4)

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_AMBIENT:DATA:NOT_PASS"; err.flush

theorem data_full_values :
    A = !![Complex.I, 0; 0, -Complex.I] ∧
    B = !![0, -1; 1, 0] ∧ C = !![0, -Complex.I; -Complex.I, 0] ∧
    gam = ![Matrix.fromBlocks 1 0 0 (-1), Matrix.fromBlocks 0 1 1 0,
      Matrix.fromBlocks 0 A (-A) 0, Matrix.fromBlocks 0 B (-B) 0,
      Matrix.fromBlocks 0 C (-C) 0] ∧
    G = (fun x : E5 => ∑ a : Fin 5, (x a : ℂ) • gam a) ∧
    Pplus = (fun p : S4 => (1 / 2 : ℂ) • (1 + G p.1)) ∧
    Pminus = (fun p : S4 => (1 / 2 : ℂ) • (1 - G p.1)) ∧
    U = (fun θ : ℝ => (Real.cos (θ / 2) : ℂ) • (1 : M) -
      (Real.sin (θ / 2) : ℂ) • (gam 3 * gam 4)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem quaternion_relations :
    (A*A = -1) ∧ (B*B = -1) ∧ (C*C = -1) ∧
    (A*B = C) ∧ (B*C = A) ∧ (C*A = B) ∧ (A*B*C = -1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [A, B, C, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, Complex.I_mul_I]

theorem gamma_clifford :
    (∀ a : Fin 5, (gam a)ᴴ = gam a) ∧
    (∀ a b : Fin 5, gam a * gam b + gam b * gam a =
      (if a = b then (2 : ℂ) else 0) • (1 : M)) ∧
    (gam 0 * gam 1 * gam 2 * gam 3 * gam 4 = -(1 : M)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a; fin_cases a <;> ext i j <;> rcases i with i | i <;>
      rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [gam, A, B, C, Matrix.conjTranspose, Matrix.fromBlocks]
  · intro a b; fin_cases a <;> fin_cases b <;> ext i j <;>
      rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [gam, A, B, C, Matrix.mul_apply, Matrix.one_apply, Matrix.fromBlocks,
        Fintype.sum_sum_type, Fin.sum_univ_succ, Complex.I_mul_I]
  · ext i j; rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [gam, A, B, C, Matrix.mul_apply, Matrix.one_apply, Matrix.fromBlocks,
        Fintype.sum_sum_type, Fin.sum_univ_succ, Complex.I_mul_I]

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_AMBIENT:FINITE:NOT_PASS"; err.flush

theorem ambient_clifford :
    (∀ x y : E5, G x * G y + G y * G x =
      ((2 : ℂ) * (∑ a : Fin 5, ((x a * y a : ℝ) : ℂ))) • (1 : M)) ∧
    (∀ x : E5, (G x)ᴴ = G x) ∧
    (∀ p : S4, (G p.1 * G p.1 = 1) ∧ (Matrix.trace (G p.1) = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [G, gam, A, B, C, Matrix.mul_apply, Matrix.one_apply, Matrix.fromBlocks,
        Fintype.sum_sum_type, Fin.sum_univ_succ, Complex.I_mul_I, Complex.I_sq] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · intro x
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [G, gam, A, B, C, Matrix.conjTranspose, Matrix.fromBlocks,
        Fin.sum_univ_succ]
  · intro p
    have hn : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
    have hs := EuclideanSpace.real_norm_sq_eq p.1
    rw [hn] at hs
    have hsc : ((∑ a : Fin 5, (p.1 a) ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast (by simpa using hs.symm : (∑ a : Fin 5, (p.1 a)^2) = 1)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hsc
    push_cast at hsc
    constructor
    · ext i j; rcases i with i | i <;> rcases j with j | j <;>
        fin_cases i <;> fin_cases j <;>
        norm_num [G, gam, A, B, C, Matrix.mul_apply, Matrix.one_apply, Matrix.fromBlocks,
          Fintype.sum_sum_type, Fin.sum_univ_succ, Complex.I_mul_I] <;>
        push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf <;> linear_combination hsc
    · simp [Matrix.trace, Matrix.diag, G, gam, A, B, C, Matrix.fromBlocks,
        Fintype.sum_sum_type, Fin.sum_univ_succ]

theorem chirality_projectors :
    ∀ p : S4, (Pplus p * Pplus p = Pplus p) ∧
    (Pminus p * Pminus p = Pminus p) ∧ ((Pplus p)ᴴ = Pplus p) ∧
    ((Pminus p)ᴴ = Pminus p) ∧ (Pplus p + Pminus p = 1) ∧
    (Pplus p * Pminus p = 0) ∧ (Pminus p * Pplus p = 0) ∧
    (Matrix.trace (Pplus p) = 2) ∧ (Matrix.trace (Pminus p) = 2) := by
  intro p
  have hs := (ambient_clifford.2.2 p).1
  have ht := (ambient_clifford.2.2 p).2
  have hh := ambient_clifford.2.1 p.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Pplus, Pminus, Matrix.conjTranspose_smul, hh, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_sub, ht, Matrix.trace_one, smul_mul_assoc,
      mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, hs, smul_smul] <;> norm_num <;>
    first | module

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_AMBIENT:PROJECTORS:NOT_PASS"; err.flush

theorem spin_rotation :
    (∀ θ : ℝ, (U θ)ᴴ = U (-θ)) ∧
    (∀ θ φ : ℝ, U θ * U φ = U (θ + φ)) ∧
    (∀ θ : ℝ, U θ * U (-θ) = 1) ∧
    (U (2 * Real.pi) = -(1 : M)) ∧ (U (4 * Real.pi) = 1) ∧
    (∀ (θ : ℝ) (x : E5), U θ * G x * U (-θ) = G (KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.ambientRotate θ x)) ∧
    (∀ (θ : ℝ) (p : S4),
      (U θ * Pplus p * U (-θ) = Pplus (KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.sphereRotate θ p)) ∧
      (U θ * Pminus p * U (-θ) = Pminus (KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.sphereRotate θ p))) := by
  have hsin (t : ℝ) := Real.sin_sq_add_cos_sq (t / 2)
  have hadd (t s : ℝ) : (t+s)/2 = t/2+s/2 := by ring
  have hdouble (t : ℝ) : t = t/2+t/2 := by ring
  have unit : ∀ θ : ℝ, U θ * U (-θ) = 1 := by
    intro θ
    have ht : ((Real.sin (θ / 2) : ℂ)^2 + (Real.cos (θ / 2) : ℂ)^2) = 1 := by
      exact_mod_cast hsin θ
    simp only [U, neg_div, Real.cos_neg, Real.sin_neg]
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [-Complex.ofReal_sin, -Complex.ofReal_cos, U, neg_div, gam, A, B, C, Matrix.mul_apply, Matrix.one_apply, Matrix.fromBlocks,
        Fintype.sum_sum_type, Fin.sum_univ_succ, Complex.I_mul_I] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring_nf <;> linear_combination ht
  have rotate : ∀ (θ : ℝ) (x : E5), U θ * G x * U (-θ) = G (KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.ambientRotate θ x) := by
    intro θ x
    have ht : ((Real.sin (θ / 2) : ℂ)^2 + (Real.cos (θ / 2) : ℂ)^2) = 1 := by
      exact_mod_cast hsin θ
    have hsquare : ((Real.sin (θ / 2) : ℂ)^2) = 1 - ((Real.cos (θ / 2) : ℂ)^2) := by
      linear_combination ht
    ring_nf at hsquare
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc
        Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by simp [Complex.I_sq]
    have hc : Real.cos θ = Real.cos (θ / 2) * Real.cos (θ / 2) - Real.sin (θ / 2) * Real.sin (θ / 2) := by
      conv_lhs => rw [hdouble θ, Real.cos_add]
    have hs : Real.sin θ = Real.sin (θ / 2) * Real.cos (θ / 2) + Real.cos (θ / 2) * Real.sin (θ / 2) := by
      conv_lhs => rw [hdouble θ, Real.sin_add]
    simp only [U, neg_div, Real.cos_neg, Real.sin_neg]
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [-Complex.ofReal_sin, -Complex.ofReal_cos, U, G, gam, A, B, C, KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.ambientRotate, Matrix.mul_apply,
        Matrix.one_apply, Matrix.fromBlocks, Fintype.sum_sum_type, Fin.sum_univ_succ,
        Complex.I_mul_I, hc, hs] <;> ring_nf <;> simp only [Complex.I_sq, hI3] <;> ring_nf <;>
      first | ring | (rw [hsquare]; ring)
  refine ⟨?_, ?_, unit, ?_, ?_, rotate, ?_⟩
  · intro θ
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [-Complex.ofReal_sin, -Complex.ofReal_cos, U, neg_div, gam, A, B, C, Matrix.conjTranspose, Matrix.mul_apply,
        Matrix.fromBlocks, Fintype.sum_sum_type, Fin.sum_univ_succ, Complex.I_mul_I] <;> ring
  · intro θ φ
    simp only [U, hadd θ φ, Real.sin_add, Real.cos_add]
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [-Complex.ofReal_sin, -Complex.ofReal_cos, U, neg_div, gam, A, B, C, Matrix.mul_apply, Matrix.one_apply, Matrix.fromBlocks,
        Fintype.sum_sum_type, Fin.sum_univ_succ, Complex.I_mul_I] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  · simp [U, show (2 * Real.pi) / 2 = Real.pi by ring]
  · simp [U, show (4 * Real.pi) / 2 = 2 * Real.pi by ring]
  · intro θ p
    have hu := unit θ
    have hr := rotate θ p.1
    constructor <;>
      simp [Pplus, Pminus, KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry.sphereRotate, mul_add, mul_sub, add_mul, sub_mul,
        smul_mul_assoc, mul_smul_comm, mul_assoc, hu, hr]

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_AMBIENT:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.S4AmbientClifford
