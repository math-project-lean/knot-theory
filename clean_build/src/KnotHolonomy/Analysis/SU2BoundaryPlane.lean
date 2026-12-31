import KnotHolonomy.Analysis.SU2BoundaryAngular
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Algebra.Group.TypeTags.Hom

/-!
# The actual constant SU(2) connection on the periodic plane

This file constructs the continuous-linear matrix-valued one-form on ℝ²,
computes its actual differential and curvature, and constructs its smooth
special-unitary transport along real paths. The explicit integer deck
representation is on the periodic plane. It is not a torus manifold bundle,
a gluing theorem, a 3D exterior flat connection, or a 4D comparison.
-/

noncomputable section

open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryAngular

namespace KnotHolonomy.Analysis.SU2BoundaryPlane

abbrev Plane := ℝ × ℝ
abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

attribute [local instance] LieRing.ofAssociativeRing

/-- The actual real continuous-linear scalar functional `ω x + v y`. -/
def phaseFunctional (ω v : ℝ) : Plane →L[ℝ] ℝ :=
  ω • ContinuousLinearMap.fst ℝ ℝ ℝ + v • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem phaseFunctional_apply (ω v : ℝ) (p : Plane) :
    phaseFunctional ω v p = ω * p.1 + v * p.2 := rfl

/-- The actual continuous-linear one-form `A(w) = -H(ω w₀ + v w₁)`. -/
def constantConnection (ω v : ℝ) : Plane →L[ℝ] Matrix2 :=
  (phaseFunctional ω v).smulRight (-H)

@[simp] theorem constantConnection_apply (ω v : ℝ) (w : Plane) :
    constantConnection ω v w = -(ω * w.1 + v * w.2) • H := by
  change (ω * w.1 + v * w.2) • (-H) = -(ω * w.1 + v * w.2) • H
  rw [smul_neg, neg_smul]

/-- Every actual coefficient of the one-form is in the real SU(2) Lie algebra. -/
theorem constantConnection_mem_su2 (ω v : ℝ) (w : Plane) :
    constantConnection ω v w ∈ su2 := by
  rw [constantConnection_apply]
  exact su2.smul_mem _ H_mem_su2

/-- The connection as a constant field of continuous-linear one-forms on the plane. -/
def connectionField (ω v : ℝ) : Plane → Plane →L[ℝ] Matrix2 :=
  fun _ => constantConnection ω v

/-- The actual Fréchet derivative of the constant one-form field is zero. -/
theorem connectionField_hasFDerivAt (ω v : ℝ) (p : Plane) :
    HasFDerivAt (connectionField ω v) (0 : Plane →L[ℝ] (Plane →L[ℝ] Matrix2)) p :=
  hasFDerivAt_const (constantConnection ω v) p

/-- The actual exterior derivative on two constant plane tangent vectors. -/
def exteriorDerivative (ω v : ℝ) (p u w : Plane) : Matrix2 :=
  (fderiv ℝ (connectionField ω v) p u) w -
    (fderiv ℝ (connectionField ω v) p w) u

@[simp] theorem exteriorDerivative_zero (ω v : ℝ) (p u w : Plane) :
    exteriorDerivative ω v p u w = 0 := by
  rw [exteriorDerivative, (connectionField_hasFDerivAt ω v p).fderiv]
  simp

/-- The actual connection matrix coefficients commute at every pair of tangent vectors. -/
theorem constantConnection_commutator_zero (ω v : ℝ) (u w : Plane) :
    constantConnection ω v u * constantConnection ω v w -
      constantConnection ω v w * constantConnection ω v u = 0 := by
  change ⁅constantConnection ω v u, constantConnection ω v w⁆ = 0
  rw [constantConnection_apply, constantConnection_apply, smul_lie, lie_smul, lie_self,
    smul_zero, smul_zero]

/-- The actual curvature `dA(u,w) + [A(u),A(w)]` on the plane. -/
def curvature (ω v : ℝ) (p u w : Plane) : Matrix2 :=
  exteriorDerivative ω v p u w +
    (constantConnection ω v u * constantConnection ω v w -
      constantConnection ω v w * constantConnection ω v u)

@[simp] theorem curvature_zero (ω v : ℝ) (p u w : Plane) :
    curvature ω v p u w = 0 := by
  rw [curvature, exteriorDerivative_zero, constantConnection_commutator_zero, add_zero]

/-- The explicit transport matrix on the actual plane. -/
def planeTransportMatrix (ω v : ℝ) (p : Plane) : Matrix2 :=
  boundaryTransportMatrix 1 (phaseFunctional ω v p)

/-- Its actual special-unitary group value, not an assumed unitary witness. -/
def planeTransport (ω v : ℝ) (p : Plane) : SU2 :=
  boundaryTransport 1 (phaseFunctional ω v p)

@[simp] theorem planeTransport_coe (ω v : ℝ) (p : Plane) :
    (planeTransport ω v p : Matrix2) = planeTransportMatrix ω v p := rfl

/-- A real continuous-linear complex phase map. -/
def complexPhase (ω v : ℝ) : Plane →L[ℝ] ℂ :=
  (phaseFunctional ω v).smulRight Complex.I

@[simp] theorem complexPhase_apply (ω v : ℝ) (p : Plane) :
    complexPhase ω v p = Complex.I * (phaseFunctional ω v p : ℂ) := by
  simp [complexPhase, Complex.real_smul, mul_comm]

/-- The matrix transport is jointly smooth in the two actual plane coordinates. -/
theorem planeTransportMatrix_contDiff (ω v : ℝ) :
    ContDiff ℝ ⊤ (planeTransportMatrix ω v) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [planeTransportMatrix, boundaryTransportMatrix, transportPhase, complexPhase_apply]
      using (complexPhase ω v).contDiff.cexp
  · simpa [planeTransportMatrix, boundaryTransportMatrix] using
      (contDiff_const : ContDiff ℝ ⊤ (fun _ : Plane => (0 : ℂ)))
  · simpa [planeTransportMatrix, boundaryTransportMatrix] using
      (contDiff_const : ContDiff ℝ ⊤ (fun _ : Plane => (0 : ℂ)))
  · simpa [planeTransportMatrix, boundaryTransportMatrix, transportPhase, complexPhase_apply]
      using (-complexPhase ω v).contDiff.cexp

/-- The actual derivative along any real path whose derivative is given at the point. -/
theorem hasDerivAt_planeTransport_path (ω v : ℝ) {γ : ℝ → Plane} {dγ : Plane} {t : ℝ}
    (hγ : HasDerivAt γ dγ t) :
    HasDerivAt (fun s : ℝ => planeTransportMatrix ω v (γ s))
      (phaseFunctional ω v dγ • (H * planeTransportMatrix ω v (γ t))) t := by
  have hβ := (phaseFunctional ω v).hasFDerivAt.comp_hasDerivAt t hγ
  have hp := (hasDerivAt_boundaryTransportMatrix 1 (phaseFunctional ω v (γ t))).scomp t hβ
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hpij := hasDerivAt_pi.mp (hasDerivAt_pi.mp hp i) j
  simpa only [Function.comp_def, one_smul, planeTransportMatrix] using hpij

/-- The explicit transport obeys the actual negative-connection matrix ODE along the path. -/
theorem planeTransport_path_parallel_equation_at (ω v : ℝ)
    {γ : ℝ → Plane} {dγ : Plane} {t : ℝ} (hγ : HasDerivAt γ dγ t) :
    deriv (fun s : ℝ => planeTransportMatrix ω v (γ s)) t +
      constantConnection ω v dγ * planeTransportMatrix ω v (γ t) = 0 := by
  have hd := (hasDerivAt_planeTransport_path ω v hγ).deriv
  calc
    _ = phaseFunctional ω v dγ • (H * planeTransportMatrix ω v (γ t)) +
        constantConnection ω v dγ * planeTransportMatrix ω v (γ t) :=
      congrArg (fun M : Matrix2 => M +
        constantConnection ω v dγ * planeTransportMatrix ω v (γ t)) hd
    _ = 0 := by
      rw [constantConnection_apply, Algebra.smul_mul_assoc, neg_smul]
      simp

/-- In particular, every C¹ path satisfies the ODE; the theorem needs only differentiability. -/
theorem planeTransport_path_parallel_equation (ω v : ℝ) (γ : ℝ → Plane)
    (hγ : Differentiable ℝ γ) (t : ℝ) :
    deriv (fun s : ℝ => planeTransportMatrix ω v (γ s)) t +
      constantConnection ω v (deriv γ t) * planeTransportMatrix ω v (γ t) = 0 :=
  planeTransport_path_parallel_equation_at ω v (hγ t).hasDerivAt

/-- Matrix multiplication of the explicit transports corresponds to addition in the plane. -/
theorem planeTransportMatrix_add (ω v : ℝ) (p q : Plane) :
    planeTransportMatrix ω v (p + q) = planeTransportMatrix ω v p * planeTransportMatrix ω v q := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [planeTransportMatrix, boundaryTransportMatrix, transportPhase, map_add,
      Complex.exp_add, mul_add]
  ring

@[simp] theorem planeTransport_zero (ω v : ℝ) : planeTransport ω v 0 = 1 := by
  apply Subtype.ext
  change boundaryTransportMatrix 1 (phaseFunctional ω v 0) = 1
  simp

theorem planeTransport_add (ω v : ℝ) (p q : Plane) :
    planeTransport ω v (p + q) = planeTransport ω v p * planeTransport ω v q := by
  apply Subtype.ext
  exact planeTransportMatrix_add ω v p q

/-- An actual group homomorphism from the additive plane to the multiplicative SU(2) group. -/
def planeTransportHom (ω v : ℝ) : Multiplicative Plane →* SU2 where
  toFun p := planeTransport ω v (Multiplicative.toAdd p)
  map_one' := planeTransport_zero ω v
  map_mul' p q := planeTransport_add ω v (Multiplicative.toAdd p) (Multiplicative.toAdd q)

/-- The constructed initial-normalized SU(2) transport from one plane point to another. -/
def normalizedTransport (ω v : ℝ) (p₀ p : Plane) : SU2 :=
  planeTransport ω v (p - p₀)

/-- Its actual identity initial value. -/
@[simp] theorem normalizedTransport_initial (ω v : ℝ) (p : Plane) :
    normalizedTransport ω v p p = 1 := by
  simp [normalizedTransport]

/-- The normalized endpoint formula is a proved group identity for the explicit solution. -/
theorem normalizedTransport_endpoint (ω v : ℝ) (p₀ p : Plane) :
    normalizedTransport ω v p₀ p = planeTransport ω v p * (planeTransport ω v p₀)⁻¹ := by
  change planeTransportHom ω v (Multiplicative.ofAdd p * (Multiplicative.ofAdd p₀)⁻¹) = _
  rw [map_mul, map_inv]
  rfl

/-- The initial-normalized matrix transport also satisfies the actual ODE on every real path. -/
theorem normalizedTransport_path_parallel_equation (ω v : ℝ) (γ : ℝ → Plane)
    (hγ : Differentiable ℝ γ) (t₀ t : ℝ) :
    deriv (fun s : ℝ => (normalizedTransport ω v (γ t₀) (γ s) : Matrix2)) t +
      constantConnection ω v (deriv γ t) *
        (normalizedTransport ω v (γ t₀) (γ t) : Matrix2) = 0 := by
  exact planeTransport_path_parallel_equation_at ω v ((hγ t).hasDerivAt.sub_const (γ t₀))

/-- The actual `2π` deck lattice embedding in the plane, respecting addition. -/
def deckEmbedding : (ℤ × ℤ) →+ Plane where
  toFun k := (2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ))
  map_zero' := by ext <;> simp
  map_add' k l := by ext <;> simp [mul_add]

/-- The actual integer deck holonomy representation into the special-unitary group. -/
def deckHolonomy (ω v : ℝ) : Multiplicative (ℤ × ℤ) →* SU2 :=
  (planeTransportHom ω v).comp (AddMonoidHom.toMultiplicative deckEmbedding)

/-- The constant one-form is genuinely periodic under every deck translation. -/
theorem connectionField_deck_periodic (ω v : ℝ) (p : Plane) (k : ℤ × ℤ) :
    connectionField ω v (p + deckEmbedding k) = connectionField ω v p := rfl

/-- The actual plane transport has exactly this deck equivariance. -/
theorem planeTransport_deck_equivariance (ω v : ℝ) (p : Plane) (k : ℤ × ℤ) :
    planeTransport ω v (p + deckEmbedding k) =
      planeTransport ω v p * deckHolonomy ω v (Multiplicative.ofAdd k) :=
  planeTransport_add ω v p (deckEmbedding k)

/-- The explicit diagonal upper entry of every integer deck holonomy. -/
theorem deckHolonomy_upper_entry (ω v : ℝ) (k l : ℤ) :
    (deckHolonomy ω v (Multiplicative.ofAdd (k, l)) : Matrix2) 0 0 =
      Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((ω * (k : ℝ) + v * (l : ℝ) : ℝ) : ℂ)) := by
  change Complex.exp (transportPhase 1 (phaseFunctional ω v (deckEmbedding (k, l)))) = _
  congr 1
  simp [transportPhase, deckEmbedding]
  ring

/-- The lower diagonal entry is the inverse phase. -/
theorem deckHolonomy_lower_entry (ω v : ℝ) (k l : ℤ) :
    (deckHolonomy ω v (Multiplicative.ofAdd (k, l)) : Matrix2) 1 1 =
      Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((ω * (k : ℝ) + v * (l : ℝ) : ℝ) : ℂ))) := by
  change Complex.exp (-transportPhase 1 (phaseFunctional ω v (deckEmbedding (k, l)))) = _
  congr 1
  simp [transportPhase, deckEmbedding]
  ring

/-- Actual meridian upper diagonal holonomy `exp(2π i ω)`. -/
theorem deckHolonomy_meridian_upper_entry (ω v : ℝ) :
    (deckHolonomy ω v (Multiplicative.ofAdd (1, 0)) : Matrix2) 0 0 =
      Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I * (ω : ℂ)) := by
  simpa using deckHolonomy_upper_entry ω v 1 0

/-- Actual longitude upper diagonal holonomy `exp(2π i v)`. -/
theorem deckHolonomy_longitude_upper_entry (ω v : ℝ) :
    (deckHolonomy ω v (Multiplicative.ofAdd (0, 1)) : Matrix2) 0 0 =
      Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I * (v : ℂ)) := by
  simpa using deckHolonomy_upper_entry ω v 0 1

/-- The upper diagonal phase is an actual standard-vector eigenvalue. -/
theorem deckHolonomy_upper_eigenvector (ω v : ℝ) (k l : ℤ) :
    Matrix.mulVec (deckHolonomy ω v (Multiplicative.ofAdd (k, l)) : Matrix2)
        (![1, 0] : Fin 2 → ℂ) =
      Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ((ω * (k : ℝ) + v * (l : ℝ) : ℝ) : ℂ)) •
        (![1, 0] : Fin 2 → ℂ) := by
  ext i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, deckHolonomy, planeTransportHom,
      AddMonoidHom.toMultiplicative, planeTransport, boundaryTransport, boundaryTransportMatrix] using
      deckHolonomy_upper_entry ω v k l
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, deckHolonomy, planeTransportHom,
      AddMonoidHom.toMultiplicative, planeTransport, boundaryTransport, boundaryTransportMatrix]

@[simp] theorem planeTransportMatrix_zero (ω v : ℝ) : planeTransportMatrix ω v 0 = 1 := by
  simp [planeTransportMatrix]

/-- The upper-row scalar equation extracted from the actual matrix ODE. -/
theorem parallel_equation_row0 (ω v : ℝ) (w : Plane) (U dU : Matrix2)
    (h : dU + constantConnection ω v w * U = 0) (j : Fin 2) :
    dU 0 j - complexPhase ω v w * U 0 j = 0 := by
  have he := congrArg (fun M : Matrix2 => M 0 j) h
  simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_two] at he
  simp [H, Complex.real_smul] at he
  simp [complexPhase_apply]
  linear_combination he

/-- The lower-row scalar equation has the opposite phase. -/
theorem parallel_equation_row1 (ω v : ℝ) (w : Plane) (U dU : Matrix2)
    (h : dU + constantConnection ω v w * U = 0) (j : Fin 2) :
    dU 1 j + complexPhase ω v w * U 1 j = 0 := by
  have he := congrArg (fun M : Matrix2 => M 1 j) h
  simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_two] at he
  simp [H, Complex.real_smul] at he
  simp [complexPhase_apply]
  linear_combination he

/-- The actual inverse transport acts by the upper-row integrating factor. -/
theorem planeTransportMatrix_neg_mul_row0 (ω v : ℝ) (p : Plane) (U : Matrix2) (j : Fin 2) :
    (planeTransportMatrix ω v (-p) * U) 0 j =
      Complex.exp (-complexPhase ω v p) * U 0 j := by
  have hc : transportPhase 1 (phaseFunctional ω v (-p)) = -complexPhase ω v p := by
    rw [map_neg]
    simp only [transportPhase, Complex.ofReal_one, mul_one, Complex.ofReal_neg,
      complexPhase_apply, mul_neg]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  change Complex.exp (transportPhase 1 (phaseFunctional ω v (-p))) * U 0 j +
    0 * U 1 j = Complex.exp (-complexPhase ω v p) * U 0 j
  rw [hc, zero_mul, add_zero]

/-- The lower-row inverse transport uses the opposite integrating factor. -/
theorem planeTransportMatrix_neg_mul_row1 (ω v : ℝ) (p : Plane) (U : Matrix2) (j : Fin 2) :
    (planeTransportMatrix ω v (-p) * U) 1 j =
      Complex.exp (complexPhase ω v p) * U 1 j := by
  have hc : transportPhase 1 (phaseFunctional ω v (-p)) = -complexPhase ω v p := by
    rw [map_neg]
    simp only [transportPhase, Complex.ofReal_one, mul_one, Complex.ofReal_neg,
      complexPhase_apply, mul_neg]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  change 0 * U 0 j + Complex.exp (-transportPhase 1 (phaseFunctional ω v (-p))) * U 1 j =
    Complex.exp (complexPhase ω v p) * U 1 j
  rw [hc, neg_neg, zero_mul, zero_add]

/-- The actual complex phase differentiates along the given real path. -/
theorem hasDerivAt_complexPhase_path (ω v : ℝ) {γ : ℝ → Plane} {dγ : Plane} {t : ℝ}
    (hγ : HasDerivAt γ dγ t) :
    HasDerivAt (fun s : ℝ => complexPhase ω v (γ s)) (complexPhase ω v dγ) t := by
  have hp := (complexPhase ω v).hasFDerivAt.comp_hasDerivAt t hγ
  simpa only [Function.comp_def] using hp

/-- An actual solution's matrix integrating factor has zero derivative.
The ODE is an equation for that solution, rather than an assumed uniqueness property. -/
theorem hasDerivAt_integratingFactor_zero (ω v : ℝ) {γ : ℝ → Plane} {U : ℝ → Matrix2}
    {dγ : Plane} {dU : Matrix2} {t : ℝ} (hγ : HasDerivAt γ dγ t)
    (hU : HasDerivAt U dU t) (hODE : dU + constantConnection ω v dγ * U t = 0) :
    HasDerivAt (fun s : ℝ => planeTransportMatrix ω v (-γ s) * U s) 0 t := by
  have hphase := hasDerivAt_complexPhase_path ω v hγ
  have hminus : HasDerivAt (fun s : ℝ => -complexPhase ω v (γ s))
      (-complexPhase ω v dγ) t := hphase.neg
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i
  · have hentry := hasDerivAt_pi.mp (hasDerivAt_pi.mp hU 0) j
    have hp := hminus.cexp.mul hentry
    have he := parallel_equation_row0 ω v dγ (U t) dU hODE j
    have hd : Complex.exp (-complexPhase ω v (γ t)) * (-complexPhase ω v dγ) * U t 0 j +
        Complex.exp (-complexPhase ω v (γ t)) * dU 0 j = 0 := by
      calc
        _ = Complex.exp (-complexPhase ω v (γ t)) *
            (dU 0 j - complexPhase ω v dγ * U t 0 j) := by ring
        _ = 0 := by rw [he, mul_zero]
    change HasDerivAt (fun s : ℝ => (planeTransportMatrix ω v (-γ s) * U s) 0 j) (0 : ℂ) t
    have hf := funext (fun s : ℝ => planeTransportMatrix_neg_mul_row0 ω v (γ s) (U s) j)
    rw [hf]
    exact hp.congr_deriv hd
  · have hentry := hasDerivAt_pi.mp (hasDerivAt_pi.mp hU 1) j
    have hp := hphase.cexp.mul hentry
    have he := parallel_equation_row1 ω v dγ (U t) dU hODE j
    have hd : Complex.exp (complexPhase ω v (γ t)) * complexPhase ω v dγ * U t 1 j +
        Complex.exp (complexPhase ω v (γ t)) * dU 1 j = 0 := by
      calc
        _ = Complex.exp (complexPhase ω v (γ t)) *
            (dU 1 j + complexPhase ω v dγ * U t 1 j) := by ring
        _ = 0 := by rw [he, mul_zero]
    change HasDerivAt (fun s : ℝ => (planeTransportMatrix ω v (-γ s) * U s) 1 j) (0 : ℂ) t
    have hf := funext (fun s : ℝ => planeTransportMatrix_neg_mul_row1 ω v (γ s) (U s) j)
    rw [hf]
    exact hp.congr_deriv hd

/-- Actual ODE uniqueness on a real path: every differentiable matrix solution
with identity initial value equals the explicitly constructed normalized transport. -/
theorem normalizedTransport_unique_solution (ω v : ℝ) (γ : ℝ → Plane) (U : ℝ → Matrix2)
    (hγ : Differentiable ℝ γ) (hU : Differentiable ℝ U)
    (hODE : ∀ t : ℝ, deriv U t + constantConnection ω v (deriv γ t) * U t = 0)
    (t₀ : ℝ) (hinit : U t₀ = 1) (t : ℝ) :
    U t = (normalizedTransport ω v (γ t₀) (γ t) : Matrix2) := by
  have hzero : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ => planeTransportMatrix ω v (-γ r) * U r) 0 s :=
    fun s => hasDerivAt_integratingFactor_zero ω v (hγ s).hasDerivAt (hU s).hasDerivAt (hODE s)
  have hc : planeTransportMatrix ω v (-γ t) * U t =
      planeTransportMatrix ω v (-γ t₀) * U t₀ := by
    ext i j
    have hij : ∀ s : ℝ, HasDerivAt
        (fun r : ℝ => (planeTransportMatrix ω v (-γ r) * U r) i j) (0 : ℂ) s :=
      fun s => hasDerivAt_pi.mp (hasDerivAt_pi.mp (hzero s) i) j
    exact is_const_of_deriv_eq_zero (fun s => (hij s).differentiableAt)
      (fun s => (hij s).deriv) t t₀
  rw [hinit, mul_one] at hc
  calc
    U t = planeTransportMatrix ω v (γ t) *
        (planeTransportMatrix ω v (-γ t) * U t) := by
      rw [← mul_assoc, ← planeTransportMatrix_add, add_neg_cancel,
        planeTransportMatrix_zero, one_mul]
    _ = planeTransportMatrix ω v (γ t) * planeTransportMatrix ω v (-γ t₀) :=
      congrArg (fun M : Matrix2 => planeTransportMatrix ω v (γ t) * M) hc
    _ = (normalizedTransport ω v (γ t₀) (γ t) : Matrix2) := by
      rw [← planeTransportMatrix_add]
      rfl

end KnotHolonomy.Analysis.SU2BoundaryPlane





