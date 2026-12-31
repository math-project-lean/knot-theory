import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

run_cmd do let err ← IO.getStderr; err.putStrLn "ROUND_S4:BEGIN:NOT_PASS"; err.flush

/-!
Coordinate draft only: this file has not been registered or elaborated.
The manifold, stereographic, linear-isometry, and tangent contracts are open.
-/

noncomputable section

open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev E5 := EuclideanSpace ℝ (Fin 5)
abbrev S4 := Metric.sphere (0 : E5) 1

local instance : Fact (Module.finrank ℝ E5 = 4 + 1) :=
  ⟨by simpa [E5] using (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 5))⟩

/-- Positive rotation in the ordered normal plane `(e₃,e₄)`. -/
def ambientRotate (θ : ℝ) (a : E5) : E5 :=
  !₂[a 0, a 1, a 2,
    Real.cos θ * a 3 - Real.sin θ * a 4,
    Real.sin θ * a 3 + Real.cos θ * a 4]

/-- The reflection changes the first chart coordinate, not a normal coordinate. -/
def reflectFirst (x : E4) : E4 := !₂[-x 0, x 1, x 2, x 3]

def normalRotate (θ : ℝ) (x : E4) : E4 :=
  !₂[x 0, x 1,
    Real.cos θ * x 2 - Real.sin θ * x 3,
    Real.sin θ * x 2 + Real.cos θ * x 3]

/-- The original two stereographic formulas before their sphere-membership proofs. -/
def chartZeroAmbient (x : E4) : E5 :=
  !₂[(1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2),
    (2 * x 0) / (1 + ‖x‖ ^ 2), (2 * x 1) / (1 + ‖x‖ ^ 2),
    (2 * x 2) / (1 + ‖x‖ ^ 2), (2 * x 3) / (1 + ‖x‖ ^ 2)]

def chartInfinityAmbient (x : E4) : E5 :=
  !₂[(‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2),
    (-2 * x 0) / (1 + ‖x‖ ^ 2), (2 * x 1) / (1 + ‖x‖ ^ 2),
    (2 * x 2) / (1 + ‖x‖ ^ 2), (2 * x 3) / (1 + ‖x‖ ^ 2)]

run_cmd do let err ← IO.getStderr; err.putStrLn "ROUND_S4:DEF:NOT_PASS"; err.flush

theorem chartZeroAmbient_norm_sq (x : E4) : ‖chartZeroAmbient x‖ ^ 2 = 1 := by
  have hden : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hx := EuclideanSpace.real_norm_sq_eq x
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hx
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
    Fin.sum_univ_zero, chartZeroAmbient, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  field_simp
  norm_num at hx ⊢ <;> nlinarith [hx]

theorem chartInfinityAmbient_norm_sq (x : E4) : ‖chartInfinityAmbient x‖ ^ 2 = 1 := by
  have hden : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hx := EuclideanSpace.real_norm_sq_eq x
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hx
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
    Fin.sum_univ_zero, chartInfinityAmbient, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  field_simp
  norm_num at hx ⊢ <;> nlinarith [hx]

def chartZero (x : E4) : S4 :=
  ⟨chartZeroAmbient x, mem_sphere_zero_iff_norm.mpr (by
    nlinarith [chartZeroAmbient_norm_sq x, norm_nonneg (chartZeroAmbient x)])⟩

def chartInfinity (x : E4) : S4 :=
  ⟨chartInfinityAmbient x, mem_sphere_zero_iff_norm.mpr (by
    nlinarith [chartInfinityAmbient_norm_sq x, norm_nonneg (chartInfinityAmbient x)])⟩

theorem ambientRotate_norm_sq (θ : ℝ) (a : E5) :
    ‖ambientRotate θ a‖ ^ 2 = ‖a‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
    Fin.sum_univ_zero, ambientRotate, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num
  have h := Real.sin_sq_add_cos_sq θ
  linear_combination (a 3 ^ 2 + a 4 ^ 2) * h

theorem ambientRotate_norm (θ : ℝ) (a : E5) : ‖ambientRotate θ a‖ = ‖a‖ := by
  nlinarith [ambientRotate_norm_sq θ a, norm_nonneg (ambientRotate θ a), norm_nonneg a]

def sphereRotate (θ : ℝ) (p : S4) : S4 :=
  ⟨ambientRotate θ p.1, by
    rw [mem_sphere_zero_iff_norm, ambientRotate_norm]
    exact mem_sphere_zero_iff_norm.mp p.2⟩

def gamma (ν : ℕ) (_h : 0 < ν) : S4 → S4 :=
  sphereRotate (2 * Real.pi / (ν : ℝ))

def axis : Set S4 := {p | p.1 3 = 0 ∧ p.1 4 = 0}

/-- Round tangent inner product induced by the native sphere inclusion. -/
def roundTangentInner (p : S4) (v w : TangentSpace (𝓡 4) p) : ℝ :=
  ⟪NormedSpace.fromTangentSpace (p : E5)
      ((mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) p) v),
    NormedSpace.fromTangentSpace (p : E5)
      ((mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) p) w)⟫_ℝ

theorem ambientRotate_add (θ φ : ℝ) (a : E5) :
    ambientRotate θ (ambientRotate φ a) = ambientRotate (θ + φ) a := by
  ext i
  fin_cases i <;>
    simp [ambientRotate, Real.sin_add, Real.cos_add] <;> ring

theorem ambientRotate_zero (a : E5) : ambientRotate 0 a = a := by
  ext i
  fin_cases i <;> simp [ambientRotate]

theorem ambientRotate_period (θ : ℝ) (a : E5) :
    ambientRotate (θ + 2 * Real.pi) a = ambientRotate θ a := by
  ext i
  fin_cases i <;> simp [ambientRotate, Real.sin_add_two_pi, Real.cos_add_two_pi]

def rotationIsometry (θ : ℝ) : E5 ≃ₗᵢ[ℝ] E5 where
  toFun := ambientRotate θ
  invFun := ambientRotate (-θ)
  left_inv a := by simpa [ambientRotate_zero] using ambientRotate_add (-θ) θ a
  right_inv a := by simpa [ambientRotate_zero] using ambientRotate_add θ (-θ) a
  map_add' a b := by
    ext i
    fin_cases i <;> simp [ambientRotate] <;> ring
  map_smul' c a := by
    ext i
    fin_cases i <;> simp [ambientRotate] <;> ring
  norm_map' := ambientRotate_norm θ

theorem sphereRotate_add (θ φ : ℝ) (p : S4) :
    sphereRotate θ (sphereRotate φ p) = sphereRotate (θ + φ) p := by
  apply Subtype.ext
  exact ambientRotate_add θ φ p.1

theorem sphereRotate_zero (p : S4) : sphereRotate 0 p = p := by
  apply Subtype.ext
  exact ambientRotate_zero p.1

theorem sphereRotate_period (θ : ℝ) (p : S4) :
    sphereRotate (θ + 2 * Real.pi) p = sphereRotate θ p := by
  apply Subtype.ext
  exact ambientRotate_period θ p.1

theorem sphereRotate_iterate (θ : ℝ) (n : ℕ) (p : S4) :
    (sphereRotate θ)^[n] p = sphereRotate ((n : ℝ) * θ) p := by
  induction n with
  | zero => simp [sphereRotate_zero]
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, sphereRotate_add]
      congr 1
      push_cast
      ring

theorem gamma_iterate (ν : ℕ) (h : 0 < ν) (p : S4) : (gamma ν h)^[ν] p = p := by
  have hn : (ν : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h)
  rw [gamma, sphereRotate_iterate]
  have hangle : (ν : ℝ) * (2 * Real.pi / (ν : ℝ)) = 2 * Real.pi := by
    field_simp
  rw [hangle]
  simpa [sphereRotate_zero] using sphereRotate_period 0 p

theorem gamma_one (p : S4) : gamma 1 (by decide) p = p := by
  simpa using gamma_iterate 1 (by decide) p

theorem sphereRotate_isometry (θ : ℝ) : Isometry (sphereRotate θ) := by
  intro p q
  change edist (ambientRotate θ p.1) (ambientRotate θ q.1) = edist p.1 q.1
  exact (rotationIsometry θ).isometry p.1 q.1

theorem axis_fixed (θ : ℝ) (p : S4) (hp : p ∈ axis) : sphereRotate θ p = p := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [sphereRotate, ambientRotate, axis] at hp ⊢ <;>
    simp [hp.1, hp.2]

theorem reflectFirst_normalRotate (θ : ℝ) (x : E4) :
    reflectFirst (normalRotate θ x) = normalRotate θ (reflectFirst x) := by
  ext i
  fin_cases i <;> simp [reflectFirst, normalRotate]

theorem normalRotate_norm_sq (θ : ℝ) (x : E4) :
    ‖normalRotate θ x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
    Fin.sum_univ_zero, normalRotate, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num
  have h := Real.sin_sq_add_cos_sq θ
  linear_combination (x 2 ^ 2 + x 3 ^ 2) * h

theorem normalRotate_norm (θ : ℝ) (x : E4) : ‖normalRotate θ x‖ = ‖x‖ := by
  nlinarith [normalRotate_norm_sq θ x, norm_nonneg (normalRotate θ x), norm_nonneg x]

theorem chartZero_equivariant (θ : ℝ) (x : E4) :
    sphereRotate θ (chartZero x) = chartZero (normalRotate θ x) := by
  apply Subtype.ext
  change ambientRotate θ (chartZeroAmbient x) = chartZeroAmbient (normalRotate θ x)
  ext i
  fin_cases i <;>
    simp only [chartZeroAmbient, normalRotate_norm] <;>
    simp [ambientRotate, normalRotate] <;> ring

theorem chartInfinity_equivariant (θ : ℝ) (x : E4) :
    sphereRotate θ (chartInfinity x) = chartInfinity (normalRotate θ x) := by
  apply Subtype.ext
  change ambientRotate θ (chartInfinityAmbient x) = chartInfinityAmbient (normalRotate θ x)
  ext i
  fin_cases i <;>
    simp only [chartInfinityAmbient, normalRotate_norm] <;>
    simp [ambientRotate, normalRotate] <;> ring

def north : E5 := EuclideanSpace.single 0 1

theorem north_norm : ‖north‖ = 1 := by simp [north]
theorem neg_north_norm : ‖-north‖ = 1 := by simp [north_norm]

def tail (x : E4) : E5 := !₂[0, x 0, x 1, x 2, x 3]

def tailNegPerp (x : E4) : (ℝ ∙ (-north))ᗮ :=
  ⟨tail x, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [north, tail, EuclideanSpace.inner_single_left]⟩

def tailPosPerp (x : E4) : (ℝ ∙ north)ᗮ :=
  ⟨tail x, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [north, tail, EuclideanSpace.inner_single_left]⟩

theorem negPerp_zero (w : (ℝ ∙ (-north))ᗮ) : (w : E5) 0 = 0 := by
  have hw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
  simpa [north, EuclideanSpace.inner_single_left] using hw

theorem posPerp_zero (w : (ℝ ∙ north)ᗮ) : (w : E5) 0 = 0 := by
  have hw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
  simpa [north, EuclideanSpace.inner_single_left] using hw

/-- Standard-coordinate identification, with no arbitrary orthonormal-basis choice. -/
def tailNegEquiv : E4 ≃ₗᵢ[ℝ] (ℝ ∙ (-north))ᗮ where
  toFun := tailNegPerp
  invFun w := !₂[(w : E5) 1, (w : E5) 2, (w : E5) 3, (w : E5) 4]
  left_inv x := by ext i; fin_cases i <;> simp [tailNegPerp, tail]
  right_inv w := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [tailNegPerp, tail, negPerp_zero]
  map_add' x y := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [tailNegPerp, tail]
  map_smul' c x := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [tailNegPerp, tail]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [tailNegPerp, tail, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]

def tailPosEquiv : E4 ≃ₗᵢ[ℝ] (ℝ ∙ north)ᗮ where
  toFun := tailPosPerp
  invFun w := !₂[(w : E5) 1, (w : E5) 2, (w : E5) 3, (w : E5) 4]
  left_inv x := by ext i; fin_cases i <;> simp [tailPosPerp, tail]
  right_inv w := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [tailPosPerp, tail, posPerp_zero]
  map_add' x y := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [tailPosPerp, tail]
  map_smul' c x := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [tailPosPerp, tail]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [tailPosPerp, tail, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]

def reflectionIsometry : E4 ≃ₗᵢ[ℝ] E4 where
  toFun := reflectFirst
  invFun := reflectFirst
  left_inv x := by ext i; fin_cases i <;> simp [reflectFirst]
  right_inv x := by ext i; fin_cases i <;> simp [reflectFirst]
  map_add' x y := by ext i; fin_cases i <;> simp [reflectFirst, add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp [reflectFirst]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [reflectFirst, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]

/-- Infinity uses `tail ∘ r`; r changes the axial coordinate, not the normal plane. -/
def reflectedTailPosEquiv : E4 ≃ₗᵢ[ℝ] (ℝ ∙ north)ᗮ :=
  reflectionIsometry.trans tailPosEquiv

def halfHomeomorph : E4 ≃ₜ E4 where
  toFun x := (1 / 2 : ℝ) • x
  invFun x := (2 : ℝ) • x
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]
  continuous_toFun := continuous_id.const_smul (1 / 2 : ℝ)
  continuous_invFun := continuous_id.const_smul (2 : ℝ)

/-- The factor 1/2 translates Mathlib's projection to the original chart coordinates. -/
def chartZeroOPH : OpenPartialHomeomorph S4 E4 :=
  (stereographic neg_north_norm).trans
    ((tailNegEquiv.symm.toHomeomorph.trans halfHomeomorph).toOpenPartialHomeomorph)

def chartInfinityOPH : OpenPartialHomeomorph S4 E4 :=
  (stereographic north_norm).trans
    ((reflectedTailPosEquiv.symm.toHomeomorph.trans halfHomeomorph).toOpenPartialHomeomorph)

theorem chartZeroOPH_value (p : S4) :
    chartZeroOPH p = (1 / 2 : ℝ) • tailNegEquiv.symm (stereoToFun (-north) p.1) := by
  simp [chartZeroOPH, halfHomeomorph, stereographic]

theorem chartInfinityOPH_value (p : S4) :
    chartInfinityOPH p =
      (1 / 2 : ℝ) • reflectedTailPosEquiv.symm (stereoToFun north p.1) := by
  simp [chartInfinityOPH, halfHomeomorph, stereographic]

theorem chartZeroOPH_inverse_value (x : E4) :
    chartZeroOPH.symm x = stereoInvFun neg_north_norm (tailNegEquiv ((2 : ℝ) • x)) := by
  simp [chartZeroOPH, halfHomeomorph, stereographic]

theorem chartInfinityOPH_inverse_value (x : E4) :
    chartInfinityOPH.symm x =
      stereoInvFun north_norm (reflectedTailPosEquiv ((2 : ℝ) • x)) := by
  simp [chartInfinityOPH, halfHomeomorph, stereographic]

theorem chartZeroOPH_inverse_literal (x : E4) : chartZeroOPH.symm x = chartZero x := by
  rw [chartZeroOPH_inverse_value]
  apply Subtype.ext
  change (stereoInvFun neg_north_norm (tailNegEquiv ((2 : ℝ) • x)) : E5) = chartZeroAmbient x
  rw [stereoInvFun_apply]
  rw [tailNegEquiv.norm_map]
  have hc : ((tailNegEquiv ((2 : ℝ) • x) : (ℝ ∙ (-north))ᗮ) : E5) =
      tail ((2 : ℝ) • x) := rfl
  rw [hc]
  ext i
  fin_cases i <;>
    simp [tailNegEquiv, tailNegPerp, tail, north,
      chartZero, chartZeroAmbient, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] <;>
    field_simp <;> ring

theorem chartInfinityOPH_inverse_literal (x : E4) :
    chartInfinityOPH.symm x = chartInfinity x := by
  rw [chartInfinityOPH_inverse_value]
  apply Subtype.ext
  change (stereoInvFun north_norm (reflectedTailPosEquiv ((2 : ℝ) • x)) : E5) =
    chartInfinityAmbient x
  rw [stereoInvFun_apply]
  rw [reflectedTailPosEquiv.norm_map]
  have hc : ((reflectedTailPosEquiv ((2 : ℝ) • x) : (ℝ ∙ north)ᗮ) : E5) =
      tail (reflectFirst ((2 : ℝ) • x)) := rfl
  rw [hc]
  ext i
  fin_cases i <;>
    simp [reflectedTailPosEquiv, reflectionIsometry,
      reflectFirst, tailPosEquiv, tailPosPerp, tail, north,
      chartInfinity, chartInfinityAmbient, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_succ] <;> field_simp <;> ring

theorem chartZero_inverse (x : E4) : chartZeroOPH (chartZero x) = x := by
  rw [← chartZeroOPH_inverse_literal]
  exact chartZeroOPH.right_inv (by simp [chartZeroOPH])

theorem chartInfinity_inverse (x : E4) : chartInfinityOPH (chartInfinity x) = x := by
  rw [← chartInfinityOPH_inverse_literal]
  exact chartInfinityOPH.right_inv (by simp [chartInfinityOPH])

theorem chartZero_source (p : S4) :
    p ∈ chartZeroOPH.source ↔ (p : E5) ≠ -north := by
  simp [chartZeroOPH, Subtype.ext_iff]

theorem chartInfinity_source (p : S4) :
    p ∈ chartInfinityOPH.source ↔ (p : E5) ≠ north := by
  simp [chartInfinityOPH, Subtype.ext_iff]

theorem chartZero_target : chartZeroOPH.target = Set.univ := by simp [chartZeroOPH]
theorem chartInfinity_target : chartInfinityOPH.target = Set.univ := by simp [chartInfinityOPH]

theorem chartZero_leftInverse (p : S4) (hp : (p : E5) ≠ -north) :
    chartZero (chartZeroOPH p) = p := by
  rw [← chartZeroOPH_inverse_literal]
  exact chartZeroOPH.left_inv ((chartZero_source p).mpr hp)

theorem chartInfinity_leftInverse (p : S4) (hp : (p : E5) ≠ north) :
    chartInfinity (chartInfinityOPH p) = p := by
  rw [← chartInfinityOPH_inverse_literal]
  exact chartInfinityOPH.left_inv ((chartInfinity_source p).mpr hp)

theorem chart_overlap (x : E4) (hx : x ≠ 0) :
    chartInfinity ((‖x‖ ^ 2)⁻¹ • reflectFirst x) = chartZero x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ hn
  have href : ‖reflectFirst x‖ = ‖x‖ := reflectionIsometry.norm_map x
  apply Subtype.ext
  ext i
  fin_cases i <;>
    simp only [chartInfinity, chartZero, chartInfinityAmbient, chartZeroAmbient,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (sq_nonneg ‖x‖), href] <;>
    simp [reflectFirst] <;> field_simp <;> ring

theorem gamma_fixed_iff (ν : ℕ) (hν : 1 < ν) (p : S4) :
    gamma ν (by omega) p = p ↔ p ∈ axis := by
  let θ : ℝ := 2 * Real.pi / (ν : ℝ)
  have hνr : (1 : ℝ) < ν := by exact_mod_cast hν
  have hθpos : 0 < θ := by dsimp [θ]; positivity
  have hθlt : θ < 2 * Real.pi := by
    dsimp [θ]
    exact div_lt_self Real.two_pi_pos hνr
  have hcne : Real.cos θ ≠ 1 := by
    intro hc
    have hθzero := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hθlt).mp hc
    linarith
  have hc : Real.cos θ < 1 := lt_of_le_of_ne (Real.cos_le_one θ) hcne
  constructor
  · intro hfix
    have h3 := congrArg (fun q : S4 => (q : E5) 3) hfix
    have h4 := congrArg (fun q : S4 => (q : E5) 4) hfix
    change Real.cos θ * p.1 3 - Real.sin θ * p.1 4 = p.1 3 at h3
    change Real.sin θ * p.1 3 + Real.cos θ * p.1 4 = p.1 4 at h4
    have htrig := Real.sin_sq_add_cos_sq θ
    have hnonzero : Real.cos θ - 1 ≠ 0 := by linarith
    have hpositive : 0 < (Real.cos θ - 1) ^ 2 := sq_pos_of_ne_zero hnonzero
    have hd : 0 < (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 := by
      nlinarith [sq_nonneg (Real.sin θ)]
    have hx3 : ((Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2) * p.1 3 = 0 := by
      linear_combination (Real.cos θ - 1) * h3 + Real.sin θ * h4
    have hx4 : ((Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2) * p.1 4 = 0 := by
      linear_combination -Real.sin θ * h3 + (Real.cos θ - 1) * h4
    exact ⟨(mul_eq_zero.mp hx3).resolve_left (ne_of_gt hd),
      (mul_eq_zero.mp hx4).resolve_left (ne_of_gt hd)⟩
  · intro hp
    exact axis_fixed θ p hp

theorem chartZeroAmbient_smooth : ContDiff ℝ ∞ chartZeroAmbient := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i <;>
    simp [chartZeroAmbient, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] <;>
    fun_prop (disch := first | positivity | (intro x; positivity))

theorem chartInfinityAmbient_smooth : ContDiff ℝ ∞ chartInfinityAmbient := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i <;>
    simp [chartInfinityAmbient, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] <;>
    fun_prop (disch := first | positivity | (intro x; positivity))

theorem chartZero_smooth : ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ chartZero := by
  apply ContMDiff.codRestrict_sphere (n := 4) chartZeroAmbient_smooth.contMDiff

theorem chartInfinity_smooth : ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ chartInfinity := by
  apply ContMDiff.codRestrict_sphere (n := 4) chartInfinityAmbient_smooth.contMDiff

theorem chartZeroOPH_smooth :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ chartZeroOPH chartZeroOPH.source := by
  have hmaps : Set.MapsTo ((↑) : S4 → E5) chartZeroOPH.source
      {x | innerSL ℝ (-north) x ≠ 1} := by
    intro p hp hinner
    have hpole := (inner_eq_one_iff_of_norm_eq_one neg_north_norm
      (mem_sphere_zero_iff_norm.mp p.2)).mp hinner
    exact (chartZero_source p).mp hp hpole.symm
  have hco : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ ((↑) : S4 → E5) := contMDiff_coe_sphere
  have hs := (contDiffOn_stereoToFun (v := -north) (n := ∞)).contMDiffOn.comp
    hco.contMDiffOn hmaps
  have ht := tailNegEquiv.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn hs
  have hhalf := (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E4).contDiff.contMDiff).comp_contMDiffOn ht
  convert hhalf using 1
  ext p
  simp [chartZeroOPH_value, Function.comp_def]

theorem chartInfinityOPH_smooth :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ chartInfinityOPH chartInfinityOPH.source := by
  have hmaps : Set.MapsTo ((↑) : S4 → E5) chartInfinityOPH.source
      {x | innerSL ℝ north x ≠ 1} := by
    intro p hp hinner
    have hpole := (inner_eq_one_iff_of_norm_eq_one north_norm
      (mem_sphere_zero_iff_norm.mp p.2)).mp hinner
    exact (chartInfinity_source p).mp hp hpole.symm
  have hco : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ ((↑) : S4 → E5) := contMDiff_coe_sphere
  have hs := (contDiffOn_stereoToFun (v := north) (n := ∞)).contMDiffOn.comp
    hco.contMDiffOn hmaps
  have ht := reflectedTailPosEquiv.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn hs
  have hhalf := (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E4).contDiff.contMDiff).comp_contMDiffOn ht
  convert hhalf using 1
  ext p
  simp [chartInfinityOPH_value, Function.comp_def]

theorem jointAmbient_smooth :
    ContDiff ℝ ∞ (fun q : ℝ × E5 => ambientRotate q.1 q.2) := by
  have hc : ContDiff ℝ ∞ (fun q : ℝ × E5 => Real.cos q.1) :=
    Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ (fun q : ℝ × E5 => Real.sin q.1) :=
    Real.contDiff_sin.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ (fun q : ℝ × E5 => q.2 3) := by fun_prop
  have h4 : ContDiff ℝ ∞ (fun q : ℝ × E5 => q.2 4) := by fun_prop
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i <;> simp [ambientRotate] <;>
    first | fun_prop | exact (hc.mul h3).sub (hs.mul h4) | exact (hs.mul h3).add (hc.mul h4)

theorem jointSphereRotate_smooth :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞
      (fun q : ℝ × S4 => sphereRotate q.1 q.2) := by
  have hambient : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, E5) ∞
      (fun q : ℝ × S4 => ambientRotate q.1 q.2.1) := by
    exact jointAmbient_smooth.contMDiff.comp
      (contMDiff_fst.prodMk_space ((contMDiff_coe_sphere (E := E5) (n := 4)).comp contMDiff_snd))
  apply ContMDiff.codRestrict_sphere (n := 4) hambient

theorem sphereRotate_smooth (θ : ℝ) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (sphereRotate θ) := by
  exact jointSphereRotate_smooth.comp (contMDiff_const.prodMk contMDiff_id)

theorem rotation_inner (θ : ℝ) (a b : E5) :
    ⟪ambientRotate θ a, ambientRotate θ b⟫_ℝ = ⟪a, b⟫_ℝ := by
  exact (rotationIsometry θ).inner_map_map a b

theorem rotation_tangent_ambient (θ : ℝ) (p v w : E5)
    (hpv : ⟪p, v⟫_ℝ = 0) (hpw : ⟪p, w⟫_ℝ = 0) :
    ⟪ambientRotate θ p, ambientRotate θ v⟫_ℝ = 0 ∧
    ⟪ambientRotate θ p, ambientRotate θ w⟫_ℝ = 0 ∧
    ⟪ambientRotate θ v, ambientRotate θ w⟫_ℝ = ⟪v, w⟫_ℝ := by
  simp [rotation_inner, hpv, hpw]

theorem sphereRotate_mfderiv_coe (θ : ℝ) (p : S4)
    (v : TangentSpace (𝓡 4) p) :
    NormedSpace.fromTangentSpace ((sphereRotate θ p : S4) : E5)
      ((mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) (sphereRotate θ p))
        ((mfderiv (𝓡 4) (𝓡 4) (sphereRotate θ) p) v)) =
      ambientRotate θ (NormedSpace.fromTangentSpace (p : E5)
        ((mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) p) v)) := by
  let L : E5 →L[ℝ] E5 := (rotationIsometry θ).toContinuousLinearEquiv.toContinuousLinearMap
  have hf := (sphereRotate_smooth θ).mdifferentiableAt (x := p) (by simp)
  have hg := (contMDiff_coe_sphere (E := E5) (n := 4) (m := ∞)).mdifferentiableAt
    (x := sphereRotate θ p) (by simp)
  have hg0 := (contMDiff_coe_sphere (E := E5) (n := 4) (m := ∞)).mdifferentiableAt
    (x := p) (by simp)
  have hL : MDifferentiableAt 𝓘(ℝ, E5) 𝓘(ℝ, E5) L (p : E5) :=
    (L.contDiff.contMDiff : ContMDiff 𝓘(ℝ, E5) 𝓘(ℝ, E5) ∞ L).mdifferentiableAt (by simp)
  have hco : ((↑) : S4 → E5) ∘ sphereRotate θ = L ∘ ((↑) : S4 → E5) := by
    funext q
    rfl
  have hleft := mvfderiv_comp_apply (I' := 𝓡 4) (I := 𝓡 4) p hg hf v
  have hright := mvfderiv_comp_apply (I' := 𝓡 4) (I := 𝓘(ℝ, E5)) p hL hg0 v
  rw [hco] at hleft
  have hh := hleft.symm.trans hright
  change NormedSpace.fromTangentSpace ((sphereRotate θ p : S4) : E5)
      ((mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) (sphereRotate θ p))
        ((mfderiv (𝓡 4) (𝓡 4) (sphereRotate θ) p) v)) =
    L (NormedSpace.fromTangentSpace (p : E5)
      ((mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) p) v))
  simpa [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] using hh

theorem sphereRotate_tangent_inner (θ : ℝ) (p : S4)
    (v w : TangentSpace (𝓡 4) p) :
    roundTangentInner (sphereRotate θ p)
      ((mfderiv (𝓡 4) (𝓡 4) (sphereRotate θ) p) v)
      ((mfderiv (𝓡 4) (𝓡 4) (sphereRotate θ) p) w) =
    roundTangentInner p v w := by
  simp only [roundTangentInner, sphereRotate_mfderiv_coe, rotation_inner]

/-- All maps are concrete maps on the actual unit sphere, not an abstract replacement. -/
structure CyclicGeometryData where
  R : ℝ → E5 ≃ₗᵢ[ℝ] E5
  rotate : ℝ → S4 → S4
  generator : (ν : ℕ) → 0 < ν → S4 → S4
  axialReflection : E4 → E4
  normalAction : ℝ → E4 → E4
  chart0 : E4 → S4
  chartInf : E4 → S4
  chart0OPH : OpenPartialHomeomorph S4 E4
  chartInfOPH : OpenPartialHomeomorph S4 E4
  fixedAxis : Set S4
  tangentInner : (p : S4) → TangentSpace (𝓡 4) p → TangentSpace (𝓡 4) p → ℝ

def cyclicGeometry : CyclicGeometryData where
  R := rotationIsometry
  rotate := sphereRotate
  generator := gamma
  axialReflection := reflectFirst
  normalAction := normalRotate
  chart0 := chartZero
  chartInf := chartInfinity
  chart0OPH := chartZeroOPH
  chartInfOPH := chartInfinityOPH
  fixedAxis := axis
  tangentInner := roundTangentInner

theorem cyclicGeometry_full_value :
    cyclicGeometry = ({
      R := rotationIsometry
      rotate := sphereRotate
      generator := gamma
      axialReflection := reflectFirst
      normalAction := normalRotate
      chart0 := chartZero
      chartInf := chartInfinity
      chart0OPH := chartZeroOPH
      chartInfOPH := chartInfinityOPH
      fixedAxis := axis
      tangentInner := roundTangentInner
    } : CyclicGeometryData) := rfl

theorem cyclicGeometry_values :
    cyclicGeometry.R = rotationIsometry ∧ cyclicGeometry.rotate = sphereRotate ∧
    cyclicGeometry.generator = gamma ∧ cyclicGeometry.axialReflection = reflectFirst ∧
    cyclicGeometry.normalAction = normalRotate ∧
    cyclicGeometry.chart0 = chartZero ∧ cyclicGeometry.chartInf = chartInfinity ∧
    cyclicGeometry.chart0OPH = chartZeroOPH ∧ cyclicGeometry.chartInfOPH = chartInfinityOPH ∧
    cyclicGeometry.fixedAxis = axis ∧ cyclicGeometry.tangentInner = roundTangentInner := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rotationIsometry_value (θ : ℝ) (a : E5) :
    rotationIsometry θ a = !₂[a 0, a 1, a 2,
      Real.cos θ * a 3 - Real.sin θ * a 4,
      Real.sin θ * a 3 + Real.cos θ * a 4] := rfl

theorem sphereRotate_value (θ : ℝ) (p : S4) :
    (sphereRotate θ p : E5) = ambientRotate θ p.1 := rfl

theorem gamma_value (ν : ℕ) (h : 0 < ν) :
    gamma ν h = sphereRotate (2 * Real.pi / (ν : ℝ)) := rfl

theorem reflectFirst_value (x : E4) : reflectFirst x = !₂[-x 0, x 1, x 2, x 3] := rfl

theorem normalRotate_value (θ : ℝ) (x : E4) :
    normalRotate θ x = !₂[x 0, x 1,
      Real.cos θ * x 2 - Real.sin θ * x 3,
      Real.sin θ * x 2 + Real.cos θ * x 3] := rfl

theorem chartZero_value (x : E4) : (chartZero x : E5) = chartZeroAmbient x := rfl
theorem chartInfinity_value (x : E4) :
    (chartInfinity x : E5) = chartInfinityAmbient x := rfl

theorem chartZero_full_value : ((↑) : S4 → E5) ∘ chartZero = chartZeroAmbient := rfl
theorem chartInfinity_full_value : ((↑) : S4 → E5) ∘ chartInfinity = chartInfinityAmbient := rfl
theorem sphereRotate_full_value (θ : ℝ) :
    ((↑) : S4 → E5) ∘ sphereRotate θ = ambientRotate θ ∘ ((↑) : S4 → E5) := rfl
theorem rotationIsometry_full_value (θ : ℝ) :
    (rotationIsometry θ : E5 → E5) = ambientRotate θ := rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "ROUND_S4:WHOLE:NOT_PASS"; err.flush

theorem rotation_contract :
    (∀ θ φ : ℝ, ∀ p : S4,
      sphereRotate θ (sphereRotate φ p) = sphereRotate (θ + φ) p) ∧
    (∀ p : S4, sphereRotate 0 p = p) ∧
    (∀ θ : ℝ, ∀ p : S4, sphereRotate (θ + 2 * Real.pi) p = sphereRotate θ p) ∧
    (∀ ν : ℕ, ∀ h : 0 < ν, ∀ p : S4, (gamma ν h)^[ν] p = p) ∧
    (∀ p : S4, gamma 1 (by decide) p = p) := by
  exact ⟨sphereRotate_add, sphereRotate_zero, sphereRotate_period, gamma_iterate, gamma_one⟩

theorem fixedAxis_contract :
    (∀ θ : ℝ, ∀ p : S4, p ∈ axis → sphereRotate θ p = p) ∧
    (∀ ν : ℕ, ∀ hν : 1 < ν, ∀ p : S4, gamma ν (by omega) p = p ↔ p ∈ axis) := by
  exact ⟨axis_fixed, gamma_fixed_iff⟩

theorem smooth_contract :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞
      (fun q : ℝ × S4 => sphereRotate q.1 q.2) ∧
    ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ chartZero ∧
    ContMDiff 𝓘(ℝ, E4) (𝓡 4) ∞ chartInfinity ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ chartZeroOPH chartZeroOPH.source ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ chartInfinityOPH chartInfinityOPH.source := by
  exact ⟨jointSphereRotate_smooth, chartZero_smooth, chartInfinity_smooth,
    chartZeroOPH_smooth, chartInfinityOPH_smooth⟩

theorem metric_contract :
    (∀ θ : ℝ, Isometry (sphereRotate θ)) ∧
    (∀ θ : ℝ, ∀ a b : E5,
      ⟪ambientRotate θ a, ambientRotate θ b⟫_ℝ = ⟪a, b⟫_ℝ) ∧
    (∀ θ : ℝ, ∀ p : S4, ∀ v w : TangentSpace (𝓡 4) p,
      roundTangentInner (sphereRotate θ p)
        ((mfderiv (𝓡 4) (𝓡 4) (sphereRotate θ) p) v)
        ((mfderiv (𝓡 4) (𝓡 4) (sphereRotate θ) p) w) =
      roundTangentInner p v w) := by
  exact ⟨sphereRotate_isometry, rotation_inner, sphereRotate_tangent_inner⟩

theorem chart_action_contract :
    (∀ θ : ℝ, ∀ x : E4, sphereRotate θ (chartZero x) = chartZero (normalRotate θ x)) ∧
    (∀ θ : ℝ, ∀ x : E4,
      sphereRotate θ (chartInfinity x) = chartInfinity (normalRotate θ x)) ∧
    (∀ θ : ℝ, ∀ x : E4,
      reflectFirst (normalRotate θ x) = normalRotate θ (reflectFirst x)) ∧
    (∀ x : E4, x ≠ 0 →
      chartInfinity ((‖x‖ ^ 2)⁻¹ • reflectFirst x) = chartZero x) := by
  exact ⟨chartZero_equivariant, chartInfinity_equivariant,
    reflectFirst_normalRotate, chart_overlap⟩

theorem chart_inverse_contract :
    (∀ x : E4, chartZeroOPH.symm x = chartZero x ∧ chartZeroOPH (chartZero x) = x) ∧
    (∀ x : E4, chartInfinityOPH.symm x = chartInfinity x ∧
      chartInfinityOPH (chartInfinity x) = x) ∧
    (∀ p : S4, (p : E5) ≠ -north → chartZero (chartZeroOPH p) = p) ∧
    (∀ p : S4, (p : E5) ≠ north → chartInfinity (chartInfinityOPH p) = p) ∧
    (∀ p : S4, p ∈ chartZeroOPH.source ↔ (p : E5) ≠ -north) ∧
    (∀ p : S4, p ∈ chartInfinityOPH.source ↔ (p : E5) ≠ north) ∧
    chartZeroOPH.target = Set.univ ∧ chartInfinityOPH.target = Set.univ := by
  exact ⟨fun x => ⟨chartZeroOPH_inverse_literal x, chartZero_inverse x⟩,
    fun x => ⟨chartInfinityOPH_inverse_literal x, chartInfinity_inverse x⟩,
    chartZero_leftInverse, chartInfinity_leftInverse, chartZero_source,
    chartInfinity_source, chartZero_target, chartInfinity_target⟩

run_cmd do let err ← IO.getStderr; err.putStrLn "ROUND_S4:SOURCE_EOF:NOT_PASS"; err.flush

end KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry
