import TauCeti.Analysis.Calculus.Hadamard
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-!
# Actual smooth weighted cusp blow-up

Repeated global parametric Hadamard factorization constructs the coefficients
of the weighted blow-up. No smooth extension of a quotient, limit, even-square
division, or local Reidemeister equivalence is assumed.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CuspBlowup

abbrev Plane := Fin 2 → ℝ
abbrev Variables := ℝ × (ℝ × ℝ)

section ParametricTaylor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual spatial partial derivative. -/
def partialS (F : ℝ × ℝ → E) (x : ℝ × ℝ) : E := fderiv ℝ F x (0, 1)

/-- The actual time partial derivative. -/
def partialT (F : ℝ × ℝ → E) (x : ℝ × ℝ) : E := fderiv ℝ F x (1, 0)

theorem partialS_contDiff {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (partialS F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

theorem partialT_contDiff {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (partialT F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

theorem hasDerivAt_spatial {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) (t s : ℝ) :
    HasDerivAt (fun u : ℝ => F (t, u)) (partialS F (t, s)) s :=
  (hF.differentiable (by simp) (t, s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))

theorem hasDerivAt_time {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) (t s : ℝ) :
    HasDerivAt (fun u : ℝ => F (u, s)) (partialT F (t, s)) t :=
  (hF.differentiable (by simp) (t, s)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))

variable [CompleteSpace E]

/-- The Hadamard coefficient in the spatial variable, with the time retained as a parameter. -/
def spatialFactor (F : ℝ × ℝ → E) (x : ℝ × ℝ) : E :=
  hadamardFactor F (x.1, 0) x (0, 1)

/-- Moving-basepoint Hadamard coefficients are globally jointly smooth, by compact parameter integration. -/
theorem spatialFactor_contDiff {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (spatialFactor F) := by
  have he (x : ℝ × ℝ) : hadamardFactor F (x.1, 0) x =
      ∫ u in Icc (0 : ℝ) 1, fderiv ℝ F (x.1, u * x.2) := by
    rw [hadamardFactor_eq_integral_Icc]
    change (∫ u in Icc (0 : ℝ) 1, fderiv ℝ F ((x.1, 0) + u • (x - (x.1, 0)))) = _
    congr 1
    funext u
    congr 1
    ext <;> simp [smul_eq_mul]
  have hi : ContDiff ℝ ∞ (fun x : ℝ × ℝ =>
      ∫ u in Icc (0 : ℝ) 1, fderiv ℝ F (x.1, u * x.2)) := by
    apply contDiff_integral_Icc_of_contDiff (⊤ : ℕ∞)
    exact (hF.fderiv_right (by simp)).comp
      (contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd))
  have hh : ContDiff ℝ ∞ (fun x : ℝ × ℝ => hadamardFactor F (x.1, 0) x) := by
    simpa only [he] using hi
  exact hh.clm_apply contDiff_const

@[simp] theorem spatialFactor_zero (F : ℝ × ℝ → E) (t : ℝ) :
    spatialFactor F (t, 0) = partialS F (t, 0) := by
  simp only [spatialFactor, hadamardFactor_self, partialS]

/-- Global exact first-order division in the spatial variable. -/
theorem spatialFactor_identity {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) (x : ℝ × ℝ) :
    F x - F (x.1, 0) = x.2 • spatialFactor F x := by
  have h := ContDiff.sub_eq_hadamardFactor_apply F (hF.of_le (by simp)) (x.1, 0) x
  have hv : x - (x.1, 0) = x.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hv, map_smul] at h
  exact h

def firstCoeff (F : ℝ × ℝ → E) (t : ℝ) : E := spatialFactor F (t, 0)
def secondCoeff (F : ℝ × ℝ → E) (t : ℝ) : E := spatialFactor (spatialFactor F) (t, 0)
def cubicRemainder (F : ℝ × ℝ → E) : ℝ × ℝ → E :=
  spatialFactor (spatialFactor (spatialFactor F))

theorem firstCoeff_contDiff {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (firstCoeff F) :=
  (spatialFactor_contDiff hF).comp (contDiff_id.prodMk contDiff_const)

theorem secondCoeff_contDiff {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (secondCoeff F) :=
  (spatialFactor_contDiff (spatialFactor_contDiff hF)).comp (contDiff_id.prodMk contDiff_const)

theorem cubicRemainder_contDiff {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (cubicRemainder F) :=
  spatialFactor_contDiff (spatialFactor_contDiff (spatialFactor_contDiff hF))

/-- The exact global cubic spatial expansion, with smooth parameter-dependent coefficients. -/
theorem spatial_taylor_three {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) (t s : ℝ) :
    F (t, s) - F (t, 0) = s • firstCoeff F t + s^2 • secondCoeff F t +
      s^3 • cubicRemainder F (t, s) := by
  have h₂ := (sub_eq_iff_eq_add).mp (spatialFactor_identity (spatialFactor_contDiff hF) (t, s))
  have h₃ := (sub_eq_iff_eq_add).mp
    (spatialFactor_identity (spatialFactor_contDiff (spatialFactor_contDiff hF)) (t, s))
  rw [spatialFactor_identity hF (t, s), h₂, h₃]
  dsimp only [firstCoeff, secondCoeff, cubicRemainder]
  module

/-- Differentiate the exact first-order factorization once, at every point. -/
theorem partialS_factor_identity {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) (t s : ℝ) :
    partialS F (t, s) = spatialFactor F (t, s) + s • partialS (spatialFactor F) (t, s) := by
  have he : (fun u : ℝ => F (t, u)) =
      (fun u : ℝ => F (t, 0) + u • spatialFactor F (t, u)) := by
    funext u
    exact ((sub_eq_iff_eq_add).mp (spatialFactor_identity hF (t, u))).trans (add_comm _ _)
  have hl := hasDerivAt_spatial hF t s
  rw [he] at hl
  have hr := (hasDerivAt_const s (F (t, 0))).add
    ((hasDerivAt_id s).smul (hasDerivAt_spatial (spatialFactor_contDiff hF) t s))
  exact hl.unique (by simpa only [Pi.add_apply, Pi.smul_apply, id_eq, zero_add, one_smul, add_comm] using! hr)

/-- Differentiate the factorization twice, retaining its exact remainder identity. -/
theorem partialSS_factor_identity {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) (t s : ℝ) :
    partialS (partialS F) (t, s) =
      (2 : ℝ) • partialS (spatialFactor F) (t, s) +
        s • partialS (partialS (spatialFactor F)) (t, s) := by
  have he : (fun u : ℝ => partialS F (t, u)) =
      (fun u : ℝ => spatialFactor F (t, u) + u • partialS (spatialFactor F) (t, u)) :=
    funext (fun u => partialS_factor_identity hF t u)
  have hl := hasDerivAt_spatial (partialS_contDiff hF) t s
  rw [he] at hl
  have hr := (hasDerivAt_spatial (spatialFactor_contDiff hF) t s).add
    ((hasDerivAt_id s).smul
      (hasDerivAt_spatial (partialS_contDiff (spatialFactor_contDiff hF)) t s))
  have hh := hl.unique hr
  simp only [id_eq, one_smul] at hh
  rw [hh]
  module

/-- The second coefficient is fixed by the actual second spatial derivative. -/
theorem second_normalization {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) (t : ℝ) :
    partialS (partialS F) (t, 0) = (2 : ℝ) • secondCoeff F t := by
  simpa only [zero_smul, add_zero, secondCoeff, spatialFactor_zero] using
    partialSS_factor_identity hF t 0

/-- The cubic coefficient is fixed by the actual third spatial derivative, with factor 3!. -/
theorem third_normalization {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) (t : ℝ) :
    partialS (partialS (partialS F)) (t, 0) = (6 : ℝ) • cubicRemainder F (t, 0) := by
  have he : (fun u : ℝ => partialS (partialS F) (t, u)) =
      (fun u : ℝ => (2 : ℝ) • partialS (spatialFactor F) (t, u) +
        u • partialS (partialS (spatialFactor F)) (t, u)) :=
    funext (fun u => partialSS_factor_identity hF t u)
  have hl := hasDerivAt_spatial (partialS_contDiff (partialS_contDiff hF)) t 0
  rw [he] at hl
  have hr := ((hasDerivAt_spatial (partialS_contDiff (spatialFactor_contDiff hF)) t 0).const_smul (2 : ℝ)).add
    ((hasDerivAt_id 0).smul
      (hasDerivAt_spatial (partialS_contDiff (partialS_contDiff (spatialFactor_contDiff hF))) t 0))
  have hh := hl.unique hr
  simp only [id_eq, one_smul, zero_smul, zero_add] at hh
  rw [hh, second_normalization (spatialFactor_contDiff hF) t]
  dsimp only [secondCoeff, cubicRemainder]
  module

/-- Univariate global Hadamard factor, retaining its value at zero by actual differentiation. -/
def timeFactor (g : ℝ → E) (t : ℝ) : E := hadamardFactor g 0 t 1

theorem timeFactor_contDiff {g : ℝ → E} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (timeFactor g) :=
  (ContDiff.contDiff_hadamardFactor g hg 0).clm_apply contDiff_const

theorem timeFactor_identity {g : ℝ → E} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    g t - g 0 = t • timeFactor g t := by
  have h := ContDiff.sub_eq_hadamardFactor_apply g (hg.of_le (by simp)) 0 t
  simpa only [timeFactor, ← map_smul, smul_eq_mul, mul_one, sub_zero] using h

@[simp] theorem timeFactor_zero (g : ℝ → E) : timeFactor g 0 = deriv g 0 := by
  simp only [timeFactor, hadamardFactor_self, deriv]

def firstTimeCoeff (F : ℝ × ℝ → E) : ℝ → E := timeFactor (firstCoeff F)
def secondTimeCoeff (F : ℝ × ℝ → E) : ℝ → E := timeFactor (secondCoeff F)

theorem firstTimeCoeff_contDiff {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (firstTimeCoeff F) := timeFactor_contDiff (firstCoeff_contDiff hF)

theorem secondTimeCoeff_contDiff {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (secondTimeCoeff F) := timeFactor_contDiff (secondCoeff_contDiff hF)

/-- The time factor of the first coefficient is the actual mixed partial at the origin. -/
theorem firstTimeCoeff_zero {F : ℝ × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    firstTimeCoeff F 0 = partialT (partialS F) (0, 0) := by
  have hd : HasDerivAt (firstCoeff F) (partialT (partialS F) (0, 0)) 0 := by
    rw [show firstCoeff F = (fun u : ℝ => partialS F (u, 0)) from
      funext (fun u => spatialFactor_zero F u)]
    exact hasDerivAt_time (partialS_contDiff hF) 0 0
  simpa only [firstTimeCoeff, timeFactor_zero] using hd.deriv

end ParametricTaylor

/-- Normalizations of actual partial derivatives at the cusp origin. -/
structure NormalizedCusp (γ : ℝ × ℝ → Plane) : Prop where
  smooth : ContDiff ℝ ∞ γ
  first : partialS γ (0, 0) = 0
  second : partialS (partialS γ) (0, 0) = ![2, 0]
  third_y : partialS (partialS (partialS γ)) (0, 0) 1 = 6
  mixed_y : partialT (partialS γ) (0, 0) 1 = -1

namespace NormalizedCusp
variable {γ : ℝ × ℝ → Plane}

@[simp] theorem firstCoeff_zero (h : NormalizedCusp γ) : firstCoeff γ 0 = 0 := by
  simpa only [firstCoeff, spatialFactor_zero] using h.first

@[simp] theorem secondCoeff_zero (h : NormalizedCusp γ) : secondCoeff γ 0 = ![1, 0] := by
  have hs := second_normalization h.smooth 0
  rw [h.second] at hs
  funext i
  fin_cases i
  · have hx := congrFun hs 0
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at hx
    change secondCoeff γ 0 0 = 1
    linarith
  · have hy := congrFun hs 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero] at hy
    change secondCoeff γ 0 1 = 0
    linarith

@[simp] theorem firstTimeCoeff_y_zero (h : NormalizedCusp γ) : firstTimeCoeff γ 0 1 = -1 := by
  rw [firstTimeCoeff_zero h.smooth]
  exact h.mixed_y

@[simp] theorem cubicRemainder_y_zero (h : NormalizedCusp γ) : cubicRemainder γ (0, 0) 1 = 1 := by
  have hy := congrFun (third_normalization h.smooth 0) 1
  change partialS (partialS (partialS γ)) (0, 0) 1 = 6 * cubicRemainder γ (0, 0) 1 at hy
  rw [h.third_y] at hy
  linarith

/-- The entire first coefficient has an actual smooth time factor. -/
theorem firstCoeff_factor (h : NormalizedCusp γ) (t : ℝ) : firstCoeff γ t = t • firstTimeCoeff γ t := by
  have he := timeFactor_identity (firstCoeff_contDiff h.smooth) t
  simpa only [h.firstCoeff_zero, sub_zero, firstTimeCoeff] using he

/-- The second y-coefficient has an actual smooth time factor because its value at zero vanishes. -/
theorem secondCoeff_y_factor (h : NormalizedCusp γ) (t : ℝ) : secondCoeff γ t 1 = t * secondTimeCoeff γ t 1 := by
  have he := congrFun (timeFactor_identity (secondCoeff_contDiff h.smooth) t) 1
  change secondCoeff γ t 1 - secondCoeff γ 0 1 = t * secondTimeCoeff γ t 1 at he
  simpa only [h.secondCoeff_zero, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] using he

end NormalizedCusp

/-- The explicit globally smooth weighted blow-up, with no division by δ in its definition. -/
def weightedFamily (γ : ℝ × ℝ → Plane) (p : Variables) : Plane :=
  let δ := p.1
  let τ := p.2.1
  let u := p.2.2
  ![δ * τ * u * firstTimeCoeff γ (δ^2 * τ) 0 +
      u^2 * secondCoeff γ (δ^2 * τ) 0 + δ * u^3 * cubicRemainder γ (δ^2 * τ, δ * u) 0,
    τ * u * firstTimeCoeff γ (δ^2 * τ) 1 +
      δ * τ * u^2 * secondTimeCoeff γ (δ^2 * τ) 1 + u^3 * cubicRemainder γ (δ^2 * τ, δ * u) 1]

/-- The actual weighted family is jointly C∞ in δ, τ, and u on all of R³. -/
theorem weightedFamily_contDiff {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (weightedFamily γ) := by
  have hd : ContDiff ℝ ∞ (fun p : Variables => p.1) := contDiff_fst
  have ht : ContDiff ℝ ∞ (fun p : Variables => p.2.1) := contDiff_snd.fst
  have hu : ContDiff ℝ ∞ (fun p : Variables => p.2.2) := contDiff_snd.snd
  have htime := (hd.pow 2).mul ht
  have hspace := hd.mul hu
  have hB1 (i : Fin 2) : ContDiff ℝ ∞
      (fun p : Variables => firstTimeCoeff γ (p.1^2 * p.2.1) i) :=
    ((ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).contDiff.comp
      (firstTimeCoeff_contDiff hγ)).comp htime
  have hA2 (i : Fin 2) : ContDiff ℝ ∞
      (fun p : Variables => secondCoeff γ (p.1^2 * p.2.1) i) :=
    ((ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).contDiff.comp
      (secondCoeff_contDiff hγ)).comp htime
  have hB2 (i : Fin 2) : ContDiff ℝ ∞
      (fun p : Variables => secondTimeCoeff γ (p.1^2 * p.2.1) i) :=
    ((ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).contDiff.comp
      (secondTimeCoeff_contDiff hγ)).comp htime
  have hR (i : Fin 2) : ContDiff ℝ ∞
      (fun p : Variables => cubicRemainder γ (p.1^2 * p.2.1, p.1 * p.2.2) i) :=
    ((ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).contDiff.comp
      (cubicRemainder_contDiff hγ)).comp (htime.prodMk hspace)
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact ((((hd.mul ht).mul hu).mul (hB1 0)).add ((hu.pow 2).mul (hA2 0))).add
      ((hd.mul (hu.pow 3)).mul (hR 0))
  · exact (((ht.mul hu).mul (hB1 1)).add (((hd.mul ht).mul (hu.pow 2)).mul (hB2 1))).add
      ((hu.pow 3).mul (hR 1))

/-- The first rescaled coordinate satisfies its exact multiplied quotient identity even at δ=0. -/
theorem weightedFamily_x_mul {γ : ℝ × ℝ → Plane} (h : NormalizedCusp γ) (δ τ u : ℝ) :
    δ^2 * weightedFamily γ (δ, τ, u) 0 = γ (δ^2 * τ, δ * u) 0 - γ (δ^2 * τ, 0) 0 := by
  have ht := congrFun (spatial_taylor_three h.smooth (δ^2 * τ) (δ * u)) 0
  have h1 := congrFun (h.firstCoeff_factor (δ^2 * τ)) 0
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht h1
  rw [ht, h1]
  simp only [weightedFamily, Matrix.cons_val_zero]
  ring

/-- The second rescaled coordinate satisfies its exact multiplied quotient identity even at δ=0. -/
theorem weightedFamily_y_mul {γ : ℝ × ℝ → Plane} (h : NormalizedCusp γ) (δ τ u : ℝ) :
    δ^3 * weightedFamily γ (δ, τ, u) 1 = γ (δ^2 * τ, δ * u) 1 - γ (δ^2 * τ, 0) 1 := by
  have ht := congrFun (spatial_taylor_three h.smooth (δ^2 * τ) (δ * u)) 1
  have h1 := congrFun (h.firstCoeff_factor (δ^2 * τ)) 1
  have h2 := h.secondCoeff_y_factor (δ^2 * τ)
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht h1
  rw [ht, h1, h2]
  simp only [weightedFamily, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- Away from zero the constructed smooth family is precisely the required weighted quotient. -/
theorem weightedFamily_division {γ : ℝ × ℝ → Plane} (h : NormalizedCusp γ)
    (δ τ u : ℝ) (hδ : δ ≠ 0) :
    weightedFamily γ (δ, τ, u) =
      ![(γ (δ^2 * τ, δ * u) 0 - γ (δ^2 * τ, 0) 0) / δ^2,
        (γ (δ^2 * τ, δ * u) 1 - γ (δ^2 * τ, 0) 1) / δ^3] := by
  funext i
  fin_cases i
  · apply (eq_div_iff (pow_ne_zero 2 hδ)).mpr
    exact (mul_comm _ _).trans (weightedFamily_x_mul h δ τ u)
  · apply (eq_div_iff (pow_ne_zero 3 hδ)).mpr
    exact (mul_comm _ _).trans (weightedFamily_y_mul h δ τ u)

/-- The δ=0 fiber is exactly the normalized cusp unfolding, derived from actual derivative values. -/
theorem weightedFamily_zero {γ : ℝ × ℝ → Plane} (h : NormalizedCusp γ) (τ u : ℝ) :
    weightedFamily γ (0, τ, u) = ![u^2, u^3 - τ*u] := by
  funext i
  fin_cases i
  · simp [weightedFamily, h.secondCoeff_zero]
  · simp [weightedFamily, h.firstTimeCoeff_y_zero, h.cubicRemainder_y_zero]
    ring

/-- Existence of the genuine global smooth weighted extension, without an extension/limit premise.
No collar gluing or Reidemeister equivalence is concluded by this theorem. -/
theorem exists_weighted_blowup {γ : ℝ × ℝ → Plane} (h : NormalizedCusp γ) :
    ∃ B : Variables → Plane, ContDiff ℝ ∞ B ∧
      (∀ δ τ u : ℝ, δ ≠ 0 → B (δ, τ, u) =
        ![(γ (δ^2 * τ, δ * u) 0 - γ (δ^2 * τ, 0) 0) / δ^2,
          (γ (δ^2 * τ, δ * u) 1 - γ (δ^2 * τ, 0) 1) / δ^3]) ∧
      (∀ τ u : ℝ, B (0, τ, u) = ![u^2, u^3 - τ*u]) :=
  ⟨weightedFamily γ, weightedFamily_contDiff h.smooth,
    weightedFamily_division h, weightedFamily_zero h⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.CuspBlowup



