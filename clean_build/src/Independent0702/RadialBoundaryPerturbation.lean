import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Radial perturbation at a zero boundary

SOURCE_ONLY: this file has not been compiled or kernel-checked by its author.
The root agent owns compilation and acceptance.

The construction is `exp (-epsilon * rho x) • f x`.  These are general analytic
helpers, with no disk, embedding, neatness, or existence conclusion.  In particular,
they do not change the assumptions of `AllProperDomain.Goal`.  No finite-dimensional
assumption is needed: the source and target may later be instantiated by
`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 4)`.
-/

noncomputable section

open scoped Topology InnerProductSpace

namespace Independent0702.RadialBoundaryPerturbation

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

section NormedTarget

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Exponentially attenuate the value of `f` by the scalar function `rho`. -/
def radialPerturb (ε : ℝ) (ρ : E → ℝ) (f : E → F) (x : E) : F :=
  Real.exp (-ε * ρ x) • f x

@[simp]
theorem radialPerturb_zero (ρ : E → ℝ) (f : E → F) :
    radialPerturb 0 ρ f = f := by
  funext x
  simp [radialPerturb]

/-- Every zero of `rho`, in particular the intended boundary, is fixed. -/
theorem radialPerturb_eq_of_rho_eq_zero
    {ε : ℝ} {ρ : E → ℝ} {f : E → F} {p : E} (hρ0 : ρ p = 0) :
    radialPerturb ε ρ f p = f p := by
  simp [radialPerturb, hρ0]

/-- Values are unchanged on any core on which `rho` vanishes. -/
theorem radialPerturb_eqOn_of_rho_eq_zero
    {ε : ℝ} {ρ : E → ℝ} {f : E → F} {U : Set E}
    (hρ : Set.EqOn ρ (fun _ => 0) U) :
    Set.EqOn (radialPerturb ε ρ f) f U := by
  intro p hp
  exact radialPerturb_eq_of_rho_eq_zero (hρ hp)

/-- Vanishing on a neighbourhood gives equality of germs, without regularity assumptions. -/
theorem eventuallyEq_radialPerturb_of_rho_eq_zero
    {ε : ℝ} {ρ : E → ℝ} {f : E → F} {p : E} {U : Set E}
    (hU : U ∈ 𝓝 p) (hρ : Set.EqOn ρ (fun _ => 0) U) :
    radialPerturb ε ρ f =ᶠ[𝓝 p] f := by
  filter_upwards [hU] with x hx
  exact radialPerturb_eq_of_rho_eq_zero (hρ hx)

/-- The derivative is unchanged where the perturbation is identically zero nearby. -/
theorem fderiv_radialPerturb_eq_of_rho_zero_nhds
    {ε : ℝ} {ρ : E → ℝ} {f : E → F} {p : E} {U : Set E}
    (hU : U ∈ 𝓝 p) (hρ : Set.EqOn ρ (fun _ => 0) U) :
    fderiv ℝ (radialPerturb ε ρ f) p = fderiv ℝ f p := by
  exact (eventuallyEq_radialPerturb_of_rho_eq_zero
    (ε := ε) (f := f) hU hρ).fderiv_eq

/-- On an open core, both values and derivatives of `f` are preserved. -/
theorem fderiv_radialPerturb_eqOn_of_isOpen
    {ε : ℝ} {ρ : E → ℝ} {f : E → F} {U : Set E}
    (hU : IsOpen U) (hρ : Set.EqOn ρ (fun _ => 0) U) :
    Set.EqOn (fderiv ℝ (radialPerturb ε ρ f)) (fderiv ℝ f) U := by
  intro p hp
  exact fderiv_radialPerturb_eq_of_rho_zero_nhds (hU.mem_nhds hp) hρ

/-- Fixed-parameter smoothness, for every differentiability order including infinity. -/
theorem contDiff_radialPerturb
    {n : WithTop ℕ∞} {ρ : E → ℝ} {f : E → F}
    (hρ : ContDiff ℝ n ρ) (hf : ContDiff ℝ n f) (ε : ℝ) :
    ContDiff ℝ n (radialPerturb ε ρ f) := by
  unfold radialPerturb
  simpa only [radialPerturb, Pi.smul_def', Pi.smul_apply, smul_eq_mul] using
    ((ContDiff.const_smul (-ε) hρ).exp.smul hf)

/-- The whole deformation is jointly smooth in the parameter and the source point. -/
theorem contDiff_radialPerturb_joint
    {n : WithTop ℕ∞} {ρ : E → ℝ} {f : E → F}
    (hρ : ContDiff ℝ n ρ) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun z : ℝ × E => radialPerturb z.1 ρ f z.2) := by
  have hε : ContDiff ℝ n (fun z : ℝ × E => -z.1) := contDiff_fst.neg
  have hρ' : ContDiff ℝ n (fun z : ℝ × E => ρ z.2) := hρ.comp contDiff_snd
  have hf' : ContDiff ℝ n (fun z : ℝ × E => f z.2) := hf.comp contDiff_snd
  simpa only [radialPerturb, Pi.smul_def', Pi.smul_apply] using (hε.mul hρ').exp.smul hf'

/-- Exact product and chain rule, before specializing to a zero of `rho`. -/
theorem hasFDerivAt_radialPerturb
    {ε : ℝ} {ρ : E → ℝ} {f : E → F} {p : E}
    {ρ' : E →L[ℝ] ℝ} {f' : E →L[ℝ] F}
    (hρ : HasFDerivAt ρ ρ' p) (hf : HasFDerivAt f f' p) :
    HasFDerivAt (radialPerturb ε ρ f)
      (Real.exp (-ε * ρ p) • f' +
        (Real.exp (-ε * ρ p) • ((-ε) • ρ')).smulRight (f p)) p := by
  unfold radialPerturb
  simpa only [radialPerturb, Pi.smul_def', Pi.smul_apply, smul_eq_mul] using
    ((hρ.const_smul (-ε)).exp.smul hf)

/-- Exact formula for the total Frechet derivative. -/
theorem fderiv_radialPerturb
    {ε : ℝ} {ρ : E → ℝ} {f : E → F} {p : E}
    (hρ : DifferentiableAt ℝ ρ p) (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (radialPerturb ε ρ f) p =
      Real.exp (-ε * ρ p) • fderiv ℝ f p +
        (Real.exp (-ε * ρ p) • ((-ε) • fderiv ℝ ρ p)).smulRight (f p) := by
  exact (hasFDerivAt_radialPerturb hρ.hasFDerivAt hf.hasFDerivAt).fderiv

/-- At a zero of `rho`, the exponential factor equals one. -/
theorem fderiv_radialPerturb_at_zero
    {ε : ℝ} {ρ : E → ℝ} {f : E → F} {p : E}
    (hρ : DifferentiableAt ℝ ρ p) (hf : DifferentiableAt ℝ f p)
    (hρ0 : ρ p = 0) :
    fderiv ℝ (radialPerturb ε ρ f) p =
      fderiv ℝ f p + ((-ε) • fderiv ℝ ρ p).smulRight (f p) := by
  simpa only [hρ0, mul_zero, Real.exp_zero, one_smul] using
    (fderiv_radialPerturb (ε := ε) hρ hf)

/-- Pointwise form of the boundary derivative formula, with its sign explicit. -/
theorem fderiv_radialPerturb_at_zero_apply
    {ε : ℝ} {ρ : E → ℝ} {f : E → F} {p v : E}
    (hρ : DifferentiableAt ℝ ρ p) (hf : DifferentiableAt ℝ f p)
    (hρ0 : ρ p = 0) :
    fderiv ℝ (radialPerturb ε ρ f) p v =
      fderiv ℝ f p v + ((-ε) * fderiv ℝ ρ p v) • f p := by
  rw [fderiv_radialPerturb_at_zero hρ hf hρ0]
  rfl

/-- If `d rho(v) = -a`, the new outward component is exactly `a * epsilon`. -/
theorem fderiv_radialPerturb_radial
    {ε a : ℝ} {ρ : E → ℝ} {f : E → F} {p v : E}
    (hρ : DifferentiableAt ℝ ρ p) (hf : DifferentiableAt ℝ f p)
    (hρ0 : ρ p = 0) (hρv : fderiv ℝ ρ p v = -a) :
    fderiv ℝ (radialPerturb ε ρ f) p v =
      fderiv ℝ f p v + (a * ε) • f p := by
  rw [fderiv_radialPerturb_at_zero_apply hρ hf hρ0, hρv,
    neg_mul_neg, mul_comm ε a]

/-- The norm changes by precisely the positive exponential factor. -/
theorem norm_radialPerturb (ε : ℝ) (ρ : E → ℝ) (f : E → F) (p : E) :
    ‖radialPerturb ε ρ f p‖ = Real.exp (-ε * ρ p) * ‖f p‖ := by
  rw [radialPerturb, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- A nonnegative parameter and a nonnegative cutoff cannot increase the norm. -/
theorem norm_radialPerturb_le
    {ε : ℝ} {ρ : E → ℝ} {f : E → F} {p : E}
    (hε : 0 ≤ ε) (hρp : 0 ≤ ρ p) :
    ‖radialPerturb ε ρ f p‖ ≤ ‖f p‖ := by
  rw [norm_radialPerturb]
  have harg : -ε * ρ p ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) hρp
  calc
    Real.exp (-ε * ρ p) * ‖f p‖ ≤ 1 * ‖f p‖ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr harg) (norm_nonneg _)
    _ = ‖f p‖ := one_mul _

end NormedTarget

section InnerProductTarget

variable {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- At the unit sphere the extra boundary pairing is exactly `a * epsilon`. -/
theorem inner_fderiv_radialPerturb_at_zero
    {ε a : ℝ} {ρ : E → ℝ} {f : E → F} {p v : E}
    (hρ : DifferentiableAt ℝ ρ p) (hf : DifferentiableAt ℝ f p)
    (hρ0 : ρ p = 0) (hρv : fderiv ℝ ρ p v = -a) (hnorm : ‖f p‖ = 1) :
    ⟪f p, fderiv ℝ (radialPerturb ε ρ f) p v⟫_ℝ =
      ⟪f p, fderiv ℝ f p v⟫_ℝ + a * ε := by
  rw [fderiv_radialPerturb_radial hρ hf hρ0 hρv]
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    hnorm, one_pow, mul_one]

/-- A weakly outward original derivative becomes strictly outward for every positive parameter. -/
theorem inner_fderiv_radialPerturb_pos
    {ε a : ℝ} {ρ : E → ℝ} {f : E → F} {p v : E}
    (hρ : DifferentiableAt ℝ ρ p) (hf : DifferentiableAt ℝ f p)
    (hρ0 : ρ p = 0) (hρv : fderiv ℝ ρ p v = -a) (hnorm : ‖f p‖ = 1)
    (hinner : 0 ≤ ⟪f p, fderiv ℝ f p v⟫_ℝ) (hε : 0 < ε) (ha : 0 < a) :
    0 < ⟪f p, fderiv ℝ (radialPerturb ε ρ f) p v⟫_ℝ := by
  rw [inner_fderiv_radialPerturb_at_zero hρ hf hρ0 hρv hnorm]
  exact add_pos_of_nonneg_of_pos hinner (mul_pos ha hε)

/-- The same positive pairing, written using the actual perturbed boundary value. -/
theorem inner_radialPerturb_fderiv_pos
    {ε a : ℝ} {ρ : E → ℝ} {f : E → F} {p v : E}
    (hρ : DifferentiableAt ℝ ρ p) (hf : DifferentiableAt ℝ f p)
    (hρ0 : ρ p = 0) (hρv : fderiv ℝ ρ p v = -a) (hnorm : ‖f p‖ = 1)
    (hinner : 0 ≤ ⟪f p, fderiv ℝ f p v⟫_ℝ) (hε : 0 < ε) (ha : 0 < a) :
    0 < ⟪radialPerturb ε ρ f p, fderiv ℝ (radialPerturb ε ρ f) p v⟫_ℝ := by
  rw [radialPerturb_eq_of_rho_eq_zero hρ0]
  exact inner_fderiv_radialPerturb_pos hρ hf hρ0 hρv hnorm hinner hε ha

end InnerProductTarget

end Independent0702.RadialBoundaryPerturbation
