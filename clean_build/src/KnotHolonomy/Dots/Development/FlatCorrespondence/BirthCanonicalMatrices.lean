import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthPhaseNeighborhood

/-! Exact comparison of the signed rotation construction with the frozen
positive physical pair. No comparison is asserted outside its stated domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

theorem birthConjugatedMeridian_matrix (θ s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
    (birthConjugatedMeridian θ s : Matrix2) =
    !![(Real.cos θ : ℂ) + Complex.I * ((1 - 2 * s ^ 2) * Real.sin θ : ℝ),
       (2 * s * Real.sqrt (1 - s ^ 2) * Real.sin θ : ℝ);
       -(2 * s * Real.sqrt (1 - s ^ 2) * Real.sin θ : ℝ),
       (Real.cos θ : ℂ) - Complex.I * ((1 - 2 * s ^ 2) * Real.sin θ : ℝ)] := by
  have hnonneg : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hsq := Real.sq_sqrt hnonneg
  have hc := congrArg (fun x : ℝ => Real.cos θ * x) hsq
  have hi := congrArg (fun x : ℝ => Real.sin θ * x) hsq
  simp only [pow_two] at hc hi
  change birthRotationMatrix s * SU2Characters.meridianMatrix θ * (birthRotationMatrix s)ᴴ = _
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [birthConjugatedMeridian, birthRotationMatrix, SU2Characters.meridianMatrix,
      diagonalMeridian, Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two,
      Real.sin_arcsin hs.1 hs.2, Real.cos_arcsin, Complex.mul_re, Complex.mul_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im, pow_two] <;> nlinarith [hc, hi]

theorem birthPhase_coordinate (m : ℕ) (u : ℝ)
    (hs : Real.sin (birthPhaseAngle m u) ≠ 0) :
    SU2Characters.coordinate (birthPhaseAngle m u) (2 * Real.cos (u / (m : ℝ))) =
      birthPhaseQ m u := by
  have hcos := Real.cos_two_mul (u / (2 * (m : ℝ)))
  have he : 2 * (u / (2 * (m : ℝ))) = u / (m : ℝ) := by ring
  rw [he] at hcos
  have htrig := Real.sin_sq_add_cos_sq (birthPhaseAngle m u)
  have htrig' := Real.sin_sq_add_cos_sq (u / (2 * (m : ℝ)))
  have hd : 4 - 4 * Real.cos (birthPhaseAngle m u) ^ 2 =
      4 * Real.sin (birthPhaseAngle m u) ^ 2 := by nlinarith
  unfold SU2Characters.coordinate birthPhaseQ birthPhaseS
  rw [hd]
  field_simp [hs]
  nlinarith

theorem birthPhase_radius (m : ℕ) (u : ℝ)
    (hs : Real.sin (birthPhaseAngle m u) ≠ 0)
    (hS : 0 ≤ birthPhaseS m u) (hS1 : birthPhaseS m u ≤ 1) :
    SU2Characters.radius (birthPhaseAngle m u) (2 * Real.cos (u / (m : ℝ))) =
      birthPhaseR m u := by
  have hn : 0 ≤ 1 - birthPhaseS m u ^ 2 := by nlinarith
  have hqr := birthPhaseQR_identity m u hn
  have hr : 0 ≤ birthPhaseR m u := by unfold birthPhaseR; positivity
  unfold SU2Characters.radius
  rw [birthPhase_coordinate m u hs]
  rw [show 1 - birthPhaseQ m u ^ 2 = birthPhaseR m u ^ 2 by linarith]
  exact Real.sqrt_sq hr

theorem birthPartner_eq_canonical_matrix (m : ℕ) (u : ℝ)
    (hs : Real.sin (birthPhaseAngle m u) ≠ 0)
    (hS : 0 ≤ birthPhaseS m u) (hS1 : birthPhaseS m u ≤ 1) :
    (birthPartner m u : Matrix2) =
      SU2Characters.partnerMatrix (birthPhaseAngle m u) (2 * Real.cos (u / (m : ℝ))) := by
  unfold birthPartner
  rw [birthConjugatedMeridian_matrix _ _ ⟨by linarith, hS1⟩]
  simp only [SU2Characters.partnerMatrix, birthPhase_coordinate m u hs,
    birthPhase_radius m u hs hS hS1, birthPhaseQ, birthPhaseR]

theorem sin_sq_birthPhaseAngle (m : ℕ) (u : ℝ) (hq : diagonalQ m u ∈ Icc (0 : ℝ) 1) :
    Real.sin (birthPhaseAngle m u) ^ 2 = diagonalQ m u := by
  unfold birthPhaseAngle
  rw [Real.sin_arcsin
    (le_trans (by norm_num) (Real.sqrt_nonneg _))
    (Real.sqrt_le_one.mpr hq.2)]
  exact Real.sq_sqrt hq.1

theorem birthPhase_physical (m : ℕ) (u : ℝ)
    (hθ : 0 < birthPhaseAngle m u) (hθhi : birthPhaseAngle m u ≤ Real.pi / 2)
    (hS : 0 < birthPhaseS m u) (hS1 : birthPhaseS m u < 1) :
    2 * Real.cos (u / (m : ℝ)) ∈
      Ioo (4 * Real.cos (birthPhaseAngle m u) ^ 2 - 2) 2 := by
  have hs := SU2Characters.sin_pos hθ hθhi
  have hq := birthPhase_coordinate m u hs.ne'
  have hqc : birthPhaseQ m u ∈ Ioo (-1 : ℝ) 1 := by
    unfold birthPhaseQ
    constructor <;> nlinarith
  rw [← hq] at hqc
  have hd := SU2Characters.coordinate_denominator_pos hθ hθhi
  unfold SU2Characters.coordinate at hqc
  have hlo := (lt_div_iff₀ hd).mp hqc.1
  have hhi := (div_lt_iff₀ hd).mp hqc.2
  constructor <;> linarith

theorem birthPhase_riley_root (m : ℕ) (hm : 2 ≤ m) (u : ℝ)
    (hu : u ∈ Icc (0 : ℝ) 1) (hq : diagonalQ m u ∈ Icc (0 : ℝ) 1) :
    rileyF (m : ℤ) (4 * Real.cos (birthPhaseAngle m u) ^ 2)
      (2 * Real.cos (u / (m : ℝ))) = 0 :=
  rileyF_eq_zero_of_q m hm u (birthPhaseAngle m u) hu
    (sin_sq_birthPhaseAngle m u hq).symm

end KnotHolonomy.Dots.Development.FlatCorrespondence
