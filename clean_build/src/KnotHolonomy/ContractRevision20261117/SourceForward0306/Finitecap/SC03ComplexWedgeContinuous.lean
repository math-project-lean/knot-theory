import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ComplexWedgeConjAndPullback
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ] ℂ)
local notation "A₄" => (E [⋀^Fin 4]→L[ℝ] ℂ)

theorem complexWedge₂₂_bound (A B : A₂) :
    ‖complexWedge₂₂ A B‖ ≤ 6 * ‖A‖ * ‖B‖ := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  have term (i j k l : Fin 4) (h :
      ‖v i‖ * ‖v j‖ * (‖v k‖ * ‖v l‖) = ∏ m, ‖v m‖) :
      ‖A ![v i,v j] * B ![v k,v l]‖ ≤ (‖A‖ * ‖B‖) * ∏ m, ‖v m‖ := by
    rw [norm_mul]
    have hA := A.le_opNorm ![v i,v j]
    have hB := B.le_opNorm ![v k,v l]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hA hB
    refine (mul_le_mul hA hB (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [←h]
    ring
  have h1 := term 0 1 2 3 (by rw [Fin.prod_univ_four]; ring)
  have h2 := term 0 2 1 3 (by rw [Fin.prod_univ_four]; ring)
  have h3 := term 0 3 1 2 (by rw [Fin.prod_univ_four]; ring)
  have h4 := term 2 3 0 1 (by rw [Fin.prod_univ_four]; ring)
  have h5 := term 1 3 0 2 (by rw [Fin.prod_univ_four]; ring)
  have h6 := term 1 2 0 3 (by rw [Fin.prod_univ_four]; ring)
  rw [complexWedge₂₂_apply]
  refine (norm_add_le _ _).trans ?_
  grw [norm_sub_le, norm_add_le, norm_add_le, norm_sub_le]
  linarith only [h1,h2,h3,h4,h5,h6]

def complexWedge₂₂Linear : A₂ →ₗ[ℝ] A₂ →ₗ[ℝ] A₄ :=
  LinearMap.mk₂ ℝ complexWedge₂₂
    (by intro a b c; ext v; simp only [complexWedge₂₂_apply, ContinuousAlternatingMap.add_apply]; ring)
    (by intro t a b; ext v; simp only [complexWedge₂₂_apply, ContinuousAlternatingMap.smul_apply, Complex.real_smul]; ring)
    (by intro a b c; ext v; simp only [complexWedge₂₂_apply, ContinuousAlternatingMap.add_apply]; ring)
    (by intro t a b; ext v; simp only [complexWedge₂₂_apply, ContinuousAlternatingMap.smul_apply, Complex.real_smul]; ring)

def complexWedge₂₂CLM : A₂ →L[ℝ] A₂ →L[ℝ] A₄ :=
  complexWedge₂₂Linear.mkContinuous₂ 6 fun A B => by
    exact complexWedge₂₂_bound A B

theorem complexWedge₂₂CLM_apply (a b : A₂) :
    complexWedge₂₂CLM a b = complexWedge₂₂ a b := rfl

#print axioms complexWedge₂₂CLM_apply
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
