import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndFrame
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ScalarODE
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21Diagonal
open KnotHolonomy.FullContracts20261013 ASDSectors

def diagonalWeight (c : Circle) (i : Fin 2) : ℂ := if i=0 then (c:ℂ)⁻¹ else (c:ℂ)
def cartanDiagonal (c : Circle) (v : SU2Model) : SU2Model :=
  WithLp.toLp 2 (fun i => diagonalWeight c i * v i)

theorem circle_coe_ne_zero (c : Circle) : (c:ℂ) ≠ 0 := by
  intro h
  have hn := Circle.norm_coe c
  simp [h] at hn

def cartanDiagonalLinear (c : Circle) : SU2Model ≃ₗ[ℂ] SU2Model where
  toFun := cartanDiagonal c
  invFun := cartanDiagonal c⁻¹
  left_inv v := by
    ext i
    by_cases hi : i=0 <;>
      simp [cartanDiagonal,diagonalWeight,hi,circle_coe_ne_zero c,mul_assoc]
  right_inv v := by
    ext i
    by_cases hi : i=0 <;>
      simp [cartanDiagonal,diagonalWeight,hi,circle_coe_ne_zero c,mul_assoc]
  map_add' v w := by
    ext i
    simp [cartanDiagonal,mul_add]
  map_smul' a v := by
    ext i
    change diagonalWeight c i * (a * v i) = a * (diagonalWeight c i * v i)
    ring

theorem cartanDiagonal_norm (c : Circle) (v : SU2Model) : ‖cartanDiagonal c v‖=‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.norm_sq_eq,cartanDiagonal,diagonalWeight,Fin.sum_univ_two,norm_mul]

/-- Genuine complex unitary transport on the ORIGINAL rank-two model.
The phase is still a free Circle here, later supplied by the given real
connection integral. No desired holonomy value is inserted. -/
def cartanDiagonalIsometry (c : Circle) : SU2Model ≃ₗᵢ[ℂ] SU2Model where
  toLinearEquiv := cartanDiagonalLinear c
  norm_map' := cartanDiagonal_norm c

theorem cartanDiagonal_mul (c d : Circle) (v : SU2Model) :
    cartanDiagonal (c*d) v = cartanDiagonal c (cartanDiagonal d v) := by
  ext i
  by_cases hi : i=0 <;> simp [cartanDiagonal,diagonalWeight,hi,mul_inv_rev,mul_assoc]
  all_goals ring

theorem cartanDiagonal_one (v : SU2Model) : cartanDiagonal 1 v=v := by
  ext i
  by_cases hi : i=0 <;> simp [cartanDiagonal,diagonalWeight,hi]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21Diagonal
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21Diagonal.cartanDiagonalIsometry
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21Diagonal.cartanDiagonal_mul
