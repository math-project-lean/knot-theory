import KnotHolonomy.Dots.Development.RepresentationDeformation.CanonicalSU2Slice
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2Coordinates

/-!
# The genuine real stabilizer line at a noncentral abelian representation

Only literal group commutation and a supplied noncentral diagonal value are
inputs. The invariant-line conclusion is derived from matrix algebra; it is not
an input certificate and does not assert an actual family/peripheral identification.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Family
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing
local instance abelianStabilizerSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

/-- The true diagonal SU2 element is its scalar identity plus its H component. -/
theorem meridianMatrix_real_split (θ : ℝ) :
    (SU2Characters.meridian θ : Matrix2) =
      Real.cos θ • (1 : Matrix2) + Real.sin θ • H := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [SU2Characters.meridian_coe, SU2Characters.meridianMatrix,
      diagonalMeridian, H, Complex.real_smul, Complex.mul_re, Complex.mul_im]

/-- Commutation with a noncentral diagonal SU2 element is exactly commutation
with its actual real Lie-algebra generator. -/
theorem commute_meridian_iff_commute_H (θ : ℝ) (hθ : Real.sin θ ≠ 0) (B : Matrix2) :
    B * (SU2Characters.meridian θ : Matrix2) = (SU2Characters.meridian θ : Matrix2) * B ↔
      B * H = H * B := by
  rw [meridianMatrix_real_split]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  constructor
  · intro h
    exact (smul_right_injective Matrix2 hθ) (add_left_cancel h)
  · intro h
    rw [h]

/-- Literal adjoint fixedness is the actual matrix centralizer equation. -/
theorem adjoint_fixed_iff_matrix_commute (U : SU2) (Y : su2) :
    adjointLinear U Y = Y ↔ (U : Matrix2) * (Y : Matrix2) = (Y : Matrix2) * U := by
  have hi : ((U⁻¹ : SU2) : Matrix2) * (U : Matrix2) = 1 := by
    change ((U⁻¹ * U : SU2) : Matrix2) = 1
    simp
  have hi' : (U : Matrix2) * ((U⁻¹ : SU2) : Matrix2) = 1 := by
    change ((U * U⁻¹ : SU2) : Matrix2) = 1
    simp
  constructor
  · intro h
    have he := congrArg (fun Z : su2 => (Z : Matrix2) * U) h
    change (U : Matrix2) * (Y : Matrix2) * ((U⁻¹ : SU2) : Matrix2) * U = _ at he
    simpa only [mul_assoc, hi, mul_one] using he
  · intro h
    apply Subtype.ext
    change (U : Matrix2) * (Y : Matrix2) * ((U⁻¹ : SU2) : Matrix2) = (Y : Matrix2)
    rw [h, mul_assoc, hi', mul_one]

/-- The centralizer in the unchanged real su2 carrier is precisely the diagonal line. -/
theorem su2_commute_H_iff (Y : su2) :
    (Y : Matrix2) * H = H * (Y : Matrix2) ↔ ∃ a : ℝ, Y = a • diagonalLie := by
  constructor
  · intro h
    have hh := congrArg (fun B : Matrix2 => B 0 1) h
    simp [H, Matrix.mul_apply, Fin.sum_univ_two] at hh
    have hz : (2 * Complex.I) * (Y : Matrix2) 0 1 = 0 := by
      linear_combination -hh
    have hz' : (matrixCoordinates Y).2 = 0 :=
      (mul_eq_zero.mp hz).resolve_left (by norm_num)
    refine ⟨(matrixCoordinates Y).1, ?_⟩
    apply coordinateEquiv.symm.injective
    rw [map_smul]
    change matrixCoordinates Y = (matrixCoordinates Y).1 • (1, 0)
    apply Prod.ext
    · simp
    · simpa using hz'
  · rintro ⟨a, rfl⟩
    change (a • H) * H = H * (a • H)
    rw [Matrix.smul_mul, Matrix.mul_smul]

/-- A noncentral diagonal element fixes exactly one real Lie-algebra line. -/
theorem adjoint_meridian_fixed_iff (θ : ℝ) (hθ : Real.sin θ ≠ 0) (Y : su2) :
    adjointLinear (SU2Characters.meridian θ) Y = Y ↔ ∃ a : ℝ, Y = a • diagonalLie := by
  rw [adjoint_fixed_iff_matrix_commute, eq_comm,
    commute_meridian_iff_commute_H θ hθ, su2_commute_H_iff]

variable {G : Type} [Group G] (ρ : G →* SU2) (μ : G) (θ : ℝ)
  (hμ : ρ μ = SU2Characters.meridian θ) (hθ : Real.sin θ ≠ 0)
  (hcomm : ∀ g, Commute (ρ g) (ρ μ))
include hμ hθ hcomm

/-- Every actual image element fixes H, derived from its actual commutation with
one noncentral image element. Pairwise abelianness is a sufficient input. -/
theorem diagonalLie_mem_adjoint_invariants : diagonalLie ∈ (adjointRep ρ).ρ.invariants := by
  intro g
  apply (adjoint_fixed_iff_matrix_commute (ρ g) diagonalLie).mpr
  change (ρ g : Matrix2) * H = H * (ρ g : Matrix2)
  apply (commute_meridian_iff_commute_H θ hθ (ρ g)).mp
  have h := congrArg (fun U : SU2 => (U : Matrix2)) (hcomm g).eq
  simpa only [Submonoid.coe_mul, hμ] using h

/-- Exact actual invariant submodule, retaining its real scalar field. -/
theorem adjoint_invariants_eq_diagonal_span :
    (adjointRep ρ).ρ.invariants = Submodule.span ℝ {diagonalLie} := by
  apply le_antisymm
  · intro Y hY
    have hy := hY μ
    change adjointLinear (ρ μ) Y = Y at hy
    rw [hμ] at hy
    obtain ⟨a, ha⟩ := (adjoint_meridian_fixed_iff θ hθ Y).mp hy
    rw [ha]
    exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton diagonalLie))
  · apply Submodule.span_le.mpr
    intro Y hY
    rw [Set.mem_singleton_iff] at hY
    subst Y
    exact diagonalLie_mem_adjoint_invariants ρ μ θ hμ hθ hcomm

/-- The genuine native group H0 stabilizer has real dimension one. The actual
representation and noncentral image equality remain explicit inputs. -/
theorem abelian_adjoint_groupH0_finrank_one :
    Module.finrank ℝ (groupCohomology.H0 (adjointRep ρ)) = 1 := by
  rw [(groupCohomology.H0Iso (adjointRep ρ)).toLinearEquiv.finrank_eq,
    adjoint_invariants_eq_diagonal_span ρ μ θ hμ hθ hcomm]
  apply finrank_span_singleton
  intro h
  have hi := congrArg (fun Y : su2 => (Y : Matrix2) 0 0) h
  simpa [diagonalLie, H] using hi

end KnotHolonomy.Dots.Development.FlatCorrespondence
