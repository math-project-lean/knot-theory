import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverDeckGauge

/-! Literal full-SU2 Weyl correction for an orientation-reversing normal lift.
The original Hilbert colour, H, diagonal and root conventions are retained. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
open Set Function Filter
open scoped Topology ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryReflectionColour
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open SingularAnalysis.CompatibleCover SingularAnalysis.SU2HilbertTrace

def weylMatrix : Matrix2 := !![0,1;-1,0]

theorem weylMatrix_mem_SU2 : weylMatrix ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weylMatrix, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.mul_apply, Fin.sum_univ_two]
  · simp [weylMatrix, Matrix.det_fin_two]

/-- Actual determinant-one unitary matrix, not merely an adjoint action. -/
def weyl : SU2 := ⟨weylMatrix,weylMatrix_mem_SU2⟩

@[simp] theorem weyl_coe : (weyl : Matrix2) = !![0,1;-1,0] := rfl

theorem weyl_inv_coe : ((weyl⁻¹ : SU2) : Matrix2) = !![0,-1;1,0] := by
  change star weylMatrix = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylMatrix, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]

theorem weyl_circleDiagonal (c : Circle) :
    weyl * circleDiagonal c * weyl⁻¹ = circleDiagonal c⁻¹ := by
  apply Subtype.ext
  change (weyl : Matrix2) * (circleDiagonal c : Matrix2) * ((weyl⁻¹ : SU2) : Matrix2) = _
  rw [weyl_coe, weyl_inv_coe, circleDiagonal_coe, circleDiagonal_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Reflection reverses the normal deck parameter; the constant Weyl matrix
restores exactly the original +ell full-SU2 character. -/
theorem weyl_deckGauge_inv (ell : ℕ) (c : Circle) :
    weyl * deckGauge ell c⁻¹ * weyl⁻¹ = deckGauge ell c := by
  change weyl * circleDiagonal (((c⁻¹)^ell)⁻¹) * weyl⁻¹ = circleDiagonal ((c^ell)⁻¹)
  rw [weyl_circleDiagonal]
  congr 1
  simp only [inv_pow, inv_inv]

theorem weyl_deckGauge_commute (ell : ℕ) (c : Circle) :
    weyl * deckGauge ell c⁻¹ = deckGauge ell c * weyl := by
  have h := congrArg (fun G : SU2 => G * weyl) (weyl_deckGauge_inv ell c)
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using h

def weylColour : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2 := gaugeIsometry weyl

@[simp] theorem weylColour_apply (u : HilbertSU2) :
    weylColour u = gaugeLinear weyl u := rfl

/-- The literal adjoint intertwining retains the inverse deck parameter. -/
theorem weylColour_deckGauge_inv (ell : ℕ) (c : Circle) (u : HilbertSU2) :
    weylColour (gaugeLinear (deckGauge ell c⁻¹) u) =
      gaugeLinear (deckGauge ell c) (weylColour u) := by
  rw [weylColour_apply, ← gaugeLinear_mul, weyl_deckGauge_commute, gaugeLinear_mul]
  rfl

@[simp] theorem weylColour_norm (u : HilbertSU2) : ‖weylColour u‖ = ‖u‖ :=
  weylColour.norm_map u

theorem weylColour_inner (u v : HilbertSU2) :
    ⟪weylColour u,weylColour v⟫_ℝ = ⟪u,v⟫_ℝ := gauge_inner weyl u v

theorem weyl_H : (weyl : Matrix2) * H * ((weyl⁻¹ : SU2) : Matrix2) = -H := by
  rw [weyl_coe,weyl_inv_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact existing diagonal-first/root-second coefficient readback. -/
theorem weylColour_coordinates (u : HilbertSU2) :
    weylColour u = WithLp.toLp 2 (-u.fst, star u.snd) := by
  apply toActual.injective
  apply Subtype.ext
  change toMatrix (gaugeLinear weyl u) = toMatrix (WithLp.toLp 2 (-u.fst,star u.snd))
  rw [toMatrix_gaugeLinear,weyl_coe,weyl_inv_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMatrix_apply, coordinateMatrix, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem weylColour_diagonal (a : ℝ) : weylColour (diagonal a) = diagonal (-a) := by
  rw [weylColour_coordinates]
  simp [SingularAnalysis.SU2HilbertTrace.diagonal]

@[simp] theorem weylColour_root (z : ℂ) : weylColour (root z) = root (star z) := by
  rw [weylColour_coordinates]
  simp [root]

@[simp] theorem weylColour_involutive (u : HilbertSU2) : weylColour (weylColour u) = u := by
  rw [weylColour_coordinates,weylColour_coordinates]
  apply WithLp.ofLp_injective 2
  simp
  rfl

/-- The same fixed colour isometry acts on genuine covectors by composition. -/
def weylCovector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →L[ℝ] HilbertSU2) : V →L[ℝ] HilbertSU2 :=
  weylColour.toContinuousLinearEquiv.toContinuousLinearMap.comp a

@[simp] theorem weylCovector_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →L[ℝ] HilbertSU2) (v : V) : weylCovector a v = weylColour (a v) := rfl

@[simp] theorem weylCovector_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →L[ℝ] HilbertSU2) (v : V) : ‖weylCovector a v‖ = ‖a v‖ :=
  weylColour.norm_map (a v)

#print axioms weyl_deckGauge_inv
#print axioms weylColour_coordinates

end KnotHolonomy.ContractRevision20261125.P003.BoundaryReflectionColour
