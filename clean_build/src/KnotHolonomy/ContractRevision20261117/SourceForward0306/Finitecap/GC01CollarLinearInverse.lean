import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01NormalRescale
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

def normalUnit4 : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Pi.single (M := fun _ : Fin 4 => ℝ) (0 : Fin 4) 1)

def collarLinear4 (w : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ContinuousLinearMap.id ℝ _ + (EuclideanSpace.proj (0 : Fin 4)).smulRight (w - normalUnit4)

def collarLinearInv4 (w : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ContinuousLinearMap.id ℝ _ -
    (EuclideanSpace.proj (0 : Fin 4)).smulRight ((w.ofLp 0)⁻¹ • (w - normalUnit4))

theorem collarLinear4_apply (w z : EuclideanSpace ℝ (Fin 4)) :
    collarLinear4 w z = z + z.ofLp 0 • (w - normalUnit4) := rfl

theorem collarLinearInv4_apply (w z : EuclideanSpace ℝ (Fin 4)) :
    collarLinearInv4 w z = z - (z.ofLp 0 / w.ofLp 0) • (w - normalUnit4) := by
  change z - z.ofLp 0 • ((w.ofLp 0)⁻¹ • (w - normalUnit4)) = _
  rw [smul_smul,div_eq_mul_inv]

theorem collarLinear4_normal (w z : EuclideanSpace ℝ (Fin 4)) :
    (collarLinear4 w z).ofLp 0 = z.ofLp 0 * w.ofLp 0 := by
  change z.ofLp 0 + z.ofLp 0 * (w.ofLp 0 - 1) = _
  ring

theorem collarLinearInv4_normal (w z : EuclideanSpace ℝ (Fin 4)) (hw : w.ofLp 0 ≠ 0) :
    (collarLinearInv4 w z).ofLp 0 = z.ofLp 0 / w.ofLp 0 := by
  rw [collarLinearInv4_apply]
  change z.ofLp 0 - (z.ofLp 0 / w.ofLp 0) * (w.ofLp 0 - 1) = _
  field_simp
  ring

theorem collarLinear4_left_inverse (w : EuclideanSpace ℝ (Fin 4)) (hw : w.ofLp 0 ≠ 0) :
    Function.LeftInverse (collarLinearInv4 w) (collarLinear4 w) := by
  intro z
  rw [collarLinearInv4_apply,collarLinear4_normal,collarLinear4_apply]
  rw [mul_div_cancel_right₀ _ hw]
  abel

theorem collarLinear4_right_inverse (w : EuclideanSpace ℝ (Fin 4)) (hw : w.ofLp 0 ≠ 0) :
    Function.RightInverse (collarLinearInv4 w) (collarLinear4 w) := by
  intro z
  rw [collarLinear4_apply,collarLinearInv4_normal w z hw,collarLinearInv4_apply]
  abel

/-- Explicit invertible differential of tangential initial-coordinate plus
normal-time flow coordinates, using only the actual nonzero inward speed. -/
def collarLinearEquiv4 (w : EuclideanSpace ℝ (Fin 4)) (hw : w.ofLp 0 ≠ 0) :
    EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun := collarLinear4 w
  invFun := collarLinearInv4 w
  left_inv := collarLinear4_left_inverse w hw
  right_inv := collarLinear4_right_inverse w hw
  map_add' := (collarLinear4 w).map_add
  map_smul' := (collarLinear4 w).map_smul
  continuous_toFun := (collarLinear4 w).continuous
  continuous_invFun := (collarLinearInv4 w).continuous

#print axioms collarLinear4_left_inverse
#print axioms collarLinear4_right_inverse
#print axioms collarLinearEquiv4
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
