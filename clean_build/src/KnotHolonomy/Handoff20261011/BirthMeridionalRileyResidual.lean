import KnotHolonomy.Handoff20261011.BirthMeridionalRelatorCurve

/-!
# Exact actual matrix residual and the Riley scalar

The real scalar is connected to the literal free-group word residual by the
same genuine normalizing matrix on both generators. This is an identity of
matrices near the actual physical root, not only an equality of zero sets.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open Set Filter Topology

namespace KnotHolonomy.Handoff20261011.BirthMeridionalRileyResidual

open KnotHolonomy.Family
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.RepresentationDeformation
open BirthMeridionalChamberSlice BirthMeridionalRelatorCurve
attribute [local instance] LieRing.ofAssociativeRing
local instance rileyResidualSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

def relationLeftWord (m : ℕ) : FreeGroup CPresentation.Generator :=
  FreeGroup.of CPresentation.Generator.a * CPresentation.word m ^ m

def relationRightWord (m : ℕ) : FreeGroup CPresentation.Generator :=
  CPresentation.word m ^ m * FreeGroup.of CPresentation.Generator.b

theorem relator_eq_relationWords (m : ℕ) :
    CPresentation.relator m = relationLeftWord m * (relationRightWord m)⁻¹ := rfl

/-- Evaluation of either literal word uses the same actual normalizing basis. -/
theorem unitaryRiley_word_intertwining (θ y : ℝ) (hθ : 0 < θ) (hhi : θ ≤ Real.pi / 2)
    (hq : |SU2Characters.coordinate θ y| < 1) (w : FreeGroup CPresentation.Generator) :
    (FreeGroup.lift (SU2Representation.generators θ y hq) w : Matrix2) *
        SU2Characters.normalizingMatrix θ y =
      SU2Characters.normalizingMatrix θ y *
        (FreeGroup.lift (CPresentation.matrixGenerators (diagonalMeridian θ)
          (diagonalMeridian θ)⁻¹ (y : ℂ)
          (mul_inv_cancel₀ (diagonalMeridian_ne_zero θ))) w : Matrix2) := by
  let P := SU2Characters.normalizingGL θ y hθ hhi hq
  have he := DFunLike.congr_fun (SU2Representation.normalized_free_lift θ y hθ hhi hq) w
  have hm := congrArg (fun U : SU2Representation.CGL => (U : Matrix2)) he
  change (((P⁻¹ : SU2Representation.CGL) : Matrix2) *
      (FreeGroup.lift (SU2Representation.generators θ y hq) w : Matrix2)) * (P : Matrix2) = _ at hm
  have hp : (P : Matrix2) * ((P⁻¹ : SU2Representation.CGL) : Matrix2) = 1 := by
    change ((P * P⁻¹ : SU2Representation.CGL) : Matrix2) = 1
    simp
  have hh := congrArg (fun Z : Matrix2 => (P : Matrix2) * Z) hm
  simp only [← mul_assoc] at hh
  rw [hp, one_mul] at hh
  exact hh

/-- The scalar matrix is proved equal to the normalized actual word residual below. -/
def scalarResidual (m : ℕ) (θ y : ℝ) : Matrix2 :=
  !![0, (rileyF (m : ℤ) (4 * Real.cos θ ^ 2) y : ℂ);
    -((2 - y : ℝ) : ℂ) * (rileyF (m : ℤ) (4 * Real.cos θ ^ 2) y : ℂ), 0]

theorem normalizedWordResidual_eq_scalarResidual (m : ℕ) (hm : 2 ≤ m) (θ y : ℝ) :
    (FreeGroup.lift (CPresentation.matrixGenerators (diagonalMeridian θ)
        (diagonalMeridian θ)⁻¹ (y : ℂ)
        (mul_inv_cancel₀ (diagonalMeridian_ne_zero θ))) (relationLeftWord m) : Matrix2) -
      (FreeGroup.lift (CPresentation.matrixGenerators (diagonalMeridian θ)
        (diagonalMeridian θ)⁻¹ (y : ℂ)
        (mul_inv_cancel₀ (diagonalMeridian_ne_zero θ))) (relationRightWord m) : Matrix2) =
          scalarResidual m θ y := by
  simp only [relationLeftWord, relationRightWord, map_mul, map_pow, FreeGroup.lift_apply_of,
    CPresentation.matrixGenerators, Units.val_mul, Units.val_pow_eq_pow_val,
    CPresentation.matrixAUnit_val, CPresentation.matrixBUnit_val, CPresentation.lift_word_val]
  rw [riley_matrix_word_residual m (by omega) _ _ _
    (mul_inv_cancel₀ (diagonalMeridian_ne_zero θ)), diagonalMeridian_trace_parameter θ,
    matrixRileyF_complex_ofReal]
  simp only [scalarResidual, Complex.ofReal_sub, Complex.ofReal_ofNat]

def canonicalYResidual (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) (y : ℝ) : Matrix2 :=
  (FreeGroup.lift (canonicalGeneratorYCurve m hm θ y) (relationLeftWord m) : Matrix2) -
    (FreeGroup.lift (canonicalGeneratorYCurve m hm θ y) (relationRightWord m) : Matrix2)

theorem canonicalGeneratorYCurve_eventually_coordinate (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    ∀ᶠ y in 𝓝 (SU2SmoothCharacterFamily.physicalRoot m hm θ.val),
      |SU2Characters.coordinate θ.val y| < 1 := by
  have hc : ContinuousAt (fun y : ℝ => |SU2Characters.coordinate θ.val y|)
      (SU2SmoothCharacterFamily.physicalRoot m hm θ.val) := by
    unfold SU2Characters.coordinate
    fun_prop
  exact hc.eventually_lt continuousAt_const (canonicalChamberCoordinate_lt_one m hm θ)

/-- The literal residual of actual SU2 words is intertwined with the actual Riley residual. -/
theorem canonicalYResidual_intertwining (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    (fun y => canonicalYResidual m hm θ y * SU2Characters.normalizingMatrix θ.val y) =ᶠ[
      𝓝 (SU2SmoothCharacterFamily.physicalRoot m hm θ.val)]
        (fun y => SU2Characters.normalizingMatrix θ.val y * scalarResidual m θ.val y) := by
  filter_upwards [canonicalGeneratorYCurve_eventually_coordinate m hm θ] with y hy
  have hg : canonicalGeneratorYCurve m hm θ y = SU2Representation.generators θ.val y hy := by
    funext gen
    cases gen <;> simp only [canonicalGeneratorYCurve, SU2Representation.generators, dite_eq_left hy]
  dsimp only [canonicalYResidual]
  rw [hg, sub_mul,
    unitaryRiley_word_intertwining θ.val y
      (SU2SmoothCharacterFamily.rootPoint m hm θ.val θ.property).theta_pos
      (SU2SmoothCharacterFamily.rootPoint m hm θ.val θ.property).theta_lt_half_pi.le hy,
    unitaryRiley_word_intertwining θ.val y
      (SU2SmoothCharacterFamily.rootPoint m hm θ.val θ.property).theta_pos
      (SU2SmoothCharacterFamily.rootPoint m hm θ.val θ.property).theta_lt_half_pi.le hy,
    ← mul_sub, normalizedWordResidual_eq_scalarResidual m hm θ.val y]

/-- The actual residual is the actual relator minus identity times the right word. -/
theorem canonicalYResidual_eq_relator_mul (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) (y : ℝ) :
    canonicalYResidual m hm θ y =
      ((FreeGroup.lift (canonicalGeneratorYCurve m hm θ y) (CPresentation.relator m) : Matrix2) - 1) *
        (FreeGroup.lift (canonicalGeneratorYCurve m hm θ y) (relationRightWord m) : Matrix2) := by
  let f := FreeGroup.lift (canonicalGeneratorYCurve m hm θ y)
  have hi : (((f (relationRightWord m))⁻¹ : SU2) : Matrix2) *
      (f (relationRightWord m) : Matrix2) = 1 := by
    change (((f (relationRightWord m))⁻¹ * f (relationRightWord m) : SU2) : Matrix2) = 1
    simp
  change (f (relationLeftWord m) : Matrix2) - (f (relationRightWord m) : Matrix2) = _
  rw [relator_eq_relationWords, map_mul, map_inv]
  change (f (relationLeftWord m) : Matrix2) - (f (relationRightWord m) : Matrix2) =
    (((f (relationLeftWord m) : Matrix2) * (((f (relationRightWord m))⁻¹ : SU2) : Matrix2)) - 1) *
      (f (relationRightWord m) : Matrix2)
  rw [sub_mul, one_mul, mul_assoc, hi, mul_one]

theorem canonicalYRelator_base (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    FreeGroup.lift (canonicalGeneratorYCurve m hm θ
      (SU2SmoothCharacterFamily.physicalRoot m hm θ.val)) (CPresentation.relator m) = 1 := by
  rw [freeEvaluation_base (SU2SmoothCharacterFamily.representation m hm θ)
    (canonicalGeneratorYCurve m hm θ) _ (canonicalGeneratorYCurve_base m hm θ)]
  rw [PresentedGroup.one_of_mem (show CPresentation.relator m ∈ CPresentation.relations m by
    simp [CPresentation.relations]), map_one]

theorem canonicalYResidual_base (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    canonicalYResidual m hm θ (SU2SmoothCharacterFamily.physicalRoot m hm θ.val) = 0 := by
  rw [canonicalYResidual_eq_relator_mul, canonicalYRelator_base]
  simp

theorem scalarResidual_base (m : ℕ) (hm : 2 ≤ m)
    (θ : SU2SmoothCharacterFamily.chamber m) :
    scalarResidual m θ.val (SU2SmoothCharacterFamily.physicalRoot m hm θ.val) = 0 := by
  have hf := (SU2SmoothCharacterFamily.physicalRoot_spec m hm θ.property).2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalarResidual, hf]

end KnotHolonomy.Handoff20261011.BirthMeridionalRileyResidual
