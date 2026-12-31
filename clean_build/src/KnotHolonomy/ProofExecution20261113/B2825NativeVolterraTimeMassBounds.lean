import KnotHolonomy.ProofExecution20261113.B2822OrderedVolterraSecondInsertion

/-! The native signed Volterra operator acts on continuous paths with a
true time-L¹ coefficient bound. Direction norm bounds no longer require
a supremum in the tested directions. -/
noncomputable section
open Set Topology Metric MeasureTheory unitInterval KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.FlatCorrespondence KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.ProofExecution20261113.B2822OrderedVolterraSecondInsertion
open scoped Matrix Matrix.Norms.Elementwise ContDiff BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.B2825NativeVolterraTimeMassBounds

def actualTimeCoefficientNorm (B : MatrixCoefficientPath) (s : ℝ) : ℝ :=
  ‖B (projIcc 0 1 zero_le_one s)‖

def actualTimeCoefficientMass (B : MatrixCoefficientPath) : ℝ :=
  ∫ s in (0 : ℝ)..1, actualTimeCoefficientNorm B s

theorem actualTimeCoefficientNorm_continuous (B : MatrixCoefficientPath) :
    Continuous (actualTimeCoefficientNorm B) :=
  (B.continuous.comp continuous_projIcc).norm

theorem actualTimeCoefficientMass_nonnegative (B : MatrixCoefficientPath) :
    0 ≤ actualTimeCoefficientMass B :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => norm_nonneg _)

theorem trueVolterra_continuous_path_operator_le_actual_time_L1 :
  ∀ B : MatrixCoefficientPath, ‖matrixVolterra B‖ ≤ actualTimeCoefficientMass B := by
  intro B
  apply ContinuousLinearMap.opNorm_le_bound _ (actualTimeCoefficientMass_nonnegative B)
  intro u
  apply (ContinuousMap.norm_le _ (mul_nonneg (actualTimeCoefficientMass_nonnegative B) (norm_nonneg u))).mpr
  intro t
  let f := matrixTimeExtend (matrixPathApply B u)
  let g := actualTimeCoefficientNorm B
  have hg : Continuous g := actualTimeCoefficientNorm_continuous B
  have hn : ∀ s : ℝ, 0 ≤ g s := fun _ => norm_nonneg _
  have hp (s : ℝ) : ‖f s‖ ≤ g s * ‖u‖ := by
    let p : I := projIcc 0 1 zero_le_one s
    change ‖B p (u p)‖ ≤ ‖B p‖ * ‖u‖
    exact ((B p).le_opNorm (u p)).trans
      (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm p) (norm_nonneg _))
  have ht : (0 : ℝ) ≤ t.val := t.property.1
  have hSub : Set.Ioc (0 : ℝ) (t : ℝ) ⊆ Set.Ioc 0 1 :=
    fun _ h => ⟨h.1, h.2.trans t.property.2⟩
  have hMono : (∫ s in (0 : ℝ)..(t : ℝ), g s) ≤ ∫ s in (0 : ℝ)..1, g s := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set ((hg.intervalIntegrable 0 1).1)
      (Filter.Eventually.of_forall hn) hSub.eventuallyLE
  calc
    ‖(matrixVolterra B u) t‖ = ‖∫ s in (0 : ℝ)..(t : ℝ), f s‖ := by
      change ‖-(matrixTimePrimitive (matrixPathApply B u) t)‖ = _
      rw [norm_neg, matrixTimePrimitive_apply]
    _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖f s‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), g s * ‖u‖ :=
      intervalIntegral.integral_mono_on ht (f.continuous.norm.intervalIntegrable _ _)
        ((hg.mul continuous_const).intervalIntegrable _ _) (fun s _ => hp s)
    _ = (∫ s in (0 : ℝ)..(t : ℝ), g s) * ‖u‖ :=
      by rw [intervalIntegral.integral_mul_const]
    _ ≤ actualTimeCoefficientMass B * ‖u‖ :=
      mul_le_mul_of_nonneg_right hMono (norm_nonneg _)

theorem half_small_true_volterra_resolvent_norm_le_two :
  ∀ C : MatrixCoefficientPath, ‖C‖ ≤ (1/2 : ℝ) →
    ‖trueVolterraResolvent C‖ ≤ (2 : ℝ) := by
  intro C hC
  have h1 : ‖C‖ < 1 := hC.trans_lt (by norm_num)
  let R := trueVolterraResolvent C
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  have hOp := Ring.mul_inverse_cancel (1 - matrixVolterra C)
    (matrixVolterra_one_sub_isUnit C h1)
  have hEq : (1 - matrixVolterra C) (R u) = u :=
    congrArg (fun op : MatrixTimePath →L[ℝ] MatrixTimePath => op u) hOp
  have hAdd : R u = u + matrixVolterra C (R u) := by
    change R u - matrixVolterra C (R u) = u at hEq
    exact sub_eq_iff_eq_add.mp hEq
  have hp : ‖matrixVolterra C (R u)‖ ≤ (1/2 : ℝ) * ‖R u‖ :=
    ((matrixVolterra C).le_opNorm (R u)).trans
      (mul_le_mul_of_nonneg_right ((matrixVolterra_norm_le C).trans hC) (norm_nonneg _))
  have hs : ‖R u‖ ≤ ‖u‖ + (1/2 : ℝ) * ‖R u‖ := calc
    ‖R u‖ = ‖u + matrixVolterra C (R u)‖ := congrArg norm hAdd
    _ ≤ ‖u‖ + ‖matrixVolterra C (R u)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl hp
  change ‖R u‖ ≤ 2 * ‖u‖
  linarith

private theorem true_insert_le_two_mul {C H : MatrixCoefficientPath}
    (hC : ‖C‖ ≤ (1/2 : ℝ)) (P : MatrixTimePath) :
    ‖trueVolterraResolvent C (matrixVolterra H P)‖ ≤ 2 * actualTimeCoefficientMass H * ‖P‖ := by
  have hR := half_small_true_volterra_resolvent_norm_le_two C hC
  have hV := trueVolterra_continuous_path_operator_le_actual_time_L1 H
  calc
    _ ≤ ‖trueVolterraResolvent C‖ * ‖matrixVolterra H P‖ := (trueVolterraResolvent C).le_opNorm _
    _ ≤ 2 * (actualTimeCoefficientMass H * ‖P‖) :=
      mul_le_mul hR (((matrixVolterra H).le_opNorm P).trans
        (mul_le_mul_of_nonneg_right hV (norm_nonneg _))) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

theorem half_small_true_volterra_solution_and_both_insertion_time_mass_bounds :
  ∀ C : MatrixCoefficientPath, ‖C‖ ≤ (1/2 : ℝ) →
    let U₀ := ContinuousMap.const I (1 : Matrix2)
    ‖matrixVolterraSolution C‖ ≤ 2 * ‖U₀‖ ∧
    (∀ H : MatrixCoefficientPath, ‖fderiv ℝ matrixVolterraSolution C H‖ ≤
      (4 * ‖U₀‖) * actualTimeCoefficientMass H) ∧
    (∀ H K : MatrixCoefficientPath, ‖volterraDoubleInsertion C H K‖ ≤
      (16 * ‖U₀‖) * actualTimeCoefficientMass H * actualTimeCoefficientMass K) := by
  intro C hC U₀
  have hsmall : ‖C‖ < 1 := hC.trans_lt (by norm_num)
  have hU : ‖matrixVolterraSolution C‖ ≤ 2 * ‖U₀‖ :=
    ((trueVolterraResolvent C).le_opNorm U₀).trans
      (mul_le_mul_of_nonneg_right (half_small_true_volterra_resolvent_norm_le_two C hC) (norm_nonneg _))
  have hFirst (H : MatrixCoefficientPath) :
      ‖trueVolterraResolvent C (matrixVolterra H (matrixVolterraSolution C))‖ ≤
        (4 * ‖U₀‖) * actualTimeCoefficientMass H := calc
    _ ≤ (2 * actualTimeCoefficientMass H) * ‖matrixVolterraSolution C‖ := true_insert_le_two_mul hC _
    _ ≤ (2 * actualTimeCoefficientMass H) * (2 * ‖U₀‖) :=
      mul_le_mul_of_nonneg_left hU (mul_nonneg (by norm_num) (actualTimeCoefficientMass_nonnegative H))
    _ = _ := by ring
  refine ⟨hU,fun H => ?_,?_⟩
  · rw [actual_small_volterra_first_variation_is_one_insertion C hsmall H]
    exact hFirst H
  · intro H K
    let U := matrixVolterraSolution C
    let R := trueVolterraResolvent C
    have hp (J L : MatrixCoefficientPath) : ‖R (matrixVolterra J (R (matrixVolterra L U)))‖ ≤
        (8 * ‖U₀‖) * actualTimeCoefficientMass J * actualTimeCoefficientMass L := calc
      _ ≤ 2 * actualTimeCoefficientMass J * ‖R (matrixVolterra L U)‖ := true_insert_le_two_mul hC _
      _ ≤ (2 * actualTimeCoefficientMass J) * ((4 * ‖U₀‖) * actualTimeCoefficientMass L) :=
        mul_le_mul_of_nonneg_left (hFirst L)
          (mul_nonneg (by norm_num) (actualTimeCoefficientMass_nonnegative J))
      _ = _ := by ring
    change ‖R (matrixVolterra H (R (matrixVolterra K U))) + R (matrixVolterra K (R (matrixVolterra H U)))‖ ≤ _
    calc
      _ ≤ ‖R (matrixVolterra H (R (matrixVolterra K U)))‖ + ‖R (matrixVolterra K (R (matrixVolterra H U)))‖ :=
        norm_add_le _ _
      _ ≤ ((8 * ‖U₀‖) * actualTimeCoefficientMass H * actualTimeCoefficientMass K) +
          ((8 * ‖U₀‖) * actualTimeCoefficientMass K * actualTimeCoefficientMass H) :=
        add_le_add (hp H K) (hp K H)
      _ = _ := by ring

end KnotHolonomy.ProofExecution20261113.B2825NativeVolterraTimeMassBounds
