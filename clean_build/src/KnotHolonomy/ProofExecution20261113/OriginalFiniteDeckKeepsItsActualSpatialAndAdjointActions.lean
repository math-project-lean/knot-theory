import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Data.ZMod.Basic

noncomputable section
open Matrix KnotHolonomy.FullContracts20261013
open scoped Matrix BigOperators
set_option Elab.async false
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover (deckGauge)
open ASDSectors (SU2Model)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)

abbrev DeckGroup (ν : ℕ) := Multiplicative (ZMod ν)

def actualFiniteDeckLift (ν ell : ℕ) (γ : DeckGroup ν) : SU2 :=
  deckGauge ell (ASDAdjoint.deckCircle ν (Int.ofNat (Multiplicative.toAdd γ).val))

def ExpectedActualFiniteDeckKeepsItsSpatialAndAdjointActions : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν],
    let τ := actualFiniteDeckLift ν ell
    ∃ O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4,
      (∀ (k : ℤ) (x : E4), O (Multiplicative.ofAdd (k : ZMod ν)) x =
        ASDAdjoint.deckCoordinates ν k x) ∧
      (Function.Injective (fun γ : DeckGroup ν =>
        ASDAdjoint.deckCircle ν (Int.ofNat (Multiplicative.toAdd γ).val))) ∧
      (∀ c : Circle, (∃ γ : DeckGroup ν,
        ASDAdjoint.deckCircle ν (Int.ofNat (Multiplicative.toAdd γ).val) = c) ↔ c ^ ν = 1) ∧
      (∀ x : E4, O 1 x = x) ∧
      (∀ (γ δ : DeckGroup ν) (x : E4), O (γ * δ) x = O γ (O δ x)) ∧
      (∀ (k : ℤ), τ (Multiplicative.ofAdd (k : ZMod ν)) =
        deckGauge ell (ASDAdjoint.deckCircle ν k)) ∧
      τ 1 = 1 ∧ (∀ γ δ : DeckGroup ν, τ (γ * δ) = τ γ * τ δ) ∧
      (∀ (γ δ : DeckGroup ν) (v : V), actualAd (τ (γ * δ))⁻¹ v =
        actualAd (τ δ)⁻¹ (actualAd (τ γ)⁻¹ v)) ∧
      ∀ (k : ℤ) (v : SU2Model),
        WithLp.toLp 2 (fun i : Fin 2 => ∑ j : Fin 2,
          ((τ (Multiplicative.ofAdd (k : ZMod ν)) : Matrix2) i j) * v j) =
          ASDAdjoint.deckUnitaryAction ν ell k v

open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
  (normalRotation normalRotation_one normalRotation_mul deckGauge_one deckGauge_mul)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead the_original_adjoint_rows_read_the_same_unitary_matrix)

set_option backward.isDefEq.respectTransparency false

private theorem tangential_apply (x : E4) :
    ASDGeometry.tangentialProjection x 0 = x 0 ∧
    ASDGeometry.tangentialProjection x 1 = x 1 ∧
    ASDGeometry.tangentialProjection x 2 = 0 ∧
    ASDGeometry.tangentialProjection x 3 = 0 := by
  simp [ASDGeometry.tangentialProjection, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

private theorem normalInclusion_apply (v : EuclideanSpace ℝ (Fin 2)) :
    ASDGeometry.normalInclusion v 0 = 0 ∧ ASDGeometry.normalInclusion v 1 = 0 ∧
    ASDGeometry.normalInclusion v 2 = v 0 ∧ ASDGeometry.normalInclusion v 3 = v 1 := by
  simp [ASDGeometry.normalInclusion, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

private theorem normalProjection_apply (x : E4) :
    ASDGeometry.normalProjection x 0 = x 2 ∧ ASDGeometry.normalProjection x 1 = x 3 := by
  simp [ASDGeometry.normalProjection, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

private def spatialRotation (c : Circle) : E4 →ₗ[ℝ] E4 :=
  ASDGeometry.tangentialProjection.toLinearMap +
    ASDGeometry.normalInclusion.toLinearMap.comp
      ((normalRotation c).toLinearEquiv.toLinearMap.comp ASDGeometry.normalProjection.toLinearMap)

private theorem spatialRotation_apply (c : Circle) (x : E4) :
    spatialRotation c x 0 = x 0 ∧ spatialRotation c x 1 = x 1 ∧
    spatialRotation c x 2 = normalRotation c (ASDGeometry.normalProjection x) 0 ∧
    spatialRotation c x 3 = normalRotation c (ASDGeometry.normalProjection x) 1 := by
  change let y := normalRotation c (ASDGeometry.normalProjection x)
    (ASDGeometry.tangentialProjection x + ASDGeometry.normalInclusion y) 0 = x 0 ∧
    (ASDGeometry.tangentialProjection x + ASDGeometry.normalInclusion y) 1 = x 1 ∧
    (ASDGeometry.tangentialProjection x + ASDGeometry.normalInclusion y) 2 = y 0 ∧
    (ASDGeometry.tangentialProjection x + ASDGeometry.normalInclusion y) 3 = y 1
  simp only [PiLp.add_apply, tangential_apply, normalInclusion_apply, add_zero, zero_add,
    and_self]

private theorem spatialRotation_proj (c : Circle) (x : E4) :
    ASDGeometry.normalProjection (spatialRotation c x) =
      normalRotation c (ASDGeometry.normalProjection x) := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact (normalProjection_apply _).1.trans (spatialRotation_apply c x).2.2.1
  · exact (normalProjection_apply _).2.trans (spatialRotation_apply c x).2.2.2

private theorem spatialRotation_one (x : E4) : spatialRotation 1 x = x := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact (spatialRotation_apply 1 x).1
  · exact (spatialRotation_apply 1 x).2.1
  · change spatialRotation 1 x 2 = x 2
    rw [(spatialRotation_apply 1 x).2.2.1, normalRotation_one, (normalProjection_apply x).1]
  · change spatialRotation 1 x 3 = x 3
    rw [(spatialRotation_apply 1 x).2.2.2, normalRotation_one, (normalProjection_apply x).2]

private theorem spatialRotation_mul (c d : Circle) (x : E4) :
    spatialRotation (c * d) x = spatialRotation c (spatialRotation d x) := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact (spatialRotation_apply (c * d) x).1.trans
      (((spatialRotation_apply c (spatialRotation d x)).1).trans
        (spatialRotation_apply d x).1).symm
  · exact (spatialRotation_apply (c * d) x).2.1.trans
      (((spatialRotation_apply c (spatialRotation d x)).2.1).trans
        (spatialRotation_apply d x).2.1).symm
  · change spatialRotation (c * d) x 2 = spatialRotation c (spatialRotation d x) 2
    simp only [spatialRotation_apply, spatialRotation_proj, normalRotation_mul]
  · change spatialRotation (c * d) x 3 = spatialRotation c (spatialRotation d x) 3
    simp only [spatialRotation_apply, spatialRotation_proj, normalRotation_mul]

private theorem spatialRotation_norm (c : Circle) (x : E4) : ‖spatialRotation c x‖ = ‖x‖ := by
  have hNormal :
      ‖normalRotation c (ASDGeometry.normalProjection x)‖ ^ 2 =
        ‖ASDGeometry.normalProjection x‖ ^ 2 :=
    congrArg (fun z : ℝ => z ^ 2) ((normalRotation c).norm_map _)
  have hSq : ‖spatialRotation c x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four,
      Fin.sum_univ_two, spatialRotation_apply, normalProjection_apply] at hNormal ⊢
    linarith
  nlinarith [norm_nonneg (spatialRotation c x), norm_nonneg x]

private def spatialRotationIso (c : Circle) : E4 ≃ₗᵢ[ℝ] E4 where
  toLinearEquiv := LinearEquiv.ofLinearMap (spatialRotation c) (spatialRotation c⁻¹)
    (by
      apply LinearMap.ext
      intro x
      change spatialRotation c (spatialRotation c⁻¹ x) = x
      rw [← spatialRotation_mul, mul_inv_cancel, spatialRotation_one])
    (by
      apply LinearMap.ext
      intro x
      change spatialRotation c⁻¹ (spatialRotation c x) = x
      rw [← spatialRotation_mul, inv_mul_cancel, spatialRotation_one])
  norm_map' := spatialRotation_norm c

private theorem deckCircle_add (ν : ℕ) (k l : ℤ) :
    ASDAdjoint.deckCircle ν (k + l) = ASDAdjoint.deckCircle ν k * ASDAdjoint.deckCircle ν l := by
  unfold ASDAdjoint.deckCircle
  rw [Int.cast_add, ← Circle.exp_add]
  congr 1
  ring

private theorem deckCircle_period (ν : ℕ) [NeZero ν] (k m : ℤ) :
    ASDAdjoint.deckCircle ν (k + (ν : ℤ) * m) = ASDAdjoint.deckCircle ν k := by
  have hν : (ν : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne ν
  have hMultiple : ASDAdjoint.deckCircle ν ((ν : ℤ) * m) = 1 := by
    unfold ASDAdjoint.deckCircle
    rw [Int.cast_mul, Int.cast_natCast]
    have hAngle : 2 * Real.pi * ((ν : ℝ) * (m : ℝ)) / (ν : ℝ) =
        2 * Real.pi * (m : ℝ) := by
      field_simp [hν]
    rw [hAngle, Circle.exp_two_pi_mul_int]
  rw [deckCircle_add, hMultiple, mul_one]

private def finiteDeckCircle (ν : ℕ) (γ : DeckGroup ν) : Circle :=
  ASDAdjoint.deckCircle ν (Int.ofNat (Multiplicative.toAdd γ).val)

private theorem finiteDeckCircle_intCast (ν : ℕ) [NeZero ν] (k : ℤ) :
    finiteDeckCircle ν (Multiplicative.ofAdd (k : ZMod ν)) = ASDAdjoint.deckCircle ν k := by
  change ASDAdjoint.deckCircle ν (((k : ZMod ν).val : ℕ) : ℤ) = ASDAdjoint.deckCircle ν k
  rw [ZMod.val_intCast]
  have h := deckCircle_period ν (k % (ν : ℤ)) (k / (ν : ℤ))
  have hDiv : k % (ν : ℤ) + (ν : ℤ) * (k / (ν : ℤ)) = k := by
    simpa only [add_comm] using Int.mul_ediv_add_emod k (ν : ℤ)
  rw [hDiv] at h
  exact h.symm

private theorem deck_intCast_surjective (ν : ℕ) [NeZero ν] :
    Function.Surjective (fun k : ℤ => Multiplicative.ofAdd (k : ZMod ν)) := by
  intro γ
  refine ⟨Int.ofNat (Multiplicative.toAdd γ).val, ?_⟩
  have hCast : (↑(Int.ofNat (Multiplicative.toAdd γ).val) : ZMod ν) =
      Multiplicative.toAdd γ :=
    (Int.cast_natCast _).trans (ZMod.natCast_zmod_val (Multiplicative.toAdd γ))
  exact congrArg Multiplicative.ofAdd hCast

private theorem finiteDeckCircle_one (ν : ℕ) [NeZero ν] : finiteDeckCircle ν 1 = 1 := by
  change finiteDeckCircle ν (Multiplicative.ofAdd (0 : ZMod ν)) = 1
  simpa only [Int.cast_zero, ASDAdjoint.deckCircle, mul_zero, zero_div, Circle.exp_zero]
    using finiteDeckCircle_intCast ν 0

private theorem finiteDeckCircle_mul (ν : ℕ) [NeZero ν] (γ δ : DeckGroup ν) :
    finiteDeckCircle ν (γ * δ) = finiteDeckCircle ν γ * finiteDeckCircle ν δ := by
  obtain ⟨k, rfl⟩ := deck_intCast_surjective ν γ
  obtain ⟨l, rfl⟩ := deck_intCast_surjective ν δ
  have hAdd : Multiplicative.ofAdd (↑(k + l) : ZMod ν) =
      Multiplicative.ofAdd (k : ZMod ν) * Multiplicative.ofAdd (l : ZMod ν) := by
    rw [Int.cast_add]
    rfl
  rw [← hAdd, finiteDeckCircle_intCast, finiteDeckCircle_intCast,
    finiteDeckCircle_intCast, deckCircle_add]

private theorem finiteDeckCircle_injective (ν : ℕ) [NeZero ν] :
    Function.Injective (finiteDeckCircle ν) := by
  intro γ δ h
  obtain ⟨k, rfl⟩ := deck_intCast_surjective ν γ
  obtain ⟨l, rfl⟩ := deck_intCast_surjective ν δ
  rw [finiteDeckCircle_intCast, finiteDeckCircle_intCast] at h
  have hn : (ν : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne ν
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hExp : Circle.exp (2 * Real.pi * (k : ℝ) / (ν : ℝ) -
      2 * Real.pi * (l : ℝ) / (ν : ℝ)) = 1 := by
    rw [Circle.exp_sub]
    change ASDAdjoint.deckCircle ν k / ASDAdjoint.deckCircle ν l = 1
    rw [h, div_self']
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp hExp
  have hDiff : ((k : ℝ) - (l : ℝ)) / (ν : ℝ) = (m : ℝ) := by
    apply mul_left_cancel₀ hp
    calc
      _ = 2 * Real.pi * (k : ℝ) / (ν : ℝ) - 2 * Real.pi * (l : ℝ) / (ν : ℝ) := by ring
      _ = _ := hm.trans (mul_comm _ _)
  have hReal : (k : ℝ) - (l : ℝ) = (m : ℝ) * (ν : ℝ) := (div_eq_iff hn).mp hDiff
  have hInt : k - l = m * (ν : ℤ) := by exact_mod_cast hReal
  have hCast := congrArg (fun z : ℤ => (z : ZMod ν)) hInt
  have hkl : (k : ZMod ν) = (l : ZMod ν) := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      sub_eq_zero] using hCast
  exact congrArg Multiplicative.ofAdd hkl

private theorem finiteDeckCircle_range (ν : ℕ) [NeZero ν] (c : Circle) :
    (∃ γ : DeckGroup ν, finiteDeckCircle ν γ = c) ↔ c ^ ν = 1 := by
  have hν : (ν : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne ν
  constructor
  · rintro ⟨γ, rfl⟩
    obtain ⟨k, rfl⟩ := deck_intCast_surjective ν γ
    rw [finiteDeckCircle_intCast, ASDAdjoint.deckCircle, ← Circle.exp_nsmul, nsmul_eq_mul]
    have hAngle : (ν : ℝ) * (2 * Real.pi * (k : ℝ) / (ν : ℝ)) =
        2 * Real.pi * (k : ℝ) := by
      field_simp [hν]
    rw [hAngle, Circle.exp_two_pi_mul_int]
  · intro hc
    have hExp : Circle.exp ((ν : ℝ) * Complex.arg (c : ℂ)) = 1 := by
      rw [← nsmul_eq_mul, Circle.exp_nsmul, Circle.exp_arg, hc]
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp hExp
    refine ⟨Multiplicative.ofAdd (k : ZMod ν), ?_⟩
    rw [finiteDeckCircle_intCast, ASDAdjoint.deckCircle]
    have hAngle : Complex.arg (c : ℂ) = 2 * Real.pi * (k : ℝ) / (ν : ℝ) :=
      (eq_div_iff hν).mpr ((mul_comm _ _).trans (hk.trans (mul_comm _ _)))
    rw [← hAngle, Circle.exp_arg]

private theorem actualAd_mul (A B : SU2) (v : V) :
    actualAd (A * B) v = actualAd A (actualAd B v) := by
  have hRead := the_original_adjoint_rows_read_the_same_unitary_matrix
  apply hRead.1
  simp only [hRead.2.2.2.2, _root_.mul_inv_rev]
  change ((A : Matrix2) * (B : Matrix2)) * matrixRead v *
      (((B⁻¹ : SU2) : Matrix2) * ((A⁻¹ : SU2) : Matrix2)) =
    (A : Matrix2) * ((B : Matrix2) * matrixRead v * ((B⁻¹ : SU2) : Matrix2)) *
      ((A⁻¹ : SU2) : Matrix2)
  simp only [mul_assoc]

theorem the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions :
    ExpectedActualFiniteDeckKeepsItsSpatialAndAdjointActions := by
  intro ν ell _
  have hLift (k : ℤ) :
      actualFiniteDeckLift ν ell (Multiplicative.ofAdd (k : ZMod ν)) =
        deckGauge ell (ASDAdjoint.deckCircle ν k) :=
    congrArg (deckGauge ell) (finiteDeckCircle_intCast ν k)
  have hLiftOne : actualFiniteDeckLift ν ell 1 = 1 := by
    change deckGauge ell (finiteDeckCircle ν 1) = 1
    rw [finiteDeckCircle_one, deckGauge_one]
  have hLiftMul (γ δ : DeckGroup ν) :
      actualFiniteDeckLift ν ell (γ * δ) = actualFiniteDeckLift ν ell γ * actualFiniteDeckLift ν ell δ := by
    change deckGauge ell (finiteDeckCircle ν (γ * δ)) =
      deckGauge ell (finiteDeckCircle ν γ) * deckGauge ell (finiteDeckCircle ν δ)
    rw [finiteDeckCircle_mul, deckGauge_mul]
  refine ⟨fun γ => spatialRotationIso (finiteDeckCircle ν γ), ?_, finiteDeckCircle_injective ν,
    finiteDeckCircle_range ν, ?_, ?_, hLift, hLiftOne, hLiftMul, ?_, ?_⟩
  · intro k x
    change spatialRotation (finiteDeckCircle ν (Multiplicative.ofAdd (k : ZMod ν))) x =
      ASDAdjoint.deckCoordinates ν k x
    rw [finiteDeckCircle_intCast]
    rfl
  · intro x
    change spatialRotation (finiteDeckCircle ν 1) x = x
    rw [finiteDeckCircle_one, spatialRotation_one]
  · intro γ δ x
    change spatialRotation (finiteDeckCircle ν (γ * δ)) x =
      spatialRotation (finiteDeckCircle ν γ) (spatialRotation (finiteDeckCircle ν δ) x)
    rw [finiteDeckCircle_mul, spatialRotation_mul]
  · intro γ δ v
    rw [hLiftMul, _root_.mul_inv_rev, actualAd_mul]
  · intro k v
    unfold ASDAdjoint.deckUnitaryAction
    rw [hLift]

end KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

#print axioms KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions
