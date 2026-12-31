import KnotHolonomy.FullContracts20261013.ASDAdjoint

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 1200000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDAdjoint

namespace KnotHolonomy.ProofExecution20261113.OriginalInverseDeckGaugeActsUnitarilyOnTheActualModel

/-- Keep both weights on the unit circle until evaluating a vector. -/
private def weight (ell : ℕ) (c : Circle) (i : Fin 2) : Circle :=
  if i = 0 then (c ^ ell)⁻¹ else c ^ ell

private theorem weightLaws (ell : ℕ) (i : Fin 2) :
    weight ell 1 i = 1 ∧
    (∀ c d : Circle, weight ell (c * d) i = weight ell c i * weight ell d i) ∧
    (∀ c : Circle, weight ell c⁻¹ i = (weight ell c i)⁻¹) := by
  refine ⟨by simp [weight], ?_, ?_⟩
  · intro c d
    by_cases hi : i = 0
    · simp only [weight, ite_eq_left hi, mul_pow, mul_inv_rev]
      exact mul_comm _ _
    · simp only [weight, ite_eq_right hi, mul_pow]
  · intro c
    by_cases hi : i = 0
    · simp only [weight, ite_eq_left hi, inv_pow]
    · simp only [weight, ite_eq_right hi, inv_pow]

/-- The actual inverse is obtained by evaluating the same weights at c⁻¹. -/
private def diagonal (ell : ℕ) (c : Circle) : SU2Model ≃ₗᵢ[ℂ] SU2Model where
  toFun v := WithLp.toLp 2 (fun i => (weight ell c i : ℂ) * v i)
  invFun v := WithLp.toLp 2 (fun i => (weight ell c⁻¹ i : ℂ) * v i)
  left_inv v := by
    apply PiLp.ext
    intro i
    change (weight ell c⁻¹ i : ℂ) * ((weight ell c i : ℂ) * v i) = v i
    rw [← mul_assoc, ← Circle.coe_mul, ← (weightLaws ell i).2.1,
      inv_mul_cancel, (weightLaws ell i).1, Circle.coe_one, one_mul]
  right_inv v := by
    apply PiLp.ext
    intro i
    change (weight ell c i : ℂ) * ((weight ell c⁻¹ i : ℂ) * v i) = v i
    rw [← mul_assoc, ← Circle.coe_mul, ← (weightLaws ell i).2.1,
      mul_inv_cancel, (weightLaws ell i).1, Circle.coe_one, one_mul]
  map_add' v w := by
    apply PiLp.ext
    intro i
    change (weight ell c i : ℂ) * (v i + w i) =
      (weight ell c i : ℂ) * v i + (weight ell c i : ℂ) * w i
    exact mul_add _ _ _
  map_smul' a v := by
    apply PiLp.ext
    intro i
    change (weight ell c i : ℂ) * (a * v i) = a * ((weight ell c i : ℂ) * v i)
    exact mul_left_comm _ _ _
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply congrArg Real.sqrt
    apply Finset.sum_congr rfl
    intro i _hi
    change ‖(weight ell c i : ℂ) * v i‖ ^ 2 = ‖v i‖ ^ 2
    rw [norm_mul, Circle.norm_coe, one_mul]

/-- Read the character directly from the original matrix, for arbitrary circle
elements. In particular no lift of a circle argument has to be selected. -/
private theorem matrixRead (ell : ℕ) (c : Circle) (v : SU2Model) :
    diagonal ell c v = WithLp.toLp 2 (fun i => ∑ j : Fin 2,
      ((CompatibleCover.deckGauge ell c :
        KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) i j) * v j) ∧
    (diagonal ell c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      diagonal ell c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) ∧
    ((diagonal ell c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (diagonal ell c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) := by
  let a : Circle := (c ^ ell)⁻¹
  have hMatrix : (CompatibleCover.deckGauge ell c :
      KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) =
      !![(a : ℂ), 0; 0, (a : ℂ)⁻¹] :=
    CompatibleCover.circleDiagonal_coe a
  have hSecond : (a : ℂ)⁻¹ = ((c ^ ell : Circle) : ℂ) := by
    rw [← Circle.coe_inv]
    simp only [a, inv_inv]
  have hForward : diagonal ell c v 0 = (a : ℂ) * v 0 ∧
      diagonal ell c v 1 = ((c ^ ell : Circle) : ℂ) * v 1 := by
    constructor <;> rfl
  refine ⟨?_, hForward, ?_⟩
  · rw [hMatrix, hSecond]
    apply PiLp.ext
    intro i
    change diagonal ell c v i =
      ∑ j : Fin 2, (!![(a : ℂ), 0; 0, ((c ^ ell : Circle) : ℂ)] i j) * v j
    fin_cases i
    · simpa [Fin.sum_univ_two] using hForward.1
    · simpa [Fin.sum_univ_two] using hForward.2
  · change (weight ell c⁻¹ 0 : ℂ) * v 0 = _ ∧
      (weight ell c⁻¹ 1 : ℂ) * v 1 = _
    rw [(weightLaws ell 0).2.2, (weightLaws ell 1).2.2]
    simp [weight]

private theorem circleLaws (ell : ℕ) :
    diagonal ell 1 = LinearIsometryEquiv.refl ℂ SU2Model ∧
    (∀ c d : Circle, diagonal ell (c * d) =
      (diagonal ell d).trans (diagonal ell c)) ∧
    (∀ c : Circle, diagonal ell c⁻¹ = (diagonal ell c).symm) ∧
    (∀ (c : Circle) (m : ℕ) (v : SU2Model),
      diagonal ell (c ^ m) v = (fun x => diagonal ell c x)^[m] v) := by
  have hOne : diagonal ell 1 = LinearIsometryEquiv.refl ℂ SU2Model := by
    apply LinearIsometryEquiv.ext
    intro v
    apply PiLp.ext
    intro i
    change (weight ell 1 i : ℂ) * v i = v i
    rw [(weightLaws ell i).1, Circle.coe_one, one_mul]
  have hMul : ∀ c d : Circle, diagonal ell (c * d) =
      (diagonal ell d).trans (diagonal ell c) := by
    intro c d
    apply LinearIsometryEquiv.ext
    intro v
    apply PiLp.ext
    intro i
    change (weight ell (c * d) i : ℂ) * v i =
      (weight ell c i : ℂ) * ((weight ell d i : ℂ) * v i)
    rw [(weightLaws ell i).2.1, Circle.coe_mul, mul_assoc]
  refine ⟨hOne, hMul, ?_, ?_⟩
  · intro c
    apply LinearIsometryEquiv.ext
    intro v
    rfl
  · intro c m v
    induction m with
    | zero =>
      rw [pow_zero, hOne]
      rfl
    | succ m ih =>
      rw [pow_succ', hMul, LinearIsometryEquiv.trans_apply,
        ih, Function.iterate_succ_apply']

private theorem deckAngles (ν : ℕ) (hν : 0 < ν) :
    deckCircle ν 0 = 1 ∧
    (∀ k l : ℤ, deckCircle ν (k+l) = deckCircle ν k * deckCircle ν l) ∧
    (∀ k : ℤ, deckCircle ν (-k) = (deckCircle ν k)⁻¹) ∧
    deckCircle ν (ν : ℤ) = 1 ∧
    (∀ m : ℤ, deckCircle ν ((ν : ℤ) * m) = 1) ∧
    (∀ k : ℤ, (deckCircle ν k) ^ ν = 1) := by
  have hn : (ν : ℝ) ≠ 0 := by exact_mod_cast hν.ne'
  have hMultiple : ∀ m : ℤ, deckCircle ν ((ν : ℤ) * m) = 1 := by
    intro m
    unfold deckCircle
    rw [Int.cast_mul, Int.cast_natCast]
    have hAngle : 2 * Real.pi * ((ν : ℝ) * (m : ℝ)) / (ν : ℝ) =
        2 * Real.pi * (m : ℝ) := by field_simp [hn]
    rw [hAngle, Circle.exp_two_pi_mul_int]
  refine ⟨by simp [deckCircle], ?_, ?_, ?_, hMultiple, ?_⟩
  · intro k l
    unfold deckCircle
    rw [Int.cast_add, ← Circle.exp_add]
    congr 1
    ring
  · intro k
    unfold deckCircle
    rw [Int.cast_neg, ← Circle.exp_neg]
    congr 1
    ring
  · simpa only [mul_one] using hMultiple 1
  · intro k
    unfold deckCircle
    rw [← Circle.exp_natCast_mul]
    have hAngle : (ν : ℝ) * (2 * Real.pi * (k : ℝ) / (ν : ℝ)) =
        2 * Real.pi * (k : ℝ) := by field_simp [hn]
    rw [hAngle, Circle.exp_two_pi_mul_int]

theorem inverseDeckGaugeActsUnitarilyOnTheActualModel :
∀ (ν ell : ℕ), 0 < ν →
    ∃ U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model,
      (∀ (c : Circle) (v : SU2Model),
        U c v = WithLp.toLp 2 (fun i => ∑ j : Fin 2,
          ((CompatibleCover.deckGauge ell c :
            KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) i j) * v j)) ∧
      (∀ (c : Circle) (v : SU2Model),
        U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
        U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) ∧
      (∀ (c : Circle) (v : SU2Model),
        (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
        (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) ∧
      U 1 = LinearIsometryEquiv.refl ℂ SU2Model ∧
      (∀ c d : Circle, U (c * d) = (U d).trans (U c)) ∧
      (∀ c : Circle, U c⁻¹ = (U c).symm) ∧
      (∀ c : Circle, U (c ^ 2) = (U c).trans (U c)) ∧
      (∀ (c : Circle) (m : ℕ) (v : SU2Model),
        U (c ^ m) v = (fun x => U c x)^[m] v) ∧
      (∀ (k : ℤ) (v : SU2Model),
        U (deckCircle ν k) v = deckUnitaryAction ν ell k v) ∧
      (∀ (k : ℤ) (v : SU2Model),
        (U (deckCircle ν k)).symm v = deckUnitaryAction ν ell (-k) v) ∧
      U (deckCircle ν 0) = LinearIsometryEquiv.refl ℂ SU2Model ∧
      (∀ k l : ℤ, U (deckCircle ν (k+l)) =
        (U (deckCircle ν l)).trans (U (deckCircle ν k))) ∧
      (∀ k : ℤ, U (deckCircle ν (-k)) = (U (deckCircle ν k)).symm) ∧
      U (deckCircle ν (ν : ℤ)) = LinearIsometryEquiv.refl ℂ SU2Model ∧
      (∀ k m : ℤ, U (deckCircle ν (k + (ν : ℤ) * m)) = U (deckCircle ν k)) ∧
      (∀ (k : ℤ) (v : SU2Model), (deckUnitaryAction ν ell k)^[ν] v = v) := by
  intro ν ell hν
  obtain ⟨hOne, hMul, hInv, hPow⟩ := circleLaws ell
  obtain ⟨hz, ha, hi, ho, hm, hp⟩ := deckAngles ν hν
  have hActual : ∀ (k : ℤ) (v : SU2Model),
      diagonal ell (deckCircle ν k) v = deckUnitaryAction ν ell k v :=
    fun k v => (matrixRead ell (deckCircle ν k) v).1
  have hNeg : ∀ k : ℤ, diagonal ell (deckCircle ν (-k)) =
      (diagonal ell (deckCircle ν k)).symm := by
    intro k
    rw [hi, hInv]
  refine ⟨diagonal ell, fun c v => (matrixRead ell c v).1,
    fun c v => (matrixRead ell c v).2.1, fun c v => (matrixRead ell c v).2.2,
    hOne, hMul, hInv, ?_, hPow, hActual, ?_, ?_, ?_, hNeg, ?_, ?_, ?_⟩
  · intro c
    rw [pow_two, hMul]
  · intro k v
    rw [← hNeg, hActual]
  · rw [hz, hOne]
  · intro k l
    rw [ha, hMul]
  · rw [ho, hOne]
  · intro k m
    rw [ha, hm, mul_one]
  · intro k v
    have he : deckUnitaryAction ν ell k = fun x => diagonal ell (deckCircle ν k) x :=
      funext fun x => (hActual k x).symm
    rw [he, ← hPow, hp, hOne]
    rfl

end KnotHolonomy.ProofExecution20261113.OriginalInverseDeckGaugeActsUnitarilyOnTheActualModel
