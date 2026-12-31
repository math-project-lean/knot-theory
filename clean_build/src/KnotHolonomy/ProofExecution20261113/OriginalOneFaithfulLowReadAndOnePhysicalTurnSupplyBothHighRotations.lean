import KnotHolonomy.ProofExecution20261113.OriginalAnAlmostEverywhereQuarterTurnOfOneQuadraticReadGivesEveryProjectedIdentity
import KnotHolonomy.ProofExecution20261113.OriginalTheActualColorTurnExtendsToTheSameNativeHodgeRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter MeasureTheory
open KnotHolonomy.ProofExecution20261113.OriginalAnAlmostEverywhereQuarterTurnOfOneQuadraticReadGivesEveryProjectedIdentity
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFaithfulLowReadAndOnePhysicalTurnSupplyBothHighRotations

theorem one_faithful_low_read_and_one_physical_turn_supply_both_high_rotations :
    ∀ (X Y : Type)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
      let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      ∀ Aall : Y →L[ℝ] H, Function.Injective Aall →
      ∀ targetFrame : Ω → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows,
      let F := fun (y : Y) (q : Ω) => targetFrame q ((Aall y) q)
      ∀ (u : Ω → NativePointRows →ₗ[ℝ] NativePointRows) (R : X →L[ℝ] X),
      let P : X →L[ℝ] X := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R)
      let J := R.comp P
      (∀ x, R (R (R (R x))) = x) →
      (∀ x, R (R x) = x → R x = x) →
      ∀ (T : X →L[ℝ] Y) (f : Y) (B : X →L[ℝ] X →L[ℝ] Y),
      (∀ x z, B x z = B z x) →
      (∀ x, ∀ᵐ q ∂μ, F (T (R x)) q = u q (F (T x) q)) →
      (∀ x, ∀ᵐ q ∂μ, F (B (R x) (R x)) q = u q (F (B x x) q)) →
      (∀ᵐ q ∂μ, u q (F f q) = F f q) →
      let Z := Filter.Germ (ae μ) NativePointRows
      ∃ (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
      let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
      let K := U.comp Q
      Function.Injective ι ∧
      (∀ y, ι y = ↑(F y)) ∧
      (∀ g : Ω → NativePointRows, U (↑g) = ↑(fun q => u q (g q))) ∧
      (∀ x, ι (T (R x)) = U (ι (T x))) ∧
      (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) ∧
      (∀ x, P (P x) = P x) ∧
      (∀ x, P (J x) = J x) ∧
      (∀ x, J (P x) = J x) ∧
      (∀ x, J (J x) = -P x) ∧
      (∀ x, ι (T (P x)) = Q (ι (T x))) ∧
      (∀ x, ι (T (J x)) = K (ι (T x))) ∧
      Q (ι f) = 0 ∧ K (ι f) = 0 ∧
      (∀ p z, P p = 0 → Q (ι (B p z)) = ι (B p (P z)) ∧
        K (ι (B p z)) = ι (B p (J z))) := by
  intro X Y _ _ _ _ _ _ Ω _ μ H Aall hinj targetFrame F u R P J h4 hfix T f B hsym hT hB hf
  have hadd (y z : Y) : ∀ᵐ q ∂μ, F (y + z) q = F y q + F z q := by
    filter_upwards [Lp.coeFn_add (Aall y) (Aall z)] with q hq
    change ((Aall y + Aall z : H) q) = (Aall y) q + (Aall z) q at hq
    dsimp only [F]
    rw [map_add Aall, hq, map_add (targetFrame q)]
  have hsmul (c : ℝ) (y : Y) : ∀ᵐ q ∂μ, F (c • y) q = c • F y q := by
    filter_upwards [Lp.coeFn_smul c (Aall y)] with q hq
    change ((c • Aall y : H) q) = c • (Aall y) q at hq
    dsimp only [F]
    rw [map_smul Aall, hq, map_smul (targetFrame q)]
  have hsep (y z : Y) (h : F y =ᵐ[μ] F z) : y = z := by
    apply hinj
    apply Lp.ext
    filter_upwards [h] with q hq
    exact (targetFrame q).injective hq
  let D := fun x : X => T x + (1 / 2 : ℝ) • B x x
  have hread (x : X) : ∀ᵐ q ∂μ,
      F (D x) q = F (T x) q + (1 / 2 : ℝ) • F (B x x) q := by
    filter_upwards [hadd (T x) ((1 / 2 : ℝ) • B x x),
      hsmul (1 / 2 : ℝ) (B x x)] with q ha hs
    exact ha.trans (congrArg (fun w => F (T x) q + w) hs)
  have hrot (x : X) : ∀ᵐ q ∂μ, F (D (R x)) q = u q (F (D x) q) := by
    filter_upwards [hread (R x), hread x, hT x, hB x] with q hr hx ht hb
    rw [hr, hx, ht, hb, map_add (u q), map_smul (u q)]
  exact an_almost_everywhere_quarter_turn_of_one_quadratic_read_gives_every_projected_identity
    X Y Ω μ NativePointRows F hadd hsmul hsep u R h4 hfix T f B hsym hrot hf

private theorem checkedExpected :
  ∀ (X Y : Type)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
      let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      ∀ Aall : Y →L[ℝ] H, Function.Injective Aall →
      ∀ targetFrame : Ω → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows,
      let F := fun (y : Y) (q : Ω) => targetFrame q ((Aall y) q)
      ∀ (u : Ω → NativePointRows →ₗ[ℝ] NativePointRows) (R : X →L[ℝ] X),
      let P : X →L[ℝ] X := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R)
      let J := R.comp P
      (∀ x, R (R (R (R x))) = x) →
      (∀ x, R (R x) = x → R x = x) →
      ∀ (T : X →L[ℝ] Y) (f : Y) (B : X →L[ℝ] X →L[ℝ] Y),
      (∀ x z, B x z = B z x) →
      (∀ x, ∀ᵐ q ∂μ, F (T (R x)) q = u q (F (T x) q)) →
      (∀ x, ∀ᵐ q ∂μ, F (B (R x) (R x)) q = u q (F (B x x) q)) →
      (∀ᵐ q ∂μ, u q (F f q) = F f q) →
      let Z := Filter.Germ (ae μ) NativePointRows
      ∃ (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
      let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
      let K := U.comp Q
      Function.Injective ι ∧
      (∀ y, ι y = ↑(F y)) ∧
      (∀ g : Ω → NativePointRows, U (↑g) = ↑(fun q => u q (g q))) ∧
      (∀ x, ι (T (R x)) = U (ι (T x))) ∧
      (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) ∧
      (∀ x, P (P x) = P x) ∧
      (∀ x, P (J x) = J x) ∧
      (∀ x, J (P x) = J x) ∧
      (∀ x, J (J x) = -P x) ∧
      (∀ x, ι (T (P x)) = Q (ι (T x))) ∧
      (∀ x, ι (T (J x)) = K (ι (T x))) ∧
      Q (ι f) = 0 ∧ K (ι f) = 0 ∧
      (∀ p z, P p = 0 → Q (ι (B p z)) = ι (B p (P z)) ∧
        K (ι (B p z)) = ι (B p (J z))) := one_faithful_low_read_and_one_physical_turn_supply_both_high_rotations

end KnotHolonomy.ProofExecution20261113.OriginalOneFaithfulLowReadAndOnePhysicalTurnSupplyBothHighRotations
