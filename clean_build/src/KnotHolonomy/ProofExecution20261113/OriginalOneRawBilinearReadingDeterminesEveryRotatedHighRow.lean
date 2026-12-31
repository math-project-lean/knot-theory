import KnotHolonomy.ProofExecution20261113.OriginalOneQuarterTurnGivesAllTheActualHighRotationIdentities
import KnotHolonomy.ProofExecution20261113.OriginalFourActualCompactSmoothPairsSufficeForTheLowQuotientCut

noncomputable section

open Set Filter MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open OriginalASDDataToCoulombQuotient
open Pro002V004.OriginalActualCutoffLocalSlot
open OriginalASDSelectedSourceUsesItsActualFrames
open scoped BigOperators Classical

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneRawBilinearReadingDeterminesEveryRotatedHighRow

universe u v w

section Representatives

variable {M : Type w} [MeasurableSpace M] {μ : Measure M}
  {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (A : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
  (frame : M → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows)

-- Each assertion compares a fixed list of representatives. In particular there
-- is no inference that evaluation of arbitrary Lp classes is linear everywhere.
private theorem read_sub_ae (x y : Y) :
    ∀ᵐ q ∂μ, frame q ((A (x - y)) q) =
      frame q ((A x) q) - frame q ((A y) q) := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (A x) (A y)] with q hq
  change ((A x - A y) q) = (A x) q - (A y) q at hq
  rw [hq, map_sub]

private theorem read_neg_ae (x : Y) :
    ∀ᵐ q ∂μ, frame q ((A (-x)) q) = -frame q ((A x) q) := by
  rw [map_neg]
  filter_upwards [Lp.coeFn_neg (A x)] with q hq
  change ((-A x) q) = -((A x) q) at hq
  rw [hq, map_neg]

private theorem read_smul_ae (c : ℝ) (x : Y) :
    ∀ᵐ q ∂μ, frame q ((A (c • x)) q) = c • frame q ((A x) q) := by
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (A x)] with q hq
  change ((c • A x) q) = c • ((A x) q) at hq
  rw [hq, map_smul]

private theorem read_sum_ae (f : Fin 4 → Y) (s : Finset (Fin 4)) :
    ∀ᵐ q ∂μ, frame q ((A (∑ i ∈ s, f i)) q) =
      ∑ i ∈ s, frame q ((A (f i)) q) := by
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [read_sub_ae A frame (0 : Y) 0] with q hq
    rw [sub_self, sub_self] at hq
    rw [Finset.sum_empty, Finset.sum_empty]
    exact hq
  | @insert i s hi ih =>
    filter_upwards [ih, Lp.coeFn_add (A (f i)) (A (∑ j ∈ s, f j))] with q hq hadd
    change ((A (f i) + A (∑ j ∈ s, f j)) q) =
      (A (f i)) q + (A (∑ j ∈ s, f j)) q at hadd
    rw [Finset.sum_insert hi, Finset.sum_insert hi, map_add, hadd, map_add, hq]

end Representatives

section Transport

variable {M : Type w} [MeasurableSpace M] {μ : Measure M}
  {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

-- The algebra here only uses the quadratic formula for P. Neither a fourth
-- power relation nor injectivity on the section space enters the transport.
private theorem projection_reading
    (R P : X →L[ℝ] X)
    (hP : ∀ x, P x = (1 / 2 : ℝ) • (x - R (R x)))
    (D : X →L[ℝ] Y)
    (read : Y → M → NativePointRows)
    (hsub : ∀ x y, ∀ᵐ q ∂μ, read (x - y) q = read x q - read y q)
    (hscale : ∀ x, ∀ᵐ q ∂μ,
      read ((1 / 2 : ℝ) • x) q = (1 / 2 : ℝ) • read x q)
    (U Q : M → NativePointRows →ₗ[ℝ] NativePointRows)
    (hQ : ∀ q x, Q q x = (1 / 2 : ℝ) • (x - U q (U q x)))
    (hrot : ∀ z, ∀ᵐ q ∂μ, read (D (R z)) q = U q (read (D z) q))
    (z : X) :
    ∀ᵐ q ∂μ, read (D (P z)) q = Q q (read (D z) q) := by
  have hDP : D (P z) = (1 / 2 : ℝ) • (D z - D (R (R z))) := by
    rw [hP, map_smul, map_sub]
  filter_upwards [hrot z, hrot (R z), hsub (D z) (D (R (R z))),
      hscale (D z - D (R (R z)))] with q h₁ h₂ hd hc
  rw [hDP, hc, hd, h₂, h₁, hQ]

private theorem both_readings
    (R P J : X →L[ℝ] X)
    (hP : ∀ x, P x = (1 / 2 : ℝ) • (x - R (R x)))
    (hJ : ∀ x, J x = R (P x))
    (A : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
    (frame : M → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows)
    (D : X →L[ℝ] Y)
    (U Q K : M → NativePointRows →ₗ[ℝ] NativePointRows)
    (hQ : ∀ q x, Q q x = (1 / 2 : ℝ) • (x - U q (U q x)))
    (hK : ∀ q x, K q x = U q (Q q x))
    (hrot : ∀ z, ∀ᵐ q ∂μ,
      frame q ((A (D (R z))) q) = U q (frame q ((A (D z)) q)))
    (z : X) :
    ∀ᵐ q ∂μ,
      frame q ((A (D (P z))) q) = Q q (frame q ((A (D z)) q)) ∧
      frame q ((A (-D (J z))) q) = -K q (frame q ((A (D z)) q)) := by
  let read := fun (y : Y) (q : M) => frame q ((A y) q)
  have hproj := projection_reading (μ := μ) R P hP D read
    (read_sub_ae A frame) (read_smul_ae A frame (1 / 2 : ℝ)) U Q hQ hrot z
  filter_upwards [hproj, hrot (P z), read_neg_ae A frame (D (J z))] with q hp hr hn
  change frame q ((A (D (P z))) q) = Q q (frame q ((A (D z)) q)) at hp
  refine ⟨hp, ?_⟩
  rw [hn, hJ, hr, hp, hK]

-- Assemble the two equalities on one common full-measure set, including
-- the actual representative of the sum of the four original products.
private theorem sum_readings
    (A : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
    (frame : M → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows)
    (Q K : M → NativePointRows →ₗ[ℝ] NativePointRows)
    (raw proj turn : Fin 4 → Y)
    (rows : ∀ i, ∀ᵐ q ∂μ,
      frame q ((A (proj i)) q) = Q q (frame q ((A (raw i)) q)) ∧
      frame q ((A (turn i)) q) = -K q (frame q ((A (raw i)) q))) :
    ∀ᵐ q ∂μ,
      frame q ((A (∑ i, proj i)) q) = Q q (frame q ((A (∑ i, raw i)) q)) ∧
      frame q ((A (∑ i, turn i)) q) = -K q (frame q ((A (∑ i, raw i)) q)) ∧
      frame q ((A (∑ i, raw i)) q) = ∑ i, frame q ((A (raw i)) q) := by
  filter_upwards [ae_all_iff.mpr rows, read_sum_ae A frame raw Finset.univ,
      read_sum_ae A frame proj Finset.univ, read_sum_ae A frame turn Finset.univ]
      with q hi hr hp ht
  refine ⟨?_, ?_, hr⟩
  · rw [hp, hr, map_sum]
    exact Finset.sum_congr rfl (fun i _ => (hi i).1)
  · rw [ht, hr, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => (hi i).2)

end Transport

/-- A single rotation rule on the second input gives both signed rows,
including their finite sums, with the original Lp representatives. -/
theorem one_raw_bilinear_reading_determines_every_rotated_high_row :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (R : X →L[ℝ] X),
      let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R)
      let J := R.comp P
      ∀ (M : Type w) [MeasurableSpace M] (μ : Measure M),
      let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      ∀ (A : Y →L[ℝ] H) (B : X →L[ℝ] X →L[ℝ] Y)
        (targetFrame : M → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows)
        (U : M → NativePointRows →ₗ[ℝ] NativePointRows),
      let read := fun (y : Y) (q : M) => targetFrame q ((A y) q)
      (∀ p z : X, P p = 0 →
        ∀ᵐ q ∂μ, read (B p (R z)) q = U q (read (B p z) q)) →
      (∀ p z : X, P p = 0 →
        ∀ᵐ q ∂μ,
          let Q := (1 / 2 : ℝ) • (LinearMap.id - (U q).comp (U q))
          let K := (U q).comp Q
          read (B p (P z)) q = Q (read (B p z) q) ∧
          read (-B p (J z)) q = -K (read (B p z) q)) ∧
      (∀ p z : Fin 4 → X, (∀ i, P (p i) = 0) →
        ∀ᵐ q ∂μ,
          let Q := (1 / 2 : ℝ) • (LinearMap.id - (U q).comp (U q))
          let K := (U q).comp Q
          read (∑ i, B (p i) (P (z i))) q =
            Q (read (∑ i, B (p i) (z i)) q) ∧
          read (∑ i, -B (p i) (J (z i))) q =
            -K (read (∑ i, B (p i) (z i)) q) ∧
          read (∑ i, B (p i) (z i)) q = ∑ i, read (B (p i) (z i)) q) := by
  intro X _ _ Y _ _ R P J M _ μ H A B targetFrame U read hrot
  let Q := fun q : M =>
    (1 / 2 : ℝ) • (LinearMap.id - (U q).comp (U q))
  let K := fun q : M => (U q).comp (Q q)
  have hP (x : X) : P x = (1 / 2 : ℝ) • (x - R (R x)) := rfl
  have hJ (x : X) : J x = R (P x) := rfl
  have hQ (q : M) (x : NativePointRows) :
      Q q x = (1 / 2 : ℝ) • (x - U q (U q x)) := rfl
  have hK (q : M) (x : NativePointRows) : K q x = U q (Q q x) := rfl
  have single (p z : X) (hp : P p = 0) :
      ∀ᵐ q ∂μ,
        read (B p (P z)) q = Q q (read (B p z) q) ∧
        read (-B p (J z)) q = -K q (read (B p z) q) :=
    both_readings R P J hP hJ A targetFrame (B p) U Q K hQ hK
      (fun x => hrot p x hp) z
  refine ⟨single, ?_⟩
  intro p z hp
  exact sum_readings A targetFrame Q K
    (fun i => B (p i) (z i))
    (fun i => B (p i) (P (z i)))
    (fun i => -B (p i) (J (z i)))
    (fun i => single (p i) (z i) (hp i))

private theorem checkedExpected :
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (R : X →L[ℝ] X),
      let P := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R)
      let J := R.comp P
      ∀ (M : Type w) [MeasurableSpace M] (μ : Measure M),
      let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      ∀ (A : Y →L[ℝ] H) (B : X →L[ℝ] X →L[ℝ] Y)
        (targetFrame : M → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows)
        (U : M → NativePointRows →ₗ[ℝ] NativePointRows),
      let read := fun (y : Y) (q : M) => targetFrame q ((A y) q)
      (∀ p z : X, P p = 0 →
        ∀ᵐ q ∂μ, read (B p (R z)) q = U q (read (B p z) q)) →
      (∀ p z : X, P p = 0 →
        ∀ᵐ q ∂μ,
          let Q := (1 / 2 : ℝ) • (LinearMap.id - (U q).comp (U q))
          let K := (U q).comp Q
          read (B p (P z)) q = Q (read (B p z) q) ∧
          read (-B p (J z)) q = -K (read (B p z) q)) ∧
      (∀ p z : Fin 4 → X, (∀ i, P (p i) = 0) →
        ∀ᵐ q ∂μ,
          let Q := (1 / 2 : ℝ) • (LinearMap.id - (U q).comp (U q))
          let K := (U q).comp Q
          read (∑ i, B (p i) (P (z i))) q =
            Q (read (∑ i, B (p i) (z i)) q) ∧
          read (∑ i, -B (p i) (J (z i))) q =
            -K (read (∑ i, B (p i) (z i)) q) ∧
          read (∑ i, B (p i) (z i)) q = ∑ i, read (B (p i) (z i)) q) := one_raw_bilinear_reading_determines_every_rotated_high_row.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalOneRawBilinearReadingDeterminesEveryRotatedHighRow
