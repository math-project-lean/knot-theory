import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeHolonomyDirectionsSupplyThePhysicalCokernel
import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeCountablePerturbationsHaveTheirTameWeights

noncomputable section
open Set Function Filter
open scoped BigOperators InnerProductSpace _root_.Topology

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRelativeWeightedCoordinatesSurjectOntoTheActualCokernel

universe u v w z

theorem the_same_weighted_holonomy_coordinates_supply_a_split_universal_differential :
    ∀ (X : Type u) (Y : Type v) (Par : Type w) (Index : Type z)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup Par] [NormedSpace ℝ Par] [CompleteSpace Par]
      (c m : ℕ),
    let C := EuclideanSpace ℝ (Fin c)
    let P := lp (fun _ : ℕ => ℝ) 2
    let decay := fun n : ℕ => (1 / 2 : ℝ) ^ n
    ∀ (Q : X →L[ℝ] Y) (B : Par →L[ℝ] Y) (ell : Y →L[ℝ] C)
      (S : C →L[ℝ] Y) (R : Y →L[ℝ] X) (rel : Submodule ℝ Par)
      (slice : C →L[ℝ] X) (read : Index → X →L[ℝ] ℝ)
      (atom : Index → Par) (countable : ℕ → Index)
      (target : Index → ℝ) (anchor : Index → Fin m → ℝ)
      (hessian : Index → C →L[ℝ] (C →L[ℝ] ℝ)) (γ : ℝ)
      (tame : ℕ → ℕ → ℝ),
      let W := Q.kerᗮ
      let row := fun a => (read a).comp slice
      IsClosed (rel : Set Par) →
      (∀ j n, 0 ≤ tame j n) →
      ell.comp Q = 0 → ell.comp S = ContinuousLinearMap.id ℝ C →
      Q.comp R = ContinuousLinearMap.id ℝ Y - S.comp ell →
      (∀ y : Y, R y ∈ W) →
      (∀ a, atom a ∈ rel ∧ ∀ x : C, row a x = inner ℝ x (ell (B (atom a)))) →
      0 < γ →
      (∀ x : C, (∀ a : Index, read a (slice x) = 0) → x = 0) →
      (∃ a₀ : Index, ∀ j : Fin m, γ ≤ |target a₀ - anchor a₀ j|) →
      (∀ (a : Index) (ε : ℝ), 0 < ε → ∃ j : ℕ,
        ‖row (countable j) - row a‖ < ε ∧
        ‖hessian (countable j) - hessian a‖ < ε ∧
        |target (countable j) - target a| < ε ∧
        ∀ i : Fin m, |anchor (countable j) i - anchor a i| < ε) →
      ∀ η : ℝ, 0 < η →
        ∃ (n : ℕ) (old : Fin n → Index) (selected : Fin n → ℕ)
          (D : EuclideanSpace ℝ (Fin n) →L[ℝ] C)
          (coeff : Fin c → Fin n → ℝ) (scale : ℕ → ℝ)
          (extension : P →L[ℝ] Par) (finite : ℕ → P →L[ℝ] Par)
          (L : C →L[ℝ] P) (universal : W × P →L[ℝ] Y)
          (rightInverse : Y →L[ℝ] W × P),
          let wgt := fun j => decay j * scale j
          (∀ j, 0 < scale j ∧ scale j ≤ 1) ∧
          (∀ k, Summable (fun j => wgt j * tame k j)) ∧
          (∀ i, ‖row (countable (selected i)) - row (old i)‖ < η ∧
            ‖hessian (countable (selected i)) - hessian (old i)‖ < η) ∧
          (∀ j i, |coeff j i| ≤ 2 * ‖D‖) ∧
          (∃ j : ℕ, ∀ i : Fin m, γ / 2 ≤ |target (countable j) - anchor (countable j) i|) ∧
          (∀ p : P, HasSum (fun j => (wgt j * p j) • atom (countable j)) (extension p) ∧
            extension p ∈ rel) ∧
          (∀ N p, finite N p = ∑ j ∈ Finset.range N, (wgt j * p j) • atom (countable j)) ∧
          (∀ N, ‖extension - finite N‖ ≤ 2 * decay N) ∧
          (∀ x : C, L x = ∑ j : Fin c, ∑ i : Fin n,
            (x j * coeff j i) • lp.single 2 (selected i) (wgt (selected i))⁻¹) ∧
          (∀ x : C, extension (L x) = ∑ j : Fin c, ∑ i : Fin n,
            (x j * coeff j i) • atom (countable (selected i))) ∧
          (ell.comp (B.comp extension)).comp L = ContinuousLinearMap.id ℝ C ∧
          (∀ x : W × P, universal x = Q (x.1 : X) + B (extension x.2)) ∧
          (∀ y : Y, ((rightInverse y).1 : X) = R (y - B (extension (L (ell y)))) ∧
            (rightInverse y).2 = L (ell y)) ∧
          universal.comp rightInverse = ContinuousLinearMap.id ℝ Y := by
  intro X Y Par Index _ _ _ _ _ _ _ _ _ c m C P decay Q B ell S R rel slice read atom countable
    target anchor hessian γ tame W row hRelClosed hTameNonneg hEllQ hEllS hQR hRKer hAtom
    hγ hSep hGap hApprox η hη
  obtain ⟨n, old, selected, D, coeff, hApproxSel, hCoeffLe, hReproduce, hValueGap,
      _hSpanLe, _hAGY24⟩ :=
    OriginalASDRelativeHolonomyDirectionsSupplyThePhysicalCokernel.the_same_finite_holonomy_directions_supply_the_actual_relative_universal_inverse
      X Y Par Index c m Q B ell S R rel slice read atom countable target anchor hessian γ
      hEllQ hEllS hQR hRKer hAtom hγ hSep hGap hApprox η hη
  obtain ⟨scale, extension, finite, hScale, _hTameBound, hTameSummable, _hCoordSummable,
      _hExtNorm, hHasSum, hFinite, hSingle, hTail, _hTendsto, _hDetect⟩ :=
    OriginalASDRelativeCountablePerturbationsHaveTheirTameWeights.the_same_countable_relative_atoms_have_positive_tame_weights_and_uniform_tails
      Par rel (fun j => atom (countable j)) tame hRelClosed (fun j => (hAtom (countable j)).1)
      hTameNonneg
  let wgt : ℕ → ℝ := fun j => decay j * scale j
  let coord : Fin c → C →L[ℝ] ℝ := fun j =>
    (ContinuousLinearMap.proj j).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin c => ℝ)).toContinuousLinearMap
  let L : C →L[ℝ] P :=
    ∑ j : Fin c, ∑ i : Fin n,
      (coeff j i • coord j).smulRight (lp.single 2 (selected i) (wgt (selected i))⁻¹)
  have hL : ∀ x : C, L x = ∑ j : Fin c, ∑ i : Fin n,
      (x j * coeff j i) • lp.single 2 (selected i) (wgt (selected i))⁻¹ := by
    intro x
    simp [L, coord, mul_comm]
    rfl
  have hExtL : ∀ x : C, extension (L x) = ∑ j : Fin c, ∑ i : Fin n,
      (x j * coeff j i) • atom (countable (selected i)) := by
    intro x
    rw [hL x, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, (hSingle (selected i)).2]
  have hSec : (ell.comp (B.comp extension)).comp L = ContinuousLinearMap.id ℝ C := by
    apply ContinuousLinearMap.ext
    intro x
    change ell (B (extension (L x))) = x
    rw [hExtL x, map_sum, map_sum]
    calc
      ∑ j : Fin c, ell (B (∑ i : Fin n, (x j * coeff j i) • atom (countable (selected i))))
          = ∑ j : Fin c, x j • ell (B (∑ i : Fin n, coeff j i • atom (countable (selected i)))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hPull :
                ∑ i : Fin n, (x j * coeff j i) • atom (countable (selected i)) =
                  x j • ∑ i : Fin n, coeff j i • atom (countable (selected i)) := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_smul]
            rw [hPull, map_smul, map_smul]
      _ = ∑ j : Fin c, x j • EuclideanSpace.single j (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hReproduce j]
      _ = ∑ j : Fin c, x j • EuclideanSpace.basisFun (Fin c) ℝ j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [EuclideanSpace.basisFun_apply]
      _ = x := by
            simpa [EuclideanSpace.basisFun_repr] using
              (EuclideanSpace.basisFun (Fin c) ℝ).sum_repr x
  let universal : W × P →L[ℝ] Y :=
    (Q.comp W.subtypeL).comp (ContinuousLinearMap.fst ℝ W P) +
      (B.comp extension).comp (ContinuousLinearMap.snd ℝ W P)
  let R_W : Y →L[ℝ] W := R.codRestrict W hRKer
  let corr : Y →L[ℝ] Y :=
    ContinuousLinearMap.id ℝ Y - B.comp (extension.comp (L.comp ell))
  let rightInverse : Y →L[ℝ] W × P :=
    (R_W.comp corr).prod (L.comp ell)
  have hUnivRight : universal.comp rightInverse = ContinuousLinearMap.id ℝ Y := by
    apply ContinuousLinearMap.ext
    intro y
    let z : Y := B (extension (L (ell y)))
    have hEllZ : ell z = ell y := DFunLike.congr_fun hSec (ell y)
    have hEllDiff : ell (y - z) = 0 := by
      rw [map_sub, hEllZ, sub_self]
    have hQDiff : Q (R (y - z)) = y - z := by
      have hQRy : Q (R (y - z)) = (y - z) - S (ell (y - z)) :=
        DFunLike.congr_fun hQR (y - z)
      rw [hQRy, hEllDiff, map_zero, sub_zero]
    change Q (R (y - z)) + z = y
    rw [hQDiff, sub_add_cancel]
  exact ⟨n, old, selected, D, coeff, scale, extension, finite, L, universal, rightInverse,
    fun j => ⟨(hScale j).1, (hScale j).2.1⟩, hTameSummable, hApproxSel, hCoeffLe, hValueGap,
    hHasSum, fun N p => (hFinite N p).1, hTail, hL, hExtL, hSec,
    fun _ => rfl, fun _ => ⟨rfl, rfl⟩, hUnivRight⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRelativeWeightedCoordinatesSurjectOntoTheActualCokernel
