import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeFiniteHolonomyPerturbationsSpanTheDifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeNonlinearObstructionReduction

noncomputable section
open Set Function Filter
open scoped BigOperators InnerProductSpace _root_.Topology

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRelativeHolonomyDirectionsSupplyThePhysicalCokernel

universe u v w z

private theorem eq_of_forall_real_inner_eq
    {c : ℕ} {a b : EuclideanSpace ℝ (Fin c)}
    (h : ∀ x : EuclideanSpace ℝ (Fin c), inner ℝ x a = inner ℝ x b) : a = b := by
  have hZero : inner ℝ (a - b) (a - b) = 0 := by
    rw [inner_sub_right, h (a - b), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hZero)

theorem the_same_finite_holonomy_directions_supply_the_actual_relative_universal_inverse :
    ∀ (X : Type u) (Y : Type v) (Par : Type w) (Index : Type z)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup Par] [NormedSpace ℝ Par] [CompleteSpace Par]
      (c m : ℕ),
    let C := EuclideanSpace ℝ (Fin c)
    ∀ (Q : X →L[ℝ] Y) (B : Par →L[ℝ] Y) (ell : Y →L[ℝ] C)
      (S : C →L[ℝ] Y) (R : Y →L[ℝ] X) (rel : Submodule ℝ Par)
      (slice : C →L[ℝ] X) (read : Index → X →L[ℝ] ℝ)
      (atom : Index → Par) (countable : ℕ → Index)
      (target : Index → ℝ) (anchor : Index → Fin m → ℝ)
      (hessian : Index → C →L[ℝ] (C →L[ℝ] ℝ)) (γ : ℝ),
      let row := fun a => (read a).comp slice
      ell.comp Q = 0 → ell.comp S = ContinuousLinearMap.id ℝ C →
      Q.comp R = ContinuousLinearMap.id ℝ Y - S.comp ell →
      (∀ y : Y, R y ∈ Q.kerᗮ) →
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
          (coeff : Fin c → Fin n → ℝ),
          let gen := fun i => atom (countable (selected i))
          let span := Submodule.span ℝ (Set.range gen)
          (∀ i, ‖row (countable (selected i)) - row (old i)‖ < η ∧
            ‖hessian (countable (selected i)) - hessian (old i)‖ < η) ∧
          (∀ j i, |coeff j i| ≤ 2 * ‖D‖) ∧
          (∀ j : Fin c, ell (B (∑ i : Fin n, coeff j i • gen i)) = EuclideanSpace.single j 1) ∧
          (∃ j : ℕ, ∀ i : Fin m, γ / 2 ≤ |target (countable j) - anchor (countable j) i|) ∧
          span ≤ rel ∧
          ∃ (ξ : Fin c → Par) (J : C →L[ℝ] Par),
            (∀ j, ξ j ∈ span ∧ ell (B (ξ j)) = EuclideanSpace.single j (1 : ℝ)) ∧
            (∀ p : C, J p = ∑ j : Fin c, p j • ξ j) ∧
            J.range ≤ span ∧ (ell.comp B).comp J = ContinuousLinearMap.id ℝ C ∧
            let W := Q.kerᗮ
            ∃ T : (W × C) ≃L[ℝ] Y,
              (∀ x : W × C, T x = Q (x.1 : X) + B (J x.2)) ∧
              (∀ y : Y, ((T.symm y).1 : X) = R (y - B (J (ell y))) ∧ (T.symm y).2 = ell y) := by
  intro X Y Par Index _ _ _ _ _ _ _ _ _ c m C Q B ell S R rel slice read atom countable
    target anchor hessian γ row hEllQ hEllS hQR hRKer hAtom hγ hSep hGap hApprox η hη
  obtain ⟨n, old, selected, _A, _A', D, _D', synthesize, extend,
      _hEntries, hApproxSel, _hDA, _hD'A', _hD'Norm, _hExtendApply, _hSynthApply, hSynthSum,
      hRightInv, _hExtendNorm, hCoeffBound, hValueGap⟩ :=
    OriginalASDRelativeFiniteHolonomyPerturbationsSpanTheDifferential.countable_relative_rows_realize_every_physical_slice_covector
      X Index c m slice read countable target anchor hessian γ hγ hSep hGap hApprox η hη
  let coord : Fin c → C →L[ℝ] ℝ := fun j => innerSL ℝ (EuclideanSpace.basisFun (Fin c) ℝ j)
  have hCoordNorm : ∀ j : Fin c, ‖coord j‖ ≤ 1 := by
    intro j
    refine ContinuousLinearMap.opNorm_le_bound (coord j) zero_le_one fun x => ?_
    have hUnit : ‖EuclideanSpace.basisFun (Fin c) ℝ j‖ = 1 :=
      (EuclideanSpace.basisFun (Fin c) ℝ).orthonormal.1 j
    calc
      ‖coord j x‖ = |inner ℝ (EuclideanSpace.basisFun (Fin c) ℝ j) x| := Real.norm_eq_abs _
      _ ≤ ‖EuclideanSpace.basisFun (Fin c) ℝ j‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ = 1 * ‖x‖ := by rw [hUnit]
  let coeff : Fin c → Fin n → ℝ :=
    fun j i => extend (coord j) (EuclideanSpace.basisFun (Fin n) ℝ i)
  let gen : Fin n → Par := fun i => atom (countable (selected i))
  let span : Submodule ℝ Par := Submodule.span ℝ (Set.range gen)
  have hCoeffLe : ∀ j i, |coeff j i| ≤ 2 * ‖D‖ := by
    intro j i
    calc
      |coeff j i| ≤ 2 * ‖D‖ * ‖coord j‖ := hCoeffBound (coord j) i
      _ ≤ 2 * ‖D‖ * 1 := mul_le_mul_of_nonneg_left (hCoordNorm j) (by positivity)
      _ = 2 * ‖D‖ := mul_one _
  have hReproduce : ∀ j : Fin c,
      ell (B (∑ i : Fin n, coeff j i • gen i)) = EuclideanSpace.single j 1 := by
    intro j
    apply eq_of_forall_real_inner_eq
    intro x
    have hRight :
        ell (B (∑ i : Fin n, coeff j i • gen i)) =
          ∑ i : Fin n, coeff j i • ell (B (gen i)) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul]
    calc
      inner ℝ x (ell (B (∑ i : Fin n, coeff j i • gen i)))
          = inner ℝ x (∑ i : Fin n, coeff j i • ell (B (gen i))) := by rw [hRight]
      _ = ∑ i : Fin n, inner ℝ x (coeff j i • ell (B (gen i))) := inner_sum _ _ _
      _ = ∑ i : Fin n, coeff j i * inner ℝ x (ell (B (gen i))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact real_inner_smul_right _ _ _
      _ = ∑ i : Fin n,
            extend (coord j) (EuclideanSpace.basisFun (Fin n) ℝ i) *
              read (countable (selected i)) (slice x) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← (hAtom (countable (selected i))).2 x]
        rfl
      _ = synthesize (extend (coord j)) x := (hSynthSum (extend (coord j)) x).symm
      _ = (synthesize.comp extend) (coord j) x := rfl
      _ = coord j x := by rw [hRightInv]; rfl
      _ = inner ℝ (EuclideanSpace.basisFun (Fin c) ℝ j) x := rfl
      _ = inner ℝ x (EuclideanSpace.basisFun (Fin c) ℝ j) := real_inner_comm _ _
      _ = inner ℝ x (EuclideanSpace.single j 1) := by rw [EuclideanSpace.basisFun_apply]
  have hSpanLe : span ≤ rel := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (hAtom (countable (selected i))).1
  have hSpanSep : ∀ a : C, a ≠ 0 → ∃ ξ ∈ span, inner ℝ a (ell (B ξ)) ≠ 0 := by
    intro a ha
    let ξ : Par := ∑ j : Fin c, a j • (∑ i : Fin n, coeff j i • gen i)
    have hMem : ξ ∈ span := by
      refine Submodule.sum_mem span fun j _ => Submodule.smul_mem span (a j) ?_
      exact Submodule.sum_mem span fun i _ =>
        Submodule.smul_mem span (coeff j i) (Submodule.subset_span ⟨i, rfl⟩)
    have hImg : ell (B ξ) = a := by
      calc
        ell (B ξ) = ∑ j : Fin c, a j • ell (B (∑ i : Fin n, coeff j i • gen i)) := by
          dsimp [ξ]
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, map_smul]
        _ = ∑ j : Fin c, a j • EuclideanSpace.single j (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hReproduce j]
        _ = ∑ j : Fin c, a j • EuclideanSpace.basisFun (Fin c) ℝ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [EuclideanSpace.basisFun_apply]
        _ = a := by
          simpa [EuclideanSpace.basisFun_repr] using
            (EuclideanSpace.basisFun (Fin c) ℝ).sum_repr a
    refine ⟨ξ, hMem, ?_⟩
    rw [hImg]
    exact mt inner_self_eq_zero.mp ha
  have hAGY24 :=
    OriginalASDRelativeNonlinearObstructionReduction.original_relative_asd_directions_supply_the_exact_finite_universal_inverse
      X Y Par c Q B ell S R span hEllQ hEllS hQR hRKer hSpanSep
  exact ⟨n, old, selected, D, coeff, hApproxSel, hCoeffLe, hReproduce, hValueGap, hSpanLe, hAGY24⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRelativeHolonomyDirectionsSupplyThePhysicalCokernel
