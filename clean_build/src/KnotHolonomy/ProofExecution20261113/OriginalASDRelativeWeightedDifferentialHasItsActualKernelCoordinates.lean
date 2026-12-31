import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeWeightedCoordinatesSurjectOntoTheActualCokernel

noncomputable section
open Set Function Filter
open scoped BigOperators InnerProductSpace _root_.Topology

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRelativeWeightedDifferentialHasItsActualKernelCoordinates

universe u v w z

private theorem right_inverse_kernel_split
    {E : Type u} {Y : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : E →L[ℝ] Y) (J : Y →L[ℝ] E)
    (hUJ : U.comp J = ContinuousLinearMap.id ℝ Y) :
    let K := U.ker
    ∃ (T : E ≃L[ℝ] (K × Y)) (kernelProjection imageProjection : E →L[ℝ] E),
      (∀ x : E, ((T x).1 : E) = x - J (U x) ∧ (T x).2 = U x) ∧
      (∀ x : K × Y, T.symm x = (x.1 : E) + J x.2) ∧
      (∀ x : E, kernelProjection x = x - J (U x) ∧ imageProjection x = J (U x)) ∧
      kernelProjection + imageProjection = ContinuousLinearMap.id ℝ E ∧
      kernelProjection.comp kernelProjection = kernelProjection ∧
      imageProjection.comp imageProjection = imageProjection ∧
      kernelProjection.comp imageProjection = 0 ∧
      imageProjection.comp kernelProjection = 0 ∧
      kernelProjection.range = K ∧ imageProjection.range = J.range ∧
      IsClosed (J.range : Set E) ∧ IsCompl K J.range ∧
      ‖kernelProjection‖ ≤ 1 + ‖J‖ * ‖U‖ ∧
      ‖imageProjection‖ ≤ ‖J‖ * ‖U‖ := by
  intro K
  have hUJ_apply : ∀ y : Y, U (J y) = y := fun y => DFunLike.congr_fun hUJ y
  let imageProjection : E →L[ℝ] E := J.comp U
  let kernelProjection : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - imageProjection
  have hKerMem : ∀ x : E, kernelProjection x ∈ K := by
    intro x
    change U (x - J (U x)) = 0
    rw [map_sub, hUJ_apply (U x), sub_self]
  let toFunCLM : E →L[ℝ] (K × Y) := (kernelProjection.codRestrict K hKerMem).prod U
  let invFunCLM : (K × Y) →L[ℝ] E :=
    K.subtypeL.comp (ContinuousLinearMap.fst ℝ K Y) + J.comp (ContinuousLinearMap.snd ℝ K Y)
  have hLeft : Function.LeftInverse invFunCLM toFunCLM := by
    intro x
    change (x - J (U x)) + J (U x) = x
    exact sub_add_cancel x (J (U x))
  have hRight : Function.RightInverse invFunCLM toFunCLM := by
    rintro ⟨k, y⟩
    apply Prod.ext
    · apply Subtype.ext
      change ((k : E) + J y) - J (U ((k : E) + J y)) = (k : E)
      have hk : U (k : E) = 0 := k.2
      rw [map_add, hk, zero_add, hUJ_apply y, add_sub_cancel_right]
    · change U ((k : E) + J y) = y
      have hk : U (k : E) = 0 := k.2
      rw [map_add, hk, zero_add, hUJ_apply y]
  let T : E ≃L[ℝ] (K × Y) :=
    { toLinearEquiv :=
        { toFun := toFunCLM
          map_add' := toFunCLM.map_add
          map_smul' := toFunCLM.map_smul
          invFun := invFunCLM
          left_inv := hLeft
          right_inv := hRight }
      continuous_toFun := toFunCLM.continuous
      continuous_invFun := invFunCLM.continuous }
  have hSum : kernelProjection + imageProjection = ContinuousLinearMap.id ℝ E :=
    sub_add_cancel (ContinuousLinearMap.id ℝ E) imageProjection
  have hKerIdem : kernelProjection.comp kernelProjection = kernelProjection := by
    apply ContinuousLinearMap.ext
    intro x
    change (x - J (U x)) - J (U (x - J (U x))) = x - J (U x)
    rw [map_sub, hUJ_apply (U x), sub_self, map_zero, sub_zero]
  have hImgIdem : imageProjection.comp imageProjection = imageProjection := by
    apply ContinuousLinearMap.ext
    intro x
    change J (U (J (U x))) = J (U x)
    rw [hUJ_apply (U x)]
  have hKerImg : kernelProjection.comp imageProjection = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change J (U x) - J (U (J (U x))) = 0
    rw [hUJ_apply (U x), sub_self]
  have hImgKer : imageProjection.comp kernelProjection = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change J (U (x - J (U x))) = 0
    rw [map_sub, hUJ_apply (U x), sub_self, map_zero]
  have hKerRange : kernelProjection.range = K := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact hKerMem w
    · intro hx
      refine ⟨x, ?_⟩
      change x - J (U x) = x
      have hUx : U x = 0 := hx
      rw [hUx, map_zero, sub_zero]
  have hImgRange : imageProjection.range = J.range := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨U w, rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨J y, ?_⟩
      change J (U (J y)) = J y
      rw [hUJ_apply y]
  have hJRangeEq : (J.range : Set E) = kernelProjection ⁻¹' {0} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change J y - J (U (J y)) = 0
      rw [hUJ_apply y, sub_self]
    · intro hx
      have hZero : x - J (U x) = 0 := hx
      exact ⟨U x, (sub_eq_zero.mp hZero).symm⟩
  have hClosed : IsClosed (J.range : Set E) := by
    rw [hJRangeEq]
    exact isClosed_singleton.preimage kernelProjection.continuous
  have hCompl : IsCompl K J.range := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxK hxJ
      rcases hxJ with ⟨y, rfl⟩
      have hUy : y = 0 := by
        have h0 : U (J y) = 0 := hxK
        rwa [hUJ_apply y] at h0
      rw [hUy, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [← sub_add_cancel x (J (U x))]
      exact Submodule.add_mem_sup (hKerMem x) ⟨U x, rfl⟩
  have hImgNorm : ‖imageProjection‖ ≤ ‖J‖ * ‖U‖ :=
    ContinuousLinearMap.opNorm_comp_le J U
  have hKerNorm : ‖kernelProjection‖ ≤ 1 + ‖J‖ * ‖U‖ := by
    calc
      ‖kernelProjection‖ = ‖ContinuousLinearMap.id ℝ E - imageProjection‖ := rfl
      _ ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖imageProjection‖ := norm_sub_le _ _
      _ ≤ 1 + ‖J‖ * ‖U‖ := add_le_add ContinuousLinearMap.norm_id_le hImgNorm
  exact ⟨T, kernelProjection, imageProjection, fun _ => ⟨rfl, rfl⟩, fun _ => rfl,
    fun _ => ⟨rfl, rfl⟩, hSum, hKerIdem, hImgIdem, hKerImg, hImgKer,
    hKerRange, hImgRange, hClosed, hCompl, hKerNorm, hImgNorm⟩

theorem the_same_weighted_universal_differential_has_its_actual_kernel_split :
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
          universal.comp rightInverse = ContinuousLinearMap.id ℝ Y
          ∧ let E := W × P
            let K := universal.ker
            ∃ (T : E ≃L[ℝ] (K × Y)) (kernelProjection imageProjection : E →L[ℝ] E),
              (∀ z : E, ((T z).1 : E) = z - rightInverse (universal z) ∧
                (T z).2 = universal z) ∧
              (∀ z : K × Y, T.symm z = (z.1 : E) + rightInverse z.2) ∧
              (∀ z : E, kernelProjection z = z - rightInverse (universal z) ∧
                imageProjection z = rightInverse (universal z)) ∧
              kernelProjection + imageProjection = ContinuousLinearMap.id ℝ E ∧
              kernelProjection.comp kernelProjection = kernelProjection ∧
              imageProjection.comp imageProjection = imageProjection ∧
              kernelProjection.comp imageProjection = 0 ∧
              imageProjection.comp kernelProjection = 0 ∧
              kernelProjection.range = K ∧ imageProjection.range = rightInverse.range ∧
              IsClosed (rightInverse.range : Set E) ∧ IsCompl K rightInverse.range ∧
              ‖kernelProjection‖ ≤ 1 + ‖rightInverse‖ * ‖universal‖ ∧
              ‖imageProjection‖ ≤ ‖rightInverse‖ * ‖universal‖ := by
  intro X Y Par Index _ _ _ _ _ _ _ _ _ c m C P decay Q B ell S R rel slice read atom countable
    target anchor hessian γ tame W row hRelClosed hTameNonneg hEllQ hEllS hQR hRKer hAtom
    hγ hSep hGap hApprox η hη
  obtain ⟨n, old, selected, D, coeff, scale, extension, finite, L, universal, rightInverse,
      hScale, hTameSummable, hApproxSel, hCoeffLe, hValueGap, hHasSum, hFinite, hTail,
      hL, hExtL, hSec, hUniv, hRightInv, hUnivRight⟩ :=
    OriginalASDRelativeWeightedCoordinatesSurjectOntoTheActualCokernel.the_same_weighted_holonomy_coordinates_supply_a_split_universal_differential
      X Y Par Index c m Q B ell S R rel slice read atom countable target anchor hessian γ tame
      hRelClosed hTameNonneg hEllQ hEllS hQR hRKer hAtom hγ hSep hGap hApprox η hη
  exact ⟨n, old, selected, D, coeff, scale, extension, finite, L, universal, rightInverse,
    hScale, hTameSummable, hApproxSel, hCoeffLe, hValueGap, hHasSum, hFinite, hTail,
    hL, hExtL, hSec, hUniv, hRightInv, hUnivRight,
    right_inverse_kernel_split universal rightInverse hUnivRight⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRelativeWeightedDifferentialHasItsActualKernelCoordinates
