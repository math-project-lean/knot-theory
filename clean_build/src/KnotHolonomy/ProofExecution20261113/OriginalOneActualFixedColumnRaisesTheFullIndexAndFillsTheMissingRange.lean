import KnotHolonomy.ProofExecution20261113.OriginalOneKernelPairAddsBothCovariantTargetsAtTheSameIndex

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

open WithLp
open private actual_compact_perturbation from
  KnotHolonomy.ProofExecution20261113.OriginalOneKernelPairAddsBothCovariantTargetsAtTheSameIndex

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualFixedColumnRaisesTheFullIndexAndFillsTheMissingRange

universe u

section Projection

variable (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Read the last coordinate on the kernel of the actual Hilbert sum projection. -/
private def verticalEquiv :
    (WithLp.fstL 2 ℝ X ℝ).ker ≃ₗ[ℝ] ℝ := by
  let p := WithLp.fstL 2 ℝ X ℝ
  let r := WithLp.sndL 2 ℝ X ℝ
  let b : p.ker →ₗ[ℝ] ℝ := r.toLinearMap.comp p.ker.subtype
  refine LinearEquiv.ofBijective b ⟨?_, ?_⟩
  · intro v w h
    apply Subtype.ext
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).injective
    apply Prod.ext
    · have hv : p v.val = 0 := v.property
      have hw : p w.val = 0 := w.property
      exact hv.trans hw.symm
    · exact h
  · intro t
    exact ⟨⟨toLp 2 (0, t), rfl⟩, rfl⟩

private theorem projection_index [CompleteSpace X] :
    let p := WithLp.fstL 2 ℝ X ℝ
    p.IsFredholm ∧ p.index = 1 := by
  intro p
  have hs : Function.Surjective p := fun x => ⟨toLp 2 (x, 0), rfl⟩
  let e : p.ker ≃ₗ[ℝ] ℝ := verticalEquiv X
  let _ : FiniteDimensional ℝ p.ker :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  have hr : Module.finrank ℝ p.ker = 1 :=
    e.finrank_eq.trans (Module.finrank_self ℝ)
  constructor
  · exact (hs.isFredholm_iff p).mpr
      ⟨p.isQuotientMap hs, Submodule.ClosedComplemented.of_finiteDimensional p.ker,
        inferInstance⟩
  · have hi : p.index = (Module.finrank ℝ p.ker : ℤ) :=
      LinearMap.index_of_surjective (f := p.toLinearMap) hs
    rw [hi, hr, Nat.cast_one]

/-- Extend by zero on the new axis, keeping the original norm on the first factor. -/
private def horizontal (A : X →L[ℝ] X) :
    WithLp 2 (X × ℝ) →L[ℝ] WithLp 2 (X × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).symm.toContinuousLinearMap.comp
    ((A.comp (WithLp.fstL 2 ℝ X ℝ)).prod (0 : WithLp 2 (X × ℝ) →L[ℝ] ℝ))

private theorem horizontal_apply (A : X →L[ℝ] X) (v : WithLp 2 (X × ℝ)) :
    horizontal X A v = toLp 2 (A (ofLp v).1, 0) := rfl

private theorem horizontal_laws (P J : X →L[ℝ] X)
    (hPP : ∀ x, P (P x) = P x)
    (hPJ : ∀ x, P (J x) = J x)
    (hJP : ∀ x, J (P x) = J x)
    (hJJ : ∀ x, J (J x) = -P x) :
    let P' := horizontal X P
    let J' := horizontal X J
    (∀ v, P' (P' v) = P' v) ∧
    (∀ v, P' (J' v) = J' v) ∧
    (∀ v, J' (P' v) = J' v) ∧
    (∀ v, J' (J' v) = -P' v) := by
  intro P' J'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    exact congrArg (fun x : X => toLp 2 (x, (0 : ℝ))) (hPP (ofLp v).1)
  · intro v
    exact congrArg (fun x : X => toLp 2 (x, (0 : ℝ))) (hPJ (ofLp v).1)
  · intro v
    exact congrArg (fun x : X => toLp 2 (x, (0 : ℝ))) (hJP (ofLp v).1)
  · intro v
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).injective
    apply Prod.ext
    · exact hJJ (ofLp v).1
    · exact (neg_zero : -(0 : ℝ) = 0).symm

end Projection

section Column

variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def extended (T : X →L[ℝ] Y) (f : Y) :
    WithLp 2 (X × ℝ) →L[ℝ] Y :=
  T.comp (WithLp.fstL 2 ℝ X ℝ) + (WithLp.sndL 2 ℝ X ℝ).smulRight f

private theorem extended_apply (T : X →L[ℝ] Y) (f : Y) (v : WithLp 2 (X × ℝ)) :
    extended T f v = T (ofLp v).1 + (ofLp v).2 • f := rfl

private theorem column_compact (f : Y) :
    IsCompactOperator ((WithLp.sndL 2 ℝ X ℝ).smulRight f :
      WithLp 2 (X × ℝ) → Y) := by
  have hid : IsCompactOperator (_root_.id : ℝ → ℝ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
  let line : ℝ →L[ℝ] Y := (ContinuousLinearMap.id ℝ ℝ).smulRight f
  exact (hid.comp_clm (WithLp.sndL 2 ℝ X ℝ)).clm_comp line

/-- The covariant operators kill the added axis. -/
private theorem extended_covariance {Z : Type u} [AddCommGroup Z] [Module ℝ Z]
    (T : X →L[ℝ] Y) (f : Y) (A : X →L[ℝ] X)
    (ι : Y →ₗ[ℝ] Z) (B : Z →ₗ[ℝ] Z)
    (hA : ∀ x, ι (T (A x)) = B (ι (T x)))
    (hf : B (ι f) = 0) (v : WithLp 2 (X × ℝ)) :
    ι (extended T f (horizontal X A v)) = B (ι (extended T f v)) := by
  change ι (T (A (ofLp v).1) + (0 : ℝ) • f) =
    B (ι (T (ofLp v).1 + (ofLp v).2 • f))
  rw [zero_smul, add_zero, hA, map_add, map_smul, map_add, map_smul,
    hf, smul_zero, add_zero]

/-- The scalar detector has no continuity requirement. -/
private theorem detect (T : X →L[ℝ] Y) (f : Y) (ell : Y →ₗ[ℝ] ℝ)
    (hellT : ∀ x, ell (T x) = 0) (v : WithLp 2 (X × ℝ)) :
    ell (extended T f v) = (ofLp v).2 * ell f := by
  rw [extended_apply, map_add, map_smul, hellT, zero_add, smul_eq_mul]

private theorem fixed_kernel (T : X →L[ℝ] Y) (f : Y) (ell : Y →ₗ[ℝ] ℝ)
    (P : X →L[ℝ] X) (hellT : ∀ x, ell (T x) = 0) (hf : 0 < ell f)
    (hfix : ∀ x, P x = 0 → T x = 0 → x = 0)
    (v : WithLp 2 (X × ℝ)) (hp : horizontal X P v = 0) (hd : extended T f v = 0) :
    v = 0 := by
  have ht : (ofLp v).2 = 0 := by
    have he := detect T f ell hellT v
    rw [hd, map_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hf.ne'
  have hx : T (ofLp v).1 = 0 := by
    rw [extended_apply, ht, zero_smul, add_zero] at hd
    exact hd
  have hp' : P (ofLp v).1 = 0 := congrArg (WithLp.fstL 2 ℝ X ℝ) hp
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).injective
  exact Prod.ext (hfix _ hp' hx) ht

private theorem range_iff (T : X →L[ℝ] Y) (f : Y) (ell : Y →ₗ[ℝ] ℝ)
    (hellT : ∀ x, ell (T x) = 0) (hf : 0 < ell f) (y : Y) :
    y ∈ (extended T f).range ↔ y - (ell y / ell f) • f ∈ T.range := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨(ofLp v).1, ?_⟩
    change T (ofLp v).1 = extended T f v - (ell (extended T f v) / ell f) • f
    rw [detect T f ell hellT, mul_div_cancel_right₀ _ hf.ne', extended_apply,
      add_sub_cancel_right]
  · rintro ⟨x, hx⟩
    refine ⟨toLp 2 (x, ell y / ell f), ?_⟩
    change T x = y - (ell y / ell f) • f at hx
    change T x + (ell y / ell f) • f = y
    exact (eq_sub_iff_add_eq.mp hx)

/-- Subtract the detected part in W before mapping the remainder back by c. -/
private theorem fill_range (T : X →L[ℝ] Y) (f : Y) (ell : Y →ₗ[ℝ] ℝ)
    (hellT : ∀ x, ell (T x) = 0) (hf : 0 < ell f)
    (W : Type u) [AddCommGroup W] [Module ℝ W]
    (c : W →ₗ[ℝ] Y) (q : Y →ₗ[ℝ] W) (w₀ : W) (hc : c w₀ = f)
    (hcT : ∀ w, ell (c w) = 0 → c w ∈ T.range)
    (y : Y) (hy : y - c (q y) ∈ T.range) :
    y ∈ (extended T f).range := by
  have hyell : ell y = ell (c (q y)) := by
    obtain ⟨x, hx⟩ := hy
    change T x = y - c (q y) at hx
    have he := hellT x
    rw [hx, map_sub] at he
    exact sub_eq_zero.mp he
  let t := ell y / ell f
  have hz : ell (c (q y - t • w₀)) = 0 := by
    rw [map_sub, map_smul, hc, map_sub, map_smul, smul_eq_mul, ← hyell]
    exact sub_eq_zero.mpr (div_mul_cancel₀ (ell y) hf.ne').symm
  have hm := hcT _ hz
  rw [map_sub, map_smul, hc] at hm
  apply (range_iff T f ell hellT hf y).mpr
  have hsum := T.range.add_mem hy hm
  rw [sub_add_sub_cancel] at hsum
  exact hsum

end Column

private theorem extended_index {X Y : Type u}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (T : X →L[ℝ] Y) (hT : T.IsFredholm) (hi : T.index = 1) (f : Y) :
    (extended T f).IsFredholm ∧ (extended T f).index = 2 := by
  let p := WithLp.fstL 2 ℝ X ℝ
  let C := (WithLp.sndL 2 ℝ X ℝ).smulRight f
  obtain ⟨hp, hip⟩ := projection_index X
  have ht : (T.comp p).IsFredholm := hT.comp hp
  have hi' : (T.comp p).index = T.index + p.index := hT.index_comp hp
  obtain ⟨hd, hid⟩ := actual_compact_perturbation (T.comp p) C ht (column_compact f)
  refine ⟨hd, hid.trans ?_⟩
  rw [hi', hi, show p.index = 1 from hip]
  norm_num

theorem one_actual_fixed_column_raises_the_full_index_and_fills_the_missing_range :
    ∀ (X Y Z : Type u)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      [AddCommGroup Z] [Module ℝ Z]
      (P J : X →L[ℝ] X) (ι : Y →ₗ[ℝ] Z) (Q K : Z →ₗ[ℝ] Z),
      Function.Injective ι →
      (∀ x, P (P x) = P x) →
      (∀ x, P (J x) = J x) →
      (∀ x, J (P x) = J x) →
      (∀ x, J (J x) = -P x) →
      ∀ T : X →L[ℝ] Y, T.IsFredholm → T.index = 1 →
      ∀ (f : Y) (ell : Y →ₗ[ℝ] ℝ),
      (∀ x, ell (T x) = 0) → 0 < ell f →
      (∀ x, P x = 0 → T x = 0 → x = 0) →
      (∀ x, ι (T (P x)) = Q (ι (T x))) →
      (∀ x, ι (T (J x)) = K (ι (T x))) →
      Q (ι f) = 0 → K (ι f) = 0 →
      let V := WithLp 2 (X × ℝ)
      ∃ D : V →L[ℝ] Y, ∃ P' J' : V →L[ℝ] V,
        (∀ v : V, D v = T (ofLp v).1 + (ofLp v).2 • f) ∧
        (∀ v : V, P' v = toLp 2 (P (ofLp v).1, 0)) ∧
        (∀ v : V, J' v = toLp 2 (J (ofLp v).1, 0)) ∧
        D.IsFredholm ∧ D.index = 2 ∧
        (∀ v, P' (P' v) = P' v) ∧
        (∀ v, P' (J' v) = J' v) ∧
        (∀ v, J' (P' v) = J' v) ∧
        (∀ v, J' (J' v) = -P' v) ∧
        (∀ v, P' v = 0 → D v = 0 → v = 0) ∧
        (∀ v, ι (D (P' v)) = Q (ι (D v))) ∧
        (∀ v, ι (D (J' v)) = K (ι (D v))) ∧
        (∀ y : Y, y ∈ D.range ↔ y - (ell y / ell f) • f ∈ T.range) ∧
        ∀ (W : Type u) [AddCommGroup W] [Module ℝ W]
          (c : W →ₗ[ℝ] Y) (q : Y →ₗ[ℝ] W) (w₀ : W),
          c w₀ = f → (∀ w, ell (c w) = 0 → c w ∈ T.range) →
          ∀ y : Y, y - c (q y) ∈ T.range → y ∈ D.range := by
  intro X Y Z _ _ _ _ _ _ _ _ P J ι Q K _hι hPP hPJ hJP hJJ T hT hi
    f ell hellT hf hfix hQ hK hfQ hfK V
  obtain ⟨hD, hdi⟩ := extended_index T hT hi f
  obtain ⟨hpp, hpj, hjp, hjj⟩ := horizontal_laws X P J hPP hPJ hJP hJJ
  exact ⟨extended T f, horizontal X P, horizontal X J,
    extended_apply T f, horizontal_apply X P, horizontal_apply X J, hD, hdi,
    hpp, hpj, hjp, hjj,
    fixed_kernel T f ell P hellT hf hfix,
    extended_covariance T f P ι Q hQ hfQ,
    extended_covariance T f J ι K hK hfK,
    range_iff T f ell hellT hf,
    fill_range T f ell hellT hf⟩

private theorem checkedExpected :
  ∀ (X Y Z : Type u)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      [AddCommGroup Z] [Module ℝ Z]
      (P J : X →L[ℝ] X) (ι : Y →ₗ[ℝ] Z) (Q K : Z →ₗ[ℝ] Z),
      Function.Injective ι →
      (∀ x, P (P x) = P x) →
      (∀ x, P (J x) = J x) →
      (∀ x, J (P x) = J x) →
      (∀ x, J (J x) = -P x) →
      ∀ T : X →L[ℝ] Y, T.IsFredholm → T.index = 1 →
      ∀ (f : Y) (ell : Y →ₗ[ℝ] ℝ),
      (∀ x, ell (T x) = 0) → 0 < ell f →
      (∀ x, P x = 0 → T x = 0 → x = 0) →
      (∀ x, ι (T (P x)) = Q (ι (T x))) →
      (∀ x, ι (T (J x)) = K (ι (T x))) →
      Q (ι f) = 0 → K (ι f) = 0 →
      let V := WithLp 2 (X × ℝ)
      ∃ D : V →L[ℝ] Y, ∃ P' J' : V →L[ℝ] V,
        (∀ v : V, D v = T (ofLp v).1 + (ofLp v).2 • f) ∧
        (∀ v : V, P' v = toLp 2 (P (ofLp v).1, 0)) ∧
        (∀ v : V, J' v = toLp 2 (J (ofLp v).1, 0)) ∧
        D.IsFredholm ∧ D.index = 2 ∧
        (∀ v, P' (P' v) = P' v) ∧
        (∀ v, P' (J' v) = J' v) ∧
        (∀ v, J' (P' v) = J' v) ∧
        (∀ v, J' (J' v) = -P' v) ∧
        (∀ v, P' v = 0 → D v = 0 → v = 0) ∧
        (∀ v, ι (D (P' v)) = Q (ι (D v))) ∧
        (∀ v, ι (D (J' v)) = K (ι (D v))) ∧
        (∀ y : Y, y ∈ D.range ↔ y - (ell y / ell f) • f ∈ T.range) ∧
        ∀ (W : Type u) [AddCommGroup W] [Module ℝ W]
          (c : W →ₗ[ℝ] Y) (q : Y →ₗ[ℝ] W) (w₀ : W),
          c w₀ = f → (∀ w, ell (c w) = 0 → c w ∈ T.range) →
          ∀ y : Y, y - c (q y) ∈ T.range → y ∈ D.range := one_actual_fixed_column_raises_the_full_index_and_fills_the_missing_range.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneActualFixedColumnRaisesTheFullIndexAndFillsTheMissingRange
