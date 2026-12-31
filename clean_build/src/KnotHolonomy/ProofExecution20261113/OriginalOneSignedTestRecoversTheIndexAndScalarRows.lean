import KnotHolonomy.ProofExecution20261113.OriginalOneCompactQuarterTurnCorrectionSufficesForTheEntireCutoff
import KnotHolonomy.ProofExecution20261113.OriginalOneKernelPairAddsBothCovariantTargetsAtTheSameIndex

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000000

open Set Function Filter WithLp
open scoped Topology ContDiff BigOperators InnerProductSpace

open private quotient_dimension_of_positive_load from
  KnotHolonomy.ProofExecution20261113.OriginalOneCompactQuarterTurnCorrectionSufficesForTheEntireCutoff
open private actual_compact_perturbation from
  KnotHolonomy.ProofExecution20261113.OriginalOneKernelPairAddsBothCovariantTargetsAtTheSameIndex

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSignedTestRecoversTheIndexAndScalarRows

universe u v w

/-- The named column of the original augmentation need not have positive sign.
We require only some positive test for the *same* functional. -/
theorem recover_from_actual_surgery :
∀ {X : Type u} {Y : Type v} {V : Type w}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T Tcorr : X →L[ℝ] Y) (q : Y →L[ℝ] V) (Λ : V →L[ℝ] ℝ) (σ : V →L[ℝ] Y)
    (L Daug : WithLp 2 (X × ℝ) →L[ℝ] Y),
    (∀ v, q (σ v) = v) →
    IsCompactOperator (L : WithLp 2 (X × ℝ) → Y) →
    (∀ v, Λ (q ((Daug + L) v)) = 0 → (ofLp v).2 = 0) →
    (∀ v, q (L v) = 0) →
    (∀ x, Tcorr x = T x + L (toLp 2 (x, (0 : ℝ)))) →
    Tcorr.range = (Λ.comp q).ker →
    Module.finrank ℝ Tcorr.ker = 2 →
    ∃ y : Y, 0 < Λ (q y) ∧
      (∀ x, q (Tcorr x) = q (T x)) ∧
      (∀ v, Λ v = 0 ↔ ∃ x, q (T x) = v) ∧
      Tcorr.IsFredholm ∧ Tcorr.index = 1 ∧ T.IsFredholm ∧ T.index = 1 := by
  intro X Y V _ _ _ _ _ _ _ _ T Tcorr q Λ σ L Daug
    hσ hc hlast hzero hcorr hrange hdim
  let z₀ : WithLp 2 (X × ℝ) := toLp 2 (0,1)
  let a := (Daug + L) z₀
  have hn : Λ (q a) ≠ 0 := fun h => (one_ne_zero : (1 : ℝ) ≠ 0) (hlast z₀ h)
  have hp : ∃ y : Y, 0 < Λ (q y) := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨-a,by rw [map_neg,map_neg]; exact neg_pos.mpr h⟩
    · exact ⟨a,h⟩
  obtain ⟨y,hy⟩ := hp
  have hq (x : X) : q (Tcorr x) = q (T x) := by
    rw [hcorr,map_add,hzero,add_zero]
  have hker (v : V) : Λ v = 0 ↔ ∃ x, q (T x) = v := by
    constructor
    · intro hv
      have h : σ v ∈ Tcorr.range := by
        rw [hrange]
        change Λ (q (σ v)) = 0
        rwa [hσ]
      obtain ⟨x,hx⟩ := h
      exact ⟨x,(hq x).symm.trans ((congrArg q hx).trans (hσ v))⟩
    · rintro ⟨x,rfl⟩
      rw [← hq]
      change Tcorr x ∈ (Λ.comp q).ker
      rw [← hrange]
      exact ⟨x,rfl⟩
  have hcod : Module.finrank ℝ (Y ⧸ Tcorr.range) = 1 :=
    quotient_dimension_of_positive_load Tcorr.range (Λ.comp q) y hrange hy
  have hclosed : IsClosed (Tcorr.range : Set Y) := by
    rw [hrange]
    exact (Λ.comp q).isClosed_ker
  have hfred : Tcorr.IsFredholm := by
    let _ : CompleteSpace Tcorr.range := hclosed.isComplete.completeSpace_coe
    let _ : CompleteSpace Tcorr.ker := Tcorr.isClosed_ker.isComplete.completeSpace_coe
    have hk : FiniteDimensional ℝ Tcorr.ker := FiniteDimensional.of_finrank_pos
      (show 0 < Module.finrank ℝ Tcorr.ker by rw [hdim]; norm_num)
    have hr : FiniteDimensional ℝ (Y ⧸ Tcorr.range) := FiniteDimensional.of_finrank_pos
      (show 0 < Module.finrank ℝ (Y ⧸ Tcorr.range) by rw [hcod]; norm_num)
    refine ⟨?_,hclosed,hk,hr,?_⟩
    · apply Topology.isStrictMap_iff_isQuotientMap_rangeFactorization.mpr
      exact Tcorr.rangeRestrict.isQuotientMap (by
        intro b
        obtain ⟨x,hx⟩ := b.property
        exact ⟨x,Subtype.ext hx⟩)
    · exact ⟨Tcorr.ker.orthogonalProjectionOnto,fun x =>
        Tcorr.ker.orthogonalProjectionOnto_mem_subspace_eq_self x⟩
  have hi : Tcorr.index = 1 := by
    change (Module.finrank ℝ Tcorr.ker : ℤ) - (Module.finrank ℝ (Y ⧸ Tcorr.range) : ℤ) = 1
    rw [hdim,hcod]
    norm_num
  let i : X →L[ℝ] WithLp 2 (X × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ X ℝ)
  have hsub : Tcorr + -(L.comp i) = T := by
    apply ContinuousLinearMap.ext
    intro x
    change Tcorr x + -L (toLp 2 (x, (0:ℝ))) = T x
    rw [hcorr,add_neg_cancel_right]
  obtain ⟨hT,hTi⟩ := actual_compact_perturbation Tcorr (-(L.comp i)) hfred (hc.comp_clm i).neg
  rw [hsub] at hT hTi
  exact ⟨y,hy,hq,hker,hfred,hi,hT,hTi.trans hi⟩

section Circle

variable {X : Type u} {Y : Type v} {Z : Type w}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [AddCommGroup Z] [Module ℝ Z]

/-- The mixed test needed by the origin extension only uses the selected quarter turn. -/
private theorem mixed_tests
    (R : X →L[ℝ] X) (B : X →L[ℝ] X →L[ℝ] Y)
    (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z)
    (hfix : ∀ x, R (R x) = x → R x = x)
    (hr : ∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) :
    let P := (1/2:ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R)
    let J := R.comp P
    let A := (1/2:ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
    let K := U.comp A
    (∀ a, P a = 0 → J a = 0) ∧
    ∀ a z, P a = 0 → A (ι (B a z)) = ι (B a (P z)) ∧
      K (ι (B a z)) = ι (B a (J z)) := by
  intro P J A K
  constructor
  · intro a ha
    change R (P a) = 0
    rw [ha,map_zero]
  intro a z ha
  have h : R a = a := by
    change (1/2:ℝ) • (a - R (R a)) = 0 at ha
    exact hfix a (sub_eq_zero.mp ((smul_eq_zero.mp ha).resolve_left (by norm_num))).symm
  have hU (x : X) : U (ι (B a x)) = ι (B a (R x)) := by
    rw [← hr,h]
  have hA : A (ι (B a z)) = ι (B a (P z)) := by
    change (1/2:ℝ) • (ι (B a z) - U (U (ι (B a z)))) =
      ι (B a ((1/2:ℝ) • (z - R (R z))))
    simp only [hU,map_smul,map_sub]
  refine ⟨hA,?_⟩
  change U (A (ι (B a z))) = ι (B a (R (P z)))
  rw [hA,hU]

end Circle

variable {X : Type u} {Y : Type v} {V : Type w}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem scalar_projection (q : Y →L[ℝ] V) (σ : V →L[ℝ] Y)
    (hσ : ∀ v, q (σ v) = v) :
    ∃ π : Y →L[ℝ] q.ker,
      (∀ y, (π y).val = y - σ (q y)) ∧
      (∀ y : q.ker, π y.val = y) ∧
      ∀ π' : Y →L[ℝ] q.ker, (∀ y, (π' y).val = y - σ (q y)) → π' = π := by
  let P := ContinuousLinearMap.id ℝ Y - σ.comp q
  have hp : ∀ y, P y ∈ q.ker := by
    intro y
    change q (y - σ (q y)) = 0
    rw [map_sub,hσ,sub_self]
  let π := P.codRestrict q.ker hp
  refine ⟨π,fun _ => rfl,?_,?_⟩
  · intro y
    apply Subtype.ext
    change y.val - σ (q y.val) = y.val
    rw [show q y.val = 0 from y.property,map_zero,sub_zero]
  · intro π' h
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext (h x)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Applies to both the central bump and every ordinary one. The target action
need not preserve the scalar kernel on all vectors of the ambient target. -/
private theorem saturated_has_zero_scalar
    (q : Y →L[ℝ] V) (Ad : (X → X) → Prop) (A : (X → X) → Y →ₗ[ℝ] Y)
    (D : Set X) (g G : X → Y)
    (hsmall : ∀ F, Ad F → ∀ x ∈ D, q (A F (g x)) = 0)
    (hmove : ∀ F, Ad F → ∀ x ∈ D, G (F x) = A F (g x))
    (hmiss : ∀ x, (¬ ∃ F, Ad F ∧ ∃ y ∈ D, F y = x) → G x = 0) :
    ∀ x, q (G x) = 0 := by
  intro x
  by_cases h : ∃ F, Ad F ∧ ∃ y ∈ D, F y = x
  · obtain ⟨F,hF,y,hy,rfl⟩ := h
    rw [hmove F hF y hy]
    exact hsmall F hF y hy
  · rw [hmiss x h,map_zero]

private theorem brackets_have_zero_scalar
    (q : Y →L[ℝ] V) (B : X →L[ℝ] X →L[ℝ] Y)
    (Ad : (X → X) → Prop) (A : (X → X) → Y →ₗ[ℝ] Y)
    (haff : ∀ F, Ad F → ∃ U : X →ₗ[ℝ] X, ∀ x z, F (x+z) = F x + U z)
    (hB : ∀ F, Ad F → ∀ U : X →ₗ[ℝ] X, (∀ x z, F (x+z) = F x + U z) →
      ∀ p z, A F (B p z) = B (U p) (U z))
    (hq : ∀ x z, q (B x z) = 0)
    (P J : X →L[ℝ] X) (pairs : List (Y × Y))
    (hpair : ∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z)))
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y)
    (hL : ∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) :
    ∀ F, Ad F →
      (∀ (c : ℝ) p z, q (A F (c • B p z)) = 0) ∧
      (∀ (c : ℝ) v, q (A F (c • L v)) = 0) := by
  intro F hF
  obtain ⟨U,hU⟩ := haff F hF
  have h (p z : X) : q (A F (B p z)) = 0 := by rw [hB F hF U hU,hq]
  constructor
  · intro c p z
    rw [map_smul,map_smul,h,smul_zero]
  · let K := (q.toLinearMap.comp (A F)).ker
    have hspan : Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2} ≤ K := by
      apply Submodule.span_le.mpr
      rintro y ⟨p,hp,he⟩
      obtain ⟨a,z,_,rfl⟩ := hpair p hp
      change q (A F y) = 0
      rcases he with rfl | rfl
      · change q (A F (-B a (J z))) = 0
        rw [map_neg,map_neg,h,neg_zero]
      · exact h a (P z)
    intro c v
    have hv : q (A F (L v)) = 0 := hspan (hL v)
    rw [map_smul,map_smul,hv,smul_zero]

/-- One equality for all parameters. It suffices to transport the projected raw
equation, the central saturation and each chosen finite column. -/
private theorem projected_equivariance
    (q : Y →L[ℝ] V) (σ : V →L[ℝ] Y) (π : Y →L[ℝ] q.ker)
    (hπ : ∀ y, (π y).val = y - σ (q y))
    (T : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) (G : X → Y)
    (hB : ∀ x z, q (B x z) = 0) (hG : ∀ x, q (G x) = 0)
    (Ad : (X → X) → Prop) (A : (X → X) → Y →ₗ[ℝ] Y)
    (hinj : ∀ F, Ad F → Function.Injective (A F))
    (hact : ∀ F, Ad F → ∀ x, G (F x) = A F (G x)) :
    let T₀ := T - σ.comp (q.comp T)
    let f := fun x => T₀ x + (1/2:ℝ) • B x x
    (∀ F, Ad F → ∀ x, A F (f x) = f (F x)) →
    let R := fun x => T x + (1/2:ℝ) • B x x + G x
    (∀ x, q (R x) = q (T x)) ∧
    (∀ x, (π (R x)).val = f x + G x) ∧
    (∀ F, Ad F → ∀ x, π (R (F x)) = 0 ↔ π (R x) = 0) ∧
    ∀ k : ℕ, ∀ (H : Fin k → X → Y),
      (∀ j x, q (H j x) = 0) →
      (∀ j F, Ad F → ∀ x, H j (F x) = A F (H j x)) →
      ∀ c : Fin k → ℝ,
      let Z := fun x => π (R x) + ∑ j, c j • π (H j x)
      ∀ F, Ad F → ∀ x,
        (Z (F x)).val = A F (Z x).val ∧ (Z (F x) = 0 ↔ Z x = 0) := by
  intro T₀ f hf R
  have hq (x : X) : q (R x) = q (T x) := by
    dsimp only [R]
    rw [map_add,map_add,map_smul,hG,hB,smul_zero,add_zero,add_zero]
  have he (x : X) : (π (R x)).val = f x + G x := by
    rw [hπ,hq]
    change T x + (1/2:ℝ) • B x x + G x - σ (q (T x)) =
      T x - σ (q (T x)) + (1/2:ℝ) • B x x + G x
    abel
  have h0 (F : X → X) (hF : Ad F) (x : X) :
      (π (R (F x))).val = A F (π (R x)).val := by
    rw [he,he,hact F hF,map_add,hf F hF]
  have hv (F : X → X) (hF : Ad F) (v w : q.ker) (h : v.val = A F w.val) :
      v = 0 ↔ w = 0 := by
    constructor
    · intro hz
      apply Subtype.ext
      apply hinj F hF
      rw [← h,hz]
      exact (map_zero (A F)).symm
    · intro hz
      apply Subtype.ext
      rw [h,hz]
      exact map_zero (A F)
  refine ⟨hq,he,fun F hF x => hv F hF _ _ (h0 F hF x),?_⟩
  intro k H hH ha c Z F hF x
  have ha' (i : Fin k) (z : X) := ha i F hF z
  have heH (i : Fin k) (z : X) : (π (H i z)).val = H i z := by
    rw [hπ,hH,map_zero,sub_zero]
  have hm : (Z (F x)).val = A F (Z x).val := by
    simp only [Z,Submodule.coe_add,Submodule.coe_sum,Submodule.coe_smul,
      h0 F hF,heH]
    simp only [ha',map_add,map_sum,map_smul]
  exact ⟨hm,hv F hF _ _ hm⟩

private theorem checkedExpected :
  ∀ {X : Type u} {Y : Type v} {V : Type w}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T Tcorr : X →L[ℝ] Y) (q : Y →L[ℝ] V) (Λ : V →L[ℝ] ℝ) (σ : V →L[ℝ] Y)
    (L Daug : WithLp 2 (X × ℝ) →L[ℝ] Y),
    (∀ v, q (σ v) = v) →
    IsCompactOperator (L : WithLp 2 (X × ℝ) → Y) →
    (∀ v, Λ (q ((Daug + L) v)) = 0 → (ofLp v).2 = 0) →
    (∀ v, q (L v) = 0) →
    (∀ x, Tcorr x = T x + L (toLp 2 (x, (0 : ℝ)))) →
    Tcorr.range = (Λ.comp q).ker →
    Module.finrank ℝ Tcorr.ker = 2 →
    ∃ y : Y, 0 < Λ (q y) ∧
      (∀ x, q (Tcorr x) = q (T x)) ∧
      (∀ v, Λ v = 0 ↔ ∃ x, q (T x) = v) ∧
      Tcorr.IsFredholm ∧ Tcorr.index = 1 ∧ T.IsFredholm ∧ T.index = 1 := recover_from_actual_surgery.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalOneSignedTestRecoversTheIndexAndScalarRows
