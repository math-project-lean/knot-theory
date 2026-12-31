import KnotHolonomy.ProofExecution20261113.OriginalASingleInvertibleOrbitTestGivesTheUniqueSmoothLocalSlice

noncomputable section
open Filter
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 35000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCountablyManyRationalRotationsGiveOneRelativeInteriorReturn

universe u

private theorem rationalRemainder (I : Set ℝ) (hI : I ∈ 𝓝 (0 : ℝ)) (r : ℝ) :
    ∃ q : ℚ, r - (q : ℝ) ∈ I := by
  have ht : Tendsto (fun t : ℝ => r - t) (𝓝 r) (𝓝 (r - r)) :=
    (continuous_const.sub continuous_id).continuousAt
  rw [sub_self] at ht
  have hpre : (fun t : ℝ => r - t) ⁻¹' I ∈ 𝓝 r := ht hI
  obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds hpre
  exact ⟨q, hq⟩

section

variable {W X : Type u} [NormedAddCommGroup W] [NormedAddCommGroup X]

private theorem coverByInverseImages
    (O : Set X) (x : X) (R : ℝ → X ≃ₜ X) (a : W → X → X) (H : ℕ → X ≃ₜ X)
    (hadd : ∀ r s z, R (r + s) z = R r (R s z))
    (hrep : ∀ y ∈ O, ∀ D ∈ 𝓝 (0 : W), ∃ (i : ℕ) (r : ℝ) (ξ : W),
      ξ ∈ D ∧ y = H i (R r (a ξ x)))
    (C : Set X) (hsmall : ∀ᶠ p : W × ℝ in 𝓝 0, R p.2 (a p.1 x) ∈ C) :
    ∀ y ∈ O, ∃ k : ℕ × ℚ, (R (k.2 : ℝ)).symm ((H k.1).symm y) ∈ C := by
  have hrect : {p : W × ℝ | R p.2 (a p.1 x) ∈ C} ∈ 𝓝 ((0 : W), (0 : ℝ)) :=
    hsmall
  obtain ⟨D, hD, I, hI, hsub⟩ := mem_nhds_prod_iff.mp hrect
  intro y hy
  obtain ⟨i, r, ξ, hξ, heq⟩ := hrep y hy D hD
  obtain ⟨q, hq⟩ := rationalRemainder I hI r
  have hrem : R (r - (q : ℝ)) (a ξ x) ∈ C :=
    @hsub (ξ, r - (q : ℝ)) ⟨hξ, hq⟩
  have hsplit : R r (a ξ x) = R (q : ℝ) (R (r - (q : ℝ)) (a ξ x)) := by
    rw [← hadd, add_comm (q : ℝ), sub_add_cancel]
  refine ⟨(i, q), ?_⟩
  change (R (q : ℝ)).symm ((H i).symm y) ∈ C
  rw [heq, (H i).symm_apply_apply, hsplit, (R (q : ℝ)).symm_apply_apply]
  exact hrem

private theorem relativeInterior [CompleteSpace X]
    (O : Set X) (hO : IsClosed O) (x : X) (hx : x ∈ O)
    (T : ℕ × ℚ → X → X) (hT : ∀ k, Continuous (T k))
    (C : Set X) (hC : IsClosed C) (hcover : ∀ y ∈ O, ∃ k, T k y ∈ C) :
    ∃ k, ∃ y ∈ O, ∀ᶠ z in 𝓝[O] y, T k z ∈ C := by
  let _ : CompleteSpace O := hO.isComplete.completeSpace_coe
  let _ : Nonempty O := ⟨⟨x, hx⟩⟩
  let piece : ℕ × ℚ → Set O := fun k => (fun z : O => T k z.val) ⁻¹' C
  have hclosed (k : ℕ × ℚ) : IsClosed (piece k) :=
    hC.preimage ((hT k).comp continuous_subtype_val)
  have hall : (⋃ k, piece k) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨k, hk⟩ := hcover z.val z.property
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨k, y, hy⟩ := nonempty_interior_of_iUnion_of_closed hclosed hall
  refine ⟨k, y.val, y.property, ?_⟩
  exact (eventually_nhds_subtype_iff O y (fun z => T k z ∈ C)).mp
    (mem_interior_iff_mem_nhds.mp hy)

private theorem pullBackInterior
    (Ad : (X → X) → Prop) (O : Set X) (x : X)
    (htrans : ∀ y ∈ O, ∃ F : X → X, Ad F ∧ ContinuousAt F x ∧ F x = y ∧ Set.MapsTo F O O)
    (hcomp : ∀ F K, Ad F → Ad K → Ad (F ∘ K))
    (C : Set X) (T : X → X) (hT : Continuous T) (hAd : Ad T)
    (y : X) (hy : y ∈ O) (hint : ∀ᶠ z in 𝓝[O] y, T z ∈ C) :
    ∃ F : X → X, Ad F ∧ ContinuousAt F x ∧ ∀ᶠ z in 𝓝[O] x, F z ∈ C := by
  obtain ⟨K, hK, hcont, hbase, hmap⟩ := htrans y hy
  have ht : Tendsto K (𝓝[O] x) (𝓝[O] (K x)) :=
    hcont.continuousWithinAt.tendsto_nhdsWithin hmap
  rw [hbase] at ht
  exact ⟨T ∘ K, hcomp T K hAd hK, hT.continuousAt.comp hcont, ht.eventually hint⟩

end

private theorem countableReturn :
    ∀ (W X : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (Ad : (X → X) → Prop) (O : Set X) (x : X),
    IsClosed O → x ∈ O →
    (∀ y ∈ O, ∃ F : X → X, Ad F ∧ ContinuousAt F x ∧ F x = y ∧ Set.MapsTo F O O) →
    ∀ (R : ℝ → X ≃ₜ X) (a : W → X → X) (H : ℕ → X ≃ₜ X),
    (∀ r s z, R (r + s) z = R r (R s z)) →
    (∀ y ∈ O, ∀ D ∈ 𝓝 (0 : W), ∃ (i : ℕ) (r : ℝ) (ξ : W),
      ξ ∈ D ∧ y = H i (R r (a ξ x))) →
    ∀ C : Set X, IsClosed C →
    (∀ᶠ p : W × ℝ in 𝓝 0, R p.2 (a p.1 x) ∈ C) →
    (∀ i (q : ℚ), Set.MapsTo ((R (q : ℝ)).symm ∘ (H i).symm) O O) →
    (∀ F K, Ad F → Ad K → Ad (F ∘ K)) →
    (∀ i (q : ℚ), Ad ((R (q : ℝ)).symm ∘ (H i).symm)) →
    ∃ F : X → X, Ad F ∧ ContinuousAt F x ∧ ∀ᶠ y in 𝓝[O] x, F y ∈ C := by
  intro W X _ _ _ _ _ Ad O x hO hx htrans R a H hadd hrep C hC hsmall _hmap hcomp had
  let T : ℕ × ℚ → X → X := fun k => (R (k.2 : ℝ)).symm ∘ (H k.1).symm
  have hT (k : ℕ × ℚ) : Continuous (T k) :=
    (R (k.2 : ℝ)).symm.continuous.comp (H k.1).symm.continuous
  have hcover : ∀ y ∈ O, ∃ k, T k y ∈ C :=
    coverByInverseImages O x R a H hadd hrep C hsmall
  obtain ⟨k, y, hy, hint⟩ := relativeInterior O hO x hx T hT C hC hcover
  exact pullBackInterior Ad O x htrans hcomp C (T k) (hT k) (had k.1 k.2) y hy hint

private theorem denseReturn :
    ∀ (W X : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (Ad : (X → X) → Prop) (O : Set X) (x : X),
    IsClosed O → x ∈ O →
    (∀ y ∈ O, ∃ F : X → X, Ad F ∧ ContinuousAt F x ∧ F x = y ∧ Set.MapsTo F O O) →
    ∀ (R : ℝ → X ≃ₜ X) (a : W → X → X) (O₀ : Set X),
    (0 : X) ∈ O₀ →
    ∀ [SecondCountableTopology X] (L : O₀ → X ≃ₜ X),
    (∀ z : O₀, L z 0 = z.val) →
    (∀ r s z, R (r + s) z = R r (R s z)) →
    (∀ y ∈ O, ∀ D ∈ 𝓝 (0 : W), ∃ U : Set X,
      IsOpen U ∧ (U ∩ O₀).Nonempty ∧
      ∀ z : O₀, z.val ∈ U → ∃ (r : ℝ) (ξ : W), ξ ∈ D ∧ y = L z (R r (a ξ x))) →
    ∀ C : Set X, IsClosed C →
    (∀ᶠ p : W × ℝ in 𝓝 0, R p.2 (a p.1 x) ∈ C) →
    (∀ (z : O₀) (q : ℚ), Set.MapsTo ((R (q : ℝ)).symm ∘ (L z).symm) O O) →
    (∀ F K, Ad F → Ad K → Ad (F ∘ K)) →
    (∀ (z : O₀) (q : ℚ), Ad ((R (q : ℝ)).symm ∘ (L z).symm)) →
    ∃ F : X → X, Ad F ∧ ContinuousAt F x ∧ ∀ᶠ y in 𝓝[O] x, F y ∈ C := by
  intro W X _ _ _ _ _ Ad O x hO hx htrans R a O₀ hzero _ L _hL hadd hlocal C hC hsmall
    hmap hcomp had
  let _ : Nonempty O₀ := ⟨⟨0, hzero⟩⟩
  let d : ℕ → O₀ := TopologicalSpace.denseSeq O₀
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq O₀
  let H : ℕ → X ≃ₜ X := fun i => L (d i)
  have hrep : ∀ y ∈ O, ∀ D ∈ 𝓝 (0 : W), ∃ (i : ℕ) (r : ℝ) (ξ : W),
      ξ ∈ D ∧ y = H i (R r (a ξ x)) := by
    intro y hy D hD
    obtain ⟨U, hU, ⟨w, hwU, hwO⟩, hgood⟩ := hlocal y hy D hD
    have hopen : IsOpen ((fun z : O₀ => z.val) ⁻¹' U) :=
      hU.preimage continuous_subtype_val
    have hne : ((fun z : O₀ => z.val) ⁻¹' U).Nonempty := ⟨⟨w, hwO⟩, hwU⟩
    obtain ⟨i, hi⟩ := hd.exists_mem_open hopen hne
    exact ⟨i, hgood (d i) hi⟩
  exact countableReturn
    W X Ad O x hO hx htrans R a H hadd hrep C hC hsmall
    (fun i q => hmap (d i) q) hcomp (fun i q => had (d i) q)

theorem countably_many_rational_rotations_give_one_relative_interior_return :
    ∀ (W X : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (Ad : (X → X) → Prop) (O : Set X) (x : X),
    IsClosed O → x ∈ O →
    (∀ y ∈ O, ∃ F : X → X, Ad F ∧ ContinuousAt F x ∧ F x = y ∧ Set.MapsTo F O O) →
    ∀ (R : ℝ → X ≃ₜ X) (a : W → X → X) (O₀ : Set X),
    (0 : X) ∈ O₀ →
    ∀ [SecondCountableTopology X] (L : O₀ → X ≃ₜ X),
    (∀ z : O₀, L z 0 = z.val) →
    (∀ r s z, R (r + s) z = R r (R s z)) →
    (∀ y ∈ O, ∃ F : X ≃ₜ X, F x = y ∧ F 0 ∈ O₀ ∧ Ad F.symm) →
    (∀ z : O₀, Ad (L z) ∧ Ad (L z).symm) →
    (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
      ∀ B : X → X, Ad B → B 0 = v → ∀ b : X, ∃ r : ℝ, b = R r (a ξ (B b))) →
    ∀ C : Set X, IsClosed C →
    (∀ᶠ p : W × ℝ in 𝓝 0, R p.2 (a p.1 x) ∈ C) →
    (∀ (z : O₀) (q : ℚ), Set.MapsTo ((R (q : ℝ)).symm ∘ (L z).symm) O O) →
    (∀ F K, Ad F → Ad K → Ad (F ∘ K)) →
    (∀ q : ℚ, Ad (R (q : ℝ)).symm) →
    ∃ F : X → X, Ad F ∧ ContinuousAt F x ∧ ∀ᶠ y in 𝓝[O] x, F y ∈ C := by
  intro W X _ _ _ _ _ Ad O x hO hx htrans R a O₀ hzero _ L hL hadd hrep had hsplit C hC
    hsmall hmap hcomp hrat
  have hlocal : ∀ y ∈ O, ∀ D ∈ 𝓝 (0 : W), ∃ U : Set X,
      IsOpen U ∧ (U ∩ O₀).Nonempty ∧
      ∀ z : O₀, z.val ∈ U → ∃ (r : ℝ) (ξ : W), ξ ∈ D ∧ y = L z (R r (a ξ x)) := by
    intro y hy D hD
    obtain ⟨F, hFx, hFzero, hFinv⟩ := hrep y hy
    let V : Set X := {v | ∃ ξ ∈ D,
      ∀ B : X → X, Ad B → B 0 = v → ∀ b : X, ∃ r : ℝ, b = R r (a ξ (B b))}
    have hV : V ∈ 𝓝 (0 : X) := hsplit D hD
    have hv0 : (0 : X) ∈ interior V := mem_interior_iff_mem_nhds.mpr hV
    refine ⟨F '' interior V, F.isOpenMap _ isOpen_interior,
      ⟨F 0, ⟨0, hv0, rfl⟩, hFzero⟩, ?_⟩
    intro z hz
    obtain ⟨v, hv, hvz⟩ := hz
    have hv' : v ∈ V := interior_subset hv
    obtain ⟨ξ, hξ, htest⟩ := hv'
    let B : X → X := F.symm ∘ L z
    let b : X := (L z).symm y
    have hB : Ad B := hcomp F.symm (L z) hFinv (had z).1
    have hBzero : B 0 = v := by
      change F.symm (L z 0) = v
      rw [hL z, ← hvz, F.symm_apply_apply]
    have hBb : B b = x := by
      change F.symm (L z ((L z).symm y)) = x
      rw [(L z).apply_symm_apply, ← hFx, F.symm_apply_apply]
    obtain ⟨r, hr⟩ := htest B hB hBzero b
    rw [hBb] at hr
    refine ⟨r, ξ, hξ, ?_⟩
    exact ((L z).apply_symm_apply y).symm.trans (congrArg (L z) hr)
  exact denseReturn W X Ad O x hO hx htrans R a O₀ hzero L hL hadd hlocal C hC hsmall
    hmap hcomp (fun z q => hcomp _ _ (hrat q) (had z).2)

private theorem checkedExpected :
  ∀ (W X : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (Ad : (X → X) → Prop) (O : Set X) (x : X),
    IsClosed O → x ∈ O →
    (∀ y ∈ O, ∃ F : X → X, Ad F ∧ ContinuousAt F x ∧ F x = y ∧ Set.MapsTo F O O) →
    ∀ (R : ℝ → X ≃ₜ X) (a : W → X → X) (O₀ : Set X),
    (0 : X) ∈ O₀ →
    ∀ [SecondCountableTopology X] (L : O₀ → X ≃ₜ X),
    (∀ z : O₀, L z 0 = z.val) →
    (∀ r s z, R (r + s) z = R r (R s z)) →
    (∀ y ∈ O, ∃ F : X ≃ₜ X, F x = y ∧ F 0 ∈ O₀ ∧ Ad F.symm) →
    (∀ z : O₀, Ad (L z) ∧ Ad (L z).symm) →
    (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
      ∀ B : X → X, Ad B → B 0 = v → ∀ b : X, ∃ r : ℝ, b = R r (a ξ (B b))) →
    ∀ C : Set X, IsClosed C →
    (∀ᶠ p : W × ℝ in 𝓝 0, R p.2 (a p.1 x) ∈ C) →
    (∀ (z : O₀) (q : ℚ), Set.MapsTo ((R (q : ℝ)).symm ∘ (L z).symm) O O) →
    (∀ F K, Ad F → Ad K → Ad (F ∘ K)) →
    (∀ q : ℚ, Ad (R (q : ℝ)).symm) →
    ∃ F : X → X, Ad F ∧ ContinuousAt F x ∧ ∀ᶠ y in 𝓝[O] x, F y ∈ C := countably_many_rational_rotations_give_one_relative_interior_return.{u}

end KnotHolonomy.ProofExecution20261113.OriginalCountablyManyRationalRotationsGiveOneRelativeInteriorReturn
