import KnotHolonomy.ProofExecution20261113.OriginalTheLocalIndexCorrectionUsesOnlyAlgebraicBracketDirections

noncomputable section
open Filter
open scoped Topology ContDiff BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCorrectedRangeSuppliesOrdinarySliceTargetsAtEveryMovingZero

universe u

private theorem projectBracketSpan
    {X Y Z : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (B : X →L[ℝ] X →L[ℝ] Y) (π₀ : Y →ₗ[ℝ] Z)
    {y : Y} (hy : y ∈ Submodule.span ℝ {w : Y | ∃ p q : X, w = B p q}) :
    π₀ y ∈ Submodule.span ℝ {z : Z | ∃ p q : X, z = π₀ (B p q)} := by
  let K := Submodule.span ℝ {z : Z | ∃ p q : X, z = π₀ (B p q)}
  have hle : Submodule.span ℝ {w : Y | ∃ p q : X, w = B p q} ≤ K.comap π₀ := by
    apply Submodule.span_le.mpr
    rintro w ⟨p, q, rfl⟩
    change π₀ (B p q) ∈ K
    exact Submodule.subset_span ⟨p, q, rfl⟩
  exact hle hy

private theorem projectPairCorrection
    {X Y Z : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (B : X →L[ℝ] X →L[ℝ] Y) (P J : X →L[ℝ] X)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y))
    (hp : ∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z)))
    (hL : ∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2})
    (π₀ : Y →ₗ[ℝ] Z) (v : WithLp 2 (X × ℝ)) :
    π₀ (L v) ∈ Submodule.span ℝ {z : Z | ∃ p q : X, z = π₀ (B p q)} := by
  let H := Submodule.span ℝ {y : Y | ∃ p q : X, y = B p q}
  have hgen (p q : X) : B p q ∈ H := Submodule.subset_span ⟨p, q, rfl⟩
  apply projectBracketSpan B π₀
  refine Submodule.span_induction (p := fun y _ => y ∈ H) ?_ H.zero_mem
    (fun _ _ _ _ hx hy => H.add_mem hx hy)
    (fun c _ _ hx => H.smul_mem c hx) (hL v)
  rintro y ⟨p, hmem, hside⟩
  obtain ⟨a, z, _, rfl⟩ := hp p hmem
  rcases hside with rfl | rfl
  · exact H.neg_mem (hgen a (J z))
  · exact hgen a (P z)

private theorem projectedGeneratorsSpanQuotient
    {X Z : Type u} [AddCommGroup Z] [Module ℝ Z]
    (R : Submodule ℝ Z) (g : X → X → Z)
    (hfull : R ⊔ Submodule.span ℝ {z : Z | ∃ p q : X, z = g p q} = ⊤) :
    Submodule.span ℝ {w : Z ⧸ R | ∃ p q : X, w = R.mkQ (g p q)} = ⊤ := by
  let W := Submodule.span ℝ {w : Z ⧸ R | ∃ p q : X, w = R.mkQ (g p q)}
  have hR : R ≤ W.comap R.mkQ := by
    intro z hz
    have hzero : R.mkQ z = 0 := by
      apply LinearMap.mem_ker.mp
      rw [Submodule.ker_mkQ]
      exact hz
    change R.mkQ z ∈ W
    rw [hzero]
    exact W.zero_mem
  have hK : Submodule.span ℝ {z : Z | ∃ p q : X, z = g p q} ≤ W.comap R.mkQ := by
    apply Submodule.span_le.mpr
    rintro z ⟨p, q, rfl⟩
    change R.mkQ (g p q) ∈ W
    exact Submodule.subset_span ⟨p, q, rfl⟩
  have hall : ⊤ ≤ W.comap R.mkQ := by
    rw [← hfull]
    exact sup_le hR hK
  apply top_unique
  intro w _
  obtain ⟨z, rfl⟩ := R.mkQ_surjective w
  exact hall (Submodule.mem_top : z ∈ (⊤ : Submodule ℝ Z))

private theorem selectFiniteProjectedGenerators
    {X Q : Type u} [AddCommGroup Q] [Module ℝ Q]
    (g : X → X → Q) (hfin : FiniteDimensional ℝ Q)
    (hspan : Submodule.span ℝ {w : Q | ∃ p q : X, w = g p q} = ⊤) :
    ∃ (m : ℕ) (p q : Fin m → X),
      Submodule.span ℝ (Set.range fun j => g (p j) (q j)) = ⊤ := by
  let W := {w : Q | ∃ p q : X, w = g p q}
  have hfg : (Submodule.span ℝ W).FG := by
    rw [show Submodule.span ℝ W = ⊤ from hspan]
    exact Module.finite_def.mp hfin
  obtain ⟨t, ht, heq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset W).mp hfg
  let e := (Fintype.equivFin ↥t).symm
  have hsel (j : Fin (Fintype.card ↥t)) : ∃ p q : X, (e j).val = g p q :=
    ht (e j).property
  choose p q hpq using hsel
  refine ⟨Fintype.card ↥t, p, q, ?_⟩
  have hsub : (t : Set Q) ⊆ Set.range (fun j => g (p j) (q j)) := by
    intro w hw
    obtain ⟨j, hj⟩ := e.surjective ⟨w, hw⟩
    exact ⟨j, (hpq j).symm.trans (congrArg Subtype.val hj)⟩
  apply top_unique
  calc
    (⊤ : Submodule ℝ Q) = Submodule.span ℝ W := hspan.symm
    _ = Submodule.span ℝ (t : Set Q) := heq
    _ ≤ _ := Submodule.span_mono hsub

private theorem finitePhysicalDirections
    {X U Z : Type u} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    (A : U →ₗ[ℝ] Z) (g : X → X → Z)
    (hfull : A.range ⊔ Submodule.span ℝ {z : Z | ∃ p q : X, z = g p q} = ⊤)
    (hfin : FiniteDimensional ℝ (Z ⧸ A.range)) :
    ∃ (m : ℕ) (p q : Fin m → X), ∀ z : Z,
      ∃ (v : U) (d : Fin m → ℝ), z = A v + ∑ j, d j • g (p j) (q j) := by
  let R := A.range
  obtain ⟨m, p, q, hspan⟩ := selectFiniteProjectedGenerators
    (fun a b => R.mkQ (g a b)) hfin (projectedGeneratorsSpanQuotient R g hfull)
  refine ⟨m, p, q, ?_⟩
  intro z
  have hz : R.mkQ z ∈ Submodule.span ℝ
      (Set.range fun j => R.mkQ (g (p j) (q j))) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
  let w := ∑ j, d j • g (p j) (q j)
  have hw : R.mkQ w = R.mkQ z := by
    simp only [w, map_sum, map_smul]
    exact hd
  have hdiff : z - w ∈ R := by
    have hker : z - w ∈ LinearMap.ker R.mkQ := by
      rw [LinearMap.mem_ker, map_sub, hw, sub_self]
    rw [Submodule.ker_mkQ] at hker
    exact hker
  obtain ⟨v, hv⟩ := hdiff
  refine ⟨v, d, ?_⟩
  change z = A v + w
  rw [hv, sub_add_cancel]

theorem the_corrected_range_supplies_ordinary_slice_targets_at_every_moving_zero :
∀ (X Y : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] X →L[ℝ] Y) (P J : X →L[ℝ] X)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z))) →
  (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
  (∀ p, IsCompactOperator (B p : X → Y)) →
  (∀ p q, B p q = B q p) →
  ∀ (χ : X → ℝ), ContDiff ℝ ∞ χ →
  let i := fun x : X => WithLp.toLp 2 (x, (0 : ℝ))
  let E := fun x => χ x • L (i x)
  ∃ (n : ℕ) (a b : Fin n → X) (c : Fin n → WithLp 2 (X × ℝ) →L[ℝ] ℝ),
    (∀ i, P (a i) = 0) ∧
    (∀ v, L v = ∑ i, c i v • B (a i) (b i)) ∧
    ∀ (G : X → Y) (Ω : Set X), IsOpen Ω →
      (∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G t = 0) ∨
        ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V : X → Y →ₗ[ℝ] Y),
          (∀ᶠ t in 𝓝 x, ∀ p q, V t (B p q) = B (U t p) (U t q)) ∧
          (∀ᶠ t in 𝓝 x, G t = V t (E (f t))) ∧
          ContDiffAt ℝ ∞ f x ∧
          (∀ j, ContDiffAt ℝ ∞ (fun t => U t (a j)) x) ∧
          (∀ j, ContDiffAt ℝ ∞ (fun t => U t (b j)) x)) →
      ∀ (T : X →L[ℝ] Y) (b : ℝ) (s : X → ℝ), ContDiffOn ℝ ∞ s Ω →
      let F := fun z => T z + b • B z z + s z • G z
      let _H := Submodule.span ℝ {y : Y | ∃ p q : X, y = B p q}
      ∀ (Z : Type u) [AddCommGroup Z] [Module ℝ Z]
        (π₀ : Y →ₗ[ℝ] Z) (ℓ : Y →ₗ[ℝ] ℝ) (Tcorr : X →L[ℝ] Y),
        (∀ x, Tcorr x = T x + L (i x)) →
        Tcorr.range = ℓ.ker →
        (∀ z : Z, ∃ y : Y, ℓ y = 0 ∧ π₀ y = z) →
        let K := Submodule.span ℝ {z : Z | ∃ p q : X, z = π₀ (B p q)}
        ∀ x ∈ Ω,
          let D := π₀.comp (fderiv ℝ F x).toLinearMap
          (∀ v, D v - π₀ (T v) ∈ K) ∧
          ∀ (S : Submodule ℝ X), (∀ v : X, ∃ w : S, D (v - w.val) = 0) →
            (D.comp S.subtype).range ⊔ K = ⊤ := by
  intro X Y _ _ _ _ B P J L pairs hp hL hB hsym χ hχ i E
  obtain ⟨n, a, b, c, ha, hc, transport⟩ :=
    OriginalTheLocalIndexCorrectionUsesOnlyAlgebraicBracketDirections.the_local_index_correction_uses_only_algebraic_bracket_directions
      X Y B P J L pairs hp hL hB hsym χ hχ
  refine ⟨n, a, b, c, ha, hc, ?_⟩
  intro G Ω hΩ hlocal T β s hs F H Z _ _ π₀ ℓ Tcorr hcorr hrange hlift K x hx D
  have hdiff : ∀ v : X, fderiv ℝ F x v - T v ∈ H :=
    ((transport G Ω hΩ hlocal T β s hs).2 x hx).2.2
  have hproj (v : X) : D v - π₀ (T v) ∈ K := by
    have h := projectBracketSpan B π₀ (hdiff v)
    rw [map_sub] at h
    exact h
  refine ⟨hproj, ?_⟩
  intro S hslice
  apply top_unique
  intro z _
  obtain ⟨y, hy, hπ₀⟩ := hlift z
  have hy' : y ∈ Tcorr.range := by
    rw [hrange]
    exact LinearMap.mem_ker.mpr hy
  obtain ⟨v, hv⟩ := hy'
  obtain ⟨w, hw⟩ := hslice v
  rw [map_sub] at hw
  have heq : D v = D w.val := sub_eq_zero.mp hw
  have hpair : π₀ (L (i v)) ∈ K := projectPairCorrection B P J L pairs hp hL π₀ (i v)
  refine Submodule.mem_sup.mpr ⟨D w.val, ⟨w, rfl⟩,
    π₀ (L (i v)) - (D v - π₀ (T v)), K.sub_mem hpair (hproj v), ?_⟩
  have htarget : π₀ (T v) + π₀ (L (i v)) = z := by
    rw [← map_add, ← hcorr, show Tcorr v = y from hv, hπ₀]
  rw [← heq, ← htarget, ← add_sub_assoc, add_comm (D v), add_sub_assoc,
    sub_sub_cancel, add_comm]

private theorem checkedExpected :
  ∀ (X Y : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] X →L[ℝ] Y) (P J : X →L[ℝ] X)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P a = 0 ∧ p = (-B a (J z), B a (P z))) →
  (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
  (∀ p, IsCompactOperator (B p : X → Y)) →
  (∀ p q, B p q = B q p) →
  ∀ (χ : X → ℝ), ContDiff ℝ ∞ χ →
  let i := fun x : X => WithLp.toLp 2 (x, (0 : ℝ))
  let E := fun x => χ x • L (i x)
  ∃ (n : ℕ) (a b : Fin n → X) (c : Fin n → WithLp 2 (X × ℝ) →L[ℝ] ℝ),
    (∀ i, P (a i) = 0) ∧
    (∀ v, L v = ∑ i, c i v • B (a i) (b i)) ∧
    ∀ (G : X → Y) (Ω : Set X), IsOpen Ω →
      (∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G t = 0) ∨
        ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V : X → Y →ₗ[ℝ] Y),
          (∀ᶠ t in 𝓝 x, ∀ p q, V t (B p q) = B (U t p) (U t q)) ∧
          (∀ᶠ t in 𝓝 x, G t = V t (E (f t))) ∧
          ContDiffAt ℝ ∞ f x ∧
          (∀ j, ContDiffAt ℝ ∞ (fun t => U t (a j)) x) ∧
          (∀ j, ContDiffAt ℝ ∞ (fun t => U t (b j)) x)) →
      ∀ (T : X →L[ℝ] Y) (b : ℝ) (s : X → ℝ), ContDiffOn ℝ ∞ s Ω →
      let F := fun z => T z + b • B z z + s z • G z
      let _H := Submodule.span ℝ {y : Y | ∃ p q : X, y = B p q}
      ∀ (Z : Type u) [AddCommGroup Z] [Module ℝ Z]
        (π₀ : Y →ₗ[ℝ] Z) (ℓ : Y →ₗ[ℝ] ℝ) (Tcorr : X →L[ℝ] Y),
        (∀ x, Tcorr x = T x + L (i x)) →
        Tcorr.range = ℓ.ker →
        (∀ z : Z, ∃ y : Y, ℓ y = 0 ∧ π₀ y = z) →
        let K := Submodule.span ℝ {z : Z | ∃ p q : X, z = π₀ (B p q)}
        ∀ x ∈ Ω,
          let D := π₀.comp (fderiv ℝ F x).toLinearMap
          (∀ v, D v - π₀ (T v) ∈ K) ∧
          ∀ (S : Submodule ℝ X), (∀ v : X, ∃ w : S, D (v - w.val) = 0) →
            (D.comp S.subtype).range ⊔ K = ⊤ := the_corrected_range_supplies_ordinary_slice_targets_at_every_moving_zero.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheCorrectedRangeSuppliesOrdinarySliceTargetsAtEveryMovingZero
