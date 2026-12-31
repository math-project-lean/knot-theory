import KnotHolonomy.ProofExecution20261113.OriginalPointwiseBundleComparisonsUseTheSameNormalizedFiberMapForEveryReading

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Classical
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open scoped Manifold InnerProductSpace
open OriginalPointwiseBundleComparisonsUseTheSameNormalizedFiberMapForEveryReading
set_option maxHeartbeats 380000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneInterpolatedFiberMapHasEveryNormalizedTwoFrameReading

universe u

private theorem weighted_pair
    (s : ℝ) (X Y : SU2) (U : Fin 2 → SU2)
    (h : ∀ i : Fin 2, (if i = 0 then 1 - s else s) ≠ 0 →
      U i = if i = 0 then X else Y) :
    (1 - s) • (X : Matrix2) + s • (Y : Matrix2) =
      ∑ i : Fin 2, (if i = 0 then 1 - s else s) • (U i : Matrix2) := by
  have h₀ : (1 - s) • (X : Matrix2) = (1 - s) • (U 0 : Matrix2) := by
    by_cases hs : 1 - s = 0
    · rw [hs, zero_smul, zero_smul]
    have he : U 0 = X := by simpa using h 0 (by simpa using hs)
    rw [he]
  have h₁ : s • (Y : Matrix2) = s • (U 1 : Matrix2) := by
    by_cases hs : s = 0
    · rw [hs, zero_smul, zero_smul]
    have he : U 1 = Y := by simpa using h 1 (by simpa using hs)
    rw [he]
  rw [Fin.sum_univ_two]
  exact congrArg₂ (· + ·) h₀ h₁

private theorem constant_pair
    (s : ℝ) (X : SU2) :
    (1 - s) • (X : Matrix2) + s • (X : Matrix2) = (X : Matrix2) := by
  rw [← add_smul, sub_add_cancel, one_smul]

private theorem normalized_unit (X : SU2) :
    (Real.sqrt (X : Matrix2).det.re)⁻¹ • (X : Matrix2) = (X : Matrix2) := by
  have hd : (X : Matrix2).det = 1 := X.property.2
  rw [hd, Complex.one_re, Real.sqrt_one, inv_one, one_smul]

private theorem same_input_same_matrix
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A : V ≃ₗᵢ[ℂ] SU2Model)
    (F G : V ≃L[ℂ] V) (X Y : SU2)
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (hx : ∀ v, op (X : Matrix2) (A v) = A (F v))
    (hy : ∀ v, op (Y : Matrix2) (A v) = A (G v))
    (he : F = G) : X = Y := by
  apply Subtype.ext
  apply op.injective
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := A.surjective v
  rw [he] at hx
  exact (hx x).trans (hy x).symm

private theorem inverse_in_the_same_frame
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A : V ≃ₗᵢ[ℂ] SU2Model)
    (H : V ≃L[ℂ] V) (P : Matrix2)
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (hp : P ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hh : ∀ v, op P (A v) = A (H v)) :
    ∀ v, op (star P) (A v) = A (H.symm v) := by
  have hu : star P * P = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hp).1
  intro v
  have h := hh (H.symm v)
  rw [H.apply_symm_apply] at h
  rw [← h]
  change (op (star P) * op P) (A (H.symm v)) = _
  rw [← map_mul, hu, map_one]
  rfl

private theorem transport_reading
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A A' : V ≃ₗᵢ[ℂ] SU2Model)
    (H : V ≃L[ℂ] V) (P P' : Matrix2)
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (hp : ∀ v, op P (A v) = A (H v)) :
    (∀ v, op P' (A' v) = A' (H v)) ↔
      ∀ y, op P' (A' (A.symm y)) = A' (A.symm (op P y)) := by
  constructor
  · intro h y
    obtain ⟨v, rfl⟩ := A.surjective y
    rw [hp, A.symm_apply_apply, A.symm_apply_apply, h]
  · intro h v
    have h' := h (A v)
    rw [hp, A.symm_apply_apply, A.symm_apply_apply] at h'
    exact h'

private theorem normalized_endpoint
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A : V ≃ₗᵢ[ℂ] SU2Model)
    (F H : V ≃L[ℂ] V) (X : SU2) (Q : Matrix2)
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (hx : ∀ v, op (X : Matrix2) (A v) = A (F v))
    (hh : ∀ v, op ((Real.sqrt Q.det.re)⁻¹ • Q) (A v) = A (H v))
    (he : Q = (X : Matrix2)) : H = F := by
  apply ContinuousLinearEquiv.ext
  funext v
  apply A.injective
  rw [← hh, ← hx, he, normalized_unit]

theorem one_interpolated_fiber_map_has_every_normalized_two_frame_reading :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G),
    letI := G.ambientCharts
    let P := ASDGeometry.Complement G
    ∀ (F G₁ : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (a : P → ℝ),
      (∀ p v w, E.Hermitian p (F p v) (F p w) = E.Hermitian p v w) →
      (∀ p v w, E.Determinant p (F p v) (F p w) = E.Determinant p v w) →
      (∀ p v w, E.Hermitian p (G₁ p v) (G₁ p w) = E.Hermitian p v w) →
      (∀ p v w, E.Determinant p (G₁ p v) (G₁ p w) = E.Determinant p v w) →
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      let N := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M
      let B := fun p : P => (1 - a p) • (F p).toContinuousLinearMap +
        a p • (G₁ p).toContinuousLinearMap
      let d := fun p : P => LinearMap.det (B p).toLinearMap
      let T := fun p : P => (Real.sqrt (d p).re)⁻¹ • B p
      ∃ H : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
        (∀ p v w, E.Hermitian p (H p v) (H p w) = E.Hermitian p v w) ∧
        (∀ p v w, E.Determinant p (H p v) (H p w) = E.Determinant p v w) ∧
        (∀ p, a p = 0 → H p = F p) ∧
        (∀ p, a p = 1 → H p = G₁ p) ∧
        (∀ p, F p = G₁ p → H p = F p) ∧
        (∀ p, a p = 0 → F p = ContinuousLinearEquiv.refl ℂ (E.Fiber p) →
          H p = ContinuousLinearEquiv.refl ℂ (E.Fiber p)) ∧
        (∀ p, a p = 1 → G₁ p = ContinuousLinearEquiv.refl ℂ (E.Fiber p) →
          H p = ContinuousLinearEquiv.refl ℂ (E.Fiber p)) ∧
        ∀ (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (X Y : SU2),
          (∀ v, op (X : Matrix2) (A v) = A (F p v)) →
          (∀ v, op (Y : Matrix2) (A v) = A (G₁ p v)) →
          let Q := (1 - a p) • (X : Matrix2) + a p • (Y : Matrix2)
          0 < Q.det.re → N Q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
          (∀ v, op Q (A v) = A (B p v)) ∧
          d p = Q.det ∧ 0 < (d p).re ∧ LinearMap.det (T p).toLinearMap = 1 ∧
          (H p).toContinuousLinearMap = T p ∧
          (∀ v, op (N Q) (A v) = A (H p v)) ∧
          (∀ v, op (star (N Q)) (A v) = A ((H p).symm v)) ∧
          (∀ (A' : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (P' : Matrix2),
            (∀ v, op P' (A' v) = A' (H p v)) ↔
              ∀ y, op P' (A' (A.symm y)) = A' (A.symm (op (N Q) y))) ∧
          (a p = 0 → N Q = (X : Matrix2)) ∧
          (a p = 1 → N Q = (Y : Matrix2)) ∧
          (F p = G₁ p → X = Y ∧ N Q = (X : Matrix2)) := by
  intro Knot disk G E
  let _ := G.ambientCharts
  intro P F G₁ a hf₁ hf₂ hg₁ hg₂ op N B d T
  let w := fun (i : Fin 2) (p : P) => if i = 0 then 1 - a p else a p
  let D : Fin 2 → ∀ p : P, E.Fiber p →L[ℂ] E.Fiber p :=
    fun i p => if i = 0 then (F p).toContinuousLinearMap else (G₁ p).toContinuousLinearMap
  let B₀ := fun p : P => ∑ i, (w i p : ℂ) • D i p
  let d₀ := fun p : P => LinearMap.det (B₀ p).toLinearMap
  let T₀ := fun p : P => (((Real.sqrt (d₀ p).re)⁻¹ : ℝ) : ℂ) • B₀ p
  have hB (p : P) : B₀ p = B p := by
    unfold B₀
    rw [Fin.sum_univ_two]
    exact congrArg₂ (· + ·)
      (RCLike.real_smul_eq_coe_smul (K := ℂ) (1 - a p)
        (F p).toContinuousLinearMap).symm
      (RCLike.real_smul_eq_coe_smul (K := ℂ) (a p)
        (G₁ p).toContinuousLinearMap).symm
  have hd (p : P) : d₀ p = d p := by
    change LinearMap.det (B₀ p).toLinearMap = _
    exact congrArg (fun C : E.Fiber p →L[ℂ] E.Fiber p => LinearMap.det C.toLinearMap) (hB p)
  have hT (p : P) : T₀ p = T p := by
    change (((Real.sqrt (d₀ p).re)⁻¹ : ℝ) : ℂ) • B₀ p = _
    rw [hd, hB]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (Real.sqrt (d p).re)⁻¹ (B p)).symm
  obtain ⟨e, he₁, he₂, hall⟩ :=
    one_pointwise_family_preserves_the_bundle_forms_and_agrees_with_every_active_normalized_reading
      E w D
  let H := fun p : P =>
    if a p = 0 ∨ F p = G₁ p then F p else if a p = 1 then G₁ p else e p
  have hleft (p : P) (h : a p = 0 ∨ F p = G₁ p) : H p = F p := ite_eq_left h
  have hright (p : P) (h : a p = 1) : H p = G₁ p := by
    by_cases h₀ : a p = 0 ∨ F p = G₁ p
    · rw [hleft p h₀]
      exact h₀.resolve_left (by rw [h]; exact one_ne_zero)
    simp only [H, ite_eq_right h₀, ite_eq_left h]
  have hcases (p : P) : H p = F p ∨ H p = G₁ p ∨ H p = e p := by
    by_cases h₀ : a p = 0 ∨ F p = G₁ p
    · exact Or.inl (hleft p h₀)
    by_cases h₁ : a p = 1
    · exact Or.inr (Or.inl (hright p h₁))
    exact Or.inr (Or.inr (by simp only [H, ite_eq_right h₀, ite_eq_right h₁]))
  refine ⟨H, ?_, ?_, fun p h => hleft p (.inl h), hright, fun p h => hleft p (.inr h),
    fun p h₀ h => (hleft p (.inl h₀)).trans h,
    fun p h₁ h => (hright p h₁).trans h, ?_⟩
  · intro p v z
    rcases hcases p with h | h | h
    · rw [h]
      exact hf₁ p v z
    · rw [h]
      exact hg₁ p v z
    · rw [h]
      exact he₁ p v z
  · intro p v z
    rcases hcases p with h | h | h
    · rw [h]
      exact hf₂ p v z
    · rw [h]
      exact hg₂ p v z
    · rw [h]
      exact he₂ p v z
  intro p A X Y hx hy Q hpos hsu
  let R := fun (i : Fin 2) (g : SU2) => g = if i = 0 then X else Y
  have huniq : ∀ i, w i p ≠ 0 → ∃! g, R i g := by
    intro i _
    exact ⟨if i = 0 then X else Y, rfl, fun _ h => h⟩
  have hsum : ∀ U : Fin 2 → SU2, (∀ i, w i p ≠ 0 → R i (U i)) →
      Q = ∑ i, w i p • (U i : Matrix2) :=
    weighted_pair (a p) X Y
  have haction : ∀ i, w i p ≠ 0 → ∀ g, R i g →
      ∀ x, op (g : Matrix2) (A x) = A (D i p x) := by
    intro i _ g hg
    change g = if i = 0 then X else Y at hg
    rw [hg]
    by_cases hi : i = 0
    · simp only [D, ite_eq_left hi]
      exact hx
    simp only [D, ite_eq_right hi]
    exact hy
  obtain ⟨hread, hdet, hp, hdetT, hvalue, hnorm⟩ :=
    hall p A R Q huniq hsum haction hpos hsu
  have hq₀ (h : a p = 0) : Q = (X : Matrix2) := by simp [Q, h]
  have hq₁ (h : a p = 1) : Q = (Y : Matrix2) := by simp [Q, h]
  have heq (h : F p = G₁ p) : X = Y :=
    same_input_same_matrix A (F p) (G₁ p) X Y op hx hy h
  have hqeq (h : F p = G₁ p) : Q = (X : Matrix2) := by
    dsimp only [Q]
    rw [← heq h]
    exact constant_pair (a p) X
  have hident : H p = e p := by
    by_cases h : a p = 0 ∨ F p = G₁ p
    · rw [hleft p h]
      exact (normalized_endpoint A (F p) (e p) X Q op hx hnorm (h.elim hq₀ hqeq)).symm
    by_cases h₁ : a p = 1
    · rw [hright p h₁]
      exact (normalized_endpoint A (G₁ p) (e p) Y Q op hy hnorm (hq₁ h₁)).symm
    simp only [H, ite_eq_right h, ite_eq_right h₁]
  refine ⟨?_, (hd p).symm.trans hdet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hB p]
    exact hread
  · rw [← hd p]
    exact hp
  · rw [← hT p]
    exact hdetT
  · rw [hident, ← hT p]
    exact ContinuousLinearMap.ext hvalue
  · rw [hident]
    exact hnorm
  · rw [hident]
    exact inverse_in_the_same_frame A (e p) (N Q) op hsu hnorm
  · intro A' P'
    rw [hident]
    exact transport_reading A A' (e p) (N Q) P' op hnorm
  · intro h
    rw [hq₀ h]
    exact normalized_unit X
  · intro h
    rw [hq₁ h]
    exact normalized_unit Y
  · intro h
    refine ⟨heq h, ?_⟩
    rw [hqeq h]
    exact normalized_unit X

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G),
    letI := G.ambientCharts
    let P := ASDGeometry.Complement G
    ∀ (F G₁ : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (a : P → ℝ),
      (∀ p v w, E.Hermitian p (F p v) (F p w) = E.Hermitian p v w) →
      (∀ p v w, E.Determinant p (F p v) (F p w) = E.Determinant p v w) →
      (∀ p v w, E.Hermitian p (G₁ p v) (G₁ p w) = E.Hermitian p v w) →
      (∀ p v w, E.Determinant p (G₁ p v) (G₁ p w) = E.Determinant p v w) →
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      let N := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M
      let B := fun p : P => (1 - a p) • (F p).toContinuousLinearMap +
        a p • (G₁ p).toContinuousLinearMap
      let d := fun p : P => LinearMap.det (B p).toLinearMap
      let T := fun p : P => (Real.sqrt (d p).re)⁻¹ • B p
      ∃ H : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
        (∀ p v w, E.Hermitian p (H p v) (H p w) = E.Hermitian p v w) ∧
        (∀ p v w, E.Determinant p (H p v) (H p w) = E.Determinant p v w) ∧
        (∀ p, a p = 0 → H p = F p) ∧
        (∀ p, a p = 1 → H p = G₁ p) ∧
        (∀ p, F p = G₁ p → H p = F p) ∧
        (∀ p, a p = 0 → F p = ContinuousLinearEquiv.refl ℂ (E.Fiber p) →
          H p = ContinuousLinearEquiv.refl ℂ (E.Fiber p)) ∧
        (∀ p, a p = 1 → G₁ p = ContinuousLinearEquiv.refl ℂ (E.Fiber p) →
          H p = ContinuousLinearEquiv.refl ℂ (E.Fiber p)) ∧
        ∀ (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (X Y : SU2),
          (∀ v, op (X : Matrix2) (A v) = A (F p v)) →
          (∀ v, op (Y : Matrix2) (A v) = A (G₁ p v)) →
          let Q := (1 - a p) • (X : Matrix2) + a p • (Y : Matrix2)
          0 < Q.det.re → N Q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
          (∀ v, op Q (A v) = A (B p v)) ∧
          d p = Q.det ∧ 0 < (d p).re ∧ LinearMap.det (T p).toLinearMap = 1 ∧
          (H p).toContinuousLinearMap = T p ∧
          (∀ v, op (N Q) (A v) = A (H p v)) ∧
          (∀ v, op (star (N Q)) (A v) = A ((H p).symm v)) ∧
          (∀ (A' : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (P' : Matrix2),
            (∀ v, op P' (A' v) = A' (H p v)) ↔
              ∀ y, op P' (A' (A.symm y)) = A' (A.symm (op (N Q) y))) ∧
          (a p = 0 → N Q = (X : Matrix2)) ∧
          (a p = 1 → N Q = (Y : Matrix2)) ∧
          (F p = G₁ p → X = Y ∧ N Q = (X : Matrix2)) := one_interpolated_fiber_map_has_every_normalized_two_frame_reading.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneInterpolatedFiberMapHasEveryNormalizedTwoFrameReading
