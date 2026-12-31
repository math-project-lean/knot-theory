import KnotHolonomy.ProofExecution20261113.OriginalOneReferenceSampleAvoidsAntipodesOnAllActualSeams
import KnotHolonomy.ProofExecution20261113.OriginalOneInterpolatedFiberMapHasEveryNormalizedTwoFrameReading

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
open OriginalOneReferenceSampleAvoidsAntipodesOnAllActualSeams
open OriginalOneInterpolatedFiberMapHasEveryNormalizedTwoFrameReading
set_option maxHeartbeats 480000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalReferenceNormalizesBothGaugeFamilies

universe u v

section Fiber

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Pull a preserved form back along the inverse of an actual sample. -/
private theorem inverse_form {D : Type*} (b : V → V → D)
    (g : V ≃L[ℂ] V) (hg : ∀ x y, b (g x) (g y) = b x y) :
    ∀ x y, b (g.symm x) (g.symm y) = b x y := by
  intro x y
  have h := hg (g.symm x) (g.symm y)
  rw [g.apply_symm_apply, g.apply_symm_apply] at h
  exact h.symm

private theorem corrected_form {D : Type*} (b : V → V → D)
    (g f : V ≃L[ℂ] V)
    (hg : ∀ x y, b (g x) (g y) = b x y)
    (hf : ∀ x y, b (f x) (f y) = b x y) :
    ∀ x y, b ((f.trans g.symm) x) ((f.trans g.symm) y) = b x y := by
  intro x y
  exact (inverse_form b g hg (f x) (f y)).trans (hf x y)

private theorem corrected_identity (g f : V ≃L[ℂ] V) :
    f.trans g.symm = ContinuousLinearEquiv.refl ℂ V ↔ f = g := by
  constructor
  · intro h
    apply ContinuousLinearEquiv.ext
    funext x
    have he : g.symm (f x) = x :=
      congrArg (fun L : V ≃L[ℂ] V => L x) h
    exact g.symm.injective (he.trans (g.symm_apply_apply x).symm)
  · intro h
    subst f
    apply ContinuousLinearEquiv.ext
    funext x
    exact g.symm_apply_apply x

/-- Cancel the reference by its group inverse before reading the
composite. This avoids any convention about inverses of raw matrices. -/
private theorem inverse_reading
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (A : V ≃ₗᵢ[ℂ] SU2Model) (X : SU2) (g : V ≃L[ℂ] V)
    (hx : ∀ x, op (X : Matrix2) (A x) = A (g x)) :
    ∀ x, op ((X⁻¹ : SU2) : Matrix2) (A x) = A (g.symm x) := by
  intro x
  have he := hx (g.symm x)
  rw [g.apply_symm_apply] at he
  have hmul : ((X⁻¹ : SU2) : Matrix2) * (X : Matrix2) = 1 := by
    change ((X⁻¹ * X : SU2) : Matrix2) = 1
    rw [inv_mul_cancel]
    rfl
  rw [← he]
  change (op ((X⁻¹ : SU2) : Matrix2) * op (X : Matrix2)) (A (g.symm x)) = _
  rw [← map_mul, hmul, map_one]
  rfl

private theorem corrected_reading
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (A : V ≃ₗᵢ[ℂ] SU2Model) (X Y : SU2) (g f : V ≃L[ℂ] V)
    (hx : ∀ x, op (X : Matrix2) (A x) = A (g x))
    (hy : ∀ x, op (Y : Matrix2) (A x) = A (f x)) :
    ∀ x, op ((X⁻¹ * Y : SU2) : Matrix2) (A x) = A ((f.trans g.symm) x) := by
  intro x
  change op (((X⁻¹ : SU2) : Matrix2) * (Y : Matrix2)) (A x) = _
  rw [map_mul]
  change op ((X⁻¹ : SU2) : Matrix2) (op (Y : Matrix2) (A x)) = _
  rw [hy]
  exact inverse_reading op A X g hx (f x)

private theorem inverse_transport
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (A A' : V ≃ₗᵢ[ℂ] SU2Model) (X Y : Matrix2) (f : V ≃L[ℂ] V)
    (hx : ∀ x, op (star X) (A x) = A (f.symm x)) :
    (∀ x, op Y (A' x) = A' (f.symm x)) ↔
      ∀ y, op Y (A' (A.symm y)) = A' (A.symm (op (star X) y)) := by
  constructor
  · intro hy y
    obtain ⟨x, rfl⟩ := A.surjective y
    rw [hx, A.symm_apply_apply, A.symm_apply_apply, hy]
  · intro hy x
    have he := hy (A x)
    rw [hx, A.symm_apply_apply, A.symm_apply_apply] at he
    exact he

end Fiber

/-- Outside a transition the active original family alone determines
the tail. On a transition agreement of both samples suffices. -/
private theorem pointwise_tail
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (g f h e T : V ≃L[ℂ] V) (a : ℝ)
    (h₀ : a = 0 → T = f.trans g.symm)
    (h₁ : a = 1 → T = e.trans h.symm)
    (hs : f.trans g.symm = e.trans h.symm → T = f.trans g.symm) :
    (a = 0 → (T = ContinuousLinearEquiv.refl ℂ V ↔ f = g)) ∧
    (a = 1 → (T = ContinuousLinearEquiv.refl ℂ V ↔ e = h)) ∧
    (f = g → e = h → T = ContinuousLinearEquiv.refl ℂ V) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    rw [h₀ ha]
    exact corrected_identity g f
  · intro ha
    rw [h₁ ha]
    exact corrected_identity h e
  · intro hf he
    have hfg := (corrected_identity g f).mpr hf
    have heh := (corrected_identity h e).mpr he
    exact (hs (hfg.trans heh.symm)).trans hfg

/-- One actual reference index and one fiber equivalence at each
point for a fixed pair of samples. The normalized formula is asserted
on the supplied readings. Nothing here requires an extension of
these readings to a global frame or any extra continuity assumption. -/
theorem the_same_physical_reference_normalizes_both_gauge_families :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G),
    letI := G.ambientCharts
    let P := ASDGeometry.Complement G
    ∀ (F G₁ : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (a : P → ℝ),
    (∀ n p x y, E.Hermitian p (F n p x) (F n p y) = E.Hermitian p x y) →
    (∀ n p x y, E.Determinant p (F n p x) (F n p y) = E.Determinant p x y) →
    (∀ n p x y, E.Hermitian p (G₁ n p x) (G₁ n p y) = E.Hermitian p x y) →
    (∀ n p x y, E.Determinant p (G₁ n p x) (G₁ n p y) = E.Determinant p x y) →
    (∀ p, a p ∈ Icc (0 : ℝ) 1) →
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ {ι : Type v} (p : ι → P) (A : ∀ i, E.Fiber (p i) ≃ₗᵢ[ℂ] SU2Model)
      (K H : ℕ → ι → SU2),
    (∀ n i x, op (K n i : Matrix2) (A i x) = A i (F n (p i) x)) →
    (∀ n i x, op (H n i : Matrix2) (A i x) = A i (G₁ n (p i) x)) →
    let q := fun n i => H n i * (K n i)⁻¹
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i,
      ‖(q n i : Matrix2) - (q m i : Matrix2)‖ < ε) →
    let W := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      let f := fun z : P => (F n z).trans (F m z).symm
      let g := fun z : P => (G₁ n z).trans (G₁ m z).symm
      let k := fun i => (K m i)⁻¹ * K n i
      let h := fun i => (H m i)⁻¹ * H n i
      let B := fun z : P => (1 - a z) • (f z).toContinuousLinearMap +
        a z • (g z).toContinuousLinearMap
      let d := fun z : P => LinearMap.det (B z).toLinearMap
      let C := fun z : P => (Real.sqrt (d z).re)⁻¹ • B z
      (∀ z x y, E.Hermitian z (f z x) (f z y) = E.Hermitian z x y) ∧
      (∀ z x y, E.Determinant z (f z x) (f z y) = E.Determinant z x y) ∧
      (∀ z x y, E.Hermitian z (g z x) (g z y) = E.Hermitian z x y) ∧
      (∀ z x y, E.Determinant z (g z x) (g z y) = E.Determinant z x y) ∧
      (∀ i x, op (k i : Matrix2) (A i x) = A i (f (p i) x)) ∧
      (∀ i x, op (h i : Matrix2) (A i x) = A i (g (p i) x)) ∧
      ∃ T : ∀ z : P, E.Fiber z ≃L[ℂ] E.Fiber z,
        (∀ z x y, E.Hermitian z (T z x) (T z y) = E.Hermitian z x y) ∧
        (∀ z x y, E.Determinant z (T z x) (T z y) = E.Determinant z x y) ∧
        (∀ z, a z = 0 → T z = f z) ∧
        (∀ z, a z = 1 → T z = g z) ∧
        (∀ z, f z = g z → T z = f z) ∧
        (∀ z, a z = 0 → (T z = ContinuousLinearEquiv.refl ℂ (E.Fiber z) ↔
          F n z = F m z)) ∧
        (∀ z, a z = 1 → (T z = ContinuousLinearEquiv.refl ℂ (E.Fiber z) ↔
          G₁ n z = G₁ m z)) ∧
        (∀ z, F n z = F m z → G₁ n z = G₁ m z →
          T z = ContinuousLinearEquiv.refl ℂ (E.Fiber z)) ∧
        (m = n → ∀ z, T z = ContinuousLinearEquiv.refl ℂ (E.Fiber z)) ∧
        ∀ i,
          let z := p i
          let Q := (1 - a z) • (k i : Matrix2) + a z • (h i : Matrix2)
          h i * (k i)⁻¹ = (H m i)⁻¹ * (q n i * (q m i)⁻¹) * H m i ∧
          2 < ((k i : Matrix2) + (h i : Matrix2)).det.re ∧
          (h i : Matrix2) ≠ -(k i : Matrix2) ∧
          1 / 2 ≤ Q.det.re ∧ W Q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
          (∀ x, op Q (A i x) = A i (B z x)) ∧
          d z = Q.det ∧ 1 / 2 ≤ (d z).re ∧
          LinearMap.det (C z).toLinearMap = 1 ∧
          (T z).toContinuousLinearMap = C z ∧
          (∀ x, op (W Q) (A i x) = A i (T z x)) ∧
          (∀ x, op (star (W Q)) (A i x) = A i ((T z).symm x)) ∧
          (a z = 0 → W Q = (k i : Matrix2)) ∧
          (a z = 1 → W Q = (h i : Matrix2)) ∧
          (f z = g z → k i = h i ∧ W Q = (k i : Matrix2)) ∧
          ∀ (A' : E.Fiber z ≃ₗᵢ[ℂ] SU2Model) (Y : Matrix2),
            ((∀ x, op Y (A' x) = A' (T z x)) ↔
              ∀ y, op Y (A' ((A i).symm y)) = A' ((A i).symm (op (W Q) y))) ∧
            ((∀ x, op Y (A' x) = A' ((T z).symm x)) ↔
              ∀ y, op Y (A' ((A i).symm y)) = A' ((A i).symm (op (star (W Q)) y))) := by
  intro Knot disk G E
  let _ := G.ambientCharts
  intro P F G₁ a hF₁ hF₂ hG₁ hG₂ ha op ι p A K H hK hH q hc W
  obtain ⟨N, hN⟩ := one_reference_sample_avoids_antipodes_on_all_actual_seams K H hc
  refine ⟨N, ?_⟩
  intro m hm n hn f g k h B d C
  have hf₁ : ∀ z x y, E.Hermitian z (f z x) (f z y) = E.Hermitian z x y := by
    intro z
    exact corrected_form (fun x y => E.Hermitian z x y)
      (F m z) (F n z) (hF₁ m z) (hF₁ n z)
  have hf₂ : ∀ z x y, E.Determinant z (f z x) (f z y) = E.Determinant z x y := by
    intro z
    exact corrected_form (fun x y => E.Determinant z x y)
      (F m z) (F n z) (hF₂ m z) (hF₂ n z)
  have hg₁ : ∀ z x y, E.Hermitian z (g z x) (g z y) = E.Hermitian z x y := by
    intro z
    exact corrected_form (fun x y => E.Hermitian z x y)
      (G₁ m z) (G₁ n z) (hG₁ m z) (hG₁ n z)
  have hg₂ : ∀ z x y, E.Determinant z (g z x) (g z y) = E.Determinant z x y := by
    intro z
    exact corrected_form (fun x y => E.Determinant z x y)
      (G₁ m z) (G₁ n z) (hG₂ m z) (hG₂ n z)
  have hk : ∀ i x, op (k i : Matrix2) (A i x) = A i (f (p i) x) := by
    intro i
    exact corrected_reading op (A i) (K m i) (K n i)
      (F m (p i)) (F n (p i)) (hK m i) (hK n i)
  have hh : ∀ i x, op (h i : Matrix2) (A i x) = A i (g (p i) x) := by
    intro i
    exact corrected_reading op (A i) (H m i) (H n i)
      (G₁ m (p i)) (G₁ n (p i)) (hH m i) (hH n i)
  obtain ⟨T, hT₁, hT₂, hleft, hright, hsame, _, _, hread⟩ :=
    one_interpolated_fiber_map_has_every_normalized_two_frame_reading
      E f g a hf₁ hf₂ hg₁ hg₂
  have htail (z : P) :=
    pointwise_tail (F m z) (F n z) (G₁ m z) (G₁ n z) (T z) (a z)
      (hleft z) (hright z) (hsame z)
  refine ⟨hf₁, hf₂, hg₁, hg₂, hk, hh, T, hT₁, hT₂, hleft, hright, hsame,
    fun z => (htail z).1, fun z => (htail z).2.1, fun z => (htail z).2.2, ?_, ?_⟩
  · intro he z
    exact (htail z).2.2 (congrArg (fun l => F l z) he.symm)
      (congrArg (fun l => G₁ l z) he.symm)
  intro i z Q
  obtain ⟨hr, _, hgt, hne, _, _, hall⟩ := hN m hm n hn i
  obtain ⟨hl, hsu, _⟩ := hall (a z) (ha z)
  have hpos : 0 < Q.det.re := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hl
  obtain ⟨hB, hd, _, hdet, hC, hforw, hinv, htrans, h₀, h₁, heq⟩ :=
    hread z (A i) (k i) (h i) (hk i) (hh i) hpos hsu
  have hbound : 1 / 2 ≤ (d z).re := by
    have hd' : d z = Q.det := hd
    rw [hd']
    exact hl
  refine ⟨hr, hgt, hne, hl, hsu, hB, hd, hbound, hdet, hC,
    hforw, hinv, h₀, h₁, heq, ?_⟩
  intro A' Y
  exact ⟨htrans A' Y, inverse_transport op (A i) A' (W Q) Y (T z) hinv⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G),
    letI := G.ambientCharts
    let P := ASDGeometry.Complement G
    ∀ (F G₁ : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (a : P → ℝ),
    (∀ n p x y, E.Hermitian p (F n p x) (F n p y) = E.Hermitian p x y) →
    (∀ n p x y, E.Determinant p (F n p x) (F n p y) = E.Determinant p x y) →
    (∀ n p x y, E.Hermitian p (G₁ n p x) (G₁ n p y) = E.Hermitian p x y) →
    (∀ n p x y, E.Determinant p (G₁ n p x) (G₁ n p y) = E.Determinant p x y) →
    (∀ p, a p ∈ Icc (0 : ℝ) 1) →
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ {ι : Type v} (p : ι → P) (A : ∀ i, E.Fiber (p i) ≃ₗᵢ[ℂ] SU2Model)
      (K H : ℕ → ι → SU2),
    (∀ n i x, op (K n i : Matrix2) (A i x) = A i (F n (p i) x)) →
    (∀ n i x, op (H n i : Matrix2) (A i x) = A i (G₁ n (p i) x)) →
    let q := fun n i => H n i * (K n i)⁻¹
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ i,
      ‖(q n i : Matrix2) - (q m i : Matrix2)‖ < ε) →
    let W := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      let f := fun z : P => (F n z).trans (F m z).symm
      let g := fun z : P => (G₁ n z).trans (G₁ m z).symm
      let k := fun i => (K m i)⁻¹ * K n i
      let h := fun i => (H m i)⁻¹ * H n i
      let B := fun z : P => (1 - a z) • (f z).toContinuousLinearMap +
        a z • (g z).toContinuousLinearMap
      let d := fun z : P => LinearMap.det (B z).toLinearMap
      let C := fun z : P => (Real.sqrt (d z).re)⁻¹ • B z
      (∀ z x y, E.Hermitian z (f z x) (f z y) = E.Hermitian z x y) ∧
      (∀ z x y, E.Determinant z (f z x) (f z y) = E.Determinant z x y) ∧
      (∀ z x y, E.Hermitian z (g z x) (g z y) = E.Hermitian z x y) ∧
      (∀ z x y, E.Determinant z (g z x) (g z y) = E.Determinant z x y) ∧
      (∀ i x, op (k i : Matrix2) (A i x) = A i (f (p i) x)) ∧
      (∀ i x, op (h i : Matrix2) (A i x) = A i (g (p i) x)) ∧
      ∃ T : ∀ z : P, E.Fiber z ≃L[ℂ] E.Fiber z,
        (∀ z x y, E.Hermitian z (T z x) (T z y) = E.Hermitian z x y) ∧
        (∀ z x y, E.Determinant z (T z x) (T z y) = E.Determinant z x y) ∧
        (∀ z, a z = 0 → T z = f z) ∧
        (∀ z, a z = 1 → T z = g z) ∧
        (∀ z, f z = g z → T z = f z) ∧
        (∀ z, a z = 0 → (T z = ContinuousLinearEquiv.refl ℂ (E.Fiber z) ↔
          F n z = F m z)) ∧
        (∀ z, a z = 1 → (T z = ContinuousLinearEquiv.refl ℂ (E.Fiber z) ↔
          G₁ n z = G₁ m z)) ∧
        (∀ z, F n z = F m z → G₁ n z = G₁ m z →
          T z = ContinuousLinearEquiv.refl ℂ (E.Fiber z)) ∧
        (m = n → ∀ z, T z = ContinuousLinearEquiv.refl ℂ (E.Fiber z)) ∧
        ∀ i,
          let z := p i
          let Q := (1 - a z) • (k i : Matrix2) + a z • (h i : Matrix2)
          h i * (k i)⁻¹ = (H m i)⁻¹ * (q n i * (q m i)⁻¹) * H m i ∧
          2 < ((k i : Matrix2) + (h i : Matrix2)).det.re ∧
          (h i : Matrix2) ≠ -(k i : Matrix2) ∧
          1 / 2 ≤ Q.det.re ∧ W Q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
          (∀ x, op Q (A i x) = A i (B z x)) ∧
          d z = Q.det ∧ 1 / 2 ≤ (d z).re ∧
          LinearMap.det (C z).toLinearMap = 1 ∧
          (T z).toContinuousLinearMap = C z ∧
          (∀ x, op (W Q) (A i x) = A i (T z x)) ∧
          (∀ x, op (star (W Q)) (A i x) = A i ((T z).symm x)) ∧
          (a z = 0 → W Q = (k i : Matrix2)) ∧
          (a z = 1 → W Q = (h i : Matrix2)) ∧
          (f z = g z → k i = h i ∧ W Q = (k i : Matrix2)) ∧
          ∀ (A' : E.Fiber z ≃ₗᵢ[ℂ] SU2Model) (Y : Matrix2),
            ((∀ x, op Y (A' x) = A' (T z x)) ↔
              ∀ y, op Y (A' ((A i).symm y)) = A' ((A i).symm (op (W Q) y))) ∧
            ((∀ x, op Y (A' x) = A' ((T z).symm x)) ↔
              ∀ y, op Y (A' ((A i).symm y)) = A' ((A i).symm (op (star (W Q)) y))) := the_same_physical_reference_normalizes_both_gauge_families.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalReferenceNormalizesBothGaugeFamilies
