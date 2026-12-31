import KnotHolonomy.ProofExecution20261113.OriginalTheActualFiniteLinearCoordinatesPreserveUniformLimitsAndHolderBoundsForTheFirstDerivative
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
set_option maxHeartbeats 82000000
set_option maxRecDepth 33000
set_option synthInstance.maxSize 4096
open KnotHolonomy.ProofExecution20261113.OriginalTheActualFiniteLinearCoordinatesPreserveUniformLimitsAndHolderBoundsForTheFirstDerivative
set_option maxHeartbeats 145000000
set_option maxRecDepth 49000

namespace KnotHolonomy.ProofExecution20261113.OriginalUniformScalarBoundsRecoverTheActualEuclideanFieldAndItsFirstAndSecondFrechetDerivatives

private theorem euclidean_resolution
    (ι : Type) [Fintype ι] :
    ∃ A : ι → ℝ →L[ℝ] EuclideanSpace ℝ ι,
      ∀ y : EuclideanSpace ℝ ι, ∑ i, A i (y.ofLp i) = y := by
  classical
  let unit : ι → EuclideanSpace ℝ ι := fun i => PiLp.single 2 i (1 : ℝ)
  let A : ι → ℝ →L[ℝ] EuclideanSpace ℝ ι :=
    fun i => ContinuousLinearMap.toSpanSingleton ℝ (unit i)
  let P : ι → EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    fun i => PiLp.proj 2 (fun _ : ι => ℝ) i
  have entry (j i : ι) (a : ℝ) : P j (A i a) = if j = i then a else 0 := by
    change P j (a • unit i) = _
    rw [map_smul]
    change a • (PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ ι).ofLp j = _
    rw [PiLp.single_apply]
    by_cases hji : j = i
    · simp [hji]
    · simp [hji]
  refine ⟨A, ?_⟩
  intro y
  apply PiLp.ext
  intro j
  change P j (∑ i, A i (y.ofLp i)) = y.ofLp j
  rw [map_sum, Fintype.sum_eq_single j]
  · rw [entry, ite_eq_left rfl]
  · intro i hij
    rw [entry, ite_eq_right (Ne.symm hij)]

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem lifted_resolution
    {ι : Type} [Fintype ι]
    (P : ι → F →L[ℝ] G) (A : ι → G →L[ℝ] F)
    (hid : ∀ y, ∑ i, A i (P i y) = y) :
    ∀ U : E →L[ℝ] F,
      ∑ i, ((A i).postcomp (σ := RingHom.id ℝ) E)
        (((P i).postcomp (σ := RingHom.id ℝ) E) U) = U := by
  intro U
  apply ContinuousLinearMap.ext
  intro t
  rw [sum_apply]
  exact hid (U t)

private theorem projected_derivative_on
    (T : F →L[ℝ] G) (v : E → F) (K : Set E) (hK : IsOpen K)
    (hd : ∀ x ∈ K, DifferentiableAt ℝ v x) :
    let Q : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] G) := T.postcomp E
    EqOn (Q ∘ fderiv ℝ v) (fderiv ℝ (T ∘ v)) K ∧
    (∀ x ∈ K, Q ∘ fderiv ℝ v =ᶠ[𝓝 x] fderiv ℝ (T ∘ v)) ∧
    ((∀ x ∈ K, DifferentiableAt ℝ (fderiv ℝ v) x) →
      EqOn ((Q.postcomp (σ := RingHom.id ℝ) E) ∘ fderiv ℝ (fderiv ℝ v))
        (fderiv ℝ (fderiv ℝ (T ∘ v))) K) := by
  intro Q
  have first : EqOn (Q ∘ fderiv ℝ v) (fderiv ℝ (T ∘ v)) K := by
    intro x hx
    have hchain : HasFDerivAt (T ∘ v) (T.comp (fderiv ℝ v x)) x :=
      T.hasFDerivAt.comp x (hd x hx).hasFDerivAt
    exact hchain.fderiv.symm
  have localFirst (x : E) (hx : x ∈ K) :
      Q ∘ fderiv ℝ v =ᶠ[𝓝 x] fderiv ℝ (T ∘ v) := by
    filter_upwards [hK.mem_nhds hx] with t ht
    exact first ht
  refine ⟨first, localFirst, ?_⟩
  intro hdd x hx
  have hchain :
      HasFDerivAt (Q ∘ fderiv ℝ v) (Q.comp (fderiv ℝ (fderiv ℝ v) x)) x :=
    Q.hasFDerivAt.comp x (hdd x hx).hasFDerivAt
  calc
    _ = fderiv ℝ (Q ∘ fderiv ℝ v) x := hchain.fderiv.symm
    _ = fderiv ℝ (fderiv ℝ (T ∘ v)) x := (localFirst x hx).fderiv_eq

private theorem transfer_derivative_estimate
    (u w : E → F) (K : Set E) (p L : ℝ)
    (heq : ∀ x ∈ K, u =ᶠ[𝓝 x] w)
    (hw : (∀ x ∈ K, HasFDerivAt w (fderiv ℝ w x) x ∧ ‖fderiv ℝ w x‖ ≤ L) ∧
      ∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ L * dist x y ^ p) :
    (∀ x ∈ K, HasFDerivAt u (fderiv ℝ u x) x ∧ ‖fderiv ℝ u x‖ ≤ L) ∧
    ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ L * dist x y ^ p := by
  have hdu (x : E) (hx : x ∈ K) : fderiv ℝ u x = fderiv ℝ w x :=
    (heq x hx).fderiv_eq
  constructor
  · intro x hx
    rw [hdu x hx]
    exact ⟨(hw.1 x hx).1.congr_of_eventuallyEq (heq x hx), (hw.1 x hx).2⟩
  · intro x hx y hy
    rw [hdu x hx, hdu y hy]
    exact hw.2 x hx y hy

end

private theorem uniform_on_equal_fields
    {X Y : Type} [UniformSpace Y]
    (K : Set X) (u w : ℕ → X → Y) (a b : X → Y)
    (hs : ∀ n, EqOn (u n) (w n) K)
    (ht : EqOn a b K) :
    TendstoUniformlyOn u a atTop K ↔ TendstoUniformlyOn w b atTop K := by
  constructor
  · intro h
    have h' : TendstoUniformlyOn w a atTop K :=
      h.congr (Eventually.of_forall hs)
    exact h'.congr_right ht
  · intro h
    have h' : TendstoUniformlyOn u b atTop K :=
      h.congr (Eventually.of_forall fun n => (hs n).symm)
    exact h'.congr_right ht.symm

theorem the_real_components_recover_the_uniform_limits_and_estimates_through_the_second_derivative :
  ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι],
    let F := EuclideanSpace ℝ ι
    let y := fun (v : E → F) (i : ι) (x : E) => (v x).ofLp i
    ∀ L : ℝ, 0 ≤ L → ∃ M : ℝ, 0 < M ∧
    ∀ (K : Set E), IsOpen K → ∀ p : ℝ,
      let b := fun (v : E → F) (d : ℝ) =>
        (∀ x ∈ K, ‖v x‖ ≤ d) ∧
        ∀ x ∈ K, ∀ y ∈ K, ‖v x - v y‖ ≤ d * dist x y ^ p
      let c := fun (v : E → ℝ) (d : ℝ) =>
        (∀ x ∈ K, ‖v x‖ ≤ d) ∧
        ∀ x ∈ K, ∀ y ∈ K, ‖v x - v y‖ ≤ d * dist x y ^ p
      let d := fun (v : E → F) (r : ℝ) =>
        (∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ r) ∧
        ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ r * dist x y ^ p
      let e := fun (v : E → ℝ) (r : ℝ) =>
        (∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ r) ∧
        ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ r * dist x y ^ p
      let d₂ := fun (v : E → E →L[ℝ] F) (r : ℝ) =>
        (∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ r) ∧
        ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ r * dist x y ^ p
      let e₂ := fun (v : E → E →L[ℝ] ℝ) (r : ℝ) =>
        (∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ r) ∧
        ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ r * dist x y ^ p
      let diff := fun v : E → F => ∀ x ∈ K, DifferentiableAt ℝ v x
      let twice := fun v : E → F => diff v ∧ ∀ x ∈ K, DifferentiableAt ℝ (fderiv ℝ v) x
      (∀ v : E → F,
        ((∀ i, c (y v i) L) → b v M) ∧
        ((∀ i, e (y v i) L) → d v M) ∧
        (diff v → (∀ i, e₂ (fderiv ℝ (y v i)) L) → d₂ (fderiv ℝ v) M)) ∧
      (∀ (v : ℕ → E → F) (z : E → F),
        (TendstoUniformlyOn v z atTop K ↔
          ∀ i, TendstoUniformlyOn (fun n => y (v n) i) (y z i) atTop K) ∧
        ((∀ n, diff (v n)) → diff z →
          (TendstoUniformlyOn (fun n => fderiv ℝ (v n)) (fderiv ℝ z) atTop K ↔
            ∀ i, TendstoUniformlyOn (fun n => fderiv ℝ (y (v n) i)) (fderiv ℝ (y z i)) atTop K)) ∧
        ((∀ n, twice (v n)) → twice z →
          (TendstoUniformlyOn (fun n => fderiv ℝ (fderiv ℝ (v n))) (fderiv ℝ (fderiv ℝ z)) atTop K ↔
            ∀ i, TendstoUniformlyOn (fun n => fderiv ℝ (fderiv ℝ (y (v n) i)))
              (fderiv ℝ (fderiv ℝ (y z i))) atTop K))) := by
  intro E ι _ _ _ F y L hL
  let P : ι → F →L[ℝ] ℝ :=
    fun i => PiLp.proj 2 (fun _ : ι => ℝ) i
  obtain ⟨A, hA⟩ := euclidean_resolution ι
  have h0 : ∀ u : F, ∑ i, A i (P i u) = u := hA

  let Q : ι → (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] ℝ) :=
    fun i => (P i).postcomp E
  let B : ι → (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] F) :=
    fun i => (A i).postcomp E
  have h1 : ∀ U : E →L[ℝ] F, ∑ i, B i (Q i U) = U :=
    lifted_resolution (E := E) P A h0

  let R : ι → (E →L[ℝ] E →L[ℝ] F) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    fun i => (Q i).postcomp E
  let C : ι → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] F) :=
    fun i => (B i).postcomp E
  have h2 : ∀ V : E →L[ℝ] E →L[ℝ] F, ∑ i, C i (R i V) = V :=
    lifted_resolution (E := E) Q B h1

  obtain ⟨M₀, hM₀, base⟩ :=
    a_finite_linear_resolution_of_identity_transfers_uniform_and_first_derivative_estimates_in_both_directions
      (E := E) P A h0 L hL
  obtain ⟨M₁, _hM₁, first⟩ :=
    a_finite_linear_resolution_of_identity_transfers_uniform_and_first_derivative_estimates_in_both_directions
      (E := E) Q B h1 L hL
  let M := max M₀ M₁
  have le₀ : M₀ ≤ M := le_max_left _ _
  have le₁ : M₁ ≤ M := le_max_right _ _
  have hM : 0 < M := hM₀.trans_le le₀
  refine ⟨M, hM, ?_⟩
  intro K hK p b c d e d₂ e₂ diff twice

  have scale₀ (x z : E) : M₀ * dist x z ^ p ≤ M * dist x z ^ p :=
    mul_le_mul_of_nonneg_right le₀ (Real.rpow_nonneg dist_nonneg _)
  have scale₁ (x z : E) : M₁ * dist x z ^ p ≤ M * dist x z ^ p :=
    mul_le_mul_of_nonneg_right le₁ (Real.rpow_nonneg dist_nonneg _)

  have baseBound (v : E → F)
      (hv : ∀ i, c (y v i) L) : b v M := by
    have raw : b v M₀ := ((base K p).1 v).2.1 hv
    constructor
    · intro x hx
      exact (raw.1 x hx).trans le₀
    · intro x hx z hz
      exact (raw.2 x hx z hz).trans (scale₀ x z)

  have firstBound (v : E → F)
      (hv : ∀ i, e (y v i) L) : d v M := by
    have raw : d v M₀ := ((base K p).1 v).2.2.2 hv
    constructor
    · intro x hx
      obtain ⟨hd, hn⟩ := raw.1 x hx
      exact ⟨hd, hn.trans le₀⟩
    · intro x hx z hz
      exact (raw.2 x hx z hz).trans (scale₀ x z)

  have localFirst (v : E → F) (hv : diff v) (i : ι) (x : E) (hx : x ∈ K) :
      Q i ∘ fderiv ℝ v =ᶠ[𝓝 x] fderiv ℝ (y v i) :=
    (projected_derivative_on (P i) v K hK hv).2.1 x hx

  have secondBound (v : E → F) (hd : diff v)
      (hv : ∀ i, e₂ (fderiv ℝ (y v i)) L) : d₂ (fderiv ℝ v) M := by
    have coordinates (i : ι) : e₂ (Q i ∘ fderiv ℝ v) L := by
      exact transfer_derivative_estimate
        (Q i ∘ fderiv ℝ v)
        (fderiv ℝ (y v i))
        K p L
        (localFirst v hd i)
        (hv i)
    have raw : d₂ (fderiv ℝ v) M₁ :=
      ((first K p).1 (fderiv ℝ v)).2.2.2 coordinates
    constructor
    · intro x hx
      obtain ⟨hder, hnorm⟩ := raw.1 x hx
      exact ⟨hder, hnorm.trans le₁⟩
    · intro x hx z hz
      exact (raw.2 x hx z hz).trans (scale₁ x z)

  constructor
  · intro v
    exact ⟨baseBound v, firstBound v, secondBound v⟩
  intro v z
  refine ⟨(base K p).2 v z, ?_, ?_⟩
  · intro hv hz
    have hcoord (u : E → F) (hu : diff u) (i : ι) :
        EqOn (Q i ∘ fderiv ℝ u) (fderiv ℝ (y u i)) K :=
      (projected_derivative_on (P i) u K hK hu).1
    have equiv (i : ι) :
        TendstoUniformlyOn
          (fun n => Q i ∘ fderiv ℝ (v n))
          (Q i ∘ fderiv ℝ z)
          atTop K ↔
        TendstoUniformlyOn
          (fun n => fderiv ℝ (y (v n) i))
          (fderiv ℝ (y z i))
          atTop K := by
      exact uniform_on_equal_fields K
        (fun n => Q i ∘ fderiv ℝ (v n))
        (fun n => fderiv ℝ (y (v n) i))
        (Q i ∘ fderiv ℝ z)
        (fderiv ℝ (y z i))
        (fun n => hcoord (v n) (hv n) i)
        (hcoord z hz i)
    have decompose := (first K p).2
      (fun n => fderiv ℝ (v n))
      (fderiv ℝ z)
    exact decompose.trans (forall_congr' equiv)
  · intro hv hz
    obtain ⟨_, _, second⟩ :=
      a_finite_linear_resolution_of_identity_transfers_uniform_and_first_derivative_estimates_in_both_directions
        (E := E) (ι := ι) (F := E →L[ℝ] E →L[ℝ] F)
        (G := E →L[ℝ] E →L[ℝ] ℝ) (P := R) (A := C) h2 L hL
    have hcoord (u : E → F) (hu : twice u) (i : ι) :
        EqOn
          (R i ∘ fderiv ℝ (fderiv ℝ u))
          (fderiv ℝ (fderiv ℝ (y u i))) K :=
      (projected_derivative_on (P i) u K hK hu.1).2.2 hu.2
    have equiv (i : ι) :
        TendstoUniformlyOn
          (fun n => R i ∘ fderiv ℝ (fderiv ℝ (v n)))
          (R i ∘ fderiv ℝ (fderiv ℝ z))
          atTop K ↔
        TendstoUniformlyOn
          (fun n => fderiv ℝ (fderiv ℝ (y (v n) i)))
          (fderiv ℝ (fderiv ℝ (y z i)))
          atTop K := by
      exact uniform_on_equal_fields K
        (fun n => R i ∘ fderiv ℝ (fderiv ℝ (v n)))
        (fun n => fderiv ℝ (fderiv ℝ (y (v n) i)))
        (R i ∘ fderiv ℝ (fderiv ℝ z))
        (fderiv ℝ (fderiv ℝ (y z i)))
        (fun n => hcoord (v n) (hv n) i)
        (hcoord z hz i)
    have decompose := (second K p).2
      (fun n => fderiv ℝ (fderiv ℝ (v n)))
      (fderiv ℝ (fderiv ℝ z))
    exact decompose.trans (forall_congr' equiv)

end KnotHolonomy.ProofExecution20261113.OriginalUniformScalarBoundsRecoverTheActualEuclideanFieldAndItsFirstAndSecondFrechetDerivatives
