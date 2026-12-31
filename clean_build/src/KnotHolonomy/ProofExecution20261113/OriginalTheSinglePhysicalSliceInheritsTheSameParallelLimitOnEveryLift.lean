import KnotHolonomy.ProofExecution20261113.OriginalFinitelyManyCentersChooseOneParallelLimitForEveryQuaternionWindow

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 50000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter
open scoped _root_.Topology ContDiff
open KnotHolonomy.ProofExecution20261113
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Q" => Quaternion ℝ
open OriginalFinitelyManyCentersChooseOneParallelLimitForEveryQuaternionWindow
  (one_common_subsequence_on_all_windows)
open private common_tail_on_all_lifts all_lifts_agree_with_uniform_limit from
  KnotHolonomy.ProofExecution20261113.OriginalFinitelyManyCentersChooseOneParallelLimitForEveryQuaternionWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSinglePhysicalSliceInheritsTheSameParallelLimitOnEveryLift

universe u

/- This choice is purely set-theoretic. Neither the projection nor a right
   inverse needs a continuity or measurability hypothesis. -/
private theorem limit_from_representatives
    {ι X : Type u} (V : ι → Set E4) (π : ι → E4 → X)
    (A : ι → E4 → Q ≃ₗᵢ[ℝ] Q) (S : ι → E4 → Q)
    (hcover : ∀ x : X, ∃ i, ∃ z ∈ V i, π i z = x)
    (hbound : ∀ i z, z ∈ V i → ‖S i z‖ ≤ 3)
    (g : ℕ → X → Q)
    (htail : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i z, z ∈ V i →
      dist ((A i z).symm (S i z)) (g n (π i z)) < ε) :
    ∃ s : X → Q, TendstoUniformly g s atTop ∧ ∀ x, ‖s x‖ ≤ 3 := by
  choose i z hz hπ using hcover
  let s : X → Q := fun x => (A (i x) (z x)).symm (S (i x) (z x))
  refine ⟨s, ?_, ?_⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [htail ε hε] with n hn x
    have hx := hn (i x) (z x) (hz x)
    rw [hπ x] at hx
    exact hx
  · intro x
    change ‖(A (i x) (z x)).symm (S (i x) (z x))‖ ≤ 3
    rw [LinearIsometryEquiv.norm_map]
    exact hbound (i x) (z x) (hz x)

theorem one_physical_slice_on_every_lift :
    ∀ (ι : Type u) [Fintype ι] (U : ι → Set E4) (c : ι → E4) (D L : ι → ℝ)
      (B : ι → Fin 4 → E4 → Q),
    (∀ i, Convex ℝ (U i) ∧ IsOpen (U i) ∧ c i ∈ U i ∧ 0 ≤ D i ∧
      (∀ x ∈ U i, ‖x - c i‖ ≤ D i) ∧ 0 ≤ L i ∧
      (∀ j, ContinuousOn (B i j) (U i)) ∧
      ∀ j x, x ∈ U i → (B i j x).re = 0 ∧ ‖B i j x‖ ≤ L i) →
    let R := fun i j (f : E4 → Q) (x : E4) =>
      fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) + B i j x * f x - f x * B i j x
    ∀ (F : ι → ℕ → E4 → Q) (a : ι → ℕ → ℝ),
    (∀ i, (∀ n, 0 ≤ a i n) ∧ Tendsto (a i) atTop (𝓝 0) ∧
      ∀ n x, x ∈ U i → DifferentiableAt ℝ (F i n) x ∧ ‖F i n x‖ ≤ 3 ∧
        ∀ j, ‖R i j (F i n) x‖ ≤ a i n) →
    ∀ (X : Type u) (V : ι → Set E4) (π : ι → E4 → X) (A : ι → E4 → Q ≃ₗᵢ[ℝ] Q),
    (∀ i, V i ⊆ U i) → (∀ x : X, ∃ i, ∃ z ∈ V i, π i z = x) →
    ∀ (f : ℕ → X → Q) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) →
    (∀ n i z, z ∈ V i → ‖F i n z - A i z (f n (π i z))‖ ≤ δ n) →
    ∃ (t : ℕ → ℕ) (S : ι → E4 → Q) (s : X → Q), StrictMono t ∧
      (∀ i, ContDiffOn ℝ 1 (S i) (U i) ∧
        (∀ j x, x ∈ U i → R i j (S i) x = 0) ∧
        (∀ x ∈ U i, ‖S i x‖ = ‖S i (c i)‖ ∧ ‖S i x‖ ≤ 3) ∧
        TendstoUniformlyOn (fun n => F i (t n)) (S i) atTop (U i) ∧
        TendstoUniformlyOn (fun n => fderiv ℝ (F i (t n))) (fderiv ℝ (S i)) atTop (U i)) ∧
      TendstoUniformly (fun n => f (t n)) s atTop ∧ (∀ x, ‖s x‖ ≤ 3) ∧
      (∀ i z, z ∈ V i → S i z = A i z (s (π i z))) := by
  intro ι _ U c D L B hU _R F a hF X V π A hsub hcover f δ hδ happ
  obtain ⟨t, S, ht, hS⟩ :=
    one_common_subsequence_on_all_windows ι U c D L B hU F a hF
  have hlim : ∀ i, TendstoUniformlyOn (fun n => F i (t n)) (S i) atTop (U i) :=
    fun i => (hS i).2.2.2.1
  have hbound : ∀ i z, z ∈ V i → ‖S i z‖ ≤ 3 :=
    fun i z hz => ((hS i).2.2.1 z (hsub i hz)).2
  have htail :=
    common_tail_on_all_lifts U V π A hsub F S f δ t ht hlim hδ happ
  obtain ⟨s, hs, hnorm⟩ :=
    limit_from_representatives V π A S hcover hbound (fun n => f (t n)) htail
  exact ⟨t, S, s, ht, hS, hs, hnorm,
    all_lifts_agree_with_uniform_limit V π A S (fun n => f (t n)) s htail hs⟩

private theorem checkedExpected :
  ∀ (ι : Type u) [Fintype ι] (U : ι → Set E4) (c : ι → E4) (D L : ι → ℝ)
      (B : ι → Fin 4 → E4 → Q),
    (∀ i, Convex ℝ (U i) ∧ IsOpen (U i) ∧ c i ∈ U i ∧ 0 ≤ D i ∧
      (∀ x ∈ U i, ‖x - c i‖ ≤ D i) ∧ 0 ≤ L i ∧
      (∀ j, ContinuousOn (B i j) (U i)) ∧
      ∀ j x, x ∈ U i → (B i j x).re = 0 ∧ ‖B i j x‖ ≤ L i) →
    let R := fun i j (f : E4 → Q) (x : E4) =>
      fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) + B i j x * f x - f x * B i j x
    ∀ (F : ι → ℕ → E4 → Q) (a : ι → ℕ → ℝ),
    (∀ i, (∀ n, 0 ≤ a i n) ∧ Tendsto (a i) atTop (𝓝 0) ∧
      ∀ n x, x ∈ U i → DifferentiableAt ℝ (F i n) x ∧ ‖F i n x‖ ≤ 3 ∧
        ∀ j, ‖R i j (F i n) x‖ ≤ a i n) →
    ∀ (X : Type u) (V : ι → Set E4) (π : ι → E4 → X) (A : ι → E4 → Q ≃ₗᵢ[ℝ] Q),
    (∀ i, V i ⊆ U i) → (∀ x : X, ∃ i, ∃ z ∈ V i, π i z = x) →
    ∀ (f : ℕ → X → Q) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) →
    (∀ n i z, z ∈ V i → ‖F i n z - A i z (f n (π i z))‖ ≤ δ n) →
    ∃ (t : ℕ → ℕ) (S : ι → E4 → Q) (s : X → Q), StrictMono t ∧
      (∀ i, ContDiffOn ℝ 1 (S i) (U i) ∧
        (∀ j x, x ∈ U i → R i j (S i) x = 0) ∧
        (∀ x ∈ U i, ‖S i x‖ = ‖S i (c i)‖ ∧ ‖S i x‖ ≤ 3) ∧
        TendstoUniformlyOn (fun n => F i (t n)) (S i) atTop (U i) ∧
        TendstoUniformlyOn (fun n => fderiv ℝ (F i (t n))) (fderiv ℝ (S i)) atTop (U i)) ∧
      TendstoUniformly (fun n => f (t n)) s atTop ∧ (∀ x, ‖s x‖ ≤ 3) ∧
      (∀ i z, z ∈ V i → S i z = A i z (s (π i z))) := one_physical_slice_on_every_lift.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSinglePhysicalSliceInheritsTheSameParallelLimitOnEveryLift
