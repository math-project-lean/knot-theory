import KnotHolonomy.ProofExecution20261113.OriginalEveryBoundedParallelQuaternionHasOneNormOnTheEntireConvexChart
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences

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
open OriginalEveryBoundedParallelQuaternionHasOneNormOnTheEntireConvexChart
  (parallel_limit_with_constant_norm_and_derivative_bound)

namespace KnotHolonomy.ProofExecution20261113.OriginalFinitelyManyCentersChooseOneParallelLimitForEveryQuaternionWindow

universe u

/- Only the evaluations at c are placed in a compact space. In particular the
   windows themselves need not be closed, and the index type may be empty. -/
private theorem common_cauchy_centers
    {ι : Type u} [Fintype ι] (c : ι → E4) (F : ι → ℕ → E4 → Q)
    (hbound : ∀ i n, ‖F i n (c i)‖ ≤ 3) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i, CauchySeq (fun n => F i (t n) (c i)) := by
  let v : ℕ → ι → Q := fun n i => F i n (c i)
  have hv : ∀ n, v n ∈ Metric.closedBall (0 : ι → Q) 3 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)).2
      (fun i => hbound i n)
  have hk : IsCompact (Metric.closedBall (0 : ι → Q) 3) :=
    isCompact_closedBall _ _
  obtain ⟨q, _, t, ht, hq⟩ := hk.tendsto_subseq hv
  refine ⟨t, ht, ?_⟩
  intro i
  have hi : Tendsto (fun n => F i (t n) (c i)) atTop (𝓝 (q i)) :=
    tendsto_pi_nhds.mp hq i
  exact hi.cauchySeq

/- Put the same extraction into the error sequence and the sections.
   In particular no second subsequence is taken for their derivatives. -/
private theorem limit_along_fixed_indices
    (U : Set E4) (c : E4) (D L : ℝ) (B : Fin 4 → E4 → Q)
    (hU : Convex ℝ U ∧ IsOpen U ∧ c ∈ U ∧ 0 ≤ D ∧
      (∀ x ∈ U, ‖x - c‖ ≤ D) ∧ 0 ≤ L ∧
      (∀ j, ContinuousOn (B j) U) ∧
      ∀ j x, x ∈ U → (B j x).re = 0 ∧ ‖B j x‖ ≤ L) :
    let R := fun j (f : E4 → Q) (x : E4) =>
      fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) + B j x * f x - f x * B j x
    ∀ (F : ℕ → E4 → Q) (a : ℕ → ℝ),
    (∀ n, 0 ≤ a n) → Tendsto a atTop (𝓝 0) →
    (∀ n x, x ∈ U → DifferentiableAt ℝ (F n) x ∧ ‖F n x‖ ≤ 3 ∧
      ∀ j, ‖R j (F n) x‖ ≤ a n) →
    ∀ t : ℕ → ℕ, StrictMono t → CauchySeq (fun n => F (t n) c) →
    ∃ S : E4 → Q, ContDiffOn ℝ 1 S U ∧
      (∀ j x, x ∈ U → R j S x = 0) ∧
      (∀ x ∈ U, ‖S x‖ = ‖S c‖ ∧ ‖S x‖ ≤ 3) ∧
      TendstoUniformlyOn (fun n => F (t n)) S atTop U ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (F (t n))) (fderiv ℝ S) atTop U := by
  intro R F a ha ha0 hF t ht hcauchy
  obtain ⟨hconv, hopen, hc, hD, hrad, hL, hcont, hB⟩ := hU
  have hskew : ∀ j x, x ∈ U → (B j x).re = 0 :=
    fun j x hx => (hB j x hx).1
  have hcoeff : ∀ j x, x ∈ U → ‖B j x‖ ≤ L :=
    fun j x hx => (hB j x hx).2
  have herrors : Tendsto (fun n => a (t n)) atTop (𝓝 0) :=
    ha0.comp ht.tendsto_atTop
  obtain ⟨S, _, hlim, hnorm, _, hC, hpar, hderiv, hconstant, _⟩ :=
    parallel_limit_with_constant_norm_and_derivative_bound
      U hconv hopen c hc D hD hrad B hskew L hL hcont hcoeff
      (fun n => F (t n)) (fun n => a (t n))
      (fun n => ha (t n)) herrors (fun n => hF (t n)) hcauchy
  exact ⟨S, hC, hpar, fun x hx => ⟨hconstant x hx, hnorm x hx⟩, hlim, hderiv⟩

/- For the physical slice all changes of frame act on values, with no
   condition on their variation in the base point. -/
private theorem inverse_frame_distance
    (A : Q ≃ₗᵢ[ℝ] Q) (u v w : Q) (d : ℝ) (h : ‖v - A w‖ ≤ d) :
    dist (A.symm u) w ≤ dist u v + d := by
  calc
    dist (A.symm u) w = dist u (A w) := by
      rw [← A.dist_map (A.symm u) w, A.apply_symm_apply]
    _ ≤ dist u v + dist v (A w) := dist_triangle _ _ _
    _ ≤ dist u v + d := by
      rw [dist_eq_norm v (A w)]
      exact add_le_add le_rfl h

/- The same tail controls *all* lifts. This estimate is made before any
   representative of a point in the quotient is selected. -/
private theorem common_tail_on_all_lifts
    {ι X : Type u} [Fintype ι]
    (U V : ι → Set E4) (π : ι → E4 → X) (A : ι → E4 → Q ≃ₗᵢ[ℝ] Q)
    (hsub : ∀ i, V i ⊆ U i)
    (F : ι → ℕ → E4 → Q) (S : ι → E4 → Q)
    (f : ℕ → X → Q) (δ : ℕ → ℝ)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (hlim : ∀ i, TendstoUniformlyOn (fun n => F i (t n)) (S i) atTop (U i))
    (hδ : Tendsto δ atTop (𝓝 0))
    (happrox : ∀ n i z, z ∈ V i → ‖F i n z - A i z (f n (π i z))‖ ≤ δ n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i z, z ∈ V i →
      dist ((A i z).symm (S i z)) (f (t n) (π i z)) < ε := by
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hcommon : ∀ᶠ n in atTop, ∀ i z, z ∈ U i →
      dist (S i z) (F i (t n) z) < ε / 2 := by
    apply Filter.eventually_all.mpr
    intro i
    exact Metric.tendstoUniformlyOn_iff.mp (hlim i) _ hhalf
  have hδt : Tendsto (fun n => δ (t n)) atTop (𝓝 0) :=
    hδ.comp ht.tendsto_atTop
  have hsmall : ∀ᶠ n in atTop, δ (t n) < ε / 2 :=
    hδt.eventually (gt_mem_nhds hhalf)
  filter_upwards [hcommon, hsmall] with n hn hd i z hz
  calc
    dist ((A i z).symm (S i z)) (f (t n) (π i z))
        ≤ dist (S i z) (F i (t n) z) + δ (t n) :=
      inverse_frame_distance (A i z) (S i z) (F i (t n) z)
        (f (t n) (π i z)) (δ (t n)) (happrox (t n) i z hz)
    _ < ε / 2 + ε / 2 := add_lt_add (hn i z (hsub i hz)) hd
    _ = ε := add_halves ε

/- The limit downstairs is independent of the choice on each fibre. To see
   this, compare the very same sequence at the projected point. -/
private theorem all_lifts_agree_with_uniform_limit
    {ι X : Type u} (V : ι → Set E4) (π : ι → E4 → X)
    (A : ι → E4 → Q ≃ₗᵢ[ℝ] Q) (S : ι → E4 → Q)
    (g : ℕ → X → Q) (s : X → Q)
    (htail : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i z, z ∈ V i →
      dist ((A i z).symm (S i z)) (g n (π i z)) < ε)
    (hs : TendstoUniformly g s atTop) :
    ∀ i z, z ∈ V i → S i z = A i z (s (π i z)) := by
  intro i z hz
  have hlocal : Tendsto (fun n => g n (π i z)) atTop (𝓝 ((A i z).symm (S i z))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [htail ε hε] with n hn
    rw [dist_comm]
    exact hn i z hz
  have heq : (A i z).symm (S i z) = s (π i z) :=
    tendsto_nhds_unique hlocal (hs.tendsto_at (π i z))
  rw [← heq, LinearIsometryEquiv.apply_symm_apply]

theorem one_common_subsequence_on_all_windows :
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
    ∃ (t : ℕ → ℕ) (S : ι → E4 → Q), StrictMono t ∧
      ∀ i, ContDiffOn ℝ 1 (S i) (U i) ∧
        (∀ j x, x ∈ U i → R i j (S i) x = 0) ∧
        (∀ x ∈ U i, ‖S i x‖ = ‖S i (c i)‖ ∧ ‖S i x‖ ≤ 3) ∧
        TendstoUniformlyOn (fun n => F i (t n)) (S i) atTop (U i) ∧
        TendstoUniformlyOn (fun n => fderiv ℝ (F i (t n))) (fderiv ℝ (S i)) atTop (U i) := by
  intro ι _ U c D L B hU R F a hF
  have hbound : ∀ i n, ‖F i n (c i)‖ ≤ 3 := by
    intro i n
    have hc : c i ∈ U i := (hU i).2.2.1
    exact ((hF i).2.2 n (c i) hc).2.1
  obtain ⟨t, ht, hcenters⟩ := common_cauchy_centers c F hbound
  have hall : ∀ i, ∃ S : E4 → Q, ContDiffOn ℝ 1 S (U i) ∧
      (∀ j x, x ∈ U i → R i j S x = 0) ∧
      (∀ x ∈ U i, ‖S x‖ = ‖S (c i)‖ ∧ ‖S x‖ ≤ 3) ∧
      TendstoUniformlyOn (fun n => F i (t n)) S atTop (U i) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (F i (t n))) (fderiv ℝ S) atTop (U i) := by
    intro i
    obtain ⟨ha, ha0, hsec⟩ := hF i
    exact limit_along_fixed_indices (U i) (c i) (D i) (L i) (B i) (hU i)
      (F i) (a i) ha ha0 hsec t ht (hcenters i)
  choose S hS using hall
  exact ⟨t, S, ht, hS⟩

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
    ∃ (t : ℕ → ℕ) (S : ι → E4 → Q), StrictMono t ∧
      ∀ i, ContDiffOn ℝ 1 (S i) (U i) ∧
        (∀ j x, x ∈ U i → R i j (S i) x = 0) ∧
        (∀ x ∈ U i, ‖S i x‖ = ‖S i (c i)‖ ∧ ‖S i x‖ ≤ 3) ∧
        TendstoUniformlyOn (fun n => F i (t n)) (S i) atTop (U i) ∧
        TendstoUniformlyOn (fun n => fderiv ℝ (F i (t n))) (fderiv ℝ (S i)) atTop (U i) := one_common_subsequence_on_all_windows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFinitelyManyCentersChooseOneParallelLimitForEveryQuaternionWindow
