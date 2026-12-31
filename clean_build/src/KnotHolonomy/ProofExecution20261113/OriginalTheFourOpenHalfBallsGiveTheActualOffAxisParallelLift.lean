import KnotHolonomy.ProofExecution20261113.OriginalOneFixedFamilySelectsAllParallelSeamsIncludingTheTerminalUnit

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

open Filter
open scoped Topology
local notation "Q" => Quaternion ℝ
local notation "E4" => EuclideanSpace ℝ (Fin 4)
open KnotHolonomy.ProofExecution20261113.OriginalOneFixedFamilySelectsAllParallelSeamsIncludingTheTerminalUnit

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFourOpenHalfBallsGiveTheActualOffAxisParallelLift

universe u

private def side (f : E4 →L[ℝ] ℝ) (a : ℝ) : Bool → Set E4
  | false => {z | f z < -a}
  | true => {z | -a < f z}

private theorem side_geometry (f : E4 →L[ℝ] ℝ) (a : ℝ) (s : Bool) :
    Convex ℝ (side f a s) ∧ IsOpen (side f a s) := by
  have hf : IsLinearMap ℝ (fun z => f z) :=
    ⟨fun y z => map_add f y z, fun b z => map_smul f b z⟩
  cases s with
  | false =>
    exact ⟨convex_halfSpace_lt hf (-a), isOpen_lt f.continuous continuous_const⟩
  | true =>
    exact ⟨convex_halfSpace_gt hf (-a), isOpen_lt continuous_const f.continuous⟩

private theorem side_criterion (f : E4 →L[ℝ] ℝ) (a : ℝ) (z : E4) :
    (∃ s, z ∈ side f a s) ↔ f z + a ≠ 0 := by
  constructor
  · rintro ⟨s, hs⟩
    cases s with
    | false =>
      change f z < -a at hs
      exact ne_of_lt (by linarith)
    | true =>
      change -a < f z at hs
      exact ne_of_gt (by linarith)
  · intro h
    rcases lt_or_gt_of_ne h with hn | hp
    · exact ⟨false, show f z < -a by linarith⟩
    · exact ⟨true, show -a < f z by linarith⟩

private def piece (x : E4) (r : ℝ) (L : E4 →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) (s : Bool) : Set E4 :=
  Metric.ball x r ∩ side ((EuclideanSpace.proj k).comp L) (v k) s

private theorem piece_geometry (x : E4) (r : ℝ)
    (L : E4 →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2))
    (k : Fin 2) (s : Bool) :
    Convex ℝ (piece x r L v k s) ∧ IsOpen (piece x r L v k s) := by
  obtain ⟨hc, ho⟩ := side_geometry ((EuclideanSpace.proj k).comp L) (v k) s
  exact ⟨(convex_ball x r).inter hc, Metric.isOpen_ball.inter ho⟩

private theorem piece_cover (x z : E4) (r : ℝ)
    (L : E4 →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) :
    (∃ k s, z ∈ piece x r L v k s) ↔ z ∈ Metric.ball x r ∧ L z + v ≠ 0 := by
  constructor
  · rintro ⟨k, s, hz⟩
    refine ⟨hz.1, ?_⟩
    have hn := (side_criterion ((EuclideanSpace.proj k).comp L) (v k) z).mp ⟨s, hz.2⟩
    intro he
    exact hn (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w k) he)
  · rintro ⟨hz, hn⟩
    have hcoord : ∃ k, L z k + v k ≠ 0 := by
      by_contra h
      apply hn
      apply PiLp.ext
      intro k
      exact Classical.byContradiction fun hk => h ⟨k, hk⟩
    obtain ⟨k, hk⟩ := hcoord
    obtain ⟨s, hs⟩ := (side_criterion ((EuclideanSpace.proj k).comp L) (v k) z).mpr hk
    exact ⟨k, s, hz, hs⟩

private theorem distance_from_chosen_center (x c z : E4) (r : ℝ)
    (hc : c ∈ Metric.ball x r) (hz : z ∈ Metric.ball x r) :
    ‖z - c‖ ≤ 2 * r := by
  have hc' : dist x c < r := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hc
  calc
    ‖z - c‖ = dist z c := (dist_eq_norm _ _).symm
    _ ≤ dist z x + dist x c := dist_triangle z x c
    _ ≤ r + r := add_le_add (Metric.mem_ball.mp hz).le hc'.le
    _ = 2 * r := (two_mul _).symm

private theorem finite_refinement (ι : Type u) [Fintype ι]
    (x : ι → E4) (r : ι → ℝ) (L : ι → E4 →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : ι → EuclideanSpace ℝ (Fin 2)) :
    let U := fun i => {z | z ∈ Metric.ball (x i) (r i) ∧ L i z + v i ≠ 0}
    ∃ (α : Type u) (_ : Fintype α) (base : α → ι) (V : α → Set E4) (c : α → E4),
      (∀ a, Convex ℝ (V a) ∧ IsOpen (V a) ∧ c a ∈ V a ∧
        V a ⊆ U (base a) ∧ ∀ z ∈ V a, ‖z - c a‖ ≤ 2 * r (base a)) ∧
      ∀ i z, z ∈ U i → ∃ a, base a = i ∧ z ∈ V a := by
  classical
  intro U
  let P := fun t : ι × Fin 2 × Bool =>
    piece (x t.1) (r t.1) (L t.1) (v t.1) t.2.1 t.2.2
  let α := {t : ι × Fin 2 × Bool // (P t).Nonempty}
  let base := fun a : α => a.val.1
  let V := fun a : α => P a.val
  let c := fun a : α => Classical.choose a.property
  have hc : ∀ a, c a ∈ V a := fun a => Classical.choose_spec a.property
  refine ⟨α, inferInstance, base, V, c, ?_, ?_⟩
  · intro a
    let i := base a
    let k := a.val.2.1
    let s := a.val.2.2
    obtain ⟨hc₁, ho⟩ := piece_geometry (x i) (r i) (L i) (v i) k s
    refine ⟨hc₁, ho, hc a, ?_, ?_⟩
    · intro z hz
      exact (piece_cover (x i) z (r i) (L i) (v i)).mp ⟨k, s, hz⟩
    · intro z hz
      exact distance_from_chosen_center (x i) (c a) z (r i) (hc a).1 hz.1
  · intro i z hz
    obtain ⟨k, s, hp⟩ := (piece_cover (x i) z (r i) (L i) (v i)).mpr hz
    exact ⟨⟨(i, k, s), z, hp⟩, rfl, hp⟩

theorem the_four_open_half_balls_give_the_actual_off_axis_parallel_lift :
    ∀ (X ι : Type u) [Fintype ι] (x : ι → E4) (r K : ι → ℝ)
      (L : ι → E4 →L[ℝ] (EuclideanSpace ℝ (Fin 2)))
      (v : ι → EuclideanSpace ℝ (Fin 2)) (B : ι → Fin 4 → E4 → Q),
    let U := fun i => {z | z ∈ Metric.ball (x i) (r i) ∧ L i z + v i ≠ 0}
    (∀ i, 0 < r i ∧ 0 ≤ K i ∧
      (∀ j, ContinuousOn (B i j) (U i)) ∧
      ∀ j z, z ∈ U i → (B i j z).re = 0 ∧ ‖B i j z‖ ≤ K i) →
    ∀ (π : ι → E4 → X) (A : ι → E4 → Q ≃ₗᵢ[ℝ] Q),
    (∀ x : X, ∃ i, ∃ z ∈ U i, π i z = x) →
    let Rcov := fun i j (f : E4 → Q) (x : E4) =>
      fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) + B i j x * f x - f x * B i j x
    let parallelLift := fun (p : X → Q) =>
      ∀ i z, z ∈ U i → ∃ V : Set E4, IsOpen V ∧ z ∈ V ∧ V ⊆ U i ∧
        ∃ W : E4 → Q, ContDiffOn ℝ 1 W V ∧
          (∀ j y, y ∈ V → Rcov i j W y = 0) ∧
          (∀ y ∈ V, W y = A i y (p (π i y)))
    ∀ C : ι → ℝ, (∀ i, 0 ≤ C i) →
    (∀ i z, z ∈ U i → A i z 1 = 1) →
    ∀ (w : ℕ → ℕ → X → Q) (Δ : ℕ → ℕ → ℝ) (N : ℕ → ℕ),
    (∀ n j, 0 < Δ n j) →
    (∀ n j, N n ≤ j → ∀ x, w n j x = 1) →
    (∀ η : ℝ, 0 < η → ∃ J : ℕ, ∀ n j, J ≤ j → Δ n j < η) →
    (∀ᶠ j in atTop, ∀ n x, 1 / 2 ≤ ‖w n j x‖ ∧ ‖w n j x‖ ≤ 2) →
    let T := fun n j x => w n (j + 1) x * star (w n j x)
    let F := fun i n j z => A i z (T n j (π i z))
    (∀ᶠ j in atTop, ∀ n i z, z ∈ U i → DifferentiableAt ℝ (F i n j) z ∧
      ∀ k, ‖Rcov i k (F i n j) z‖ ≤ C i * Real.sqrt (Δ n j)) →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ J : ℕ, ∃ p : ℕ → ℕ → X → Q,
      (∀ n j, parallelLift (p n j) ∧ ∀ x, p n j x ≠ 0) ∧
      (∀ n j, N n ≤ j → ∀ x, p n j x = 1) ∧
      ∀ n j, J ≤ j → ∀ x, ‖T n j x - p n j x‖ ^ 2 ≤ C₀ * Δ n j ∧
        ‖T n j x - p n j x‖ ≤ 1 / 8 ∧ 1 / 8 ≤ ‖p n j x‖ := by
  classical
  intro X ι inst x r K L v B U hwin π A hπ Rcov parallelLift C hC hunit
    w Δ N hpos hend hlim hw T F hF
  obtain ⟨α, instα, base, V, c, hgeom, hcover⟩ := finite_refinement ι x r L v
  let _ : Fintype α := instα
  let D := fun a => 2 * r (base a)
  let K' := fun a => K (base a)
  let B' := fun a => B (base a)
  let π' := fun a => π (base a)
  let A' := fun a => A (base a)
  let C' := fun a => C (base a)
  have hsub : ∀ a, V a ⊆ U (base a) := fun a => (hgeom a).2.2.2.1
  have hwin' : ∀ a, Convex ℝ (V a) ∧ IsOpen (V a) ∧ c a ∈ V a ∧ 0 ≤ D a ∧
      (∀ z ∈ V a, ‖z - c a‖ ≤ D a) ∧ 0 ≤ K' a ∧
      (∀ j, ContinuousOn (B' a j) (V a)) ∧
      ∀ j z, z ∈ V a → (B' a j z).re = 0 ∧ ‖B' a j z‖ ≤ K' a := by
    intro a
    obtain ⟨hconv, hopen, hc, hs, hd⟩ := hgeom a
    obtain ⟨hr, hK, hcont, hb⟩ := hwin (base a)
    refine ⟨hconv, hopen, hc, ?_, hd, hK, ?_, ?_⟩
    · exact mul_nonneg (by norm_num) hr.le
    · intro j
      exact (hcont j).mono hs
    · intro j z hz
      exact hb j z (hs hz)
  have hπ' : ∀ y : X, ∃ a, ∃ z ∈ V a, π' a z = y := by
    intro y
    obtain ⟨i, z, hz, he⟩ := hπ y
    obtain ⟨a, ha, hv⟩ := hcover i z hz
    refine ⟨a, z, hv, ?_⟩
    change π (base a) z = y
    rw [ha, he]
  have hC' : ∀ a, 0 ≤ C' a := fun a => hC (base a)
  have hunit' : ∀ a z, z ∈ V a → A' a z 1 = 1 := by
    intro a z hz
    exact hunit (base a) z (hsub a hz)
  have hF' : ∀ᶠ j in atTop, ∀ n a z, z ∈ V a →
      DifferentiableAt ℝ (F (base a) n j) z ∧
        ∀ k, ‖Rcov (base a) k (F (base a) n j) z‖ ≤ C' a * Real.sqrt (Δ n j) := by
    apply hF.mono
    intro j hj n a z hz
    exact hj n (base a) z (hsub a hz)
  obtain ⟨C₀, hC₀, J, p, hp, ht, herr⟩ :=
    one_fixed_family_selects_all_parallel_seams_including_the_terminal_unit
      X α V c D K' B' hwin' π' A' hπ' C' hC' hunit' w Δ N hpos hend hlim hw hF'
  refine ⟨C₀, hC₀, J, p, ?_, ht, herr⟩
  intro n j
  refine ⟨?_, (hp n j).2⟩
  obtain ⟨W, hW⟩ := (hp n j).1
  intro i z hz
  obtain ⟨a, ha, hv⟩ := hcover i z hz
  subst i
  obtain ⟨hd, he, hw'⟩ := hW a
  exact ⟨V a, (hgeom a).2.1, hv, hsub a, W a, hd, he, hw'⟩

private theorem checkedExpected :
  ∀ (X ι : Type u) [Fintype ι] (x : ι → E4) (r K : ι → ℝ)
      (L : ι → E4 →L[ℝ] (EuclideanSpace ℝ (Fin 2)))
      (v : ι → EuclideanSpace ℝ (Fin 2)) (B : ι → Fin 4 → E4 → Q),
    let U := fun i => {z | z ∈ Metric.ball (x i) (r i) ∧ L i z + v i ≠ 0}
    (∀ i, 0 < r i ∧ 0 ≤ K i ∧
      (∀ j, ContinuousOn (B i j) (U i)) ∧
      ∀ j z, z ∈ U i → (B i j z).re = 0 ∧ ‖B i j z‖ ≤ K i) →
    ∀ (π : ι → E4 → X) (A : ι → E4 → Q ≃ₗᵢ[ℝ] Q),
    (∀ x : X, ∃ i, ∃ z ∈ U i, π i z = x) →
    let Rcov := fun i j (f : E4 → Q) (x : E4) =>
      fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) + B i j x * f x - f x * B i j x
    let parallelLift := fun (p : X → Q) =>
      ∀ i z, z ∈ U i → ∃ V : Set E4, IsOpen V ∧ z ∈ V ∧ V ⊆ U i ∧
        ∃ W : E4 → Q, ContDiffOn ℝ 1 W V ∧
          (∀ j y, y ∈ V → Rcov i j W y = 0) ∧
          (∀ y ∈ V, W y = A i y (p (π i y)))
    ∀ C : ι → ℝ, (∀ i, 0 ≤ C i) →
    (∀ i z, z ∈ U i → A i z 1 = 1) →
    ∀ (w : ℕ → ℕ → X → Q) (Δ : ℕ → ℕ → ℝ) (N : ℕ → ℕ),
    (∀ n j, 0 < Δ n j) →
    (∀ n j, N n ≤ j → ∀ x, w n j x = 1) →
    (∀ η : ℝ, 0 < η → ∃ J : ℕ, ∀ n j, J ≤ j → Δ n j < η) →
    (∀ᶠ j in atTop, ∀ n x, 1 / 2 ≤ ‖w n j x‖ ∧ ‖w n j x‖ ≤ 2) →
    let T := fun n j x => w n (j + 1) x * star (w n j x)
    let F := fun i n j z => A i z (T n j (π i z))
    (∀ᶠ j in atTop, ∀ n i z, z ∈ U i → DifferentiableAt ℝ (F i n j) z ∧
      ∀ k, ‖Rcov i k (F i n j) z‖ ≤ C i * Real.sqrt (Δ n j)) →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ J : ℕ, ∃ p : ℕ → ℕ → X → Q,
      (∀ n j, parallelLift (p n j) ∧ ∀ x, p n j x ≠ 0) ∧
      (∀ n j, N n ≤ j → ∀ x, p n j x = 1) ∧
      ∀ n j, J ≤ j → ∀ x, ‖T n j x - p n j x‖ ^ 2 ≤ C₀ * Δ n j ∧
        ‖T n j x - p n j x‖ ≤ 1 / 8 ∧ 1 / 8 ≤ ‖p n j x‖ := the_four_open_half_balls_give_the_actual_off_axis_parallel_lift.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheFourOpenHalfBallsGiveTheActualOffAxisParallelLift
