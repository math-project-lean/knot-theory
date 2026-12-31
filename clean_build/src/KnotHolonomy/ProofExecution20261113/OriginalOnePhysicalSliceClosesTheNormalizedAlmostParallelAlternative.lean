import KnotHolonomy.ProofExecution20261113.OriginalTheSinglePhysicalSliceInheritsTheSameParallelLimitOnEveryLift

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
open KnotHolonomy.ProofExecution20261113.OriginalTheSinglePhysicalSliceInheritsTheSameParallelLimitOnEveryLift

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalSliceClosesTheNormalizedAlmostParallelAlternative

universe u

/-- Residual in a single window. The two actions of the coefficient
are kept separate because the quaternion product is noncommutative. -/
private def residual (b : Fin 4 → E4 → Q) (j : Fin 4)
    (g : E4 → Q) (x : E4) : Q :=
  fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ)) +
    b j x * g x - g x * b j x

private def centered (r : ℝ) (y w : E4 → Q) : E4 → Q :=
  r⁻¹ • (y - w)

private theorem centered_eval (r : ℝ) (y w : E4 → Q) (x : E4) :
    centered r y w x = r⁻¹ • (y x - w x) := rfl

/-- Subtracting a genuine parallel lift leaves the residual unchanged.
This computation only needs differentiability at the evaluation point. -/
private theorem residual_subtract (b : Fin 4 → E4 → Q) (j : Fin 4)
    (y w : E4 → Q) (x : E4)
    (hy : DifferentiableAt ℝ y x)
    (hw : DifferentiableAt ℝ w x)
    (hzero : residual b j w x = 0) :
    residual b j (y - w) x = residual b j y x := by
  calc
    residual b j (y - w) x = residual b j y x - residual b j w x := by
      unfold residual
      rw [fderiv_sub hy hw, sub_apply, Pi.sub_apply,
        mul_sub, sub_mul]
      abel
    _ = residual b j y x := by rw [hzero, sub_zero]

private theorem residual_scale (b : Fin 4 → E4 → Q) (j : Fin 4)
    (g : E4 → Q) (x : E4) (s : ℝ)
    (hg : DifferentiableAt ℝ g x) :
    residual b j (s • g) x = s • residual b j g x := by
  have hderiv : fderiv ℝ (s • g) x (EuclideanSpace.single j (1 : ℝ)) =
      s • fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ)) := by
    rw [fderiv_const_smul hg s, smul_apply]
  have hleft : b j x * (s • g) x = s • (b j x * g x) :=
    by rw [Pi.smul_apply, mul_smul_comm]
  have hright : (s • g) x * b j x = s • (g x * b j x) :=
    by rw [Pi.smul_apply, smul_mul_assoc]
  unfold residual
  rw [hderiv, hleft, hright, smul_sub, smul_add]

/-- Use the open window, including any points not used as samples, to
recover the ordinary Fréchet derivative of the chosen lift. -/
private theorem centered_jet
    (U : Set E4) (hopen : IsOpen U) (b : Fin 4 → E4 → Q)
    (y w : E4 → Q) (r e : ℝ)
    (hw : ContDiffOn ℝ 1 w U)
    (hpar : ∀ j x, x ∈ U → residual b j w x = 0)
    (x : E4) (hx : x ∈ U)
    (hy : DifferentiableAt ℝ y x)
    (he : ∀ j, ‖r⁻¹ • residual b j y x‖ ≤ e) :
    DifferentiableAt ℝ (centered r y w) x ∧
      ∀ j, ‖residual b j (centered r y w) x‖ ≤ e := by
  have hdw : DifferentiableAt ℝ w x :=
    (hw.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hx)
  have hsub : DifferentiableAt ℝ (y - w) x := hy.sub hdw
  refine ⟨hsub.const_smul r⁻¹, ?_⟩
  intro j
  have hres : residual b j (centered r y w) x = r⁻¹ • residual b j y x := by
    unfold centered
    rw [residual_scale b j (y - w) x r⁻¹ hsub,
      residual_subtract b j y w x hy hdw (hpar j x hx)]
  rw [hres]
  exact he j

/-- In each frame the two occurrences of the parallel value cancel
before any norm estimate. The original error is therefore sufficient. -/
private theorem sample_identity
    (A : Q ≃ₗᵢ[ℝ] Q) (r : ℝ) (y w : E4 → Q) (z : E4)
    (T p : Q) (hw : w z = A p) :
    centered r y w z - A (r⁻¹ • (T - p)) = r⁻¹ • (y z - A T) := by
  have hcancel : (y z - A p) - (A T - A p) = y z - A T := by abel
  calc
    centered r y w z - A (r⁻¹ • (T - p))
        = r⁻¹ • (y z - A p) - r⁻¹ • (A T - A p) := by
          rw [centered_eval, hw, map_smul, map_sub]
    _ = r⁻¹ • ((y z - A p) - (A T - A p)) := (smul_sub _ _ _).symm
    _ = r⁻¹ • (y z - A T) := by rw [hcancel]

private theorem sample_bound
    (A : Q ≃ₗᵢ[ℝ] Q) (v q : Q) (δ : ℝ)
    (hδ : δ ≤ 1) (hq : ‖q‖ ≤ 2)
    (he : ‖v - A q‖ ≤ δ) :
    ‖v‖ ≤ 3 := by
  calc
    ‖v‖ = ‖v - A q + A q‖ := by rw [sub_add_cancel]
    _ ≤ ‖v - A q‖ + ‖A q‖ := norm_add_le _ _
    _ ≤ 1 + (2 : ℝ) := by
      rw [A.norm_map]
      exact add_le_add (he.trans hδ) hq
    _ = 3 := by norm_num

/-- Only continuity at the target is needed. No extension of the frame
or of the physical projection across the omitted set is required. -/
private theorem extend_bound
    (V : Set E4) (g : E4 → Q) (x : E4)
    (hx : x ∈ closure V) (hg : DifferentiableAt ℝ g x)
    (h : ∀ z ∈ V, ‖g z‖ ≤ 3) :
    ‖g x‖ ≤ 3 := by
  exact ContinuousWithinAt.closure_le (f := fun z => ‖g z‖) (g := fun _ => (3 : ℝ))
    hx hg.continuousAt.norm.continuousWithinAt continuousWithinAt_const h

/-- On one window, carry the sampled estimate over to every point where
the connection equation will be used. -/
private theorem window_estimates
    (X : Type u) (U V : Set E4)
    (π : E4 → X) (A : E4 → Q ≃ₗᵢ[ℝ] Q)
    (hopen : IsOpen U) (hdense : U ⊆ closure V)
    (b : Fin 4 → E4 → Q) (r e δ : ℝ)
    (T p : X → Q) (y w : E4 → Q)
    (hw : ContDiffOn ℝ 1 w U)
    (hpar : ∀ j x, x ∈ U → residual b j w x = 0)
    (hlift : ∀ z ∈ V, w z = A z (p (π z)))
    (hf : ∀ x, ‖r⁻¹ • (T x - p x)‖ ≤ 2)
    (hδ : δ ≤ 1)
    (herr : ∀ z ∈ V, ‖r⁻¹ • (y z - A z (T (π z)))‖ ≤ δ)
    (hy : ∀ x, x ∈ U → DifferentiableAt ℝ y x ∧
      ∀ j, ‖r⁻¹ • residual b j y x‖ ≤ e) :
    (∀ z ∈ V, ‖centered r y w z - A z (r⁻¹ • (T (π z) - p (π z)))‖ ≤ δ) ∧
    ∀ x, x ∈ U → DifferentiableAt ℝ (centered r y w) x ∧
      ‖centered r y w x‖ ≤ 3 ∧
      ∀ j, ‖residual b j (centered r y w) x‖ ≤ e := by
  have hsample : ∀ z ∈ V,
      ‖centered r y w z - A z (r⁻¹ • (T (π z) - p (π z)))‖ ≤ δ := by
    intro z hz
    rw [sample_identity (A z) r y w z (T (π z)) (p (π z)) (hlift z hz)]
    exact herr z hz
  have hnorm : ∀ z ∈ V, ‖centered r y w z‖ ≤ 3 := by
    intro z hz
    exact sample_bound (A z) (centered r y w z) _ δ hδ (hf (π z)) (hsample z hz)
  refine ⟨hsample, ?_⟩
  intro x hx
  obtain ⟨hdy, he⟩ := hy x hx
  obtain ⟨hd, hres⟩ := centered_jet U hopen b y w r e hw hpar x hx hdy he
  exact ⟨hd, extend_bound V (centered r y w) x (hdense hx) hd hnorm, hres⟩

/-- Select the lift once per approximant. In particular the same choice
is used in every window and for each of the four derivative estimates. -/
private theorem lift_sequence
    (ι X : Type u) (U V : ι → Set E4)
    (π : ι → E4 → X) (A : ι → E4 → Q ≃ₗᵢ[ℝ] Q)
    (B : ι → Fin 4 → E4 → Q)
    (P : Submodule ℝ (X → Q))
    (hP : ∀ q ∈ P, ∃ W : ι → E4 → Q,
      ∀ i, ContDiffOn ℝ 1 (W i) (U i) ∧
        (∀ j x, x ∈ U i → residual (B i) j (W i) x = 0) ∧
        (∀ x ∈ V i, W i x = A i x (q (π i x))))
    (p : ℕ → X → Q) (hp : ∀ n, p n ∈ P) :
    ∃ W : ℕ → ι → E4 → Q,
      ∀ n i, ContDiffOn ℝ 1 (W n i) (U i) ∧
        (∀ j x, x ∈ U i → residual (B i) j (W n i) x = 0) ∧
        (∀ x ∈ V i, W n i x = A i x (p n (π i x))) := by
  exact Classical.axiomOfChoice (fun n => hP (p n) (hp n))

/-- The normalized fields have one uniform limit in the original
submodule. The approximating lifts are not required to converge. -/
theorem one_physical_slice_closes_the_normalized_almost_parallel_alternative :
    ∀ (ι : Type u) [Fintype ι] (U : ι → Set E4) (c : ι → E4) (D L : ι → ℝ)
      (B : ι → Fin 4 → E4 → Q),
    (∀ i, Convex ℝ (U i) ∧ IsOpen (U i) ∧ c i ∈ U i ∧ 0 ≤ D i ∧
      (∀ x ∈ U i, ‖x - c i‖ ≤ D i) ∧ 0 ≤ L i ∧
      (∀ j, ContinuousOn (B i j) (U i)) ∧
      ∀ j x, x ∈ U i → (B i j x).re = 0 ∧ ‖B i j x‖ ≤ L i) →
    let R := fun i j (f : E4 → Q) (x : E4) =>
      fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) + B i j x * f x - f x * B i j x
    ∀ (X : Type u) (V : ι → Set E4) (π : ι → E4 → X) (A : ι → E4 → Q ≃ₗᵢ[ℝ] Q),
    (∀ i, V i ⊆ U i ∧ U i ⊆ closure (V i)) →
    (∀ x : X, ∃ i, ∃ z ∈ V i, π i z = x) →
    let parallelLift := fun (p : X → Q) => ∃ W : ι → E4 → Q,
      ∀ i, ContDiffOn ℝ 1 (W i) (U i) ∧
        (∀ j x, x ∈ U i → R i j (W i) x = 0) ∧
        (∀ x ∈ V i, W i x = A i x (p (π i x)))
    ∀ (P : Submodule ℝ (X → Q)), (∀ p, p ∈ P ↔ parallelLift p) →
    ∀ (T p : ℕ → X → Q) (scale : ℕ → ℝ), (∀ n, p n ∈ P) → (∀ n, 0 < scale n) →
    let f := fun n x => (scale n)⁻¹ • (T n x - p n x)
    (∀ n x, ‖f n x‖ ≤ 2) →
    ∀ (Y : ι → ℕ → E4 → Q) (a : ι → ℕ → ℝ) (δ : ℕ → ℝ),
    Tendsto δ atTop (𝓝 0) → (∀ n, δ n ≤ 1) →
    (∀ n i z, z ∈ V i → ‖(scale n)⁻¹ • (Y i n z - A i z (T n (π i z)))‖ ≤ δ n) →
    (∀ i, (∀ n, 0 ≤ a i n) ∧ Tendsto (a i) atTop (𝓝 0) ∧
      ∀ n x, x ∈ U i → DifferentiableAt ℝ (Y i n) x ∧
        ∀ j, ‖(scale n)⁻¹ • R i j (Y i n) x‖ ≤ a i n) →
    ∃ (t : ℕ → ℕ) (s : X → Q), StrictMono t ∧ s ∈ P ∧
      TendstoUniformly (fun n => f (t n)) s atTop := by
  intro ι _ U c D L B hU R X V π A hV hcover parallelLift P hP
    T p scale hp _hscale f hf Y a δ hδ hsmall herr hY
  obtain ⟨W, hW⟩ :=
    lift_sequence ι X U V π A B P (fun q hq => (hP q).mp hq) p hp
  let F : ι → ℕ → E4 → Q :=
    fun i n => centered (scale n) (Y i n) (W n i)

  -- Assemble both estimates using exactly the same normalization.
  have hboth : ∀ i n,
      (∀ z ∈ V i, ‖F i n z - A i z (f n (π i z))‖ ≤ δ n) ∧
      ∀ x, x ∈ U i → DifferentiableAt ℝ (F i n) x ∧
        ‖F i n x‖ ≤ 3 ∧ ∀ j, ‖R i j (F i n) x‖ ≤ a i n := by
    intro i n
    obtain ⟨hw, hpar, hlift⟩ := hW n i
    have hopen : IsOpen (U i) := (hU i).2.1
    have hdense : U i ⊆ closure (V i) := (hV i).2
    exact window_estimates X (U i) (V i) (π i) (A i) hopen hdense
      (B i) (scale n) (a i n) (δ n) (T n) (p n) (Y i n) (W n i)
      hw hpar hlift (hf n) (hsmall n) (herr n i) ((hY i).2.2 n)

  -- The error sequences retain their original indices and rates.
  have hF : ∀ i, (∀ n, 0 ≤ a i n) ∧ Tendsto (a i) atTop (𝓝 0) ∧
      ∀ n x, x ∈ U i → DifferentiableAt ℝ (F i n) x ∧ ‖F i n x‖ ≤ 3 ∧
        ∀ j, ‖R i j (F i n) x‖ ≤ a i n := by
    intro i
    exact ⟨(hY i).1, (hY i).2.1, fun n => (hboth i n).2⟩
  have hsample : ∀ n i z, z ∈ V i →
      ‖F i n z - A i z (f n (π i z))‖ ≤ δ n := by
    intro n i
    exact (hboth i n).1
  have hsub : ∀ i, V i ⊆ U i := fun i => (hV i).1
  obtain ⟨t, S, s, ht, hS, hconv, _, hmatch⟩ :=
    one_physical_slice_on_every_lift ι U c D L B hU F a hF
      X V π A hsub hcover f δ hδ hsample

  -- The limit lifts witness membership in the very submodule used to
  -- choose the approximants. No closedness assumption on P is needed.
  have hparallel : parallelLift s := by
    refine ⟨S, ?_⟩
    intro i
    have hsmooth : ContDiffOn ℝ 1 (S i) (U i) := (hS i).1
    have hzero : ∀ j x, x ∈ U i → R i j (S i) x = 0 := (hS i).2.1
    exact ⟨hsmooth, hzero, hmatch i⟩
  exact ⟨t, s, ht, (hP s).mpr hparallel, hconv⟩

private theorem checkedExpected :
  ∀ (ι : Type u) [Fintype ι] (U : ι → Set E4) (c : ι → E4) (D L : ι → ℝ)
      (B : ι → Fin 4 → E4 → Q),
    (∀ i, Convex ℝ (U i) ∧ IsOpen (U i) ∧ c i ∈ U i ∧ 0 ≤ D i ∧
      (∀ x ∈ U i, ‖x - c i‖ ≤ D i) ∧ 0 ≤ L i ∧
      (∀ j, ContinuousOn (B i j) (U i)) ∧
      ∀ j x, x ∈ U i → (B i j x).re = 0 ∧ ‖B i j x‖ ≤ L i) →
    let R := fun i j (f : E4 → Q) (x : E4) =>
      fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) + B i j x * f x - f x * B i j x
    ∀ (X : Type u) (V : ι → Set E4) (π : ι → E4 → X) (A : ι → E4 → Q ≃ₗᵢ[ℝ] Q),
    (∀ i, V i ⊆ U i ∧ U i ⊆ closure (V i)) →
    (∀ x : X, ∃ i, ∃ z ∈ V i, π i z = x) →
    let parallelLift := fun (p : X → Q) => ∃ W : ι → E4 → Q,
      ∀ i, ContDiffOn ℝ 1 (W i) (U i) ∧
        (∀ j x, x ∈ U i → R i j (W i) x = 0) ∧
        (∀ x ∈ V i, W i x = A i x (p (π i x)))
    ∀ (P : Submodule ℝ (X → Q)), (∀ p, p ∈ P ↔ parallelLift p) →
    ∀ (T p : ℕ → X → Q) (scale : ℕ → ℝ), (∀ n, p n ∈ P) → (∀ n, 0 < scale n) →
    let f := fun n x => (scale n)⁻¹ • (T n x - p n x)
    (∀ n x, ‖f n x‖ ≤ 2) →
    ∀ (Y : ι → ℕ → E4 → Q) (a : ι → ℕ → ℝ) (δ : ℕ → ℝ),
    Tendsto δ atTop (𝓝 0) → (∀ n, δ n ≤ 1) →
    (∀ n i z, z ∈ V i → ‖(scale n)⁻¹ • (Y i n z - A i z (T n (π i z)))‖ ≤ δ n) →
    (∀ i, (∀ n, 0 ≤ a i n) ∧ Tendsto (a i) atTop (𝓝 0) ∧
      ∀ n x, x ∈ U i → DifferentiableAt ℝ (Y i n) x ∧
        ∀ j, ‖(scale n)⁻¹ • R i j (Y i n) x‖ ≤ a i n) →
    ∃ (t : ℕ → ℕ) (s : X → Q), StrictMono t ∧ s ∈ P ∧
      TendstoUniformly (fun n => f (t n)) s atTop := one_physical_slice_closes_the_normalized_almost_parallel_alternative.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalSliceClosesTheNormalizedAlmostParallelAlternative
