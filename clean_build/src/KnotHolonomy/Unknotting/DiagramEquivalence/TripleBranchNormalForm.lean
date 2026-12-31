import KnotHolonomy.Unknotting.DiagramEquivalence.TripleNormalForms
import KnotHolonomy.Unknotting.DiagramEquivalence.LocalMotionExtension

/-!
# Full ordinary triple-branch local coordinates

This module continues the frozen reduced RIII and two-branch constructions.
All coordinate representatives are derived from actual inverse charts and
smooth cutoff extension. No local normal form is added as a hypothesis.
-/

noncomputable section
open Set Function Filter Module
open scoped Topology ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TripleBranchNormalForm
open TripleNormalForms PlanarNormalForms

/-- A smooth map on a genuine open neighbourhood has a globally smooth
representative equal to it near the point, using an actual compact cutoff. -/
theorem exists_global_representative {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {x : E} {f : E → F} (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨g, hg, _, _, heq⟩ := LocalMotionExtension.exists_compactlySupported_local_extension
    hU (isCompact_closedBall x r) hball f hf
  exact ⟨g, hg, Filter.eventually_of_mem (Metric.closedBall_mem_nhds x hr) heq⟩

/-- The actual derivative of the zero-time source slice. -/
theorem branch_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ × ℝ → F} (hγ : ContDiff ℝ ∞ γ) :
    HasDerivAt (fun s => γ (0, s)) (branchVelocity γ) 0 :=
  ((hγ.differentiable (by simp) (0, 0)).hasFDerivAt).comp_hasDerivAt
    (f := fun s : ℝ => (0, s)) 0 ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id 0))

/-- Actual source velocities commute with scalar coordinate projections. -/
theorem branchVelocity_fst {Z : ℝ × ℝ → ℝ × ℝ} (hZ : ContDiff ℝ ∞ Z) :
    branchVelocity (fun p => (Z p).1) = (branchVelocity Z).1 := by
  have hf : ContDiff ℝ ∞ (fun p => (Z p).1) := contDiff_fst.comp hZ
  rw [branchVelocity_eq_deriv hf]
  exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt
    (f := fun s => Z (0, s)) 0 (branch_hasDerivAt hZ)).deriv

theorem branchVelocity_snd {Z : ℝ × ℝ → ℝ × ℝ} (hZ : ContDiff ℝ ∞ Z) :
    branchVelocity (fun p => (Z p).2) = (branchVelocity Z).2 := by
  have hf : ContDiff ℝ ∞ (fun p => (Z p).2) := contDiff_snd.comp hZ
  rw [branchVelocity_eq_deriv hf]
  exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt
    (f := fun s => Z (0, s)) 0 (branch_hasDerivAt hZ)).deriv

/-- A third curve has actual jointly smooth coordinate representatives in the
inverse ambient chart; the representative is constructed by cutoff extension. -/
theorem exists_curve_coordinates {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ × (ℝ × ℝ) → F} {γ : ℝ × ℝ → F} (hγ : ContDiff ℝ ∞ γ)
    (hγ0 : γ (0, 0) = 0)
    (e : OpenPartialHomeomorph (ℝ × (ℝ × ℝ)) (ℝ × F))
    (he : ∀ p, e p = (p.1, φ p)) (he0 : (0, 0) ∈ e.source)
    (hφ0 : φ (0, 0) = 0) (hei : ContDiffOn ℝ ∞ e.symm e.target) :
    ∃ Z : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ Z ∧ Z (0, 0) = 0 ∧
      ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), (p.1, γ p) ∈ e.target ∧
        Z p = (e.symm (p.1, γ p)).2 ∧ φ (p.1, Z p) = γ p := by
  have heval : e (0, 0) = (0, 0) := by rw [he, hφ0]
  have het0 : (0, 0) ∈ e.target := heval ▸ e.map_source he0
  have heinv : e.symm (0, 0) = (0, 0) := by
    calc e.symm (0, 0) = e.symm (e (0, 0)) := congrArg e.symm heval.symm
         _ = (0, 0) := e.left_inv he0
  let θ : ℝ × ℝ → ℝ × F := fun p => (p.1, γ p)
  have hθ : ContDiff ℝ ∞ θ := contDiff_fst.prodMk hγ
  let U : Set (ℝ × ℝ) := θ ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage hθ.continuous
  have hU0 : (0, 0) ∈ U := by simpa [U, θ, hγ0] using het0
  have hz : ContDiffOn ℝ ∞ (fun p => (e.symm (θ p)).2) U :=
    contDiff_snd.comp_contDiffOn (hei.comp hθ.contDiffOn (fun _ hp => hp))
  obtain ⟨Z, hZ, hZeq⟩ := exists_global_representative hU hU0 hz
  have hZ0 : Z (0, 0) = 0 := by
    have h := hZeq.self_of_nhds
    simpa [θ, hγ0, heinv] using h
  refine ⟨Z, hZ, hZ0, ?_⟩
  filter_upwards [hU.mem_nhds hU0, hZeq] with p hp hzp
  have ht : (e.symm (p.1, γ p)).1 = p.1 :=
    inverse_preserves_time e (fun p => by rw [he]) hp
  have hpair : e.symm (p.1, γ p) = (p.1, Z p) := Prod.ext ht hzp.symm
  have hi := congrArg Prod.snd (e.right_inv hp)
  rw [he, hpair] at hi
  exact ⟨hp, hzp, hi⟩

/-- Differentiating the actual coordinate identity computes the actual third
source tangent in the ambient two-branch frame. -/
theorem coordinate_velocity {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ × (ℝ × ℝ) → F} {γ : ℝ × ℝ → F} {Z : ℝ × ℝ → ℝ × ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hγ : ContDiff ℝ ∞ γ) (hZ : ContDiff ℝ ∞ Z)
    (hZ0 : Z (0, 0) = 0) (A : (ℝ × ℝ) ≃L[ℝ] F)
    (hA : ∀ v, fderiv ℝ φ (0, 0) (0, v) = A v)
    (heq : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), φ (p.1, Z p) = γ p) :
    A (branchVelocity Z) = branchVelocity γ := by
  have hp : HasDerivAt (fun s : ℝ => ((0 : ℝ), Z (0, s))) (0, branchVelocity Z) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (branch_hasDerivAt hZ)
  have hd := ((hφ.differentiable (by simp) (0, 0)).hasFDerivAt).comp_hasDerivAt_of_eq
    0 hp (by simp [hZ0])
  have heq' : (fun s : ℝ => φ (0, Z (0, s))) =ᶠ[𝓝 0] fun s => γ (0, s) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually heq
  have he := hd.unique ((branch_hasDerivAt hγ).congr_of_eventuallyEq heq')
  simpa only [hA] using he

/-- Transversality to each axis forces both actual coordinate tangents to be
nonzero. No graph coordinate or scalar derivative is assumed. -/
theorem coordinate_velocity_components {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : (ℝ × ℝ) ≃L[ℝ] F) (V₀ V₁ W : F) (w : ℝ × ℝ)
    (hA : ∀ p, A p = p.1 • V₀ + p.2 • V₁) (hw : A w = W)
    (h₀ : LinearIndependent ℝ ![W, V₀]) (h₁ : LinearIndependent ℝ ![W, V₁]) :
    w.1 ≠ 0 ∧ w.2 ≠ 0 := by
  constructor
  · intro hx
    apply (linearIndependent_fin2.mp h₁).2 w.2
    simpa [hA, hx] using hw
  · intro hy
    apply (linearIndependent_fin2.mp h₀).2 w.1
    simpa [hA, hy] using hw

/-- A nonzero vertical source velocity forces the slope of an actual graph
representation to be nonzero. -/
theorem graph_slope_ne_zero {X Y k : ℝ × ℝ → ℝ}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (hk : ContDiff ℝ ∞ k)
    (hX0 : X (0, 0) = 0) (hYv : branchVelocity Y ≠ 0)
    (heq : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), Y p = k (p.1, X p)) :
    fderiv ℝ k (0, 0) (0, 1) ≠ 0 := by
  intro hkx
  have hp : HasDerivAt (fun s : ℝ => ((0 : ℝ), X (0, s))) (0, branchVelocity X) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (branch_hasDerivAt hX)
  have hd := ((hk.differentiable (by simp) (0, 0)).hasFDerivAt).comp_hasDerivAt_of_eq
    0 hp (by simp [hX0])
  have heq' : (fun s : ℝ => Y (0, s)) =ᶠ[𝓝 0] fun s => k (0, X (0, s)) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually heq
  have he := (branch_hasDerivAt hY).unique (hd.congr_of_eventuallyEq heq')
  have hv : fderiv ℝ k (0, 0) (0, branchVelocity X) =
      branchVelocity X * fderiv ℝ k (0, 0) (0, 1) := by
    simpa using (fderiv ℝ k (0, 0)).map_smul (branchVelocity X) ((0 : ℝ), 1)
  rw [hv, hkx, mul_zero] at he
  exact hYv he

/-- The genuine source root of a scalar family with nonzero source derivative.
The earlier scalar implicit theorem is applied after swapping time and source. -/
theorem exists_source_root {X : ℝ × ℝ → ℝ} (hX : ContDiff ℝ ∞ X)
    (hX0 : X (0, 0) = 0) (hXv : branchVelocity X ≠ 0) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), X (t, σ t) = 0 := by
  let H : ℝ × ℝ → ℝ := fun p => X (p.2, p.1)
  have hH : ContDiff ℝ ∞ H := hX.comp (contDiff_snd.prodMk contDiff_fst)
  have hHv : fderiv ℝ H (0, 0) (1, 0) = branchVelocity X := by
    have hd := ((hH.differentiable (by simp) (0, 0)).hasFDerivAt).comp_hasDerivAt
      (f := fun s : ℝ => (s, 0)) 0 ((hasDerivAt_id 0).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    exact hd.unique (branch_hasDerivAt hX)
  obtain ⟨σ, hσ0, hσ, hroot⟩ := exists_global_smooth_zero_time_graph hH hX0 (hHv ▸ hXv)
  exact ⟨σ, hσ, hσ0, hroot⟩

/-- Actual graphization of a jointly smooth curve in the two-axis coordinates.
The source chart and the smooth graph representative are constructed, and
nonzero graph slope is derived from the actual vertical source derivative. -/
theorem exists_graph_representative {Z : ℝ × ℝ → ℝ × ℝ}
    (hZ : ContDiff ℝ ∞ Z) (hZ0 : Z (0, 0) = 0)
    (hx : (branchVelocity Z).1 ≠ 0) (hy : (branchVelocity Z).2 ≠ 0) :
    ∃ (k : ℝ × ℝ → ℝ) (σ : ℝ → ℝ)
      (C : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      ContDiff ℝ ∞ k ∧ k (0, 0) = 0 ∧ fderiv ℝ k (0, 0) (0, 1) ≠ 0 ∧
      ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧
      (∀ p, C p = (p.1, (Z p).1)) ∧ (0, 0) ∈ C.source ∧ C (0, 0) = (0, 0) ∧
      ContDiffOn ℝ ∞ C C.source ∧ ContDiffOn ℝ ∞ C.symm C.target ∧
      (∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), p ∈ C.source ∧ (Z p).2 = k (p.1, (Z p).1)) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), (Z (t, σ t)).1 = 0) := by
  let X : ℝ × ℝ → ℝ := fun p => (Z p).1
  let Y : ℝ × ℝ → ℝ := fun p => (Z p).2
  have hX : ContDiff ℝ ∞ X := contDiff_fst.comp hZ
  have hY : ContDiff ℝ ∞ Y := contDiff_snd.comp hZ
  have hX0 : X (0, 0) = 0 := congrArg Prod.fst hZ0
  have hXv : branchVelocity X ≠ 0 := by rw [branchVelocity_fst hZ]; exact hx
  have hYv : branchVelocity Y ≠ 0 := by rw [branchVelocity_snd hZ]; exact hy
  obtain ⟨C, hC, hcSource, hCs, hCi⟩ := exists_spaceLevel_chart hX hXv
  have hC0 : C (0, 0) = (0, 0) := by rw [hC, hX0]
  have hcTarget : (0, 0) ∈ C.target := hC0 ▸ C.map_source hcSource
  have hcInv0 : C.symm (0, 0) = (0, 0) := by
    calc C.symm (0, 0) = C.symm (C (0, 0)) := congrArg C.symm hC0.symm
         _ = (0, 0) := C.left_inv hcSource
  let raw : ℝ × ℝ → ℝ := fun q => (Z (C.symm q)).2
  have hraw : ContDiffOn ℝ ∞ raw C.target := contDiff_snd.comp_contDiffOn (hZ.comp_contDiffOn hCi)
  obtain ⟨k, hk, hkeq⟩ := exists_global_representative C.open_target hcTarget hraw
  have hk0 : k (0, 0) = 0 := by simpa [raw, hcInv0, hZ0] using hkeq.self_of_nhds
  have hCt : Tendsto C (𝓝 ((0, 0) : ℝ × ℝ)) (𝓝 ((0, 0) : ℝ × ℝ)) := by
    simpa only [hC0] using (C.continuousAt hcSource).tendsto
  have hgraph : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), p ∈ C.source ∧ Y p = k (p.1, X p) := by
    filter_upwards [C.open_source.mem_nhds hcSource, hCt.eventually hkeq] with p hp hkp
    change k (C p) = (Z (C.symm (C p))).2 at hkp
    rw [C.left_inv hp, hC] at hkp
    exact ⟨hp, hkp.symm⟩
  have hkx := graph_slope_ne_zero hX hY hk hX0 hYv (hgraph.mono (fun _ hp => hp.2))
  obtain ⟨σ, hσ, hσ0, hroot⟩ := exists_source_root hX hX0 hXv
  exact ⟨k, σ, C, hk, hk0, hkx, hσ, hσ0, hC, hcSource, hC0, hCs, hCi, hgraph, hroot⟩

/-- The actual two pair differences of three moving branches. -/
def tripleDifference {F : Type*} [NormedAddCommGroup F]
    (γ₀ γ₁ γ₂ : ℝ × ℝ → F) (p : ℝ × (ℝ × (ℝ × ℝ))) : F × F :=
  (γ₀ (p.1, p.2.1) - γ₁ (p.1, p.2.2.1),
    γ₀ (p.1, p.2.1) - γ₂ (p.1, p.2.2.2))

theorem tripleDifference_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ₀ γ₁ γ₂ : ℝ × ℝ → F} (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (h₂ : ContDiff ℝ ∞ γ₂) : ContDiff ℝ ∞ (tripleDifference γ₀ γ₁ γ₂) := by
  unfold tripleDifference
  fun_prop

/-- The graph's time derivative is forced to be nonzero by the actual original
triple-difference Jacobian. A zero time derivative would produce a nonzero
kernel vector with time component one. It is NOT an extra triple hypothesis. -/
theorem time_derivative_ne_zero_of_triple_jacobian
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ₀ γ₁ γ₂ : ℝ × ℝ → F} {φ : ℝ × (ℝ × ℝ) → F} {k : ℝ × ℝ → ℝ}
    {u v σ : ℝ → ℝ}
    (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁) (h₂ : ContDiff ℝ ∞ γ₂)
    (hφ : ContDiff ℝ ∞ φ) (hk : ContDiff ℝ ∞ k) (hk0 : k (0, 0) = 0)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hσ : ContDiff ℝ ∞ σ)
    (hu0 : u 0 = 0) (hv0 : v 0 = 0) (hσ0 : σ 0 = 0)
    (h01 : ∀ᶠ t in 𝓝 (0 : ℝ), γ₀ (t, u t) = γ₁ (t, v t))
    (hcenter : ∀ᶠ t in 𝓝 (0 : ℝ), φ (t, 0) = γ₀ (t, u t))
    (hthird : ∀ᶠ t in 𝓝 (0 : ℝ), γ₂ (t, σ t) = φ (t, (0, k (t, 0))))
    (hinj : Injective (fderiv ℝ (tripleDifference γ₀ γ₁ γ₂) (0, 0))) :
    fderiv ℝ k (0, 0) (1, 0) ≠ 0 := by
  intro hkt
  let P : ℝ → ℝ × (ℝ × (ℝ × ℝ)) := fun t => (t, (u t, (v t, σ t)))
  have hP : ContDiff ℝ ∞ P := contDiff_id.prodMk (hu.prodMk (hv.prodMk hσ))
  have hP0 : P 0 = (0, 0) := by ext <;> simp [P, hu0, hv0, hσ0]
  have hPd := (hP.differentiable (by simp) 0).hasDerivAt
  have hPf : (deriv P 0).1 = 1 := by
    have hd := (ContinuousLinearMap.fst ℝ ℝ (ℝ × (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt
      (f := P) 0 hPd
    simpa [P, Function.comp_def] using hd.deriv.symm
  have hkd : HasDerivAt (fun t : ℝ => k (t, 0)) 0 0 := by
    have hd := ((hk.differentiable (by simp) (0, 0)).hasFDerivAt).comp_hasDerivAt
      (f := fun t : ℝ => (t, 0)) 0 ((hasDerivAt_id 0).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    simpa only [hkt, Function.comp_def] using hd
  have hp₀ : HasDerivAt (fun t : ℝ => (t, (0 : ℝ × ℝ))) (1, 0) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ × ℝ))
  have hp₁ : HasDerivAt (fun t : ℝ => (t, ((0 : ℝ), k (t, 0)))) (1, (0, 0)) 0 :=
    (hasDerivAt_id 0).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hkd)
  have hd₀ := ((hφ.differentiable (by simp) (0, 0)).hasFDerivAt).comp_hasDerivAt 0 hp₀
  have hd₁ := ((hφ.differentiable (by simp) (0, 0)).hasFDerivAt).comp_hasDerivAt_of_eq
    0 hp₁ (by ext <;> simp [hk0])
  have hdifference : HasDerivAt (fun t : ℝ => φ (t, 0) - φ (t, (0, k (t, 0)))) 0 0 := by
    rw [show ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) = (1, (0 : ℝ × ℝ)) from rfl] at hd₁
    simpa [Function.comp_def, Pi.sub_def] using hd₀.sub hd₁
  have hzero : HasDerivAt (fun t : ℝ => ((0 : F), φ (t, 0) - φ (t, (0, k (t, 0)))))
      (0, 0) 0 := (hasDerivAt_const (0 : ℝ) (0 : F)).prodMk hdifference
  have heq : (fun t => tripleDifference γ₀ γ₁ γ₂ (P t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ((0 : F), φ (t, 0) - φ (t, (0, k (t, 0)))) := by
    filter_upwards [h01, hcenter, hthird] with t h01t hct h2t
    dsimp [tripleDifference, P]
    rw [← h01t, ← hct, h2t]
    simp
  have hactual := hzero.congr_of_eventuallyEq heq
  have hchain := (((tripleDifference_smooth h₀ h₁ h₂).differentiable
    (by simp) (0, 0)).hasFDerivAt).comp_hasDerivAt_of_eq 0 hPd hP0.symm
  have hd := hchain.unique hactual
  have hdz : fderiv ℝ (tripleDifference γ₀ γ₁ γ₂) (0, 0) (deriv P 0) = (0 : F × F) := by
    rw [show (0 : F × F) = (0, 0) from rfl]
    exact hd
  have hdp : deriv P 0 = 0 := hinj (hdz.trans (map_zero _).symm)
  have hz := congrArg Prod.fst hdp
  rw [hPf] at hz
  norm_num at hz

/-- The third actual branch becomes a genuine smooth graph in the ambient
coordinates of the first two. Both scalar spatial nondegeneracy and the
actual source chart are conclusions of transversality. -/
theorem exists_third_branch_graph {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ × (ℝ × ℝ) → F} {γ : ℝ × ℝ → F}
    (hφ : ContDiff ℝ ∞ φ) (hγ : ContDiff ℝ ∞ γ) (hφ0 : φ (0, 0) = 0) (hγ0 : γ (0, 0) = 0)
    (e : OpenPartialHomeomorph (ℝ × (ℝ × ℝ)) (ℝ × F))
    (he : ∀ p, e p = (p.1, φ p)) (he0 : (0, 0) ∈ e.source)
    (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (A : (ℝ × ℝ) ≃L[ℝ] F) (V₀ V₁ : F)
    (hA : ∀ v, fderiv ℝ φ (0, 0) (0, v) = A v)
    (hframe : ∀ p, A p = p.1 • V₀ + p.2 • V₁)
    (h₀ : LinearIndependent ℝ ![branchVelocity γ, V₀])
    (h₁ : LinearIndependent ℝ ![branchVelocity γ, V₁]) :
    ∃ (k : ℝ × ℝ → ℝ) (σ : ℝ → ℝ)
      (C : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      ContDiff ℝ ∞ k ∧ k (0, 0) = 0 ∧ fderiv ℝ k (0, 0) (0, 1) ≠ 0 ∧
      ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧ (∀ p, (C p).1 = p.1) ∧
      (0, 0) ∈ C.source ∧ C (0, 0) = (0, 0) ∧
      ContDiffOn ℝ ∞ C C.source ∧ ContDiffOn ℝ ∞ C.symm C.target ∧
      (∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), p ∈ C.source ∧ (p.1, γ p) ∈ e.target ∧
        (e.symm (p.1, γ p)).2 = ((C p).2, k (p.1, (C p).2))) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), γ (t, σ t) = φ (t, (0, k (t, 0)))) := by
  obtain ⟨Z, hZ, hZ0, hcoordinates⟩ := exists_curve_coordinates hγ hγ0 e he he0 hφ0 hei
  have hvelocity := coordinate_velocity hφ hγ hZ hZ0 A hA
    (hcoordinates.mono (fun _ hp => hp.2.2))
  obtain ⟨hx, hy⟩ := coordinate_velocity_components A V₀ V₁ (branchVelocity γ)
    (branchVelocity Z) hframe hvelocity h₀ h₁
  obtain ⟨k, σ, C, hk, hk0, hkx, hσ, hσ0, hC, hCs0, hC0, hCs, hCi, hgraph, hroot⟩ :=
    exists_graph_representative hZ hZ0 hx hy
  refine ⟨k, σ, C, hk, hk0, hkx, hσ, hσ0, (fun p => by rw [hC]),
    hCs0, hC0, hCs, hCi, ?_, ?_⟩
  · filter_upwards [hcoordinates, hgraph] with p hp hg
    refine ⟨hg.1, hp.1, ?_⟩
    rw [← hp.2.1, hC]
    apply Prod.ext
    · rfl
    · exact hg.2
  · have ht : Tendsto (fun t : ℝ => (t, σ t)) (𝓝 0) (𝓝 ((0, 0) : ℝ × ℝ)) := by
      have hsAt : ContinuousAt (fun t : ℝ => (t, σ t)) 0 :=
        continuous_id.continuousAt.prodMk hσ.continuous.continuousAt
      simpa only [hσ0] using hsAt.tendsto
    filter_upwards [ht.eventually hcoordinates, ht.eventually hgraph, hroot] with t hp hg hx0
    have hz : Z (t, σ t) = (0, k (t, 0)) := by
      apply Prod.ext
      · exact hx0
      · simpa only [hx0] using hg.2
    simpa only [hz] using hp.2.2.symm

section ChartFamilies
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- An analytic property of actual partial charts: smooth slices and joint
smoothness of both directions at every point where they are defined. -/
def SmoothChartFamily (A : ℝ → OpenPartialHomeomorph E F) : Prop :=
  (∀ t, ContDiffOn ℝ ∞ (A t) (A t).source ∧ ContDiffOn ℝ ∞ (A t).symm (A t).target) ∧
  (∀ q : ℝ × E, q.2 ∈ (A q.1).source →
    ContDiffAt ℝ ∞ (fun p : ℝ × E => A p.1 p.2) q) ∧
  (∀ q : ℝ × F, q.2 ∈ (A q.1).target →
    ContDiffAt ℝ ∞ (fun p : ℝ × F => (A p.1).symm p.2) q)

/-- Inverting actual chart families preserves both joint smoothness assertions. -/
theorem SmoothChartFamily.symm {A : ℝ → OpenPartialHomeomorph E F} (hA : SmoothChartFamily A) :
    SmoothChartFamily (fun t => (A t).symm) :=
  ⟨fun t => ⟨(hA.1 t).2, (hA.1 t).1⟩, hA.2.2, hA.2.1⟩

/-- Composition is proved from the actual partial-chart source/target guards
and the joint chain rule in each direction. -/
theorem SmoothChartFamily.trans {A : ℝ → OpenPartialHomeomorph E F}
    {B : ℝ → OpenPartialHomeomorph F G} (hA : SmoothChartFamily A) (hB : SmoothChartFamily B) :
    SmoothChartFamily (fun t => (A t).trans (B t)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    exact ⟨(hB.1 t).1.comp ((hA.1 t).1.mono inter_subset_left) inter_subset_right,
      (hA.1 t).2.comp ((hB.1 t).2.mono inter_subset_left) inter_subset_right⟩
  · intro q hq
    exact (hB.2.1 (q.1, A q.1 q.2) hq.2).comp q
      (contDiffAt_fst.prodMk (hA.2.1 q hq.1))
  · intro q hq
    exact (hA.2.2 (q.1, (B q.1).symm q.2) hq.2).comp q
      (contDiffAt_fst.prodMk (hB.2.2 q hq.1))

/-- Time fibers of an actual parameter-preserving inverse chart form a smooth
family in both directions. -/
theorem smoothChartFamily_slice (e : OpenPartialHomeomorph (ℝ × E) (ℝ × F))
    (he : ∀ p, (e p).1 = p.1) (hes : ContDiffOn ℝ ∞ e e.source)
    (hei : ContDiffOn ℝ ∞ e.symm e.target) : SmoothChartFamily (sliceChart e he) :=
  ⟨sliceChart_smooth e he hes hei,
    fun _ hq => sliceChart_joint_smooth e he hes hq,
    fun _ hq => sliceChart_joint_inverse_smooth e he hei hq⟩

end ChartFamilies

/-- Source translation is an actual global chart, not a formal change of variables. -/
def sourceShift (a : ℝ) : OpenPartialHomeomorph ℝ ℝ where
  toFun s := s - a
  invFun s := s + a
  source := univ
  target := univ
  map_source' := by intros; trivial
  map_target' := by intros; trivial
  left_inv' := by intros; simp
  right_inv' := by intros; simp
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := (continuous_id.sub continuous_const).continuousOn
  continuousOn_invFun := (continuous_id.add continuous_const).continuousOn

@[simp] theorem sourceShift_apply (a s : ℝ) : sourceShift a s = s - a := rfl
@[simp] theorem sourceShift_symm_apply (a s : ℝ) : (sourceShift a).symm s = s + a := rfl

theorem smoothChartFamily_sourceShift {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    SmoothChartFamily (fun t => sourceShift (u t)) := by
  refine ⟨fun t => ⟨(contDiff_id.sub contDiff_const).contDiffOn,
    (contDiff_id.add contDiff_const).contDiffOn⟩, ?_, ?_⟩
  · intro q _
    exact contDiffAt_snd.sub (hu.contDiffAt.comp q contDiffAt_fst)
  · intro q _
    exact contDiffAt_snd.add (hu.contDiffAt.comp q contDiffAt_fst)

theorem smoothChartFamily_scalarScale {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
    SmoothChartFamily (fun t => scalarScale (b t)) := by
  refine ⟨fun t => scalarScale_smooth (b t), ?_, ?_⟩
  · intro q hq
    exact contDiffAt_snd.div (hb.contDiffAt.comp q contDiffAt_fst) hq
  · intro q _
    exact contDiffAt_snd.mul (hb.contDiffAt.comp q contDiffAt_fst)

/-- The three exact polynomial core branches of the RIII template. -/
def tripleModel (t : ℝ) : Fin 3 → ℝ → ℝ × ℝ :=
  ![fun s => (s, 0), fun s => (0, s), fun s => (s, s + t)]

/-- A common time-preserving ambient chart for the first two actual branches.
Unlike the sliced interface, this conclusion exposes the common open source
and target needed to take coordinates of the third branch. -/
theorem exists_pair_ambient_coordinates {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {γ₀ γ₁ : ℝ × ℝ → F}
    (hF : Module.finrank ℝ F = 2) (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (h₀0 : γ₀ (0, 0) = 0) (h₁0 : γ₁ (0, 0) = 0)
    (htrans : LinearIndependent ℝ ![branchVelocity γ₀, branchVelocity γ₁]) :
    ∃ (u v : ℝ → ℝ) (φ : ℝ × (ℝ × ℝ) → F)
      (e : OpenPartialHomeomorph (ℝ × (ℝ × ℝ)) (ℝ × F)) (L : (ℝ × ℝ) ≃L[ℝ] F),
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ u 0 = 0 ∧ v 0 = 0 ∧
      ContDiff ℝ ∞ φ ∧ φ (0, 0) = 0 ∧
      (∀ p, e p = (p.1, φ p)) ∧ (0, 0) ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ w, L w = w.1 • branchVelocity γ₀ + w.2 • branchVelocity γ₁) ∧
      (∀ w, fderiv ℝ φ (0, 0) (0, w) = L w) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), γ₀ (t, u t) = γ₁ (t, v t)) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), φ (t, 0) = γ₀ (t, u t)) ∧
      (∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ),
        (p.1, γ₀ p) ∈ e.target ∧ (e.symm (p.1, γ₀ p)).2 = (p.2 - u p.1, 0) ∧
        (p.1, γ₁ p) ∈ e.target ∧ (e.symm (p.1, γ₁ p)).2 = (0, p.2 - v p.1)) := by
  obtain ⟨u, v, hu, hv, hu0, hv0, hroot⟩ := exists_two_branch_intersection hF h₀ h₁
    (h₀0.trans h₁0.symm) htrans
  let A : ℝ × ℝ → F := fun p => γ₀ (p.1, u p.1 + p.2)
  let B : ℝ × ℝ → F := fun p => γ₁ (p.1, v p.1 + p.2)
  let c : ℝ → F := fun t => γ₀ (t, u t)
  have hA : ContDiff ℝ ∞ A := h₀.comp (contDiff_fst.prodMk ((hu.comp contDiff_fst).add contDiff_snd))
  have hB : ContDiff ℝ ∞ B := h₁.comp (contDiff_fst.prodMk ((hv.comp contDiff_fst).add contDiff_snd))
  have hc : ContDiff ℝ ∞ c := h₀.comp (contDiff_id.prodMk hu)
  have hAv : branchVelocity A = branchVelocity γ₀ := shifted_branchVelocity h₀ hu hu0
  have hBv : branchVelocity B = branchVelocity γ₁ := shifted_branchVelocity h₁ hv hv0
  obtain ⟨L, hL⟩ := exists_two_vector_frame hF (branchVelocity γ₀) (branchVelocity γ₁) htrans
  let φ : ℝ × (ℝ × ℝ) → F := fun p => A (p.1, p.2.1) + B (p.1, p.2.2) - c p.1
  have hφ : ContDiff ℝ ∞ φ :=
    ((hA.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).add
      (hB.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))).sub (hc.comp contDiff_fst)
  have hφ0 : φ (0, 0) = 0 := by simp [φ, A, B, c, hu0, hv0, h₀0, h₁0]
  have hdφ : ∀ w, fderiv ℝ φ (0, 0) (0, w) = L w := by
    intro w
    rw [sum_center_spatial_derivative hA hB hc, hAv, hBv, hL]
  obtain ⟨e, he, he0, hes, hei⟩ := exists_parameter_preserving_chart hφ L hdφ
  have hcenter : ∀ᶠ t in 𝓝 (0 : ℝ), φ (t, 0) = γ₀ (t, u t) := by
    filter_upwards [hroot] with t ht
    simp [φ, A, B, c, ← ht]
  refine ⟨u, v, φ, e, L, hu, hv, hu0, hv0, hφ, hφ0, he, he0, hes, hei,
    hL, hdφ, hroot, hcenter, ?_⟩
  let T₀ : ℝ × ℝ → ℝ × (ℝ × ℝ) := fun p => (p.1, (p.2 - u p.1, 0))
  let T₁ : ℝ × ℝ → ℝ × (ℝ × ℝ) := fun p => (p.1, (0, p.2 - v p.1))
  have hT₀ : ContDiff ℝ ∞ T₀ := contDiff_fst.prodMk
    ((contDiff_snd.sub (hu.comp contDiff_fst)).prodMk contDiff_const)
  have hT₁ : ContDiff ℝ ∞ T₁ := contDiff_fst.prodMk
    (contDiff_const.prodMk (contDiff_snd.sub (hv.comp contDiff_fst)))
  have hT₀0 : T₀ (0, 0) = (0, 0) := by ext <;> simp [T₀, hu0]
  have hT₁0 : T₁ (0, 0) = (0, 0) := by ext <;> simp [T₁, hv0]
  have ht₀ : Tendsto T₀ (𝓝 ((0, 0) : ℝ × ℝ)) (𝓝 (0, 0)) := by
    simpa only [hT₀0] using (hT₀.continuous.continuousAt : ContinuousAt T₀ (0, 0)).tendsto
  have ht₁ : Tendsto T₁ (𝓝 ((0, 0) : ℝ × ℝ)) (𝓝 (0, 0)) := by
    simpa only [hT₁0] using (hT₁.continuous.continuousAt : ContinuousAt T₁ (0, 0)).tendsto
  have hr : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), γ₀ (p.1, u p.1) = γ₁ (p.1, v p.1) :=
    (continuous_fst.continuousAt : ContinuousAt (fun p : ℝ × ℝ => p.1) (0, 0)).eventually hroot
  filter_upwards [ht₀.eventually (e.open_source.mem_nhds he0),
    ht₁.eventually (e.open_source.mem_nhds he0), hr] with p hp₀ hp₁ hp
  have ha : u p.1 + (p.2 - u p.1) = p.2 := by ring
  have hb : v p.1 + (p.2 - v p.1) = p.2 := by ring
  have he₀ : e (T₀ p) = (p.1, γ₀ p) := by
    rw [he]
    apply Prod.ext
    · rfl
    · simp [φ, A, B, c, T₀, ha, ← hp]
  have he₁ : e (T₁ p) = (p.1, γ₁ p) := by
    rw [he]
    apply Prod.ext
    · rfl
    · simp [φ, A, B, c, T₁, hb]
  have htarget₀ := e.map_source hp₀
  have htarget₁ := e.map_source hp₁
  rw [he₀] at htarget₀
  rw [he₁] at htarget₁
  have hinv₀ := congrArg Prod.snd (e.left_inv hp₀)
  have hinv₁ := congrArg Prod.snd (e.left_inv hp₁)
  rw [he₀] at hinv₀
  rw [he₁] at hinv₁
  exact ⟨htarget₀, hinv₀, htarget₁, hinv₁⟩

/-- Full ordinary RIII polynomial germ normal form. The inputs are the three
actual smooth branches, their common event point, pairwise independent actual
source tangents, and injectivity of the actual full triple-difference Jacobian.
All source/plane charts and both jointly smooth inverses are CONCLUSIONS. -/
theorem exists_triple_branch_normal_form_with_plane_guard {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hF : Module.finrank ℝ F = 2)
    (γ : Fin 3 → ℝ × ℝ → F) (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hzero : ∀ i, γ i (0, 0) = 0)
    (htrans : ∀ i j : Fin 3, i ≠ j → LinearIndependent ℝ ![branchVelocity (γ i), branchVelocity (γ j)])
    (hjac : Injective (fderiv ℝ (tripleDifference (γ 0) (γ 1) (γ 2)) (0, 0))) :
    ∃ (P : ℝ → OpenPartialHomeomorph F (ℝ × ℝ))
      (S : Fin 3 → ℝ → OpenPartialHomeomorph ℝ ℝ),
      SmoothChartFamily P ∧ (∀ i, SmoothChartFamily (S i)) ∧
      (∀ i, 0 ∈ (S i 0).source) ∧ (0 : F) ∈ (P 0).source ∧
      (∀ i, S i 0 0 = 0) ∧ P 0 0 = (0, 0) ∧
      (∀ᶠ q in 𝓝 ((0, 0) : ℝ × F), q.2 ∈ (P q.1).source) ∧
      ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), ∀ i : Fin 3,
        p.2 ∈ (S i p.1).source ∧ γ i p ∈ (P p.1).source ∧
          P p.1 (γ i p) = tripleModel p.1 i (S i p.1 p.2) := by
  obtain ⟨u, v, φ, e, L, hu, hv, hu0, hv0, hφ, hφ0, heq, he0, hes, hei,
    hL, hdφ, hroot, hcenter, haxes⟩ := exists_pair_ambient_coordinates hF (hγ 0) (hγ 1)
      (hzero 0) (hzero 1) (htrans 0 1 (by decide))
  have he : ∀ p, (e p).1 = p.1 := fun p => by rw [heq]
  obtain ⟨k, σ, C, hk, hk0, hkx, hσ, hσ0, hC, hCs0, hC0, hCs, hCi, hthirdCoordinates, hthird⟩ :=
    exists_third_branch_graph hφ (hγ 2) hφ0 (hzero 2) e heq he0 hei L
      (branchVelocity (γ 0)) (branchVelocity (γ 1)) hdφ hL
      (htrans 2 0 (by decide)) (htrans 2 1 (by decide))
  have hkt := time_derivative_ne_zero_of_triple_jacobian (hγ 0) (hγ 1) (hγ 2) hφ hk hk0
    hu hv hσ hu0 hv0 hσ0 hroot hcenter hthird hjac
  obtain ⟨b, R, N, hb, hb0, hR0source, hN0source, hRN, hRj, hRij, hNj, hNij, hNsource, hmodels⟩ :=
    exists_reduced_triple_normal_form_with_plane_guard hk hk0 hkx hkt
  have hR : SmoothChartFamily R := ⟨fun t => ⟨(hRN t).1, (hRN t).2.1⟩, hRj, hRij⟩
  have hN : SmoothChartFamily N := ⟨fun t => ⟨(hRN t).2.2.1, (hRN t).2.2.2⟩, hNj, hNij⟩
  let Q := sliceChart e he
  have hQ : SmoothChartFamily Q := smoothChartFamily_slice e he hes hei
  let P : ℝ → OpenPartialHomeomorph F (ℝ × ℝ) := fun t => (Q t).symm.trans (N t)
  have hP : SmoothChartFamily P := hQ.symm.trans hN
  have hezero : e (0, 0) = (0, 0) := by rw [heq, hφ0]
  have het0 : ((0, 0) : ℝ × F) ∈ e.target := hezero ▸ e.map_source he0
  have heinv0 : e.symm (0, 0) = (0, 0) := by
    calc e.symm (0, 0) = e.symm (e (0, 0)) := congrArg e.symm hezero.symm
         _ = (0, 0) := e.left_inv he0
  have htinv : Tendsto e.symm (𝓝 ((0, 0) : ℝ × F)) (𝓝 (0, 0)) := by
    simpa only [heinv0] using (e.continuousAt_symm het0).tendsto
  have hPguard : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × F), q.2 ∈ (P q.1).source := by
    filter_upwards [e.open_target.mem_nhds het0, htinv.eventually hNsource] with q hq hn
    have ht : (e.symm q).1 = q.1 := inverse_preserves_time e he hq
    refine ⟨hq, ?_⟩
    change (e.symm q).2 ∈ (N q.1).source
    rw [ht] at hn
    exact hn
  let S₀ : ℝ → OpenPartialHomeomorph ℝ ℝ := fun t => (sourceShift (u t)).trans (R t)
  let S₁ : ℝ → OpenPartialHomeomorph ℝ ℝ := fun t => (sourceShift (v t)).trans (scalarScale (b t))
  let S₂ : ℝ → OpenPartialHomeomorph ℝ ℝ := fun t => (sliceChart C hC t).trans (R t)
  have hS₀ : SmoothChartFamily S₀ := (smoothChartFamily_sourceShift hu).trans hR
  have hS₁ : SmoothChartFamily S₁ := (smoothChartFamily_sourceShift hv).trans (smoothChartFamily_scalarScale hb)
  have hS₂ : SmoothChartFamily S₂ := (smoothChartFamily_slice C hC hCs hCi).trans hR
  let S : Fin 3 → ℝ → OpenPartialHomeomorph ℝ ℝ := ![S₀, S₁, S₂]
  have hS : ∀ i, SmoothChartFamily (S i) := by
    intro i
    fin_cases i
    · exact hS₀
    · exact hS₁
    · exact hS₂
  let T₀ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 - u p.1)
  let T₁ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 - v p.1)
  have hT₀ : ContDiff ℝ ∞ T₀ := contDiff_fst.prodMk (contDiff_snd.sub (hu.comp contDiff_fst))
  have hT₁ : ContDiff ℝ ∞ T₁ := contDiff_fst.prodMk (contDiff_snd.sub (hv.comp contDiff_fst))
  have hT₀0 : T₀ (0, 0) = (0, 0) := by simp [T₀, hu0]
  have hT₁0 : T₁ (0, 0) = (0, 0) := by simp [T₁, hv0]
  have ht₀ : Tendsto T₀ (𝓝 ((0, 0) : ℝ × ℝ)) (𝓝 (0, 0)) := by
    simpa only [hT₀0] using (hT₀.continuous.continuousAt : ContinuousAt T₀ (0, 0)).tendsto
  have ht₁ : Tendsto T₁ (𝓝 ((0, 0) : ℝ × ℝ)) (𝓝 (0, 0)) := by
    simpa only [hT₁0] using (hT₁.continuous.continuousAt : ContinuousAt T₁ (0, 0)).tendsto
  have htC : Tendsto C (𝓝 ((0, 0) : ℝ × ℝ)) (𝓝 (0, 0)) := by
    simpa only [hC0] using (C.continuousAt hCs0).tendsto
  have hbnear : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), b p.1 ≠ 0 :=
    (hb.continuous.comp continuous_fst).continuousAt.eventually_ne hb0
  have hzeroEvent : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ),
      p.2 ∈ (S₀ p.1).source ∧ γ 0 p ∈ (P p.1).source ∧
        P p.1 (γ 0 p) = (S₀ p.1 p.2, 0) := by
    filter_upwards [haxes, ht₀.eventually hmodels] with p hp hm
    dsimp only [T₀] at hm
    obtain ⟨hRs, hNs, _, _, hEq, _, _⟩ := hm
    refine ⟨⟨Set.mem_univ _, hRs⟩, ⟨hp.1, ?_⟩, ?_⟩
    · change (e.symm (p.1, γ 0 p)).2 ∈ (N p.1).source
      rw [hp.2.1]
      exact hNs
    · change N p.1 (e.symm (p.1, γ 0 p)).2 = (R p.1 (p.2 - u p.1), 0)
      rw [hp.2.1]
      exact hEq
  have honeEvent : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ),
      p.2 ∈ (S₁ p.1).source ∧ γ 1 p ∈ (P p.1).source ∧
        P p.1 (γ 1 p) = (0, S₁ p.1 p.2) := by
    filter_upwards [haxes, ht₁.eventually hmodels, hbnear] with p hp hm hbp
    dsimp only [T₁] at hm
    obtain ⟨_, _, hNs, _, _, hEq, _⟩ := hm
    refine ⟨⟨Set.mem_univ _, hbp⟩, ⟨hp.2.2.1, ?_⟩, ?_⟩
    · change (e.symm (p.1, γ 1 p)).2 ∈ (N p.1).source
      rw [hp.2.2.2]
      exact hNs
    · change N p.1 (e.symm (p.1, γ 1 p)).2 = (0, (p.2 - v p.1) / b p.1)
      rw [hp.2.2.2]
      exact hEq
  have htwoEvent : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ),
      p.2 ∈ (S₂ p.1).source ∧ γ 2 p ∈ (P p.1).source ∧
        P p.1 (γ 2 p) = (S₂ p.1 p.2, S₂ p.1 p.2 + p.1) := by
    filter_upwards [hthirdCoordinates, htC.eventually hmodels] with p hp hm
    simp only [hC p] at hm
    have hkC : k (C p) = k (p.1, (C p).2) := congrArg k (Prod.ext (hC p) rfl)
    rw [hkC] at hm
    obtain ⟨hRs, _, _, hNs, _, _, hEq⟩ := hm
    refine ⟨⟨hp.1, hRs⟩, ⟨hp.2.1, ?_⟩, ?_⟩
    · change (e.symm (p.1, γ 2 p)).2 ∈ (N p.1).source
      rw [hp.2.2]
      exact hNs
    · change N p.1 (e.symm (p.1, γ 2 p)).2 = (R p.1 (C p).2, R p.1 (C p).2 + p.1)
      rw [hp.2.2]
      exact hEq
  have hAll : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), ∀ i : Fin 3,
      p.2 ∈ (S i p.1).source ∧ γ i p ∈ (P p.1).source ∧
        P p.1 (γ i p) = tripleModel p.1 i (S i p.1 p.2) := by
    filter_upwards [hzeroEvent, honeEvent, htwoEvent] with p hp₀ hp₁ hp₂
    intro i
    fin_cases i
    · exact hp₀
    · exact hp₁
    · exact hp₂
  have hinit := hAll.self_of_nhds
  have hsource : ∀ i, 0 ∈ (S i 0).source := fun i => (hinit i).1
  have hPsource : (0 : F) ∈ (P 0).source := by simpa only [hzero 0] using (hinit 0).2.1
  have hS₁0 : S₁ 0 0 = 0 := by change (0 - v 0) / b 0 = 0; rw [hv0]; simp
  have hPzero : P 0 0 = (0, 0) := by
    have hi := (hinit 1).2.2
    change P 0 (γ 1 (0, 0)) = (0, S₁ 0 0) at hi
    simpa only [hzero 1, hS₁0] using hi
  have hS₀0 : S₀ 0 0 = 0 := by
    have hi := (hinit 0).2.2
    change P 0 (γ 0 (0, 0)) = (S₀ 0 0, 0) at hi
    rw [hzero 0, hPzero] at hi
    exact (congrArg Prod.fst hi).symm
  have hS₂0 : S₂ 0 0 = 0 := by
    have hi := (hinit 2).2.2
    change P 0 (γ 2 (0, 0)) = (S₂ 0 0, S₂ 0 0 + 0) at hi
    rw [hzero 2, hPzero] at hi
    exact (congrArg Prod.fst hi).symm
  have hSzero : ∀ i, S i 0 0 = 0 := by
    intro i
    fin_cases i
    · exact hS₀0
    · exact hS₁0
    · exact hS₂0
  exact ⟨P, S, hP, hS, hsource, hPsource, hSzero, hPzero, hPguard, hAll⟩

theorem exists_triple_branch_normal_form {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hF : Module.finrank ℝ F = 2)
    (γ : Fin 3 → ℝ × ℝ → F) (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hzero : ∀ i, γ i (0, 0) = 0)
    (htrans : ∀ i j : Fin 3, i ≠ j → LinearIndependent ℝ ![branchVelocity (γ i), branchVelocity (γ j)])
    (hjac : Injective (fderiv ℝ (tripleDifference (γ 0) (γ 1) (γ 2)) (0, 0))) :
    ∃ (P : ℝ → OpenPartialHomeomorph F (ℝ × ℝ))
      (S : Fin 3 → ℝ → OpenPartialHomeomorph ℝ ℝ),
      SmoothChartFamily P ∧ (∀ i, SmoothChartFamily (S i)) ∧
      (∀ i, 0 ∈ (S i 0).source) ∧ (0 : F) ∈ (P 0).source ∧
      (∀ i, S i 0 0 = 0) ∧ P 0 0 = (0, 0) ∧
      ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), ∀ i : Fin 3,
        p.2 ∈ (S i p.1).source ∧ γ i p ∈ (P p.1).source ∧
          P p.1 (γ i p) = tripleModel p.1 i (S i p.1 p.2) := by
  obtain ⟨P, S, hP, hS, hS0, hP0, hSz, hPz, _, hm⟩ :=
    exists_triple_branch_normal_form_with_plane_guard hF γ hγ hzero htrans hjac
  exact ⟨P, S, hP, hS, hS0, hP0, hSz, hPz, hm⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.TripleBranchNormalForm






