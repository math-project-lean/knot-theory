import KnotHolonomy.Unknotting.DiagramEquivalence.LocalMotionExtension

/-!
# A uniform ambient family extending an actual local spacetime motion

The Eulerian velocity of a time-preserving smooth open partial homeomorphism
is cut off around one compact spacetime track inside the prescribed spatial
open set. A single actual all-real flow and its actual inverse then supply a
jointly smooth ambient family, with one compact spatial support. Local ODE
uniqueness on an interval containing zero gives uniform tracking for positive
and negative times. Scaled clock paths produce genuine diffeotopy endpoints.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.ParametricLocalMotion
open LocalMotionExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual flow at each real time, bundled using the proved actual inverse. -/
def flowDiffeomorph (Z : ℝ × E → E) (hZ : ContDiff ℝ ∞ Z)
    (hcompact : HasCompactSupport Z) (t : ℝ) : E ≃ₘ[ℝ] E where
  toFun := normedTimeDependentFlow Z hZ hcompact t
  invFun := normedTimeDependentInverse Z hZ hcompact t
  left_inv := normedTimeDependentInverse_flow Z hZ hcompact t
  right_inv := normedTimeDependentFlow_inverse Z hZ hcompact t
  contMDiff_toFun := ((normedTimeDependentFlow_contDiff Z hZ hcompact).comp
    (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := ((normedTimeDependentInverse_contDiff Z hZ hcompact).comp
    (contDiff_const.prodMk contDiff_id)).contMDiff

@[simp] theorem flowDiffeomorph_apply (Z : ℝ × E → E) (hZ : ContDiff ℝ ∞ Z)
    (hcompact : HasCompactSupport Z) (t : ℝ) (x : E) :
    flowDiffeomorph Z hZ hcompact t x = normedTimeDependentFlow Z hZ hcompact t x := rfl

@[simp] theorem flowDiffeomorph_symm_apply (Z : ℝ × E → E) (hZ : ContDiff ℝ ∞ Z)
    (hcompact : HasCompactSupport Z) (t : ℝ) (x : E) :
    (flowDiffeomorph Z hZ hcompact t).symm x = normedTimeDependentInverse Z hZ hcompact t x := rfl

@[simp] theorem flowDiffeomorph_zero (Z : ℝ × E → E) (hZ : ContDiff ℝ ∞ Z)
    (hcompact : HasCompactSupport Z) :
    flowDiffeomorph Z hZ hcompact 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ := by
  apply Diffeomorph.ext
  intro x
  exact normedTimeDependentFlow_zero Z hZ hcompact x

theorem flowDiffeomorph_contDiff (Z : ℝ × E → E) (hZ : ContDiff ℝ ∞ Z)
    (hcompact : HasCompactSupport Z) :
    ContDiff ℝ ∞ (fun p : ℝ × E => flowDiffeomorph Z hZ hcompact p.1 p.2) :=
  normedTimeDependentFlow_contDiff Z hZ hcompact

theorem flowDiffeomorph_inverse_contDiff (Z : ℝ × E → E) (hZ : ContDiff ℝ ∞ Z)
    (hcompact : HasCompactSupport Z) :
    ContDiff ℝ ∞ (fun p : ℝ × E => (flowDiffeomorph Z hZ hcompact p.1).symm p.2) :=
  normedTimeDependentInverse_contDiff Z hZ hcompact

/-- Every real-time endpoint belongs to an actual identity-starting diffeotopy,
using a scaled clock and the same jointly smooth actual inverse. -/
def scaledFlowDiffeotopy (Z : ℝ × E → E) (hZ : ContDiff ℝ ∞ Z)
    (hcompact : HasCompactSupport Z) (t : ℝ) : TauCeti.Diffeotopy 𝓘(ℝ, E) ∞ E := by
  have hs : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : unitInterval × E => (p.1 : ℝ) * t) :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_fst).mul contMDiff_const
  have hp : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) ∞
      (fun p : unitInterval × E => ((p.1 : ℝ) * t, p.2)) :=
    (contMDiff_prod_module_iff _).mpr ⟨hs, contMDiff_snd⟩
  refine {
    toDiffeomorph := {
      toEquiv := {
        toFun := fun p => (p.1, normedTimeDependentFlow Z hZ hcompact ((p.1 : ℝ) * t) p.2)
        invFun := fun p => (p.1, normedTimeDependentInverse Z hZ hcompact ((p.1 : ℝ) * t) p.2)
        left_inv := fun p => Prod.ext rfl (normedTimeDependentInverse_flow Z hZ hcompact ((p.1 : ℝ) * t) p.2)
        right_inv := fun p => Prod.ext rfl (normedTimeDependentFlow_inverse Z hZ hcompact ((p.1 : ℝ) * t) p.2) }
      contMDiff_toFun := contMDiff_fst.prodMk
        ((normedTimeDependentFlow_contDiff Z hZ hcompact).comp_contMDiff hp)
      contMDiff_invFun := contMDiff_fst.prodMk
        ((normedTimeDependentInverse_contDiff Z hZ hcompact).comp_contMDiff hp) }
    fst_apply := fun _ => rfl
    snd_apply_zero' := ?_ }
  intro x
  change normedTimeDependentFlow Z hZ hcompact (0 * t) x = x
  rw [zero_mul, normedTimeDependentFlow_zero]

@[simp] theorem scaledFlowDiffeotopy_apply (Z : ℝ × E → E) (hZ : ContDiff ℝ ∞ Z)
    (hcompact : HasCompactSupport Z) (t : ℝ) (s : unitInterval) (x : E) :
    scaledFlowDiffeotopy Z hZ hcompact t (s, x) = flowDiffeomorph Z hZ hcompact ((s : ℝ) * t) x := rfl

@[simp] theorem scaledFlowDiffeotopy_final (Z : ℝ × E → E) (hZ : ContDiff ℝ ∞ Z)
    (hcompact : HasCompactSupport Z) (t : ℝ) (x : E) :
    (scaledFlowDiffeotopy Z hZ hcompact t).final x = flowDiffeomorph Z hZ hcompact t x := by
  simp [TauCeti.Diffeotopy.final_apply]

/-- The same compact spatial support works for every endpoint path, including
negative real endpoint times. -/
theorem scaledFlowDiffeotopy_eq_self (Z : ℝ × E → E) (hZ : ContDiff ℝ ∞ Z)
    (hcompact : HasCompactSupport Z) (t : ℝ) (s : unitInterval) {x : E}
    (hx : x ∉ normedTimeFlowSupport Z) : scaledFlowDiffeotopy Z hZ hcompact t (s, x) = x :=
  normedTimeDependentFlow_eq_self Z hZ hcompact hx ((s : ℝ) * t)

/-- Local uniqueness on one closed interval with zero in its interior proves
agreement on both time sides with the one actual all-real flow. -/
theorem normedFlow_eq_solution_on_interval (Z : ℝ × E → E) (hZ : ContDiff ℝ ∞ Z)
    (hcompact : HasCompactSupport Z) {a b : ℝ} (hzero : (0 : ℝ) ∈ Ioo a b)
    {γ : ℝ → E} (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (Z (t, γ t)) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    normedTimeDependentFlow Z hZ hcompact t (γ 0) = γ t := by
  obtain ⟨C, hC⟩ := hZ.lipschitzWith_of_hasCompactSupport hcompact (by simp)
  have hs : ∀ s, LipschitzWith C (fun x : E => Z (s, x)) := by
    intro s
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa using hC.dist_le_mul (s, x) (s, y)
  have hf : ContinuousOn (fun s => normedTimeDependentFlow Z hZ hcompact s (γ 0)) (Icc a b) :=
    fun s _ => (normedTimeDependentFlow_hasDerivAt Z hZ hcompact (γ 0) s).continuousAt.continuousWithinAt
  have hg : ContinuousOn γ (Icc a b) :=
    fun s hs => (hγ s hs).continuousAt.continuousWithinAt
  have he := ODE_solution_unique_of_mem_Icc (v := fun s x => Z (s, x))
    (s := fun _ => (univ : Set E))
    (fun s _ => (hs s).lipschitzOnWith) hzero hf
    (fun s _ => normedTimeDependentFlow_hasDerivAt Z hZ hcompact (γ 0) s)
    (fun _ _ => mem_univ _) hg
    (fun s hs => hγ s ⟨hs.1.le, hs.2.le⟩)
    (fun _ _ => mem_univ _) (normedTimeDependentFlow_zero Z hZ hcompact (γ 0))
  exact he ht

/-- One actual compact spacetime track inside the local chart and spatial U
has an actually constructed globally smooth compactly supported Eulerian field. -/
theorem exists_uniform_local_velocity
    (A : OpenPartialHomeomorph (ℝ × E) (ℝ × E))
    (hA : ContDiffOn ℝ ∞ A A.source) (hAi : ContDiffOn ℝ ∞ A.symm A.target)
    (htime : ∀ y ∈ A.source, (A y).1 = y.1)
    (hsource0 : (0, 0) ∈ A.source) (hA0 : A (0, 0) = (0, 0))
    (U : Set E) (hU : IsOpen U) (hU0 : (0 : E) ∈ U) :
    ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ ∃ Z : ℝ × E → E,
      ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧ tsupport Z ⊆ A.target ∩ (univ ×ˢ U) ∧
      (∀ t ∈ Icc (-ε) ε, ∀ x, ‖x‖ ≤ r → (t, x) ∈ A.source) ∧
      (∀ x, ‖x‖ ≤ r → ∀ t ∈ Icc (-ε) ε,
        HasDerivAt (fun s => (A (s, x)).2) (Z (t, (A (t, x)).2)) t) := by
  have hAc : ContinuousAt A (0, 0) :=
    ((hA (0, 0) hsource0).contDiffAt (A.open_source.mem_nhds hsource0)).continuousAt
  have hUimage : (A (0, 0)).2 ∈ U := by simpa only [hA0] using hU0
  have hnear : A.source ∩ {p : ℝ × E | (A p).2 ∈ U} ∈ 𝓝 ((0, 0) : ℝ × E) :=
    inter_mem (A.open_source.mem_nhds hsource0)
      ((continuous_snd.continuousAt.comp hAc).preimage_mem_nhds (hU.mem_nhds hUimage))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let ε : ℝ := δ / 2
  let r : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hr : 0 < r := half_pos hδ
  let B : Set (ℝ × E) := Icc (-ε) ε ×ˢ Metric.closedBall (0 : E) r
  have hBcompact : IsCompact B := isCompact_Icc.prod (isCompact_closedBall 0 r)
  have hB : ∀ p ∈ B, p ∈ A.source ∧ (A p).2 ∈ U := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    apply hball
    change dist (t, x) ((0, 0) : ℝ × E) < δ
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs, max_lt_iff]
    have htx : |t| ≤ ε := abs_le.mpr ht
    have hxx : ‖x‖ ≤ r := by simpa using hx
    constructor <;> dsimp [ε, r] at * <;> linarith
  let C : Set (ℝ × E) := A '' B
  have hC : IsCompact C := hBcompact.image_of_continuousOn (hA.continuousOn.mono (fun p hp => (hB p hp).1))
  have hCT : C ⊆ A.target ∩ (univ ×ˢ U) := by
    rintro y ⟨p, hp, rfl⟩
    exact ⟨A.map_source (hB p hp).1, mem_univ _, (hB p hp).2⟩
  have hTopen : IsOpen (A.target ∩ (univ ×ˢ U)) := A.open_target.inter (isOpen_univ.prod hU)
  obtain ⟨Z, hZ, hZc, hZsupp, hZeq⟩ := exists_compactlySupported_local_extension
    hTopen hC hCT (localVelocity A)
      ((localVelocity_contDiffOn A hA hAi).mono inter_subset_left)
  have hsourceBox : ∀ t ∈ Icc (-ε) ε, ∀ x, ‖x‖ ≤ r → (t, x) ∈ A.source := by
    intro t ht x hx
    exact (hB (t, x) ⟨ht, by simpa using hx⟩).1
  refine ⟨ε, r, hε, hr, Z, hZ, hZc, hZsupp, hsourceBox, ?_⟩
  intro x hx t ht
  have htx : (t, x) ∈ B := ⟨ht, by simpa using hx⟩
  have hsource : (t, x) ∈ A.source := (hB (t, x) htx).1
  have hpair : (t, (A (t, x)).2) = A (t, x) := Prod.ext (htime (t, x) hsource).symm rfl
  have htrack : A (t, x) ∈ C := ⟨(t, x), htx, rfl⟩
  rw [hpair, hZeq htrack]
  exact localVelocity_hasDerivAt A hA hsource

/-- A single actual all-real ambient family extends the original local motion
on a uniform source/time box. Its actual inverse is jointly smooth; one compact
support stays inside U; every real-time endpoint has an actual diffeotopy. -/
theorem exists_uniform_parametric_local_motion
    (A : OpenPartialHomeomorph (ℝ × E) (ℝ × E))
    (hA : ContDiffOn ℝ ∞ A A.source) (hAi : ContDiffOn ℝ ∞ A.symm A.target)
    (htime : ∀ y ∈ A.source, (A y).1 = y.1)
    (hsource0 : (0, 0) ∈ A.source) (hA0 : A (0, 0) = (0, 0))
    (U : Set E) (hU : IsOpen U) (hU0 : (0 : E) ∈ U) :
    ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ ∃ (ρ : ℝ → E ≃ₘ[ℝ] E) (L : Set E),
      IsCompact L ∧ L ⊆ U ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => ρ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => (ρ p.1).symm p.2) ∧
      (∀ x, ρ 0 x = x) ∧ (∀ t x, x ∉ L → ρ t x = x) ∧
      (∀ t, |t| < ε → ∀ x, ‖x‖ ≤ r → (t, x) ∈ A.source ∧
        ρ t (A (0, x)).2 = (A (t, x)).2) ∧
      (∀ t, ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, E) ∞ E,
        (∀ s : unitInterval, ∀ x, x ∉ L → Φ (s, x) = x) ∧ ∀ x, Φ.final x = ρ t x) := by
  obtain ⟨ε, r, hε, hr, Z, hZ, hZc, hZsupp, hsourceBox, htrajectory⟩ :=
    exists_uniform_local_velocity A hA hAi htime hsource0 hA0 U hU hU0
  let ρ := flowDiffeomorph Z hZ hZc
  let L := normedTimeFlowSupport Z
  have hL : IsCompact L := normedTimeFlowSupport_isCompact Z hZc
  have hLU : L ⊆ U := by
    rintro x ⟨p, hp, rfl⟩
    exact (hZsupp hp).2.2
  refine ⟨ε, r, hε, hr, ρ, L, hL, hLU,
    flowDiffeomorph_contDiff Z hZ hZc, flowDiffeomorph_inverse_contDiff Z hZ hZc,
    normedTimeDependentFlow_zero Z hZ hZc, ?_, ?_, ?_⟩
  · intro t x hx
    exact normedTimeDependentFlow_eq_self Z hZ hZc hx t
  · intro t ht x hx
    refine ⟨hsourceBox t ⟨(abs_lt.mp ht).1.le, (abs_lt.mp ht).2.le⟩ x hx, ?_⟩
    exact normedFlow_eq_solution_on_interval Z hZ hZc
      (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨neg_lt_zero.mpr hε, hε⟩)
      (htrajectory x hx) ⟨(abs_lt.mp ht).1.le, (abs_lt.mp ht).2.le⟩
  · intro t
    exact ⟨scaledFlowDiffeotopy Z hZ hZc t,
      fun s x hx => scaledFlowDiffeotopy_eq_self Z hZ hZc t s hx,
      scaledFlowDiffeotopy_final Z hZ hZc t⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.ParametricLocalMotion
