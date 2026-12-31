import KnotHolonomy.Unknotting.DiagramEquivalence.NormedTimeDependentFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extend a smooth local motion along a compact track

A time-preserving smooth open partial homeomorphism supplies its actual
Eulerian velocity on its open target. A smooth cutoff, supported inside
that target and equal to one along the compact track, gives a globally
smooth compactly supported field. Its genuine flow agrees with the local
motion by ODE uniqueness on the unit interval.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence.LocalMotionExtension

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Cut off a smooth local map without assuming any ambient extension. -/
theorem exists_compactlySupported_local_extension {U C : Set E}
    (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    (f : E → V) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : E → V, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ U ∧ EqOn g f C := by
  obtain ⟨L, hL, hLclosed, hCL, hLU⟩ := exists_compact_closed_between hC hU hCU
  obtain ⟨ψ, hψone, hψzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, E)) hC.isClosed hCL
      (n := (⊤ : ℕ∞))
  have hψsupp : support (ψ : E → ℝ) ⊆ L := by
    intro x hx
    by_contra hxL
    exact hx (hψzero x hxL)
  have hψtsupp : tsupport (ψ : E → ℝ) ⊆ L :=
    closure_minimal hψsupp hLclosed
  let g : E → V := fun x => ψ x • f x
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport (ψ : E → ℝ)
    · exact ψ.contMDiff.contDiff.contDiffAt.smul
        ((hf x (hLU (hψtsupp hx))).contDiffAt (hU.mem_nhds (hLU (hψtsupp hx))))
    · have hz : (ψ : E → ℝ) =ᶠ[𝓝 x] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hx
      have hgeq : g =ᶠ[𝓝 x] (fun _ => (0 : V)) := by
        filter_upwards [hz] with y hy
        simp only [g, hy, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hgeq
  have hgsupp : support g ⊆ L := by
    intro x hx
    by_contra hxL
    exact hx (by simp [g, hψzero x hxL])
  refine ⟨g, hg, HasCompactSupport.of_support_subset_isCompact hL hgsupp,
    (closure_minimal hgsupp hLclosed).trans hLU, ?_⟩
  intro x hx
  have hψ : ψ x = 1 := hψone.self_of_nhdsSet x hx
  simp [g, hψ]

/-- The actual velocity field obtained from the local motion and its actual inverse. -/
def localVelocity (A : OpenPartialHomeomorph (ℝ × E) (ℝ × E)) (y : ℝ × E) : E :=
  (fderiv ℝ A (A.symm y) (1, 0)).2

omit [FiniteDimensional ℝ E] in
/-- The Eulerian velocity is smooth on the local motion's open target. -/
theorem localVelocity_contDiffOn (A : OpenPartialHomeomorph (ℝ × E) (ℝ × E))
    (hA : ContDiffOn ℝ ∞ A A.source) (hAi : ContDiffOn ℝ ∞ A.symm A.target) :
    ContDiffOn ℝ ∞ (localVelocity A) A.target := by
  have hd := hA.fderiv_of_isOpen A.open_source (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  exact ((hd.comp hAi (fun y hy => A.map_target hy)).clm_apply contDiffOn_const).snd

omit [FiniteDimensional ℝ E] in
/-- On the source track the Eulerian velocity is the genuine time derivative. -/
theorem localVelocity_hasDerivAt (A : OpenPartialHomeomorph (ℝ × E) (ℝ × E))
    (hA : ContDiffOn ℝ ∞ A A.source) {t : ℝ} {x : E} (htx : (t, x) ∈ A.source) :
    HasDerivAt (fun s => (A (s, x)).2) (localVelocity A (A (t, x))) t := by
  have hdiff := ((hA (t, x) htx).contDiffAt (A.open_source.mem_nhds htx)).differentiableAt (by simp)
  have hd := hdiff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hds := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t hd
  simpa only [localVelocity, A.left_inv htx, Function.comp_def, id_eq, ContinuousLinearMap.coe_snd'] using hds

/-- The global compact-support flow agrees with any actual solution on the unit interval. -/
theorem normedFlow_eq_solution_Icc (Z : ℝ × E → E) (hZ : ContDiff ℝ ∞ Z)
    (hcompact : HasCompactSupport Z) {γ : ℝ → E}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (Z (t, γ t)) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    normedTimeDependentFlow Z hZ hcompact t (γ 0) = γ t := by
  obtain ⟨C, hC⟩ := hZ.lipschitzWith_of_hasCompactSupport hcompact (by simp)
  have hs : ∀ s, LipschitzWith C (fun x : E => Z (s, x)) := by
    intro s
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa using hC.dist_le_mul (s, x) (s, y)
  have hf : ContinuousOn (fun s => normedTimeDependentFlow Z hZ hcompact s (γ 0)) (Icc (0 : ℝ) 1) :=
    fun s _ => (normedTimeDependentFlow_hasDerivAt Z hZ hcompact (γ 0) s).continuousAt.continuousWithinAt
  have hg : ContinuousOn γ (Icc (0 : ℝ) 1) :=
    fun s hs => (hγ s hs).continuousAt.continuousWithinAt
  have he := ODE_solution_unique_of_mem_Icc_right (v := fun s x => Z (s, x))
    (s := fun _ => (univ : Set E))
    (fun s _ => (hs s).lipschitzOnWith) hf
    (fun s _ => (normedTimeDependentFlow_hasDerivAt Z hZ hcompact (γ 0) s).hasDerivWithinAt)
    (fun _ _ => mem_univ _) hg
    (fun s hs => (hγ s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (fun _ _ => mem_univ _) (normedTimeDependentFlow_zero Z hZ hcompact (γ 0))
  exact he ht

/-- The compact local track admits an actually constructed compactly supported ambient velocity. -/
theorem exists_localMotion_velocity
    (A : OpenPartialHomeomorph (ℝ × E) (ℝ × E))
    (hA : ContDiffOn ℝ ∞ A A.source) (hAi : ContDiffOn ℝ ∞ A.symm A.target)
    (htime : ∀ y ∈ A.source, (A y).1 = y.1)
    (K : Set E) (hK : IsCompact K) (hsource : Icc (0 : ℝ) 1 ×ˢ K ⊆ A.source) :
    ∃ Z : ℝ × E → E, ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧ tsupport Z ⊆ A.target ∧
      ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => (A (s, x)).2) (Z (t, (A (t, x)).2)) t := by
  let C := A '' (Icc (0 : ℝ) 1 ×ˢ K)
  have hC : IsCompact C :=
    (isCompact_Icc.prod hK).image_of_continuousOn (hA.continuousOn.mono hsource)
  have hCT : C ⊆ A.target := by
    rintro y ⟨z, hz, rfl⟩
    exact A.map_source (hsource hz)
  obtain ⟨Z, hZ, hZc, hZsupp, hZeq⟩ := exists_compactlySupported_local_extension
    A.open_target hC hCT (localVelocity A) (localVelocity_contDiffOn A hA hAi)
  refine ⟨Z, hZ, hZc, hZsupp, ?_⟩
  intro x hx t ht
  have htx : (t, x) ∈ A.source := hsource ⟨ht, hx⟩
  have hpair : (t, (A (t, x)).2) = A (t, x) :=
    Prod.ext (htime (t, x) htx).symm rfl
  have htrack : A (t, x) ∈ C := ⟨(t, x), ⟨ht, hx⟩, rfl⟩
  rw [hpair, hZeq htrack]
  exact localVelocity_hasDerivAt A hA htx

/-- Extend a genuine smooth local motion along a compact track to a compactly supported ambient
motion. The original time parameter is retained, and the initial local map need not be the identity. -/
theorem exists_localMotion_diffeotopy
    (A : OpenPartialHomeomorph (ℝ × E) (ℝ × E))
    (hA : ContDiffOn ℝ ∞ A A.source) (hAi : ContDiffOn ℝ ∞ A.symm A.target)
    (htime : ∀ y ∈ A.source, (A y).1 = y.1)
    (K : Set E) (hK : IsCompact K) (hsource : Icc (0 : ℝ) 1 ×ˢ K ⊆ A.source) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, E) ∞ E, ∃ L : Set E,
      IsCompact L ∧ (∀ t : unitInterval, ∀ y ∉ L, Φ (t, y) = y) ∧
      ∀ t : unitInterval, ∀ x ∈ K, Φ (t, (A (0, x)).2) = (A ((t : ℝ), x)).2 := by
  obtain ⟨Z, hZ, hZc, -, htrajectory⟩ := exists_localMotion_velocity A hA hAi htime K hK hsource
  refine ⟨normedTimeDependentFlowDiffeotopy Z hZ hZc, normedTimeFlowSupport Z,
    normedTimeFlowSupport_isCompact Z hZc, ?_, ?_⟩
  · intro t y hy
    exact normedTimeDependentFlow_eq_self Z hZ hZc hy (t : ℝ)
  · intro t x hx
    exact normedFlow_eq_solution_Icc Z hZ hZc (htrajectory x hx) t t.property

end KnotHolonomy.Unknotting.DiagramEquivalence.LocalMotionExtension



