import KnotHolonomy.Unknotting.DiagramEquivalence.ParametricLocalMotion

/-!
# One actual supported motion along a compact interval track

A single compact Eulerian velocity extension supplies an actual all-real
joint ambient flow and inverse. Closed interval tracking includes both time
sides and all points of the prescribed compact source set.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CompactParametricMotion
open LocalMotionExtension ParametricLocalMotion
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Extend one actual compact local track on a whole closed time interval.
The resulting family and its inverse are actual joint smooth maps, with one
compact spatial support and actual diffeotopies at every real endpoint. -/
theorem exists_compact_interval_motion
    (A : OpenPartialHomeomorph (ℝ × E) (ℝ × E))
    (hA : ContDiffOn ℝ ∞ A A.source) (hAi : ContDiffOn ℝ ∞ A.symm A.target)
    (htime : ∀ y ∈ A.source, (A y).1 = y.1)
    (a b : ℝ) (hzero : (0 : ℝ) ∈ Ioo a b)
    (K : Set E) (hK : IsCompact K) (hsource : Icc a b ×ˢ K ⊆ A.source)
    (U : Set E) (hU : IsOpen U) (htrack : ∀ p ∈ Icc a b ×ˢ K, (A p).2 ∈ U) :
    ∃ (ρ : ℝ → E ≃ₘ[ℝ] E) (L : Set E),
      IsCompact L ∧ L ⊆ U ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => ρ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => (ρ p.1).symm p.2) ∧
      (∀ x, ρ 0 x = x) ∧ (∀ t x, x ∉ L → ρ t x = x) ∧
      (∀ t ∈ Icc a b, ∀ x ∈ K, ρ t (A (0,x)).2 = (A (t,x)).2) ∧
      ∀ t, ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, E) ∞ E,
        (∀ s : unitInterval, ∀ x, x ∉ L → Φ (s,x) = x) ∧ ∀ x, Φ.final x = ρ t x := by
  let C : Set (ℝ × E) := A '' (Icc a b ×ˢ K)
  have hC : IsCompact C := (isCompact_Icc.prod hK).image_of_continuousOn
    (hA.continuousOn.mono hsource)
  have hCT : C ⊆ A.target ∩ (univ ×ˢ U) := by
    rintro y ⟨p,hp,rfl⟩
    exact ⟨A.map_source (hsource hp),mem_univ _,htrack p hp⟩
  have hT : IsOpen (A.target ∩ (univ ×ˢ U)) := A.open_target.inter (isOpen_univ.prod hU)
  obtain ⟨Z,hZ,hZc,hZsupp,hZeq⟩ := exists_compactlySupported_local_extension hT hC hCT
    (localVelocity A) ((localVelocity_contDiffOn A hA hAi).mono inter_subset_left)
  have htrajectory : ∀ x ∈ K, ∀ t ∈ Icc a b,
      HasDerivAt (fun s => (A (s,x)).2) (Z (t,(A (t,x)).2)) t := by
    intro x hx t ht
    have htx : (t,x) ∈ A.source := hsource ⟨ht,hx⟩
    have hpair : (t,(A (t,x)).2) = A (t,x) := Prod.ext (htime (t,x) htx).symm rfl
    have hm : A (t,x) ∈ C := ⟨(t,x),⟨ht,hx⟩,rfl⟩
    rw [hpair,hZeq hm]
    exact localVelocity_hasDerivAt A hA htx
  let ρ := flowDiffeomorph Z hZ hZc
  let L := normedTimeFlowSupport Z
  have hLU : L ⊆ U := by
    rintro x ⟨p,hp,rfl⟩
    exact (hZsupp hp).2.2
  refine ⟨ρ,L,normedTimeFlowSupport_isCompact Z hZc,hLU,
    flowDiffeomorph_contDiff Z hZ hZc,flowDiffeomorph_inverse_contDiff Z hZ hZc,
    normedTimeDependentFlow_zero Z hZ hZc,?_,?_,?_⟩
  · intro t x hx
    exact normedTimeDependentFlow_eq_self Z hZ hZc hx t
  · intro t ht x hx
    exact normedFlow_eq_solution_on_interval Z hZ hZc hzero (htrajectory x hx) ht
  · intro t
    exact ⟨scaledFlowDiffeotopy Z hZ hZc t,
      fun s x hx => scaledFlowDiffeotopy_eq_self Z hZ hZc t s hx,
      scaledFlowDiffeotopy_final Z hZ hZc t⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.CompactParametricMotion
