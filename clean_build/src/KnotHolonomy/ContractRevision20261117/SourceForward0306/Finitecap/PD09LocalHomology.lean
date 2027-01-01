import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
open PD04 GC01 DG01 DG01.RationalCap

/-- The original integral compact-support pair has no homology in degrees
at least two other than the native four-dimensional orientation degree. -/
theorem original_chart_integral_off_top
    {X E : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph X E) {K : Set X}
    (inside : K ⊆ e.source) (compact : IsCompact K)
    (star : StarConvex ℝ 0 (e '' K)) (nonempty : K.Nonempty)
    (dimension : Module.finrank ℝ E = 4)
    (k : ℕ) (lower : 2 ≤ k) (off : k ≠ 4) :
    Subsingleton (integralRelativeHomology k Kᶜ) := by
  let L := e '' K
  have cp : IsCompact L := compact.image_of_continuousOn (e.continuousOn.mono inside)
  have target : L ⊆ e.target := by
    rintro _ ⟨p,hp,rfl⟩
    exact e.map_source (inside hp)
  have back : e.symm '' L = K := by
    ext x
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      simpa [e.left_inv (inside hp)] using hp
    · intro hx
      exact ⟨e x,⟨x,hx,rfl⟩,e.left_inv (inside hx)⟩
  have origin : (0:E) ∈ L := star.mem (nonempty.image _)
  have chart : Nonempty ((integralRelativeHomology k Kᶜ) ≃ₗ[ℤ]
      integralRelativeHomology k Lᶜ) := by
    rw [← back]
    exact ⟨(integralRelativeHomologyOpenPartialHomeomorphIso k e L cp target).toLinearEquiv⟩
  obtain ⟨m,rfl⟩ : ∃ m,k=m+2 := ⟨k-2,by omega⟩
  letI := integralSphereHomology_subsingleton 3 (m+1) E dimension (by omega) (by omega)
  let T := integralSupportSphere m origin star cp
  letI : Subsingleton (integralRelativeHomology (m+2) Lᶜ) := T.injective.subsingleton
  exact chart.some.injective.subsingleton

/-- The same vanishing after the existing, literal integer-to-rational
relative chain comparison; the carrier is the original `qSubsetPair`. -/
theorem original_chart_rational_off_top
    {X E : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph X E) {K : Set X}
    (inside : K ⊆ e.source) (compact : IsCompact K)
    (star : StarConvex ℝ 0 (e '' K)) (nonempty : K.Nonempty)
    (dimension : Module.finrank ℝ E = 4)
    (k : ℕ) (lower : 2 ≤ k) (off : k ≠ 4) :
    Subsingleton (PD04.HQ k K) := by
  letI := original_chart_integral_off_top e inside compact star nonempty dimension k lower off
  exact qzero_of_positive_multiples
    (integerToRationalRelativeH Kᶜ k).hom.toAddMonoidHom
    (actual_relative_integer_to_rational Kᶜ k).1

/-- All degrees other than four vanish at the original local point, including
zero and one. The punctured-space and sphere maps are the native integral ones. -/
theorem original_four_point_off_top
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (dimension : Module.finrank ℝ E = 4) (k : ℕ) (off : k ≠ 4) :
    Subsingleton (integralLocalHomology k (0:E)) := by
  have dimrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, dimension]
    norm_num
  letI : PathConnectedSpace ({(0:E)}ᶜ : Set E) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_compl_singleton_of_one_lt_rank dimrank 0)
  rcases k with _|k
  · exact integralRelativeZero_subsingleton _
  rcases k with _|k
  · exact connected_relative_one_vanishes _
  let T := (integralRelativeConnectingEquivOfContractible (k+1) (by omega)
      ({(0:E)}ᶜ)).trans (integralPuncturedSpaceSphereHomologyEquiv E (k+1))
  letI := integralSphereHomology_subsingleton 3 (k+1) E dimension (by omega) (by omega)
  exact T.injective.subsingleton

/-- Full off-top integral computation on the same nonempty native compact
star support. No cohomology, duality, or independently chosen generator is assumed. -/
theorem original_chart_integral_all_off_top
    {X E : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph X E) {K : Set X}
    (inside : K ⊆ e.source) (compact : IsCompact K)
    (star : StarConvex ℝ 0 (e '' K)) (nonempty : K.Nonempty)
    (dimension : Module.finrank ℝ E = 4) (k : ℕ) (off : k ≠ 4) :
    Subsingleton (integralRelativeHomology k Kᶜ) := by
  let L := e '' K
  have cp : IsCompact L := compact.image_of_continuousOn (e.continuousOn.mono inside)
  have target : L ⊆ e.target := by
    rintro _ ⟨p,hp,rfl⟩
    exact e.map_source (inside hp)
  have back : e.symm '' L = K := by
    ext x
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      simpa [e.left_inv (inside hp)] using hp
    · intro hx
      exact ⟨e x,⟨x,hx,rfl⟩,e.left_inv (inside hx)⟩
  have origin : (0:E) ∈ L := star.mem (nonempty.image _)
  have chart : Nonempty ((integralRelativeHomology k Kᶜ) ≃ₗ[ℤ]
      integralRelativeHomology k Lᶜ) := by
    rw [← back]
    exact ⟨(integralRelativeHomologyOpenPartialHomeomorphIso k e L cp target).toLinearEquiv⟩
  letI := original_four_point_off_top dimension k off
  let T := (integralBoundedStarConvexLocalHomologyIso k origin star cp.isBounded).toLinearEquiv
  letI : Subsingleton (integralRelativeHomology k Lᶜ) := T.injective.subsingleton
  exact chart.some.injective.subsingleton

theorem original_chart_rational_all_off_top
    {X E : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph X E) {K : Set X}
    (inside : K ⊆ e.source) (compact : IsCompact K)
    (star : StarConvex ℝ 0 (e '' K)) (nonempty : K.Nonempty)
    (dimension : Module.finrank ℝ E = 4) (k : ℕ) (off : k ≠ 4) :
    Subsingleton (PD04.HQ k K) := by
  letI := original_chart_integral_all_off_top e inside compact star nonempty dimension k off
  exact qzero_of_positive_multiples
    (integerToRationalRelativeH Kᶜ k).hom.toAddMonoidHom
    (actual_relative_integer_to_rational Kᶜ k).1

#print axioms original_four_point_off_top
#print axioms original_chart_integral_all_off_top
#print axioms original_chart_rational_all_off_top

#print axioms original_chart_integral_off_top
#print axioms original_chart_rational_off_top
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
