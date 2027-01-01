import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09SupportColimit

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
open PD07Reentry1056

section RadialHull
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compact radial enlargement of a support, in the same chart. -/
def chartRadialHull (K : Set E) : Set E :=
  (fun z : ℝ × E => z.1 • z.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ insert 0 K)

theorem chartRadialHull_compact {K : Set E} (hK : IsCompact K) :
    IsCompact (chartRadialHull K) :=
  (isCompact_Icc.prod (hK.insert 0)).image (continuous_fst.smul continuous_snd)

theorem chartRadialHull_contains (K : Set E) : K ⊆ chartRadialHull K := by
  intro x hx
  exact ⟨(1, x), ⟨⟨by norm_num, le_rfl⟩, Set.mem_insert_of_mem _ hx⟩, one_smul _ _⟩

theorem chartRadialHull_zero (K : Set E) : (0 : E) ∈ chartRadialHull K := by
  exact ⟨(0, 0), ⟨⟨le_rfl, by norm_num⟩, Set.mem_insert _ _⟩, zero_smul _ _⟩

theorem chartRadialHull_star (K : Set E) : StarConvex ℝ 0 (chartRadialHull K) := by
  rintro x ⟨⟨t,y⟩, ⟨ht,hy⟩, rfl⟩ a b ha hb hab
  refine ⟨(b * t, y), ⟨⟨mul_nonneg hb ht.1, ?_⟩, hy⟩, ?_⟩
  · calc
      b * t ≤ 1 * t := mul_le_mul_of_nonneg_right (by linarith) ht.1
      _ ≤ 1 := by simpa using ht.2
  · simp [smul_smul]

theorem chartRadialHull_subset {K U : Set E}
    (hK : K ⊆ U) (h0 : (0 : E) ∈ U) (hU : StarConvex ℝ 0 U) :
    chartRadialHull K ⊆ U := by
  rintro _ ⟨⟨t,y⟩, ⟨ht,hy⟩, rfl⟩
  have hyU : y ∈ U := by
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact h0
    · exact hK hy
  have hh := hU hyU (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simpa using hh
end RadialHull

/-- Every original compact support in a global chart has a larger original
compact support whose coordinate image is star-convex about the chart origin.
No new underlying space or cohomology model is introduced. -/
theorem original_chart_cofinal_radial
    (X : TopCat.{0}) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph X E) (source : e.source = Set.univ)
    (origin : (0 : E) ∈ e.target) (target : StarConvex ℝ 0 e.target)
    (K : CompactSupportIndex X) :
    ∃ L : CompactSupportIndex X, K ≤ L ∧
      StarConvex ℝ 0 (e '' (L : Set X)) ∧ (L : Set X).Nonempty := by
  have ins : (K : Set X) ⊆ e.source := by rw [source]; exact Set.subset_univ _
  let H := chartRadialHull (e '' (K : Set X))
  have hH : IsCompact H := chartRadialHull_compact (K.property.image_of_continuousOn
    (e.continuousOn.mono ins))
  have Htarget : H ⊆ e.target := chartRadialHull_subset
    (by rintro _ ⟨x,hx,rfl⟩; exact e.map_source (ins hx)) origin target
  let L : CompactSupportIndex X :=
    ⟨e.symm '' H, hH.image_of_continuousOn (e.continuousOn_symm.mono Htarget)⟩
  have imageL : e '' (L : Set X) = H := by
    ext y
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      simpa only [e.right_inv (Htarget hz)] using hz
    · intro hy
      exact ⟨e.symm y, ⟨y,hy,rfl⟩, e.right_inv (Htarget hy)⟩
  refine ⟨L, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨e x, chartRadialHull_contains _ ⟨x,hx,rfl⟩, e.left_inv (ins hx)⟩
  · rw [imageL]
    exact chartRadialHull_star _
  · exact ⟨e.symm 0, ⟨0, chartRadialHull_zero _, rfl⟩⟩

/-- The original PD07 compact-support cohomology vanishes off degree four
on a rank-four oriented chart with star-convex coordinate target. -/
theorem original_chart_compactSupport_off_top
    (X : TopCat.{0}) [T2Space X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph X E) (source : e.source = Set.univ)
    (origin : (0 : E) ∈ e.target) (target : StarConvex ℝ 0 e.target)
    (dimension : Module.finrank ℝ E = 4) (q : ℕ) (off : q ≠ 4) :
    Subsingleton (compactSupportCohomology X DG01.coeff q) := by
  apply cofinal_homology_subsingleton X q
  intro K
  obtain ⟨L,larger,star,nonempty⟩ := original_chart_cofinal_radial X e source origin target K
  refine ⟨L, larger, ?_⟩
  exact original_chart_rational_all_off_top e
    (by rw [source]; exact Set.subset_univ _) L.property star nonempty dimension q off

#print axioms original_chart_cofinal_radial
#print axioms original_chart_compactSupport_off_top
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
