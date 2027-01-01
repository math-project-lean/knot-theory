import P032TE01LocalHomology
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09ChartTopCap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09Empty

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Manifold DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE01
open PD04 PD07Reentry1056 PD08Reentry1057 PD03Reentry1024 DG01 DG01.RationalCap PD09

theorem original_chart_compactSupport_off_top
    (X : TopCat.{0}) [T2Space X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph X E) (source : e.source = Set.univ)
    (origin : (0 : E) ∈ e.target) (target : StarConvex ℝ 0 e.target)
    (dimension : Module.finrank ℝ E = 2) (q : ℕ) (off : q ≠ 2) :
    Subsingleton (compactSupportCohomology X DG01.coeff q) := by
  apply cofinal_homology_subsingleton X q
  intro K
  obtain ⟨L,larger,star,nonempty⟩ := original_chart_cofinal_radial X e source origin target K
  refine ⟨L, larger, ?_⟩
  exact original_chart_rational_all_off_top e
    (by rw [source]; exact Set.subset_univ _) L.property star nonempty dimension q off


theorem original_chart_cofinal_top_lines
    (X : TopCat.{0}) [T2Space X] (e : OpenPartialHomeomorph X (V 2))
    (source : e.source = Set.univ) (origin : (0 : V 2) ∈ e.target)
    (target : StarConvex ℝ 0 e.target) (K : CompactSupportIndex X) :
    ∃ L : CompactSupportIndex X, K ≤ L ∧
      Nonempty (SupportStage X coeff 2 L ≃ₗ[ℚ] ℚ) := by
  obtain ⟨L,larger,star,nonempty⟩ := original_chart_cofinal_radial X e source origin target K
  obtain ⟨_,_,_,z,_,_,G,_⟩ := PD04.actual.positive2 e (L : Set X) L.property
    (by rw [source]; exact Set.subset_univ _) star nonempty
  exact ⟨L, larger, ⟨((actualSupportStageUCT X 2 L).trans
    (LinearEquiv.congrLeft ℚ ℚ G)).trans (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ)⟩⟩


theorem original_local_top_cap_unit (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (v : (awQChains Y).homology 2)
    (K : CompactSupportIndex Y) (inside : (K : Set Y) ⊆ U)
    (nonzero : (PD06.absoluteRestriction Y 2 (K : Set Y)).hom v ≠ 0) :
    ∃ u : compactSupportCohomology (TopCat.of U) coeff 2,
      (rationalH0Count (TopCat.of U)).hom
        (actualLocalGradedCompactCap Y U hU 2 0 v u) = ⟨1⟩ := by
  let R := relQ (subsetPair Y (K : Set Y)ᶜ)
  let P := (TopPair.toSSetPair.obj (subsetPair Y (K : Set Y)ᶜ)).chainComplexπ coeff
  have hn : (HomologicalComplex.homologyMap P 2).hom v ≠ 0 := by
    rw [original_absoluteRestriction_projection] at nonzero
    exact nonzero
  obtain ⟨a,ha,hvalue⟩ := original_cocycle_detects_homology R 2
    ((HomologicalComplex.homologyMap P 2).hom v) hn
  have closed : R.d 3 2 ≫ a = 0 := by
    have ht := ha
    change R.d ((ComplexShape.down ℕ).prev 2) 2 ≫ a = 0 at ht
    rw [(ComplexShape.down ℕ).prev_eq'
      (show (ComplexShape.down ℕ).Rel 3 2 from rfl)] at ht
    exact ht
  let A : AmbientSupportIndex Y U := ⟨K,inside⟩
  let c : AmbientDiagramStage Y U 2 A := actualCoclass Y (K : Set Y)ᶜ 2 a closed
  let u := (intrinsicAmbientDiagramEquiv Y U hU 2).symm (ambientDiagramOf Y U 2 A c)
  have read := actual_local_graded_cap_ambient_generator Y U hU 2 0 v A c
  change actualLocalGradedCompactCap Y U hU 2 0 v u =
    (actualLocalGradedSupportClass Y (K : Set Y) U K.property.isClosed hU inside 2 0
      (actualCoclass Y (K : Set Y)ᶜ 2 a closed)).hom v at read
  rw [actual_local_graded_class_representative] at read
  refine ⟨u, ?_⟩
  rw [read]
  exact (ConcreteCategory.congr_hom
    (original_absolute_top_homology_count Y (K : Set Y) U K.property.isClosed hU inside 2 a closed) v).trans hvalue

/-- The actual top cap is bijective on an original native star chart.
Only the local nonzero orientation restriction is needed here; the
physical specialization below supplies it from the accepted PD06 class. -/
theorem original_chart_top_cap_bijective (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (e : OpenPartialHomeomorph U (V 2))
    (source : e.source = Set.univ) (origin : (0 : V 2) ∈ e.target)
    (target : StarConvex ℝ 0 e.target) (v : (awQChains Y).homology 2)
    (positive : ∀ p : Y, (PD06.absoluteRestriction Y 2 ({p} : Set Y)).hom v ≠ 0) :
    Function.Bijective (actualLocalGradedCompactCap Y U hU 2 0 v) := by
  let p : U := e.symm 0
  let K : CompactSupportIndex Y := ⟨{p.val}, isCompact_singleton⟩
  have inside : (K : Set Y) ⊆ U := Set.singleton_subset_iff.mpr p.property
  obtain ⟨u,hu⟩ := original_local_top_cap_unit Y U hU v K inside (positive p.val)
  let f : compactSupportCohomology (TopCat.of U) coeff 2 →ₗ[ℚ] ℚ :=
    rationalCoefficientEquiv.toLinearMap.comp ((rationalH0Count (TopCat.of U)).hom.comp
      (actualLocalGradedCompactCap Y U hU 2 0 v))
  have fu : f u = 1 := by
    change rationalCoefficientEquiv ((rationalH0Count (TopCat.of U)).hom
      (actualLocalGradedCompactCap Y U hU 2 0 v u)) = 1
    rw [hu]
    rfl
  have fbij := cofinal_lines_scalar_bijective (TopCat.of U) 2
    (original_chart_cofinal_top_lines (TopCat.of U) e source origin target) f u
    (by rw [fu]; norm_num)
  have countinj : Function.Injective (rationalH0Count (TopCat.of U)).hom :=
    (original_chart_H0_equiv (TopCat.of U) e source target).injective
  constructor
  · intro a b hab
    apply fbij.1
    exact congrArg (fun z => rationalCoefficientEquiv ((rationalH0Count (TopCat.of U)).hom z)) hab
  · intro z
    obtain ⟨a,ha⟩ := fbij.2 (rationalCoefficientEquiv ((rationalH0Count (TopCat.of U)).hom z))
    refine ⟨a, ?_⟩
    apply countinj
    apply rationalCoefficientEquiv.injective
    exact ha


/-- The actual cap is an isomorphism in the two off-top surface degrees. -/
theorem original_actual_cap_off_top_bijective
    (Y : TopCat.{0}) [T2Space Y] (U : Set Y) (hU : IsOpen U)
    (e : OpenPartialHomeomorph U (V 2)) (source : e.source = univ)
    (origin : (0 : V 2) ∈ e.target) (target : StarConvex ℝ 0 e.target)
    (p q : ℕ) (hp : p ≠ 2) (hq : q ≠ 0)
    (v : (awQChains Y).homology (p+q)) :
    Function.Bijective (actualLocalGradedCompactCap Y U hU p q v) := by
  letI := original_chart_compactSupport_off_top (TopCat.of U) e source origin target
    (by simp [V]) p hp
  letI := PD09.original_chart_homology_off_zero (TopCat.of U) e source origin target q hq
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun z => ⟨0,Subsingleton.elim _ z⟩⟩

/-- Every positive point mark is the rationalization of the literal plane cube. -/
theorem original_two_point_orientation_ne_zero
    {X : Type} [TopologicalSpace X] [T2Space X]
    (a : X → OpenPartialHomeomorph X (V 2)) (ac : ∀ p, p ∈ (a p).source) (p : X) :
    PD05.trueTwoPointOrientation a ac p ≠ 0 := by
  let A := PD05.actualPhysicalChartNormalizingIso 2 (a p) p (ac p)
  intro hz
  have hq : (integerToRationalRelativeH ({p}ᶜ) 2).hom
      (A.inv.hom literalPlaneTwo) = 0 := hz
  obtain ⟨m,hm,hv⟩ := (actual_relative_integer_to_rational ({p}ᶜ) 2).2 _ hq
  have hh := congrArg (fun z => orientedPlaneClock (A.hom.hom z)) hv
  simp only [map_nsmul, map_zero] at hh
  have hi : A.hom.hom (A.inv.hom literalPlaneTwo) = literalPlaneTwo :=
    ConcreteCategory.congr_hom A.inv_hom_id literalPlaneTwo
  rw [hi,literal_plane_cube_positive] at hh
  have hm0 : (m : ℤ) = 0 := by simpa only [nsmul_eq_mul, mul_one] using hh
  omega

/-- The normalized actual top cap produces the positive point, not just a nonzero scalar. -/
theorem original_local_top_cap_positive_point
    (Y : TopCat.{0}) [T2Space Y] (U : Set Y) (hU : IsOpen U)
    (e : OpenPartialHomeomorph U (V 2)) (source : e.source = univ)
    (origin : (0 : V 2) ∈ e.target) (target : StarConvex ℝ 0 e.target)
    (v : (awQChains Y).homology 2)
    (positive : ∀ p : Y, (PD06.absoluteRestriction Y 2 ({p} : Set Y)).hom v ≠ 0) :
    ∃ a : OpenCompactH Y U 2,
      actualLocalGradedCompactCap Y U hU 2 0 v a =
        pointH0Class (TopCat.of U) ((includePoint (TopCat.of U) (e.symm 0)).hom ⟨1⟩) := by
  let p : U := e.symm 0
  let K : CompactSupportIndex Y := ⟨{p.val},isCompact_singleton⟩
  obtain ⟨a,ha⟩ := original_local_top_cap_unit Y U hU v K
    (singleton_subset_iff.mpr p.property) (positive p.val)
  refine ⟨a,?_⟩
  apply (PD09.original_chart_H0_equiv (TopCat.of U) e source target).injective
  exact ha.trans (original_point_count_include (TopCat.of U) p ⟨1⟩).symm

#print axioms original_chart_compactSupport_off_top
#print axioms original_chart_top_cap_bijective
#print axioms original_actual_cap_off_top_bijective
#print axioms original_two_point_orientation_ne_zero
#print axioms original_local_top_cap_positive_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE01
