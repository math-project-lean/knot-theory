import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09ChartTop
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09CocycleDetector
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09LocalCapCount
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09PhysicalPositivity

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
open PD04 PD07Reentry1056 PD08Reentry1057 PD03Reentry1024 DG01 DG01.RationalCap

/-- A nonzero restriction of the original fundamental class produces a
unit for the actual local top cap. The proof constructs an actual closed
cochain on the exact original relative chain complex, then applies PD08's
literal compact representative and its small-chain cap readback. -/
theorem original_local_top_cap_unit (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (v : (awQChains Y).homology 4)
    (K : CompactSupportIndex Y) (inside : (K : Set Y) ⊆ U)
    (nonzero : (PD06.absoluteRestriction Y 4 (K : Set Y)).hom v ≠ 0) :
    ∃ u : compactSupportCohomology (TopCat.of U) coeff 4,
      (rationalH0Count (TopCat.of U)).hom
        (actualLocalGradedCompactCap Y U hU 4 0 v u) = ⟨1⟩ := by
  let R := relQ (subsetPair Y (K : Set Y)ᶜ)
  let P := (TopPair.toSSetPair.obj (subsetPair Y (K : Set Y)ᶜ)).chainComplexπ coeff
  have hn : (HomologicalComplex.homologyMap P 4).hom v ≠ 0 := by
    rw [original_absoluteRestriction_projection] at nonzero
    exact nonzero
  obtain ⟨a,ha,hvalue⟩ := original_cocycle_detects_homology R 4
    ((HomologicalComplex.homologyMap P 4).hom v) hn
  have closed : R.d 5 4 ≫ a = 0 := by
    have ht := ha
    change R.d ((ComplexShape.down ℕ).prev 4) 4 ≫ a = 0 at ht
    rw [(ComplexShape.down ℕ).prev_eq'
      (show (ComplexShape.down ℕ).Rel 5 4 from rfl)] at ht
    exact ht
  let A : AmbientSupportIndex Y U := ⟨K,inside⟩
  let c : AmbientDiagramStage Y U 4 A := actualCoclass Y (K : Set Y)ᶜ 4 a closed
  let u := (intrinsicAmbientDiagramEquiv Y U hU 4).symm (ambientDiagramOf Y U 4 A c)
  have read := actual_local_graded_cap_ambient_generator Y U hU 4 0 v A c
  change actualLocalGradedCompactCap Y U hU 4 0 v u =
    (actualLocalGradedSupportClass Y (K : Set Y) U K.property.isClosed hU inside 4 0
      (actualCoclass Y (K : Set Y)ᶜ 4 a closed)).hom v at read
  rw [actual_local_graded_class_representative] at read
  refine ⟨u, ?_⟩
  rw [read]
  exact (ConcreteCategory.congr_hom
    (original_absolute_top_homology_count Y (K : Set Y) U K.property.isClosed hU inside 4 a closed) v).trans hvalue

/-- The actual top cap is bijective on an original native star chart.
Only the local nonzero orientation restriction is needed here; the
physical specialization below supplies it from the accepted PD06 class. -/
theorem original_chart_top_cap_bijective (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (e : OpenPartialHomeomorph U (V 4))
    (source : e.source = Set.univ) (origin : (0 : V 4) ∈ e.target)
    (target : StarConvex ℝ 0 e.target) (v : (awQChains Y).homology 4)
    (positive : ∀ p : Y, (PD06.absoluteRestriction Y 4 ({p} : Set Y)).hom v ≠ 0) :
    Function.Bijective (actualLocalGradedCompactCap Y U hU 4 0 v) := by
  let p : U := e.symm 0
  let K : CompactSupportIndex Y := ⟨{p.val}, isCompact_singleton⟩
  have inside : (K : Set Y) ⊆ U := Set.singleton_subset_iff.mpr p.property
  obtain ⟨u,hu⟩ := original_local_top_cap_unit Y U hU v K inside (positive p.val)
  let f : compactSupportCohomology (TopCat.of U) coeff 4 →ₗ[ℚ] ℚ :=
    rationalCoefficientEquiv.toLinearMap.comp ((rationalH0Count (TopCat.of U)).hom.comp
      (actualLocalGradedCompactCap Y U hU 4 0 v))
  have fu : f u = 1 := by
    change rationalCoefficientEquiv ((rationalH0Count (TopCat.of U)).hom
      (actualLocalGradedCompactCap Y U hU 4 0 v u)) = 1
    rw [hu]
    rfl
  have fbij := cofinal_lines_scalar_bijective (TopCat.of U) 4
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

def original_chart_D4 (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (e : OpenPartialHomeomorph U (V 4))
    (source : e.source = Set.univ) (origin : (0 : V 4) ∈ e.target)
    (target : StarConvex ℝ 0 e.target) (v : (awQChains Y).homology 4)
    (positive : ∀ p : Y, (PD06.absoluteRestriction Y 4 ({p} : Set Y)).hom v ≠ 0) :
    compactSupportCohomology (TopCat.of U) coeff 4 ≃ₗ[ℚ]
      (awQChains (TopCat.of U)).homology 0 :=
  LinearEquiv.ofBijective (actualLocalGradedCompactCap Y U hU 4 0 v)
    (original_chart_top_cap_bijective Y U hU e source origin target v positive)

section Physical
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The physical specialization has no orientation, duality, or nonzero
premise: every point restriction is proved nonzero from PD06.actual. -/
theorem original_physical_chart_top_cap_bijective
    (U : Set (doubleTop x d n hn)) (hU : IsOpen U)
    (e : OpenPartialHomeomorph U (V 4)) (source : e.source = Set.univ)
    (origin : (0 : V 4) ∈ e.target) (target : StarConvex ℝ 0 e.target) :
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    Function.Bijective (actualLocalGradedCompactCap (doubleTop x d n hn) U hU 4 0
      (PD11.originalDoubleFundamentalClass x d n hn)) := by
  letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
  apply original_chart_top_cap_bijective (doubleTop x d n hn) U hU e source origin target
  intro p
  exact original_double_support_ne_zero x d n hn {p} (Set.singleton_nonempty p)
end Physical

#print axioms original_local_top_cap_unit
#print axioms original_chart_D4
#print axioms original_physical_chart_top_cap_bijective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
