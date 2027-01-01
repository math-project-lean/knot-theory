import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09ChartTopCap

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open PD04 PD07Reentry1056 PD08Reentry1057 DG01 DG01.RationalCap
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapSmallConePair

/-- Original P028 local cap output. All cohomology, chain maps, and point
classes below are the retained singular objects. Chart hypotheses describe
the original native chart, and the physical top field uses the exact single
PD06 cap/double class retained by PD11Physical. -/
structure PD09Data : Prop where
  compact_support (X : TopCat.{0}) [T2Space X]
      (e : OpenPartialHomeomorph X (V 4)) (source : e.source = Set.univ)
      (origin : (0 : V 4) ∈ e.target) (target : StarConvex ℝ 0 e.target)
      (q : ℕ) (off : q ≠ 4) :
    Subsingleton (compactSupportCohomology X coeff q)
  ordinary (X : TopCat.{0}) (e : OpenPartialHomeomorph X (V 4))
      (source : e.source = Set.univ) (origin : (0 : V 4) ∈ e.target)
      (target : StarConvex ℝ 0 e.target) (q : ℕ) (off : q ≠ 0) :
    Subsingleton ((awQChains X).homology q)
  ordinary_zero (X : TopCat.{0}) (e : OpenPartialHomeomorph X (V 4))
      (source : e.source = Set.univ) (target : StarConvex ℝ 0 e.target) :
    ∃ E : (awQChains X).homology 0 ≃ₗ[ℚ] coeff,
      E.toLinearMap = (PD09.rationalH0Count X).hom
  retained_class : AD08.normalizedClass AD08.retainedCocycle =
    SourceOriginalCubeModelClass001.originalCubeModelClass
  retained_positive_point : PD09.retainedOriginalTopCap =
    PD09.pointH0Class ambientFourPuncturedPair.right
      ((PD09.includePoint ambientFourPuncturedPair.right
        (0 : KnotHolonomy.Dots.SharedGeometry.E4)).hom ⟨1⟩)
  local_D2 (Y : TopCat.{0}) [T2Space Y] (U : Set Y) (hU : IsOpen U)
      (e : OpenPartialHomeomorph U (V 4)) (source : e.source = Set.univ)
      (origin : (0 : V 4) ∈ e.target) (target : StarConvex ℝ 0 e.target)
      (v : (awQChains Y).homology 4) :
    ∃ D : compactSupportCohomology (TopCat.of U) coeff 2 ≃ₗ[ℚ]
        (awQChains (TopCat.of U)).homology 2,
      D.toLinearMap = actualLocalGradedCompactCap Y U hU 2 2 v ∧
      Function.LeftInverse D.symm (actualLocalGradedCompactCap Y U hU 2 2 v) ∧
      Function.RightInverse D.symm (actualLocalGradedCompactCap Y U hU 2 2 v)
  local_D3 (Y : TopCat.{0}) [T2Space Y] (U : Set Y) (hU : IsOpen U)
      (e : OpenPartialHomeomorph U (V 4)) (source : e.source = Set.univ)
      (origin : (0 : V 4) ∈ e.target) (target : StarConvex ℝ 0 e.target)
      (v : (awQChains Y).homology 4) :
    ∃ D : compactSupportCohomology (TopCat.of U) coeff 3 ≃ₗ[ℚ]
        (awQChains (TopCat.of U)).homology 1,
      D.toLinearMap = actualLocalGradedCompactCap Y U hU 3 1 v ∧
      Function.LeftInverse D.symm (actualLocalGradedCompactCap Y U hU 3 1 v) ∧
      Function.RightInverse D.symm (actualLocalGradedCompactCap Y U hU 3 1 v)
  physical_D4 (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
      (U : Set (doubleTop x d n hn)) (hU : IsOpen U)
      (e : OpenPartialHomeomorph U (V 4)) (source : e.source = Set.univ)
      (origin : (0 : V 4) ∈ e.target) (target : StarConvex ℝ 0 e.target) :
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    ∃ D : compactSupportCohomology (TopCat.of U) coeff 4 ≃ₗ[ℚ]
        (awQChains (TopCat.of U)).homology 0,
      D.toLinearMap = actualLocalGradedCompactCap (doubleTop x d n hn) U hU 4 0
        (PD11.originalDoubleFundamentalClass x d n hn) ∧
      Function.LeftInverse D.symm (actualLocalGradedCompactCap (doubleTop x d n hn) U hU 4 0
        (PD11.originalDoubleFundamentalClass x d n hn)) ∧
      Function.RightInverse D.symm (actualLocalGradedCompactCap (doubleTop x d n hn) U hU 4 0
        (PD11.originalDoubleFundamentalClass x d n hn))
  above_four (X : TopCat.{0}) [T2Space X]
      (e : OpenPartialHomeomorph X (V 4)) (source : e.source = Set.univ)
      (origin : (0 : V 4) ∈ e.target) (target : StarConvex ℝ 0 e.target)
      (q : ℕ) (above : 4 < q) :
    Subsingleton (compactSupportCohomology X coeff q)

namespace PD09

theorem actual : PD09Data := by
  constructor
  · intro X _ e source origin target q off
    exact original_chart_compactSupport_off_top X e source origin target
      (by simp [V]) q off
  · intro X e source origin target q off
    exact original_chart_homology_off_zero X e source origin target q off
  · intro X e source target
    exact ⟨original_chart_H0_equiv X e source target, rfl⟩
  · exact retained_normalized_class_is_original
  · exact retained_original_top_cap_positive_point
  · intro Y _ U hU e source origin target v
    let D := original_chart_D2 Y U hU e source origin target (by simp [V]) v
    exact ⟨D,rfl,D.left_inv,D.right_inv⟩
  · intro Y _ U hU e source origin target v
    let D := original_chart_D3 Y U hU e source origin target (by simp [V]) v
    exact ⟨D,rfl,D.left_inv,D.right_inv⟩
  · intro x d n hn U hU e source origin target
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    let D := LinearEquiv.ofBijective
      (actualLocalGradedCompactCap (doubleTop x d n hn) U hU 4 0
        (PD11.originalDoubleFundamentalClass x d n hn))
      (original_physical_chart_top_cap_bijective x d n hn U hU e source origin target)
    exact ⟨D,rfl,D.left_inv,D.right_inv⟩
  · intro X _ e source origin target q above
    exact original_chart_compactSupport_off_top X e source origin target
      (by simp [V]) q (by omega)

#print axioms actual
end PD09
end KnotHolonomy.ContractRevision20261117.SourceForward0306
