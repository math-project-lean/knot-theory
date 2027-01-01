import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09Empty
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD10TopChase
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD10FiniteCover
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD10NativeCover

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
open DG01 DG01.RationalCap PD07Reentry1056 PD08Reentry1057
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

theorem original_empty_open_duality (Y : TopCat.{0}) [T2Space Y]
    (v : (awQChains Y).homology 4) : OriginalOpenDuality Y v ∅ := by
  refine ⟨isOpen_empty,?_,?_,?_,?_⟩
  · letI := original_empty_compact_cohomology Y 2
    letI := PD09.original_empty_open_homology Y 2
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun z => ⟨0,Subsingleton.elim _ _⟩⟩
  · letI := original_empty_compact_cohomology Y 3
    letI := PD09.original_empty_open_homology Y 1
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun z => ⟨0,Subsingleton.elim _ _⟩⟩
  · letI := original_empty_compact_cohomology Y 4
    letI := PD09.original_empty_open_homology Y 0
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun z => ⟨0,Subsingleton.elim _ _⟩⟩
  · intro p _
    exact original_empty_compact_cohomology Y p

/-- Every chart uses the SAME retained physical double class. The top
normalization is the original AD08 cube/point normalization in PD09. -/
theorem original_physical_chart_duality
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (U : Set (doubleTop x d n hn)) (hU : IsOpen U)
    (e : OpenPartialHomeomorph U (PD04.V 4)) (source : e.source = univ)
    (origin : (0 : PD04.V 4) ∈ e.target) (target : StarConvex ℝ 0 e.target) :
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    OriginalOpenDuality (doubleTop x d n hn)
      (PD11.originalDoubleFundamentalClass x d n hn) U := by
  letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
  refine ⟨hU,?_,?_,?_,?_⟩
  · obtain ⟨D,hD,_,_⟩ := PD09.actual.local_D2 (doubleTop x d n hn)
      U hU e source origin target (PD11.originalDoubleFundamentalClass x d n hn)
    rw [←hD]
    exact D.bijective
  · obtain ⟨D,hD,_,_⟩ := PD09.actual.local_D3 (doubleTop x d n hn)
      U hU e source origin target (PD11.originalDoubleFundamentalClass x d n hn)
    rw [←hD]
    exact D.bijective
  · obtain ⟨D,hD,_,_⟩ := PD09.actual.physical_D4 x d n hn U hU e source origin target
    rw [←hD]
    exact D.bijective
  · intro p hp
    exact PD09.actual.above_four (TopCat.of U) e source origin target p hp

/-- The actual signed five-term comparison is applied inductively to
the finite native cover AND all intersected subfamilies of that cover. -/
theorem original_physical_native_cover_duality
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (U : Set (doubleTop x d n hn)) (cover : NativeStarCover (doubleTop x d n hn) U) :
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    OriginalOpenDuality (doubleTop x d n hn)
      (PD11.originalDoubleFundamentalClass x d n hn) U := by
  classical
  letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
  obtain ⟨ι,fin,s,V,hopen,hcover,hcharts⟩ := cover
  letI := fin
  rw [←hcover]
  apply finite_cover_intersection_induction
    (OriginalOpenDuality (doubleTop x d n hn) (PD11.originalDoubleFundamentalClass x d n hn))
    (original_empty_open_duality _ _)
    (original_open_duality_union _ _)
    s V
  intro J hJ
  by_cases nonempty : (⋂ i ∈ J, V i).Nonempty
  · obtain ⟨e,source,origin,target⟩ := hcharts J hJ nonempty
    exact original_physical_chart_duality x d n hn (⋂ i ∈ J, V i)
      (J.toFinite.isOpen_biInter (fun i _ => hopen i)) e source origin target
  · rw [not_nonempty_iff_eq_empty.mp nonempty]
    exact original_empty_open_duality _ _

/-- Original clipped physical cap branch; no global duality premise. -/
theorem original_cap_open_duality
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    OriginalOpenDuality (doubleTop x d n hn)
      (PD11.originalDoubleFundamentalClass x d n hn)
      (range (GC01.actualInteriorInclusion x d n hn)) := by
  exact original_physical_native_cover_duality x d n hn _
    (original_cap_native_star_cover x d n hn (PD11.originalDoubleFundamentalClass x d n hn))

/-- The required closed FOUR-dimensional branch is the original physical
double, covered by its original native balls with the same class. -/
theorem original_double_open_duality
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := PD06.censusCapT2 (GC01.actualGC01Data x d n hn)
    OriginalOpenDuality (doubleTop x d n hn)
      (PD11.originalDoubleFundamentalClass x d n hn) univ := by
  exact original_physical_native_cover_duality x d n hn _
    (original_double_native_star_cover x d n hn (PD11.originalDoubleFundamentalClass x d n hn))

#print axioms original_physical_native_cover_duality
#print axioms original_cap_open_duality
#print axioms original_double_open_duality
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
