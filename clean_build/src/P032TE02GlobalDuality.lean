import P032TE02SignedInduction
import P032TE02NativeCover
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD10FiniteCover

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Manifold DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE02
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 Geometry.GP03 PD04 PD05 PD06
open DG01 DG01.RationalCap PD07Reentry1056 PD08Reentry1057 PD10 TE01
attribute [local instance] quotientTopology

theorem original_empty_open_duality (Y : TopCat.{0}) [T2Space Y]
    (v : (awQChains Y).homology 2) : OriginalOpenDuality Y v ∅ := by
  refine ⟨isOpen_empty,?_,?_,?_,?_⟩
  · letI := PD10.original_empty_compact_cohomology Y 0
    letI := PD09.original_empty_open_homology Y 2
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun z => ⟨0,Subsingleton.elim _ _⟩⟩
  · letI := PD10.original_empty_compact_cohomology Y 1
    letI := PD09.original_empty_open_homology Y 1
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun z => ⟨0,Subsingleton.elim _ _⟩⟩
  · letI := PD10.original_empty_compact_cohomology Y 2
    letI := PD09.original_empty_open_homology Y 0
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun z => ⟨0,Subsingleton.elim _ _⟩⟩
  · intro p _
    exact PD10.original_empty_compact_cohomology Y p

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Sigma" => OriginalSigma x d S.completion
local instance surfaceChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sigma :=
  originalSigmaChartedSpace x d S.completion
local instance surfaceIsManifold : IsManifold (𝓡 2) ∞ Sigma :=
  originalSigmaIsManifold x d S.completion (actualGP01 x d n S)
local instance surfaceT2Space : T2Space Sigma :=
  originalSigmaHausdorff x d S.completion
local instance surfaceCompactSpace : CompactSpace Sigma :=
  originalSigma_compact x d S.completion

/-- Each original native chart uses the same PD06 surface class. -/
theorem original_surface_chart_duality
    (U : Set Sigma) (hU : IsOpen U) (e : OpenPartialHomeomorph U (V 2))
    (source : e.source = univ) (origin : (0 : V 2) ∈ e.target)
    (target : StarConvex ℝ 0 e.target) :
    OriginalOpenDuality (TopCat.of Sigma) (surfaceFundamentalClass x d n S) U := by
  obtain ⟨h0,h1,h2⟩ := actual_surface_local_cap_bijections x d n S U hU e source origin target
  refine ⟨hU,h0,h1,h2,?_⟩
  intro p hp
  exact TE01.original_chart_compactSupport_off_top (TopCat.of U) e source origin target
    (by simp [V]) p (by omega)

/-- The signed PD08 comparison is used in every union step and every
intersected subfamily of the actual finite native cover. -/
theorem original_surface_native_cover_duality
    (U : Set Sigma) (cover : NativeStarCover Sigma U) :
    OriginalOpenDuality (TopCat.of Sigma) (surfaceFundamentalClass x d n S) U := by
  classical
  obtain ⟨ι,fin,s,V,hopen,hcover,hcharts⟩ := cover
  letI := fin
  rw [←hcover]
  apply PD10.finite_cover_intersection_induction
    (OriginalOpenDuality (TopCat.of Sigma) (surfaceFundamentalClass x d n S))
    (original_empty_open_duality _ _)
    (original_open_duality_union _ _)
    s V
  intro J hJ
  by_cases ne : (⋂ i ∈ J, V i).Nonempty
  · obtain ⟨e,source,origin,target⟩ := hcharts J hJ ne
    exact original_surface_chart_duality x d n S _
      (J.toFinite.isOpen_biInter (fun i _ => hopen i)) e source origin target
  · rw [not_nonempty_iff_eq_empty.mp ne]
    exact original_empty_open_duality _ _

/-- Closed original surface duality is constructed from the original
GC07 cover with this exact Raw as physical payload. -/
theorem original_surface_open_duality :
    OriginalOpenDuality (TopCat.of Sigma) (surfaceFundamentalClass x d n S) univ := by
  exact original_surface_native_cover_duality x d n S univ
    (original_closed_native_star_cover (Y:=Sigma)
      (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) S)

theorem original_surface_cap_bijections :
    Function.Bijective (actualLocalGradedCompactCap (TopCat.of Sigma) univ isOpen_univ 0 2
      (surfaceFundamentalClass x d n S)) ∧
    Function.Bijective (actualLocalGradedCompactCap (TopCat.of Sigma) univ isOpen_univ 1 1
      (surfaceFundamentalClass x d n S)) ∧
    Function.Bijective (actualLocalGradedCompactCap (TopCat.of Sigma) univ isOpen_univ 2 0
      (surfaceFundamentalClass x d n S)) := by
  obtain ⟨_,h0,h1,h2,_⟩ := original_surface_open_duality x d n S
  exact ⟨h0,h1,h2⟩

#print axioms original_surface_native_cover_duality
#print axioms original_surface_open_duality
#print axioms original_surface_cap_bijections
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE02
