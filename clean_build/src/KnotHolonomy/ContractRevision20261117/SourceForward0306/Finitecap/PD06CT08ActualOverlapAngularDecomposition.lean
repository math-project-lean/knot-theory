import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualAngularMVRetainedMap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualQDisjointFromIntegral
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP02 PD06 PD05 DG01 DG01.RationalCap
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "A" => ct01ActualRetained x d G
local notation "B" => (ct01ActualIncoming x d G ∪ ct01ActualOutgoing x d G)
local notation "W" => (A ∩ B)
local notation "T" => capAttachmentTimeOpen x d

abbrev ct08RQH1 (X : Type) [TopologicalSpace X] := (ct08QChain X).homology 1
abbrev ct08AngularH1 (side : Bool) (t : T) : ct08RQH1 Circle ⟶ ct08RQH1 ↥W :=
  HomologicalComplex.homologyMap (qPush (TopCat.ofHom (ct08ActualAngularToOverlap x d G side t))) 1

/-- Each class in the literal signed MV overlap is a sum of the genuine
two angular images with the chosen actual physical clock values. -/
theorem ct08_actual_overlap_H1_angular_sum (ti tout : T) (w : ct08RQH1 ↥W) :
    ∃ a b : ct08RQH1 Circle,
      w = (ct08AngularH1 x d G false ti).hom a + (ct08AngularH1 x d G true tout).hom b := by
  let U := ct08PhysicalOverlapSide x d G false
  let V := ct08PhysicalOverlapSide x d G true
  obtain ⟨hu,hv,hd,cov⟩ := ct08_physical_overlap_is_disjoint_open x d G
  let F := TopCat.toSSet ⋙ QF ⋙ HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 1
  let l := F.map (TopCat.ofHom (ContinuousMap.subtypeVal U))
  let r := F.map (TopCat.ofHom (ContinuousMap.subtypeVal V))
  obtain ⟨a₀,b₀,hz⟩ := ct08_two_disjoint_open_H1_sum_via_integral (↥W) U V hu hv hd cov w
  change w = l.hom a₀ + r.hom b₀ at hz
  let ei := ct08_actual_angular_overlap_homotopy_equiv x d G false ti
  let eo := ct08_actual_angular_overlap_homotopy_equiv x d G true tout
  haveI : IsIso (F.map (TopCat.ofHom ei.toFun)) := absoluteSupportEquiv ei 1
  haveI : IsIso (F.map (TopCat.ofHom eo.toFun)) := absoluteSupportEquiv eo 1
  obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective (F.map (TopCat.ofHom ei.toFun))).mp
      inferInstance a₀
  obtain ⟨b,hb⟩ := (ModuleCat.epi_iff_surjective (F.map (TopCat.ofHom eo.toFun))).mp
      inferInstance b₀
  refine ⟨a,b,?_⟩
  rw [hz,←ha,←hb]
  have ai : ct08AngularH1 x d G false ti = F.map (TopCat.ofHom ei.toFun) ≫ l := by
    symm
    exact (F.map_comp _ _).symm
  have ao : ct08AngularH1 x d G true tout = F.map (TopCat.ofHom eo.toFun) ≫ r := by
    symm
    exact (F.map_comp _ _).symm
  simp only [ai,ao]
  rfl


#print axioms ct08_actual_overlap_H1_angular_sum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
