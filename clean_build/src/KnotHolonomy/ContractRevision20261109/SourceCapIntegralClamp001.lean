import KnotHolonomy.ContractRevision20261109.SourceCapRawComparisonParameters
import KnotHolonomy.ContractRevision20261109.SourceOriginalRationalTorus001

/-! The same actual compact-core clamp preserves the ORIGINAL integral
loop class. The signed raw comparison step is inside the original
whole-carrier separation interval before any loop is chosen. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set
namespace KnotHolonomy.ContractRevision20261109.SourceCapIntegralClamp001
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open SourceEndpointContracts SourceActualCapNormalCharts SourceCapInteriorMembrane
open SourceCapRawOffsetRibbon SourceCapRawComparisonParameters

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capInteriorClamp_H1Z :
    (HnFunctorZ 1).map (TopCat.ofHom (capInteriorClamp x d))=𝟙 (HnObjectZ 1 (CapSurface x)) :=
  (Hn_map_eq_of_homotopy 1 (capInteriorClampHomotopy x d)).symm.trans
    ((HnFunctorZ 1).map_id (TopCat.of (CapSurface x)))

theorem capInteriorLoop_H1Z {p : CapSurface x} (γ : Path p p) :
    loopClassZ (capInteriorLoop x d γ)=loopClassZ γ := by
  change loopClassZ (γ.map (capInteriorClamp x d).continuous)=_
  rw [←loopClassZ_map,capInteriorClamp_H1Z]
  rfl

theorem capRawComparisonStep_mem_separation :
    capRawComparisonStep x d ∈ Ioo 0
      (KnotHolonomy.Handoff20261011.TargetPushOffSeparation.separationWidth x.m (capRawPositive x)) :=
  ⟨capRawComparisonStep_pos x d,
    (capRawComparisonStep_le x d).trans_lt (capRawComparisonRadius_lt_separation x d)⟩

#print axioms capInteriorLoop_H1Z
end KnotHolonomy.ContractRevision20261109.SourceCapIntegralClamp001
