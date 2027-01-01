import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08RadialLiftCharacterization

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceActualCapComplementLocalTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

private theorem qualifiedSlit_isOpenEmbedding :
    IsOpenEmbedding (sourceCapSlitInclusion x d) := by
  refine ⟨?_,sourceCapSlitInclusion_range_open x d⟩
  apply IsEmbedding.of_comp (sourceCapSlitInclusion x d).continuous
    (show Continuous (fun z : SourceCapComplement x d => (z.val : E4)) from
      continuous_subtype_val.comp continuous_subtype_val)
  exact (IsEmbedding.subtypeVal : IsEmbedding (fun z : SourceCapSlit x d => z.val))

/-- This is the old whole-slit section prescription as an actual
existing unique lift, re-evaluated with the present qualified providers.
It does not route or assume identity of the old incompatible native file. -/
theorem originalFormulaSlit_existsUnique (e : CurrentRadialOriginFiber x d n) :
    ∃! F : C(SourceCapSlit x d,CapCyclicComplementCover x d n),
      F (sourceCapSlitOrigin x d)=e.val ∧
      capCyclicCoverProjection x d n ∘ F = sourceCapSlitInclusion x d := by
  letI := (sourceCapSlitHomotopyEquivPoint.{0} x d).contractibleSpace
  letI := sourceCapComplement_locallyPathConnected x d
  letI := (qualifiedSlit_isOpenEmbedding x d).locallyPathConnectedSpace
  exact (capCyclicCoverProjection_isCovering x d n).existsUnique_continuousMap_lifts
    (sourceCapSlitInclusion x d) (sourceCapSlitOrigin x d) e.val e.property

def originalFormulaSlitSection (e : CurrentRadialOriginFiber x d n) :
    C(SourceCapSlit x d,CapCyclicComplementCover x d n) :=
  (originalFormulaSlit_existsUnique x d n e).choose

/-- Pointwise agreement between the historic unique whole-slit rule and
our geometric radial sheet on all radial parameters below the mouth. -/
theorem originalFormulaSlit_radial_eq (e : CurrentRadialOriginFiber x d n) :
    (originalFormulaSlitSection x d n e).comp (capRadialInteriorMap x d) =
      currentRadialSheetLift x d n e := by
  apply currentRadialSheetLift_unique x d n e
  · intro q
    exact congrFun (originalFormulaSlit_existsUnique x d n e).choose_spec.1.2 (capRadialInteriorMap x d q)
  · intro p
    change originalFormulaSlitSection x d n e (capRadialInteriorMap x d (p,⟨0,by norm_num⟩)) = e.val
    rw [capRadialInteriorMap_zero]
    exact (originalFormulaSlit_existsUnique x d n e).choose_spec.1.1

#print axioms originalFormulaSlit_existsUnique
#print axioms originalFormulaSlit_radial_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
