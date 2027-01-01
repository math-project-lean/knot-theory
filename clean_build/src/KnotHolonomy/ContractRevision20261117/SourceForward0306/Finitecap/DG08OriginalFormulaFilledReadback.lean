import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08OriginalFormulaSlitSection
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentWidthReferenceComparison

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar
open CurrentSphereGeometry CurrentSphereCycle CurrentFreeMembrane CurrentLoopCircle

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (e : CurrentRadialOriginFiber x d n)

/-- CP027's actual geometric radial formula, in the original cap model
and with the current accepted lower providers. It uses the distinct,
whole-slit choice of section below t=1 and literal axis at t=1. -/
def originalFormulaRadialFilled (q : CapSurface x × I) : CapFilledCarrier x d n :=
  if h : q.2.val<1 then
    capCoverInclusion x d n (originalFormulaSlitSection x d n e
      (capRadialInteriorMap x d (q.1,⟨q.2.val,q.2.property.1,h⟩)))
  else capBranchInclusion x d n q.1

theorem originalFormulaRadialFilled_eq : originalFormulaRadialFilled x d n e = currentRadialFilled x d n e := by
  funext q
  unfold originalFormulaRadialFilled currentRadialFilled
  split_ifs with h
  · let z : CapRadialOpenParameters x := (q.1,⟨q.2.val,q.2.property.1,h⟩)
    have hz := DFunLike.congr_fun (originalFormulaSlit_radial_eq x d n e) z
    change (originalFormulaSlitSection x d n e) (capRadialInteriorMap x d z) =
      currentRadialSheetLift x d n e z at hz
    exact congrArg (capCoverInclusion x d n) hz
  · rfl

variable (hn : 0 < n)

def originalFormulaRadialFilledMap : C(CapSurface x × I,CapFilledCarrier x d n) :=
  ⟨originalFormulaRadialFilled x d n e,
    (originalFormulaRadialFilled_eq x d n e).symm ▸ currentRadialFilled_continuous x d n hn e⟩

theorem originalFormulaRadialFilledMap_eq :
    originalFormulaRadialFilledMap x d n e hn = currentRadialFilledMap x d n hn e :=
  ContinuousMap.ext (congrFun (originalFormulaRadialFilled_eq x d n e))

def originalFormulaRadialCircleMap (L : C(Circle,ActualInteriorMouthSource x d)) :
    C(I × Circle,CapFilledCarrier x d n) :=
  (originalFormulaRadialFilledMap x d n e hn).comp
    ⟨fun q => ((L q.2).val,q.1),
      (continuous_subtype_val.comp (L.continuous.comp continuous_snd)).prodMk continuous_fst⟩

theorem originalFormulaRadialCircleMap_eq (L : C(Circle,ActualInteriorMouthSource x d)) :
    originalFormulaRadialCircleMap x d n e hn L = currentRadialCircleMap x d n hn e L := by
  unfold originalFormulaRadialCircleMap currentRadialCircleMap
  rw [originalFormulaRadialFilledMap_eq]

/-- Exact signed chain in the filled cap, including original source
parameter and oriented adjacent numerical slots. Formula readback
uses the whole-slit prescription, not merely agreement after H₂. -/
theorem originalFormulaOrdered_filled_chain (w : ℝ) (hw : 0 < w) (h : w < capCollarWidth x d)
    (j : Fin n) (i : Fin 2) :
    let L := currentArchiveFormulaCircle x d w hw h i
    let a := currentNumberedRadialSheet x d n hn (currentPreviousSheet n j)
    let b := currentNumberedRadialSheet x d n hn j
    ((sphereMembraneCycle ≫ HomologicalComplex.cyclesMap
        (chainMap (currentArchiveFormulaSphere x d n hn w hw h j i)) 2) ≫
      HomologicalComplex.cyclesMap (chainMap (forgetActualInterior x d n hn)) 2) ≫
      (chainComplexQ (CapFilledCarrier x d n)).iCycles 2 =
    freeLoopMembrane
      ((originalFormulaRadialCircleMap x d n b hn L).comp ((ContinuousMap.id unitInterval).prodMap positiveCircleParam))
      (capCoverInclusion x d n b.val) -
    freeLoopMembrane
      ((originalFormulaRadialCircleMap x d n a hn L).comp ((ContinuousMap.id unitInterval).prodMap positiveCircleParam))
      (capCoverInclusion x d n a.val) := by
  dsimp only
  unfold currentArchiveFormulaSphere currentNumberedInteriorSphere
  rw [currentInteriorSphere_cycle_pushforward,originalFormulaRadialCircleMap_eq,
    originalFormulaRadialCircleMap_eq]
  exact currentInteriorAdjacentCycle_filled_readback x d n hn _ _ _

#print axioms originalFormulaRadialFilledMap_eq
#print axioms originalFormulaOrdered_filled_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
