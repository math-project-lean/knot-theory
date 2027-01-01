import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SheetTorsor
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualCapCollarHomotopy
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapCyclicCover SourceActualCapCyclicFibers SourceCapPositiveDeckMonodromy
open SourceActualCapPositiveDeck SourceActualCapPositiveMeridian
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open GG20 GG22 GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
def actualCollarCapPath (q : trueCapParam x d) : Path (sourceCapBoundaryInclusion x d q.1) (trueCapInterior x d q) where
  toFun t := actualCollarToBoundary x d (t,q)
  continuous_toFun := (actualCollarToBoundary x d).continuous.comp (continuous_id.prodMk continuous_const)
  source' := (actualCollarToBoundary x d).map_zero_left q
  target' := (actualCollarToBoundary x d).map_one_left q
def actualCollarSheetEquiv (q : trueCapParam x d) :
    (capCyclicCoverProjection x d n ⁻¹' {sourceCapBoundaryInclusion x d q.1}) ≃
    (capCyclicCoverProjection x d n ⁻¹' {trueCapInterior x d q}) where
  toFun := (capCyclicCoverProjection_isCovering x d n).monodromy (Path.Homotopic.Quotient.mk (actualCollarCapPath x d q))
  invFun := (capCyclicCoverProjection_isCovering x d n).monodromy (Path.Homotopic.Quotient.mk (actualCollarCapPath x d q)).symm
  left_inv a := by rw [←IsCoveringMap.monodromy_trans_apply,Path.Homotopic.Quotient.trans_symm,IsCoveringMap.monodromy_refl]; rfl
  right_inv a := by rw [←IsCoveringMap.monodromy_trans_apply,Path.Homotopic.Quotient.symm_trans,IsCoveringMap.monodromy_refl]; rfl
theorem actualCollarSheetEquiv_clock (q : trueCapParam x d) (k : ℕ)
    (a : capCyclicCoverProjection x d n ⁻¹' {sourceCapBoundaryInclusion x d q.1}) :
    actualCollarSheetEquiv x d n q ((capPositiveDeckOnFiber x d n _)^[k] a) =
      (capPositiveDeckOnFiber x d n _)^[k] (actualCollarSheetEquiv x d n q a) := by
  apply Function.Semiconj.iterate_right _ k
  intro z; exact (capPositiveDeckOnFiber_monodromy x d n (Path.Homotopic.Quotient.mk (actualCollarCapPath x d q)) z).symm
#print axioms actualCollarSheetEquiv_clock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
