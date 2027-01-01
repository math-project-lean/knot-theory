import Mathlib.LinearAlgebra.Dimension.Constructions
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30SphereMVOriginalPositiveCoordinate
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CompactTracePositivePrism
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


open SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01 CurrentCoefficients
open scoped ContDiff Manifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
open scoped BigOperators
section SheetSum
variable (p : ℕ)
private abbrev label (j : Fin (p+1)) := currentNumberedRadialSheet x d (p+1) (Nat.zero_lt_succ p) j
/-- Sheet sum on the genuine radial origin fiber in its actual residue order. -/
def physicalSheetTotal (V : Type) [AddCommGroup V] [Module ℚ V] :
    (CurrentRadialOriginFiber x d (p+1) → V) →ₗ[ℚ] V where
  toFun a := ∑ j : Fin (p+1),a (label x d p j)
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum]
def physicalSheetKernelCoordinates (V : Type) [AddCommGroup V] [Module ℚ V] :
    LinearMap.ker (physicalSheetTotal x d p V) ≃ₗ[ℚ] (Fin p → V) where
  toFun a j := a.val (label x d p j.succ)
  invFun u := ⟨fun e => Fin.cases (motive := fun _ => V) (-(∑ j,u j)) u ((currentNumberedRadialSheet x d (p+1) (by omega)).symm e),by
    change (∑ j : Fin (p+1),Fin.cases (motive := fun _ => V) (-(∑ j,u j)) u ((currentNumberedRadialSheet x d (p+1) (Nat.zero_lt_succ p)).symm (label x d p j)))=(0:V)
    simp [label,Fin.sum_univ_succ]⟩
  left_inv a := by
    apply Subtype.ext
    funext e
    obtain ⟨j,rfl⟩ := (currentNumberedRadialSheet x d (p+1) (by omega)).surjective e
    simp only [Equiv.symm_apply_apply]
    refine Fin.cases ?_ (fun _ => rfl) j
    have h := a.property
    change (∑ j : Fin (p+1),a.val (label x d p j))=0 at h
    rw [Fin.sum_univ_succ] at h
    change -(∑ i : Fin p,a.val (label x d p i.succ))=a.val (label x d p 0)
    exact (eq_neg_of_add_eq_zero_left h).symm
  right_inv u := by funext i; simp [label]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem physicalOneBandSheetNullity :
    Module.finrank ℚ (LinearMap.ker (physicalSheetTotal x d p ℚ)) = p := by
  rw [(physicalSheetKernelCoordinates x d p ℚ).finrank_eq]
  simp
theorem physicalTwoBandSheetNullity :
    Module.finrank ℚ (LinearMap.ker (physicalSheetTotal x d p (Fin 2 → ℚ))) = p*2 := by
  rw [(physicalSheetKernelCoordinates x d p (Fin 2 → ℚ)).finrank_eq]
  simp [Module.finrank_pi_fintype]
end SheetSum
#print axioms physicalOneBandSheetNullity
#print axioms physicalTwoBandSheetNullity
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
