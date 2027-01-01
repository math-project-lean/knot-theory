import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30PhysicalSheetSumNullity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30ActualNumberedSheetTelescoping
import Mathlib.LinearAlgebra.Dimension.Constructions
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
variable (p : ℕ) (L : C(Circle,ActualInteriorMouthSource x d))
private abbrev num := currentNumberedRadialSheet x d (p+1) (Nat.zero_lt_succ p)
private abbrev cls (a b : Fin (p+1)) :=
    (currentInteriorAdjacentClass x d (p+1) (Nat.zero_lt_succ p)
      (num x d p a) (num x d p b) L).hom (ULift.up (1:ℚ))

def physicalSignedSheet (a b : Fin (p+1)) : LinearMap.ker (physicalSheetTotal x d p ℚ) :=
  ⟨fun e => (if (num x d p).symm e = b then 1 else 0) -
      (if (num x d p).symm e = a then 1 else 0),by
    change (∑ j : Fin (p+1),((if (num x d p).symm (num x d p j)=b then 1 else 0) -
      (if (num x d p).symm (num x d p j)=a then 1 else 0) : ℚ)) = 0
    simp [Finset.sum_sub_distrib]⟩

/-- From the genuine sum hyperplane to actual homology for the given physical
mouth loop. Its image (not the whole target by assumption) is the membrane sector. -/
def realizeSheetKernel : LinearMap.ker (physicalSheetTotal x d p ℚ) →ₗ[ℚ]
    (chainComplexQ (ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))).homology 2 where
  toFun z := ∑ j : Fin (p+1), z.val (num x d p j) • cls x d p L 0 j
  map_add' z y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c z := by simp [Finset.smul_sum,mul_smul]

theorem realize_actual_signed_sheet (a b : Fin (p+1)) :
    realizeSheetKernel x d p L (physicalSignedSheet x d p a b) = cls x d p L a b := by
  change (∑ j : Fin (p+1),((if (num x d p).symm (num x d p j)=b then (1:ℚ) else 0) -
    (if (num x d p).symm (num x d p j)=a then 1 else 0)) • cls x d p L 0 j) = _
  simp only [Equiv.symm_apply_apply,sub_smul,Finset.sum_sub_distrib,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have h := ConcreteCategory.congr_hom
    (physicalSheetDifference_add x d (p+1) (Nat.zero_lt_succ p) L
      (num x d p 0) (num x d p a) (num x d p b)) (ULift.up (1:ℚ))
  change cls x d p L 0 a + cls x d p L a b = cls x d p L 0 b at h
  rw [←h]; abel
#print axioms realize_actual_signed_sheet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
