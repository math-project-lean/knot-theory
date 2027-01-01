import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30GeometricSheetKernelRealization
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
private abbrev numF := currentNumberedRadialSheet x d (p+1) (Nat.zero_lt_succ p)
private abbrev clsF (a b : Fin (p+1)) :=
    (currentInteriorAdjacentClass x d (p+1) (Nat.zero_lt_succ p)
      (numF x d p a) (numF x d p b) L).hom (ULift.up (1:ℚ))

def sheetClassInFilled (a b : Fin (p+1)) :=
    (HomologicalComplex.homologyMap (chainMap (forgetActualInterior x d (p+1) (Nat.zero_lt_succ p))) 2).hom
      (clsF x d p L a b)
def realizeSheetInFilled : LinearMap.ker (physicalSheetTotal x d p ℚ) →ₗ[ℚ]
    (chainComplexQ (CapFilledCarrier x d (p+1))).homology 2 :=
  (HomologicalComplex.homologyMap (chainMap (forgetActualInterior x d (p+1) (Nat.zero_lt_succ p))) 2).hom.comp
    (realizeSheetKernel x d p L)
theorem realizeFilledSignedPair (a b : Fin (p+1)) :
    realizeSheetInFilled x d p L (physicalSignedSheet x d p a b) = sheetClassInFilled x d p L a b :=
  congrArg _ (realize_actual_signed_sheet x d p L a b)
def actualFilledMembraneSector :=
  Submodule.span ℚ (Set.range (fun ab : Fin (p+1) × Fin (p+1) => sheetClassInFilled x d p L ab.1 ab.2))
theorem filledMembraneSector_eq_range :
    actualFilledMembraneSector x d p L = LinearMap.range (realizeSheetInFilled x d p L) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩,rfl⟩
    exact ⟨_,realizeFilledSignedPair x d p L a b⟩
  · rintro _ ⟨z,rfl⟩
    change (HomologicalComplex.homologyMap (chainMap (forgetActualInterior x d (p+1) _)) 2).hom
      (∑ j : Fin (p+1),z.val (numF x d p j) • clsF x d p L 0 j) ∈ _
    rw [map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0,j),rfl⟩)
theorem filledMembraneSector_rank_bound :
    Module.finrank ℚ (actualFilledMembraneSector x d p L) ≤ p := by
  letI := (physicalSheetKernelCoordinates x d p ℚ).symm.finiteDimensional
  rw [filledMembraneSector_eq_range]
  exact (LinearMap.finrank_range_le (realizeSheetInFilled x d p L)).trans_eq (physicalOneBandSheetNullity x d p)
#print axioms filledMembraneSector_eq_range
#print axioms filledMembraneSector_rank_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
