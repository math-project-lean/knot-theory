import P040FourOrientation
import P040NormalBoxBaseClass
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
open Set Function CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBoundary
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open PD04 CT04ActualGP02MarkPatchGlue

/-- Both retained integral generators are the same original triangulated four-cube. -/
theorem native_original_cube_eq_literalFour :
    actualOriginalCubeFourLocalClass = PD04.literalFourClass := by
  apply congrArg (moduleHomologyClass ((integralRelativeChains ({(0 : PD04.V 4)}ᶜ)).sc 4))
  apply Subtype.ext
  rw [PD04.literalFourCycle_chain]
  change ((integralRelativeChainSequence ({(0 : PD04.V 4)}ᶜ)).g.f 4).hom
      (cubeChain 4 originalAmbientCubeSimplex) = _
  have e : originalAmbientCubeSimplex = PD04.fourOriginal := by
    funext π
    apply ContinuousMap.ext
    intro t
    rfl
  rw [e]

/-- CT04 and PD05 use the same actual local chart and translation to zero. -/
theorem nativeChart_normalization_eq_physical
    {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (e : OpenPartialHomeomorph Y (PD04.V 4)) (p : Y) (hp : p ∈ e.source) :
    (actualNativeChartAtPointEquiv e p hp).toLinearMap =
      (PD05.actualPhysicalChartNormalizingIso 4 e p hp).hom.hom := by
  apply LinearMap.ext
  intro a
  rw [PD05.actualPhysicalChartNormalizingIso_hom, PD05.physicalChartToZero_readback]
  change actualPointToNativeZeroEquiv (e p)
    ((integralLocalHomologyOpenPartialHomeomorphIso 4 e p hp).hom.hom a) = _
  rw [← LinearEquiv.coe_coe, actualPointToNativeZeroEquiv_readback]
  unfold KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall.actualAmbientFourLocalNormalization
  unfold PD04.shiftZ
  congr 2
  apply ContinuousMap.ext
  intro y
  change y - e p = y + (0 - e p)
  simp [sub_eq_add_neg]

/-- The original native CT04 mark is the exact PD05 inverse-image of the literal cube. -/
theorem nativeChart_mark_eq_physical
    {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (e : OpenPartialHomeomorph Y (PD04.V 4)) (p : Y) (hp : p ∈ e.source) :
    (actualNativeChartAtPointEquiv e p hp).symm actualOriginalCubeFourLocalClass =
      (PD05.actualPhysicalChartNormalizingIso 4 e p hp).inv.hom PD04.literalFourClass := by
  apply (actualNativeChartAtPointEquiv e p hp).injective
  rw [LinearEquiv.apply_symm_apply]
  change actualOriginalCubeFourLocalClass =
    (actualNativeChartAtPointEquiv e p hp).toLinearMap
      ((PD05.actualPhysicalChartNormalizingIso 4 e p hp).inv.hom PD04.literalFourClass)
  rw [nativeChart_normalization_eq_physical]
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
  exact native_original_cube_eq_literalFour

#print axioms native_original_cube_eq_literalFour
#print axioms nativeChart_normalization_eq_physical
#print axioms nativeChart_mark_eq_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
