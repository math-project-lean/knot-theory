import P040FourPositiveInverse
import P040OriginalXThomLocalNormalization
import P040OriginalXGlobalProductFamily

universe uRaw36

/-! The original-X DG03 supplier has the literal retained AD08 +1 gauge
in the same native CT04 positive charts and actual DG02 metric tube. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110 SourceEndpointContracts
open SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open DG01 DG01.RationalCap DG07 P040DG03 P040DG06 P040FourOrientation
attribute [local instance] GP031045V2.quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "XX" => ActualTwoCapAttachment x d raw.completion
local notation "Y" => originalXTop x d n raw
local notation "I4" => 𝓘(ℝ,E4)
local instance : ChartedSpace E4 XX := (actualGP02 x d n raw).ordinaryCharts
local instance : IsManifold I4 ∞ XX := (actualGP02 x d n raw).ordinaryManifold
local instance : T2Space XX := (actualGP02 x d n raw).hausdorff
local instance : CompactSpace XX := (actualGP02 x d n raw).compact
local notation "e" => fourPointChart (originalXPhysicalTopForm x d n raw)
local notation "ec" => fourPointChart_source (originalXPhysicalTopForm x d n raw)
local notation "T" => originalXTube x d n raw
local notation "τ" => originalXTubeThomCochain x d n raw
local notation "hτ" => originalXTubeThomCochain_closed x d n raw

def originalXNormalBox : NormalBoxGeometry Y e T :=
  positiveNormalBoxGeometry Y e ec T (originalXTube_open x d n raw) (originalXTube_diagonal x d n raw)

def originalXNormalGeometry : NormalFiberGeometry Y e T :=
  (originalXNormalBox x d n raw).normalFiberGeometry Y e ec

theorem originalXNormalFiber_class
    (G : NormalFiberGeometry (originalXTop x d n raw)
      (fourPointChart (originalXPhysicalTopForm x d n raw)) (originalXTube x d n raw))
    (p : Y) :
    (TopPair.singularCohomologyMap (normalFiberPair Y e G p) 4).hom
      (originalXTubeThomClass x d n raw) = AD08.normalizedClass AD08.retainedCocycle := by
  let L := (fourPointCorrection (originalXPhysicalTopForm x d n raw) p).symm
  apply originalXNormalFiber_class_of_positiveChart x d n raw e ec G p L
  · exact fourPointChart_inverse_derivative (originalXPhysicalTopForm x d n raw) p
  · exact (originalXPhysicalTopForm_positive x d n raw p _).mp
      (fourPointChart_inverse_positive (originalXPhysicalTopForm x d n raw) p)

def originalXModelThomNormalization
    (G : NormalFiberGeometry (originalXTop x d n raw)
      (fourPointChart (originalXPhysicalTopForm x d n raw)) (originalXTube x d n raw)) :
    ModelThomNormalization Y e τ :=
  modelThomNormalizationOfClass Y e G τ hτ (fun p =>
    (congrArg (TopPair.singularCohomologyMap (normalFiberPair Y e G p) 4).hom
      (originalXTubeThomCochain_class x d n raw)).trans
        (originalXNormalFiber_class x d n raw G p))

def originalXDG03ThomNormalization : ModelThomNormalization Y e τ :=
  originalXModelThomNormalization x d n raw (originalXNormalGeometry x d n raw)

theorem originalXThom_positive_cube (p : Y) :
    (normalThomPullback Y e (originalXNormalGeometry x d n raw) τ p).hom
      AD08.OriginalCube.chain = ULift.up (1:ℚ) :=
  modelThom_positive_cube Y e τ (originalXDG03ThomNormalization x d n raw) p

#print axioms originalXNormalBox
#print axioms originalXNormalFiber_class
#print axioms originalXDG03ThomNormalization
#print axioms originalXThom_positive_cube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
