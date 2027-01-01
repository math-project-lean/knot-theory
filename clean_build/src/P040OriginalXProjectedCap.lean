import P040OriginalXNormalizedThom
import P040ProjectedCapPointReadback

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
open DG01 DG01.RationalCap DG07 P040DG03 P040DG06 P040FourOrientation P040DG06Glue PD05 PD06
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


variable (F : OriginalXGlobalProductFamily x d n raw)
local notation "z" => originalXGlobalProductCycle x d n raw F
local notation "c" => originalXGlobalProductRepresentative x d n raw F
local notation "read" => originalXGlobalProductRepresentative_readback x d n raw F

def originalXProjectedCapClass : AbsoluteH Y 4 := projectedRelativeCapClass Y τ hτ z c read

theorem originalXProductCap_closed :
    ((awQChains (TopCat.of T)).d 4 3).hom (tubeThomCap T τ c) = 0 :=
  originalTubeThomCap_closed T τ hτ z c read

theorem originalXProjectedCapClass_readback :
    originalXProjectedCapClass x d n raw F =
      Absolute.relCy4 Y (((qPush (tubeFirst T)).f 4).hom (tubeThomCap T τ c))
        (projectedCycle_closed (tubeFirst T) _ (originalXProductCap_closed x d n raw F)) := by
  unfold originalXProjectedCapClass projectedRelativeCapClass relativeCapCycle
  rw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  rfl

theorem originalXProjectedCapClass_positive (p : Y) :
    (absoluteRestriction Y 4 {p}).hom (originalXProjectedCapClass x d n raw F) =
      primitivePointOrientation 4 PD04.literalFourClass e ec p := by
  apply projectedRelativeCap_point_readback Y e ec (originalXNormalBox x d n raw)
    τ hτ z c read (originalXTube_open x d n raw) p (originalXTube_diagonal x d n raw p)
  · rw [originalXGlobalProductCycle_class]
    exact originalXGlobalTubeClass_positive x d n raw F p
  · exact (congrArg (TopPair.singularCohomologyMap
        (normalFiberPair Y e (originalXNormalGeometry x d n raw) p) 4).hom
        (originalXTubeThomCochain_class x d n raw)).trans
      (originalXNormalFiber_class x d n raw (originalXNormalGeometry x d n raw) p)

theorem originalXProjectedCapClass_independent (G : OriginalXGlobalProductFamily x d n raw) :
    originalXProjectedCapClass x d n raw F = originalXProjectedCapClass x d n raw G := by
  apply originalX_homology4_ext x d n raw
  intro p
  exact (originalXProjectedCapClass_positive x d n raw F p).trans
    (originalXProjectedCapClass_positive x d n raw G p).symm

#print axioms originalXProductCap_closed
#print axioms originalXProjectedCapClass_positive
#print axioms originalXProjectedCapClass_independent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
