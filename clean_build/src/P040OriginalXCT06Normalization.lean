import P040OriginalXProjectedCap
import P040OriginalXPositiveCharts
import P040NativePD04MarkBridge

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
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open P040OriginalX CT06ActualIsomorphisms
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


variable (TD : TopologyData d.disk) (hTD : TD.Conditions)

/- The unchanged CT06 integral positive class, with literal coefficients,
restricts to the primitive in its exact native positive GP02 chart. -/
include TD hTD in
theorem originalXCT06Positive_point (p : Y) :
    (absoluteRestriction Y 4 {p}).hom (originalRationalPositiveClass x d n raw) =
      primitivePointOrientation 4 PD04.literalFourClass e ec p := by
  have h := originalRationalPositiveClass_point x d n raw
    (actual_CT06Data_fromRaw x d n raw) TD hTD p
  rw [absoluteRestriction_is_quotient]
  refine h.trans ?_
  unfold primitivePointOrientation
  apply congrArg (integerToRationalRelativeH ({p}ᶜ : Set Y) 4).hom
  exact (originalXPositiveChart_nativeMark x d n raw p).symm.trans
    (nativeChart_mark_eq_physical (e p) p (ec p))

/- Point detection identifies the computed, normalized actual diagonal
cap with the original CT06 positive class. There is no normalization premise. -/
include TD hTD in
theorem originalXProjectedCapClass_eq_CT06
    (F : OriginalXGlobalProductFamily x d n raw) :
    originalXProjectedCapClass x d n raw F = originalRationalPositiveClass x d n raw := by
  apply originalX_homology4_ext x d n raw
  intro p
  exact (originalXProjectedCapClass_positive x d n raw F p).trans
    (originalXCT06Positive_point x d n raw TD hTD p).symm

#print axioms originalXCT06Positive_point
#print axioms originalXProjectedCapClass_eq_CT06
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
