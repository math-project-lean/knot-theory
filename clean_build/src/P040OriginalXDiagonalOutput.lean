import P040OriginalXCT06Normalization
import P040OriginalXAllCompactCap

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

def originalXDiagonalCapOutput : DiagonalCapOutput Y (originalRationalPositiveClass x d n raw) where
  tube := T
  tube_open := originalXTube_open x d n raw
  diagonal_mem := originalXTube_diagonal x d n raw
  normal_path := originalXTubeProjectionHomotopy x d n raw
  thom := τ
  thom_closed := hτ
  product_support_cycle := originalXGlobalProductCycle x d n raw (originalXGlobalProductFamily x d n raw)
  product_representative := originalXGlobalProductRepresentative x d n raw (originalXGlobalProductFamily x d n raw)
  product_readback := originalXGlobalProductRepresentative_readback x d n raw (originalXGlobalProductFamily x d n raw)
  cap_closed := originalXProductCap_closed x d n raw (originalXGlobalProductFamily x d n raw)
  projection_normalization :=
    (originalXProjectedCapClass_readback x d n raw (originalXGlobalProductFamily x d n raw)).symm.trans
      (originalXProjectedCapClass_eq_CT06 x d n raw TD hTD (originalXGlobalProductFamily x d n raw))
  radial_support := compactDiagonalSupport Y T (originalXTube_open x d n raw) (originalXTube_diagonal x d n raw)

include TD hTD in
theorem originalXAllCompactCT06_normalization
    (C : Set (originalXTop x d n raw)) (hC : IsCompact C)
    (F : OriginalXCompactProductFamily x d n raw C) :
    originalXCompactCapMap x d n raw C hC (originalXCompactFamilyTubeClass x d n raw C hC F) =
      (absoluteRestriction Y 4 C).hom (originalRationalPositiveClass x d n raw) :=
  (originalXCompactThomCap_normalization x d n raw C hC (originalXGlobalProductFamily x d n raw) F).trans
    (congrArg (absoluteRestriction Y 4 C).hom
      (originalXProjectedCapClass_eq_CT06 x d n raw TD hTD (originalXGlobalProductFamily x d n raw)))

#print axioms originalXDiagonalCapOutput
#print axioms originalXAllCompactCT06_normalization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
