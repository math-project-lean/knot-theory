import P040OriginalXCT06Normalization
import P040OriginalXDiagonalOutput
import P040DG11PositiveAbsoluteProduct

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


def originalXWholeProductClass : AbsoluteH (Y × Y) 8 :=
  Classical.choose (absolutePositiveUnique (Y × Y) 8
    (originalXProductOrientation x d n raw) (originalX_whole_product_support x d n raw).2.2)

theorem originalXWholeProductClass_positive (q : Y × Y) :
    (absoluteRestriction (Y × Y) 8 {q}).hom (originalXWholeProductClass x d n raw) =
      originalXProductOrientation x d n raw q :=
  (Classical.choose_spec (absolutePositiveUnique (Y × Y) 8
    (originalXProductOrientation x d n raw) (originalX_whole_product_support x d n raw).2.2)).1 q

theorem originalXWholeProductClass_eq_of_positive (a : AbsoluteH (Y × Y) 8)
    (positive : ∀ q : Y × Y, (absoluteRestriction (Y × Y) 8 {q}).hom a =
      originalXProductOrientation x d n raw q) : a = originalXWholeProductClass x d n raw := by
  apply originalX_product_homology8_ext x d n raw
  intro q
  exact (positive q).trans (originalXWholeProductClass_positive x d n raw q).symm

theorem originalXWholeProductClass_family (F : OriginalXGlobalProductFamily x d n raw) :
    (absoluteRestriction (Y × Y) 8 F.carrier).hom (originalXWholeProductClass x d n raw) =
      F.fundamental := by
  apply F.point_separates
  intro q
  change supportRestriction 8 _ (supportRestriction 8 _
    ((absoluteToUnivSupport (Y × Y) 8).hom.hom (originalXWholeProductClass x d n raw))) = _
  rw [supportRestriction_comp]
  exact (originalXWholeProductClass_positive x d n raw q.val).trans (F.positive q).symm

theorem originalXGlobalTubeClass_whole (F : OriginalXGlobalProductFamily x d n raw) :
    (TopPair.singularHomologyMap (P040Sigma.tubeToDiagonalPair Y T) coeff 8).hom
      (originalXGlobalTubeClass x d n raw F) =
        (absoluteRestriction (Y × Y) 8 (originalXDiagonal x d n raw)).hom
          (originalXWholeProductClass x d n raw) := by
  rw [originalXGlobalTubeClass_ambient, ←originalXWholeProductClass_family x d n raw F]
  exact supportRestriction_comp 8 _ _ _

variable (TD : TopologyData d.disk) (hTD : TD.Conditions)

theorem originalXDiagonalCapOutput_ambient :
    (TopPair.singularHomologyMap (P040Sigma.tubeToDiagonalPair Y T) coeff 8).hom
      (((relQ (tubeDiagonalPair T)).homologyπ 8).hom
        (originalXDiagonalCapOutput x d n raw TD hTD).product_support_cycle) =
      (absoluteRestriction (Y × Y) 8 (originalXDiagonal x d n raw)).hom
        (originalXWholeProductClass x d n raw) := by
  change (TopPair.singularHomologyMap _ coeff 8).hom
    (((relQ (tubeDiagonalPair T)).homologyπ 8).hom
      (originalXGlobalProductCycle x d n raw (originalXGlobalProductFamily x d n raw))) = _
  rw [originalXGlobalProductCycle_class]
  exact originalXGlobalTubeClass_whole x d n raw (originalXGlobalProductFamily x d n raw)

include TD hTD in
theorem originalXFundamentalShuffle_class
    (c d' : (awQChains Y).X 4)
    (hc : ((awQChains Y).d 4 3).hom c = 0) (hd : ((awQChains Y).d 4 3).hom d' = 0)
    (hcF : P040DG11.absoluteCycleClass Y 3 c hc = originalRationalPositiveClass x d n raw)
    (hdF : P040DG11.absoluteCycleClass Y 3 d' hd = originalRationalPositiveClass x d n raw) :
    P040DG11.absoluteShuffleClass44 Y Y c d' hc hd = originalXWholeProductClass x d n raw := by
  apply originalXWholeProductClass_eq_of_positive x d n raw
  intro q
  apply absoluteShuffle_positive44 Y e ec (originalXNormalBox x d n raw) c d' hc hd
  · intro p
    rw [hcF]
    exact originalXCT06Positive_point x d n raw TD hTD p
  · intro p
    rw [hdF]
    exact originalXCT06Positive_point x d n raw TD hTD p

#print axioms originalXWholeProductClass_family
#print axioms originalXDiagonalCapOutput_ambient
#print axioms originalXFundamentalShuffle_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
