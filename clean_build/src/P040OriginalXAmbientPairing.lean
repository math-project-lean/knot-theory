import P040OriginalXAmbientThomEvaluation
import P040OriginalXWholeProductClass
import P040RationalDiagonalEvaluation
import P040DG11CapCrossEvaluation
import P040DG11OriginalClassPairing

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
open scoped Topology ContDiff Manifold TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110 SourceEndpointContracts
open SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open P040OriginalX TE03.PureAW
open DG01 DG01.RationalCap DG07 P040DG03 P040DG05 P040DG06 P040DG11 P040DG11.Coefficient P040FourOrientation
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

local notation "P" => originalXAmbientDiagonalPair x d n raw
local notation "u" => originalXAmbientThomCochain x d n raw
local notation "hu" => originalXAmbientThomCochain_closed x d n raw

theorem originalXAmbientThomCochain_restrict_class :
    cohomologyClass4 (tubeDiagonalPair T) ((pairChainMap (tubeInclude Y T)).f 4 ≫ u)
      (pullbackCochain4_closed (tubeInclude Y T) u hu) =
      cohomologyClass4 (tubeDiagonalPair T) τ hτ := by
  rw [pullbackCochain4_class (tubeInclude Y T) u hu,
    originalXAmbientThomCochain_class,originalXTubeThomCochain_class]
  exact ambientThomClass_restrict Y T (originalXTube_open x d n raw)
    (originalXTube_diagonal x d n raw) (originalXTubeThomClass x d n raw)

variable (TD : TopologyData d.disk) (hTD : TD.Conditions)

include TD hTD in
theorem originalXAmbientCup_pairing
    (a b : qCochain (TopCat.toSSet.obj Y) 2)
    (ha : (awQChains Y).d 3 2 ≫ a = 0) (hb : (awQChains Y).d 3 2 ≫ b = 0)
    (c : (awQChains Y).X 4) (hc : ((awQChains Y).d 4 3).hom c = 0)
    (hcF : absoluteCycleClass Y 3 c hc = originalRationalPositiveClass x d n raw) :
    (relativeCup44Evaluation P u hu (rationalCross22 Y Y a b)
      (rationalCross22_closed Y Y a b ha hb)).hom
      ((PD06.absoluteRestriction (Y × Y) 8 (actualDiagonal (X:=Y))).hom
        (originalXWholeProductClass x d n raw)) = (rationalCup Y 2 2 a b).hom c := by
  let D6 := originalXDiagonalCapOutput x d n raw TD hTD
  have h := relativeCup44Evaluation_transport (tubeInclude Y T) u hu τ hτ
    (originalXAmbientThomCochain_restrict_class x d n raw)
    (rationalCross22 Y Y a b) (rationalCross22_closed Y Y a b ha hb)
    D6.product_support_cycle D6.product_representative D6.product_readback
  have hD : (TopPair.singularHomologyMap (tubeInclude Y T) coeff 8).hom
      (((relQ (tubeDiagonalPair T)).homologyπ 8).hom D6.product_support_cycle) =
      (PD06.absoluteRestriction (Y × Y) 8 (actualDiagonal (X:=Y))).hom
        (originalXWholeProductClass x d n raw) :=
    originalXDiagonalCapOutput_ambient x d n raw TD hTD
  rw [hD] at h
  exact h.trans (rationalDiagonalCap_evaluation Y (originalRationalPositiveClass x d n raw)
    D6 a b ha hb c hc hcF)

include TD hTD in
theorem originalXAmbientCup_shuffle
    (a b : qCochain (TopCat.toSSet.obj Y) 2)
    (ha : (awQChains Y).d 3 2 ≫ a = 0) (hb : (awQChains Y).d 3 2 ≫ b = 0)
    (c d' : (awQChains Y).X 4)
    (hc : ((awQChains Y).d 4 3).hom c = 0) (hd : ((awQChains Y).d 4 3).hom d' = 0)
    (hcF : absoluteCycleClass Y 3 c hc = originalRationalPositiveClass x d n raw)
    (hdF : absoluteCycleClass Y 3 d' hd = originalRationalPositiveClass x d n raw) :
    (rationalCross22 Y Y a b).hom
      ((rationalAWChains (actualProduct Y Y) 4 4 (pairπ P 4 ≫ u)).hom
        (actualShuffleBidegree Y Y 4 4 (c ⊗ₜ[ℚ] d'))) = (rationalCup Y 2 2 a b).hom c := by
  have h := relativeCup44Evaluation_absolute (actualProduct Y Y) (actualDiagonal (X:=Y))
    u hu (rationalCross22 Y Y a b) (rationalCross22_closed Y Y a b ha hb)
    (actualShuffleBidegree Y Y 4 4 (c ⊗ₜ[ℚ] d')) (shuffle_absolute_cycle44 Y Y c d' hc hd)
  change (relativeCup44Evaluation P u hu (rationalCross22 Y Y a b)
    (rationalCross22_closed Y Y a b ha hb)).hom
    ((PD06.absoluteRestriction (Y × Y) 8 (actualDiagonal (X:=Y))).hom
      (absoluteShuffleClass44 Y Y c d' hc hd)) = _ at h
  rw [originalXFundamentalShuffle_class x d n raw TD hTD c d' hc hd hcF hdF] at h
  exact h.symm.trans (originalXAmbientCup_pairing x d n raw TD hTD a b ha hb c hc hcF)

include TD hTD in
theorem originalXAmbientThom_cappedShuffle
    (a b : qCochain (TopCat.toSSet.obj Y) 2)
    (ha : (awQChains Y).d 3 2 ≫ a = 0) (hb : (awQChains Y).d 3 2 ≫ b = 0)
    (c d' : (awQChains Y).X 4)
    (hc : ((awQChains Y).d 4 3).hom c = 0) (hd : ((awQChains Y).d 4 3).hom d' = 0)
    (hcF : absoluteCycleClass Y 3 c hc = originalRationalPositiveClass x d n raw)
    (hdF : absoluteCycleClass Y 3 d' hd = originalRationalPositiveClass x d n raw) :
    (pairπ P 4 ≫ u).hom (actualShuffleBidegree Y Y 2 2
      ((rationalAWChains Y 2 2 (normalizedTwo _ a)).hom c ⊗ₜ[ℚ]
        (rationalAWChains Y 2 2 (normalizedTwo _ b)).hom d')) =
      (rationalCup Y 2 2 a b).hom c :=
  (capCross_evaluation Y Y (actualDiagonal (X:=Y)) u hu a b ha hb c d' hc hd).symm.trans
    (originalXAmbientCup_shuffle x d n raw TD hTD a b ha hb c d' hc hd hcF hdF)

include TD hTD in
theorem originalXAmbientThom_dualCapClasses
    (a b : qCochain (TopCat.toSSet.obj Y) 2)
    (ha : (awQChains Y).d 3 2 ≫ a = 0) (hb : (awQChains Y).d 3 2 ≫ b = 0)
    (c d' : (awQChains Y).X 4)
    (hc : ((awQChains Y).d 4 3).hom c = 0) (hd : ((awQChains Y).d 4 3).hom d' = 0)
    (hcF : absoluteCycleClass Y 3 c hc = originalRationalPositiveClass x d n raw)
    (hdF : absoluteCycleClass Y 3 d' hd = originalRationalPositiveClass x d n raw) :
    originalXAmbientThomEvaluation x d n raw
      ((PD06.absoluteRestriction (Y × Y) 4 (actualDiagonal (X:=Y))).hom
        (absoluteShuffleClass22 Y Y
          ((rationalAWChains Y 2 2 (normalizedTwo _ a)).hom c)
          ((rationalAWChains Y 2 2 (normalizedTwo _ b)).hom d')
          (Absolute.cap22_cycle Y _ (normalizedTwo_closed _ a ha) c hc)
          (Absolute.cap22_cycle Y _ (normalizedTwo_closed _ b hb) d' hd))) =
      ((rationalCup Y 2 2 a b).hom c).down := by
  rw [originalXAmbientThomEvaluation_kronecker]
  exact (rationalPairEvaluation_absolute (actualProduct Y Y) (actualDiagonal (X:=Y)) u hu
    (actualShuffleBidegree Y Y 2 2
      ((rationalAWChains Y 2 2 (normalizedTwo _ a)).hom c ⊗ₜ[ℚ]
        (rationalAWChains Y 2 2 (normalizedTwo _ b)).hom d')) _).trans
      (congrArg ULift.down
        (originalXAmbientThom_cappedShuffle x d n raw TD hTD a b ha hb c d' hc hd hcF hdF))

#print axioms originalXAmbientThom_dualCapClasses
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
