import P040DG11AmbientCupTransport
import P040DG11OriginalRationalCross
import P040DG11OriginalThomEvaluation
import P040DG11OriginalProductFundamental
import P040DG11CapCrossEvaluation
import P040WholeProductDiagonalOutput

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
open Set CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap DG07 P040DG03 P040DG06 P040DG06Product TE03.PureAW
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => doubleTop x d n hn
local notation "T" => originalTube x d n hn raw
local notation "P" => originalAmbientDiagonalPair x d n hn
local notation "u" => originalAmbientThomCochain x d n hn raw
local notation "hu" => originalAmbientThomCochain_closed x d n hn raw
local notation "τ" => originalTubeThomCochain x d n hn raw
local notation "hτ" => originalTubeThomCochain_closed x d n hn raw
local instance : T2Space Y := GC01.actualAuxiliaryDouble_hausdorff x d n hn

theorem originalAmbientThomCochain_restrict_class :
    cohomologyClass4 (tubeDiagonalPair T) ((pairChainMap (tubeInclude Y T)).f 4 ≫ u)
      (pullbackCochain4_closed (tubeInclude Y T) u hu) =
      cohomologyClass4 (tubeDiagonalPair T) τ hτ := by
  rw [pullbackCochain4_class (tubeInclude Y T) u hu,
    originalAmbientThomCochain_class,originalTubeThomCochain_class]
  exact ambientThomClass_restrict Y T (originalTube_open x d n hn raw)
    (originalTube_diagonal x d n hn raw) (originalTubeThomClass x d n hn raw)

/-- The original P035 scalar, evaluated on the independently fixed whole
positive product class and the unique ambient extension of the same Thom. -/
theorem originalAmbientCup_pairing (A B : OriginalH2 x d n hn) :
    (((relativeCup44Evaluation P u hu (originalRationalCross x d n hn A B)
      (originalRationalCross_closed x d n hn A B)).hom
      ((PD06.absoluteRestriction (Y × Y) 8 (actualDiagonal (X:=Y))).hom
        (originalWholeProductClass x d n hn raw))).down : ℂ) =
      originalIntersectionPairing x d n hn A B := by
  have h := relativeCup44Evaluation_transport (tubeInclude Y T) u hu τ hτ
    (originalAmbientThomCochain_restrict_class x d n hn raw)
    (originalRationalCross x d n hn A B) (originalRationalCross_closed x d n hn A B)
    (wholeProductCycle x d n hn raw) (wholeProductRepresentative x d n hn raw)
    (wholeProductRepresentative_readback x d n hn raw)
  have hc : (TopPair.singularHomologyMap (tubeInclude Y T) coeff 8).hom
      (((relQ (tubeDiagonalPair T)).homologyπ 8).hom (wholeProductCycle x d n hn raw)) =
      (PD06.absoluteRestriction (Y × Y) 8 (actualDiagonal (X:=Y))).hom
        (originalWholeProductClass x d n hn raw) :=
    wholeNormalizedDG06Output_ambient x d n hn raw
  rw [hc] at h
  exact (congrArg (fun q : coeff => (q.down : ℂ)) h).trans
    (originalTubeCross_rational_evaluation x d n hn
      (wholeNormalizedDG06Output x d n hn raw).core A B)

/-- The positive product in the previous result is exactly the actual
shuffle of the two original SC24/PD11 fundamental representatives. -/
theorem originalAmbientCup_shuffle (A B : OriginalH2 x d n hn) :
    (((originalRationalCross x d n hn A B).hom
      ((rationalAWChains (actualProduct Y Y) 4 4 (pairπ P 4 ≫ u)).hom
        (actualShuffleBidegree Y Y 4 4
          (originalFundamentalChain x d n hn ⊗ₜ[ℚ] originalFundamentalChain x d n hn)))).down : ℂ) =
      originalIntersectionPairing x d n hn A B := by
  have h := relativeCup44Evaluation_absolute (actualProduct Y Y) (actualDiagonal (X:=Y))
    u hu (originalRationalCross x d n hn A B) (originalRationalCross_closed x d n hn A B)
    (actualShuffleBidegree Y Y 4 4
      (originalFundamentalChain x d n hn ⊗ₜ[ℚ] originalFundamentalChain x d n hn))
    (shuffle_absolute_cycle44 Y Y _ _ (originalFundamentalChain_closed x d n hn)
      (originalFundamentalChain_closed x d n hn))
  change (relativeCup44Evaluation P u hu (originalRationalCross x d n hn A B)
    (originalRationalCross_closed x d n hn A B)).hom
    ((PD06.absoluteRestriction (Y × Y) 8 (actualDiagonal (X:=Y))).hom
      (absoluteShuffleClass44 Y Y (originalFundamentalChain x d n hn)
        (originalFundamentalChain x d n hn) (originalFundamentalChain_closed x d n hn)
        (originalFundamentalChain_closed x d n hn))) = _ at h
  rw [originalFundamentalShuffle_class x d n hn raw] at h
  exact (congrArg (fun q : coeff => (q.down : ℂ)) h.symm).trans
    (originalAmbientCup_pairing x d n hn raw A B)

/-- The actual cap/cross bridge: no product class, cap, or scalar equality
has been added as a receiving premise. -/
theorem originalAmbientThom_cappedShuffle (A B : OriginalH2 x d n hn) :
    (((pairπ P 4 ≫ u).hom (actualShuffleBidegree Y Y 2 2
      ((rationalAWChains Y 2 2 (normalizedTwo _ (originalInverseCochain x d n hn A))).hom
          (originalFundamentalChain x d n hn) ⊗ₜ[ℚ]
        (rationalAWChains Y 2 2 (normalizedTwo _ (originalInverseCochain x d n hn B))).hom
          (originalFundamentalChain x d n hn)))).down : ℂ) =
      originalIntersectionPairing x d n hn A B := by
  have h := capCross_evaluation Y Y (actualDiagonal (X:=Y)) u hu
    (originalInverseCochain x d n hn A) (originalInverseCochain x d n hn B)
    (originalInverseCochain_closed x d n hn A) (originalInverseCochain_closed x d n hn B)
    (originalFundamentalChain x d n hn) (originalFundamentalChain x d n hn)
    (originalFundamentalChain_closed x d n hn) (originalFundamentalChain_closed x d n hn)
  exact (congrArg (fun q : coeff => (q.down : ℂ)) h.symm).trans
    (originalAmbientCup_shuffle x d n hn raw A B)

#print axioms originalAmbientThom_cappedShuffle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
