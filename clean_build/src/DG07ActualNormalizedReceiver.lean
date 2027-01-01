import DG07OriginalNormalizedSupplier
import DG07DiagonalSupportProduct

universe uRaw36

/-! The concrete DG07 receiving expression for P035. It consumes the
independently normalized original DG03/DG06 operands and the actual PD11
double inverse classes, constructs the relative supported Thom/cross
product on the selected radial support, and applies the designated SC24
prism to prove its scalar comparison. This is the P035 contribution at
the genuine incoming supplier boundary, not a construction of all P040. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap SC20Actual SC22 SC24

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

/-- The actual all-H2 receiving result, including material original
normalizations and support maps. The scalar pairing is proved, not an
input field. -/
structure ActualDG07SC24Result (D6 : OriginalNormalizedDG06Output x d n hn)
    (A B : OriginalH2 x d n hn) : Prop where
  relative_product_closed :
    relativeCochainD (ordinarySubsetPair (tubeRadialSupport x d n hn D6.core A B)ᶜ) 8
      (actualRadialThomCross x d n hn D6.core A B) = 0
  scalar :
    (relativeForget (ordinarySubsetPair (tubeRadialSupport x d n hn D6.core A B)ᶜ) 8
      (actualRadialThomCross x d n hn D6.core A B)).hom D6.core.product_representative =
      originalIntersectionPairing x d n hn A B
  original_relative_cycle :
    (actualDiagonalRelativeThomCross x d n hn D6.core A B).hom
      (((relQ (tubeDiagonalPair D6.core.tube)).iCycles 8).hom D6.core.product_support_cycle) =
      originalIntersectionPairing x d n hn A B
  actual_SC24 :
    (relativeForget (ordinarySubsetPair (tubeRadialSupport x d n hn D6.core A B)ᶜ) 8
      (actualRadialThomCross x d n hn D6.core A B)).hom D6.core.product_representative =
    (originalClassCrossCup x d n hn A B).hom
      ((shuffleOperator (originalDoubleSSet x d n hn) 4).hom
        (originalFundamentalChain x d n hn))
  same_original_Thom : ∀ p : doubleTop x d n hn,
    (originalNormalThomPullback x d n hn D6.thom_normalization.geometry D6.core.thom p).hom
      AD08.OriginalCube.chain = ULift.up (1 : ℚ)
  same_original_product : OriginalPositiveProductClass x d n hn D6.core.tube
    (((relQ (tubeDiagonalPair D6.core.tube)).homologyπ 8).hom D6.core.product_support_cycle)
  radial_support :
    (fun p : doubleTop x d n hn => (p,p)) '' (originalPairSupport x d n hn A B).val ⊆
      interior (originalDiagonalSupport x d n hn D6.core A B).val
  radial_in_tube : (originalDiagonalSupport x d n hn D6.core A B).val ⊆ D6.core.tube

include raw in
/-- The designated actual DG07 call holds for every original rational H2
class, with the original scalar coefficient cast and no replacement PD or
pairing hypothesis. -/
theorem actualSC24_DG07_receiver (D6 : OriginalNormalizedDG06Output x d n hn)
    (A B : OriginalH2 x d n hn) : ActualDG07SC24Result x d n hn D6 A B := by
  have hs := actualRadialThomCross_pairing x d n hn D6.core A B
  have hc := consumeActualSC24OnAllH2 x d n hn raw A B
  exact
    { relative_product_closed := actualRadialThomCross_closed x d n hn D6.core A B
      scalar := hs
      original_relative_cycle := actualDiagonalRelativeThomCross_pairing x d n hn D6.core A B
      actual_SC24 := hs.trans hc.symm
      same_original_Thom := originalNormalizedThom_cube x d n hn D6
      same_original_product := D6.product_normalization
      radial_support := (originalDiagonalSupport_spec x d n hn D6.core A B).1
      radial_in_tube := (originalDiagonalSupport_spec x d n hn D6.core A B).2 }

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
