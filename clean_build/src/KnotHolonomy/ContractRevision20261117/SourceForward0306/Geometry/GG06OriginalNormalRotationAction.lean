import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualNativePhaseLinear
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06IncomingOriginalCover
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001 SourceOpenCollarGluing
open GG01 GG25Canonical GP01 GG13 GG17 GG13CoverNative GP02
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ) (hn : 0<n)
open SourceNativeDiskRadial SourceNativeProductAngleCover SourceNativeDiskFibers
open SourceNativeAngleCoverDeck SourceNativeDiskPositiveLift SourceNativeNormalRadial SourceActualCapNativeCoverTransition SourceFiniteFourier
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
#check nativeNormalRotation_complex
#print nativeDeckPower
#check IsPrimitiveRoot.pow_inj
#check actualAngleCover_fiber_iff_deck
#print nativeDiskFiberOverCoverEquiv
#check deckRoot_isPrimitiveRoot
def normalDeck (n : ℕ) (k : ℕ) := nativeNormalRotation ((deckRoot n)^k)
theorem normalDeck_zero (v : E2) : normalDeck n 0 v = v := by simp [normalDeck,nativeNormalRotation_one]
theorem normalDeck_add (i j : ℕ) (v : E2) : normalDeck n (i+j) v = normalDeck n i (normalDeck n j v) := by
  apply (Complex.orthonormalBasisOneI.repr.symm.injective)
  change normalComplexCLM _ = normalComplexCLM _
  simp only [normalDeck,nativeNormalRotation_complex,pow_add,mul_assoc]
include hn in
theorem normalDeck_cover (k : ℕ) (v : E2) : coverMap n (normalDeck n k v) = coverMap n v := by
  induction k with
  | zero => rw [normalDeck_zero]
  | succ k ih =>
    rw [show k+1=1+k by omega,normalDeck_add]
    let u := normalDeck n k v
    change coverMap n (nativeNormalRotation ((deckRoot n)^1) u) = _
    rw [pow_one]
    by_cases h : u=0
    · have hz : nativeNormalRotation (deckRoot n) 0 = 0 := (GC01.actualNativeRotationLinear _).map_zero
      rw [h,hz]; exact h ▸ ih
    · let p : puncturedNativeDisk (‖u‖+1) := ⟨u,h,by linarith⟩
      exact (congrArg (fun z : puncturedNativeDisk (‖u‖+1) => z.val) (nativeDiskPositiveDeck_cover n hn _ p)).trans ih
#print axioms normalDeck_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
