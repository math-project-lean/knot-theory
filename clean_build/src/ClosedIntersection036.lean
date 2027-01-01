import K036FlatSourceChartTests
import K036SourceChartTests
import IncomingBackEnergy
import IncomingEndpointSymbol
import AddedRaw
import ExceptionalSquare036
import GaugePanel
import GaussianAtlas
import MarkedDual036
import TangentZeros036
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Pairing
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold
open P040DG11 P040OriginalX DG01.RationalCap
local instance (X : SSet.{0}) (i : ℕ) : AddCommGroup (SC20Actual.Cochain X i) :=
  inferInstanceAs (AddCommGroup (((X.chainComplex rationalCoeff).X i) ⟶ complexCoeff))

open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261027
open NativeActualArbitraryPairingConsequences NativeActualOriginalIntersectionForm
open NativeActualCompactAmbientH0
open FloerObjects ASDGeometry EndpointIndexContracts
open CT06OriginalCapNaturality CT07Construction CT03RationalCoefficient
open Knot036.Chart
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "M₀" => ActualTwoCapAttachment x d S.completion
local instance : TopologicalSpace (M₀) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "S₀" => (ordinarySSet (M:=(M₀)))

theorem signed_square (a : Cs (S₀) 2) (ha : ClosedC a) :
    (period (awCup (S₀) 2 2 a (SC22.conjugateCochain (S₀) 2 a))
      (aw_closed a _ ha (star_closed a ha)) (originalRationalPositiveClass x d n S)).re =
      -∑ i : ActualDoublePoint d.disk, Complex.normSq (period a ha (markedTwo x d n S i)) := by
  obtain ⟨b⟩ := middle_card_basis x d n S
  exact exceptional_square b (markedTwo x d n S) (originalRationalPositiveClass x d n S)
    (dual_coordinate x d n S) a ha

theorem signed_integral (N : NativeAtlasData (M₀)) (I : OX04Input N) (D : OX04DRInput N I)
    (a : InvariantForm N 2) (ha : OX07.Closed N a) (hr : OX07.IsReal N a)
    (z : Knot036.Pairing.Cycle (nativeSSet N) 4)
    (hz : ((Cx (S₀)).homologyπ 4).hom (nativeCycleImage N 4 z) = originalRationalPositiveClass x d n S) :
    ((integration N I 4 (topWedgeForm N 2 a a)).hom
      (((Cx (nativeSSet N)).iCycles 4).hom z)).re ≤ 0 := by
  have h := real_wedge_period I D a ha hr z
  dsimp only at h
  rw [hz] at h
  rw [h,signed_square x d n S _ (ordinaryDRCochain_closed N I D 2 a ha)]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)

#print axioms signed_square
#print axioms signed_integral
end Knot036.Pairing
end
