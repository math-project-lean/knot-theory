import DualSpan036
import OriginalDiagonal
import OutgoingEndpointSymbol
import ExceptionalMatrix036
import ConeRegularSite036
import PairRepresentative036
import WindowPanel
import EvaluationCycle036
import PositiveClass036
import EulerTrace036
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
local notation "D₀" => actual_CT02Data_fromRaw x d n S
local notation "D₆" => actual_CT06Data_fromRaw x d n S
local notation "Eℤ" => integralBasis (D₀) (D₆)
local notation "P₀" => Xp x d S.completion

open CT06NativeCapHomology CT06IntersectionPreservation

def markedTwo (i : ActualDoublePoint d.disk) : HC (S₀) 2 :=
  (homologyCoefficientMap (P₀).right 2).hom ((Eℤ) i)

theorem dual_coordinate (i : ActualDoublePoint d.disk) :
    ∃ (a : Cs (S₀) 2) (ha : ClosedC a),
      (∀ j, period a ha (markedTwo x d n S j) = if i = j then (-1 : ℂ) else 0) ∧
      (∀ (b : Cs (S₀) 2) (hb : ClosedC b),
        period (awCup (S₀) 2 2 a b) (aw_closed a b ha hb) (originalRationalPositiveClass x d n S)
          = period b hb (markedTwo x d n S i)) := by
  obtain ⟨T,hT⟩ := Knot036.Numbers.topology_exists d.disk
  let q := ((D₆).capEquiv T hT).symm ((Eℤ) i)
  obtain ⟨a,ha,he,hc⟩ := from_integer_dual (P₀) (CT06OriginalPositiveClass x d n S) q
  refine ⟨a,ha,?_,?_⟩
  · intro j
    have hh := he ((Eℤ) j)
    have hi : CT06AbsoluteEvaluation.absoluteEvaluate (P₀)
        ((CT06OriginalAbsoluteForgetSquare.forgetTwo (P₀)).hom q) ((Eℤ) j) =
        if i = j then (-1:ℤ) else 0 := original_diagonal x d n S T hT i j
    rw [hi] at hh
    refine hh.trans ?_
    split <;> simp
  · intro b hb
    have hr : D_X (P₀) (CT06OriginalPositiveClass x d n S) q = (Eℤ) i :=
      ((D₆).capEquiv T hT).apply_symm_apply _
    have hh := hc b hb
    rw [hr] at hh
    exact hh

theorem middle_card_basis :
    Nonempty (Module.Basis (ActualDoublePoint d.disk) ℚ (HC (S₀) 2)) :=
  ⟨actualRationalBasis (M₀) 2 (Eℤ)⟩

#print axioms markedTwo
#print axioms dual_coordinate
#print axioms middle_card_basis
end Knot036.Pairing
end
