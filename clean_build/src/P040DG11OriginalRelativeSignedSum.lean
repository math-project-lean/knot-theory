import P040DG11ActualZeroBallFamily
import P040OriginalProjectionNormalization
import P040DG11OriginalThomEvaluation

universe uRaw36
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
open Set Function Metric CategoryTheory DifferentialGeometry.Topology
open scoped Topology unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry DG01 DG01.RationalCap DG07 P040DG03 P040DG06 Coefficient
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : T2Space (doubleTop x d n hn) := GC01.actualAuxiliaryDouble_hausdorff x d n hn
variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
variable (a b : C(S,doubleTop x d n hn))

theorem originalDouble_coincidences_compact : IsCompact (pairCoincidences (doubleTop x d n hn) a b) :=
  (isClosed_eq a.continuous b.continuous).isCompact

variable (C : ∀ p : pairCoincidences (doubleTop x d n hn) a b,
  ActualTransverseChart (doubleTop x d n hn) (originalPositiveChart x d n hn) a b p)

def originalDoubleZeroBallFamily :
    ActualZeroBallFamily (doubleTop x d n hn) (originalPositiveChart x d n hn)
      (originalPositiveChart_mem x d n hn) (originalTubeBoxGeometry x d n hn raw) a b C :=
  actualZeroBallFamily _ _ _ _ _ _ (originalDouble_coincidences_compact x d n hn a b) C

include raw C in
theorem originalDouble_coincidences_finite : (pairCoincidences (doubleTop x d n hn) a b).Finite :=
  (originalDoubleZeroBallFamily x d n hn raw a b C).finite

/-- The genuine relative DG11 formula for the same original degree-four
Thom class. The only class readback supplied is the defining positive
local orientation of the actual source relative fundamental class. The
normal +1 and every zero-ball diagram are proved from original DG03. -/
theorem originalDouble_relative_signed_sum
    [Fintype (pairCoincidences (doubleTop x d n hn) a b)]
    (boundary : Set S)
    (avoidBoundary : boundary ⊆ (pairCoincidences (doubleTop x d n hn) a b)ᶜ)
    (c : (TopPair.ofSubset (X:=TopCat.of S) boundary).singularHomology
      (C:=ModuleCat ℚ) DG01.coeff 4)
    (fundamental : ∀ p : pairCoincidences (doubleTop x d n hn) a b,
      supportRestriction DG01.coeff 4 (Set.singleton_subset_iff.mpr p.property)
        (relativeLocalization DG01.coeff 4 boundary (pairCoincidences (doubleTop x d n hn) a b)
          avoidBoundary c) =
      (integerToRationalRelativeH ({p.val}ᶜ) 4).hom
        ((PD05.actualPhysicalChartNormalizingIso 4 (C p).chart p.val (C p).point_source).inv.hom
          PD04.literalFourClass)) :
    originalAmbientThomEvaluation x d n hn raw
      (relativeSupportMap DG01.coeff 4 boundary (actualDiagonal (X:=doubleTop x d n hn))
        (orderedPairMap a b) (fun q hq => pairCoincidences_avoids (doubleTop x d n hn) a b
          (avoidBoundary hq)) c) =
      ((∑ p : pairCoincidences (doubleTop x d n hn) a b,
        (SignType.sign (LinearMap.det (C p).derivative.toLinearMap) : ℤ) : ℤ) : ℚ) := by
  classical
  let F := originalDoubleZeroBallFamily x d n hn raw a b C
  have hf : ∀ p : pairCoincidences (doubleTop x d n hn) a b,
      supportRestriction DG01.coeff 4 (Set.singleton_subset_iff.mpr p.property)
        (relativeLocalization DG01.coeff 4 boundary _ avoidBoundary c) =
      rationalizeSupport 4 {p.val} (F.diagram p).sourcePointClass :=
    fun p => (fundamental p).trans (F.diagram_sourcePointClass p).symm
  have hnrm : ∀ p, originalAmbientThomEvaluation x d n hn raw
      ((TopPair.singularHomologyMap (F.diagram p).fibre DG01.coeff 4).hom
        (rationalizeSupport 4 _ nativePositiveFour)) = 1 := by
    intro p
    rw [F.diagram_fibre]
    exact originalAmbient_normal_value x d n hn raw
      ((originalTubeBoxGeometry x d n hn raw).normalFiberGeometry (doubleTop x d n hn)
        (originalPositiveChart x d n hn) (originalPositiveChart_mem x d n hn)) (a p.val)
  have hs := relative_rational_signed_sum boundary (pairCoincidences (doubleTop x d n hn) a b)
    F.finite (actualDiagonal (X:=doubleTop x d n hn)) (orderedPairMap a b)
    avoidBoundary (pairCoincidences_avoids (doubleTop x d n hn) a b) F.diagram c hf
    (originalAmbientThomEvaluation x d n hn raw) hnrm
  rw [hs]
  congr 1
  exact Finset.sum_congr rfl (fun p _ => F.diagram_sign p)

#print axioms originalDouble_coincidences_finite
#print axioms originalDouble_relative_signed_sum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
