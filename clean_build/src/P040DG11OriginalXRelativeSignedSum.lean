import P040DG11ActualZeroBallFamily
import P040OriginalXAmbientThomEvaluation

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
open scoped ContDiff Manifold
open scoped Topology unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry DG01 DG01.RationalCap DG07 P040DG03 P040DG06 P040DG11 P040DG11.Coefficient P040FourOrientation
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
attribute [local instance] GP031045V2.quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ChartedSpace E4 (ActualTwoCapAttachment x d raw.completion) :=
  (actualGP02 x d n raw).ordinaryCharts
local instance : IsManifold 𝓘(ℝ,E4) ∞ (ActualTwoCapAttachment x d raw.completion) :=
  (actualGP02 x d n raw).ordinaryManifold
local instance : T2Space (originalXTop x d n raw) := (actualGP02 x d n raw).hausdorff
variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
variable (a b : C(S,originalXTop x d n raw))

theorem originalX_coincidences_compact : IsCompact (pairCoincidences (originalXTop x d n raw) a b) :=
  (isClosed_eq a.continuous b.continuous).isCompact

variable (C : ∀ p : pairCoincidences (originalXTop x d n raw) a b,
  ActualTransverseChart (originalXTop x d n raw) (fourPointChart (originalXPhysicalTopForm x d n raw)) a b p)

def originalXZeroBallFamily :
    ActualZeroBallFamily (originalXTop x d n raw) (fourPointChart (originalXPhysicalTopForm x d n raw))
      (fourPointChart_source (originalXPhysicalTopForm x d n raw)) (originalXNormalBox x d n raw) a b C :=
  actualZeroBallFamily _ _ _ _ _ _ (originalX_coincidences_compact x d n raw a b) C

include C in
theorem originalX_coincidences_finite : (pairCoincidences (originalXTop x d n raw) a b).Finite :=
  (originalXZeroBallFamily x d n raw a b C).finite

/-- The genuine relative DG11 formula for the same original degree-four
Thom class. The only class readback supplied is the defining positive
local orientation of the actual source relative fundamental class. The
normal +1 and every zero-ball diagram are proved from original DG03. -/
theorem originalX_relative_signed_sum
    [Fintype (pairCoincidences (originalXTop x d n raw) a b)]
    (boundary : Set S)
    (avoidBoundary : boundary ⊆ (pairCoincidences (originalXTop x d n raw) a b)ᶜ)
    (c : (TopPair.ofSubset (X:=TopCat.of S) boundary).singularHomology
      (C:=ModuleCat ℚ) DG01.coeff 4)
    (fundamental : ∀ p : pairCoincidences (originalXTop x d n raw) a b,
      supportRestriction DG01.coeff 4 (Set.singleton_subset_iff.mpr p.property)
        (relativeLocalization DG01.coeff 4 boundary (pairCoincidences (originalXTop x d n raw) a b)
          avoidBoundary c) =
      (integerToRationalRelativeH ({p.val}ᶜ) 4).hom
        ((PD05.actualPhysicalChartNormalizingIso 4 (C p).chart p.val (C p).point_source).inv.hom
          PD04.literalFourClass)) :
    originalXAmbientThomEvaluation x d n raw
      (relativeSupportMap DG01.coeff 4 boundary (actualDiagonal (X:=originalXTop x d n raw))
        (orderedPairMap a b) (fun q hq => pairCoincidences_avoids (originalXTop x d n raw) a b
          (avoidBoundary hq)) c) =
      ((∑ p : pairCoincidences (originalXTop x d n raw) a b,
        (SignType.sign (LinearMap.det (C p).derivative.toLinearMap) : ℤ) : ℤ) : ℚ) := by
  classical
  let F := originalXZeroBallFamily x d n raw a b C
  have hf : ∀ p : pairCoincidences (originalXTop x d n raw) a b,
      supportRestriction DG01.coeff 4 (Set.singleton_subset_iff.mpr p.property)
        (relativeLocalization DG01.coeff 4 boundary _ avoidBoundary c) =
      rationalizeSupport 4 {p.val} (F.diagram p).sourcePointClass :=
    fun p => (fundamental p).trans (F.diagram_sourcePointClass p).symm
  have hnrm : ∀ p, originalXAmbientThomEvaluation x d n raw
      ((TopPair.singularHomologyMap (F.diagram p).fibre DG01.coeff 4).hom
        (rationalizeSupport 4 _ nativePositiveFour)) = 1 := by
    intro p
    rw [F.diagram_fibre]
    exact originalXAmbient_normal_value x d n raw
      ((originalXNormalBox x d n raw).normalFiberGeometry (originalXTop x d n raw)
        (fourPointChart (originalXPhysicalTopForm x d n raw)) (fourPointChart_source (originalXPhysicalTopForm x d n raw))) (a p.val)
  have hs := relative_rational_signed_sum boundary (pairCoincidences (originalXTop x d n raw) a b)
    F.finite (actualDiagonal (X:=originalXTop x d n raw)) (orderedPairMap a b)
    avoidBoundary (pairCoincidences_avoids (originalXTop x d n raw) a b) F.diagram c hf
    (originalXAmbientThomEvaluation x d n raw) hnrm
  rw [hs]
  congr 1
  exact Finset.sum_congr rfl (fun p _ => F.diagram_sign p)

#print axioms originalX_coincidences_finite
#print axioms originalX_relative_signed_sum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
