import P040DG11OriginalXRelativeSignedSum
import P040DG11AbsoluteSignedSum
import P040OriginalXSurfacePairing
import P040DG11LocalChartCube

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
open Set Metric CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open scoped TensorProduct ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P040DG11 P040FourOrientation
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
attribute [local instance] GP031045V2.quotientTopology
open KnotHolonomy.Dots.SharedGeometry DG01 DG01.RationalCap DG07 P040DG03 P040DG06 Coefficient TE03.PureAW
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) 
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => originalXTop x d n raw
local instance : ChartedSpace E4 (ActualTwoCapAttachment x d raw.completion) :=
  (actualGP02 x d n raw).ordinaryCharts
local instance : IsManifold 𝓘(ℝ,E4) ∞ (ActualTwoCapAttachment x d raw.completion) :=
  (actualGP02 x d n raw).ordinaryManifold
local instance : T2Space Y := (actualGP02 x d n raw).hausdorff

theorem originalX_absolute_signed_sum
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    (a b : C(S,Y))
    (C : ∀ p : pairCoincidences Y a b, ActualTransverseChart Y (fourPointChart (originalXPhysicalTopForm x d n raw)) a b p)
    [Fintype (pairCoincidences Y a b)]
    (c : (awQChains (TopCat.of S)).homology 4)
    (fundamental : ∀ p : pairCoincidences Y a b,
      (PD06.absoluteRestriction S 4 {p.val}).hom c =
      chartPointClass 4 (C p).chart p.val (C p).point_source PD04.literalFourClass) :
    originalXAmbientThomEvaluation x d n raw
      ((PD06.absoluteRestriction (Y × Y) 4 (actualDiagonal (X:=Y))).hom
        ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom (orderedPairMap a b))) 4).hom c)) =
      ((∑ p : pairCoincidences Y a b,
        (SignType.sign (LinearMap.det (C p).derivative.toLinearMap) : ℤ) : ℤ) : ℚ) := by
  classical
  let F := originalXZeroBallFamily x d n raw a b C
  have hf : ∀ p : pairCoincidences Y a b,
      (PD06.absoluteRestriction S 4 {p.val}).hom c =
      rationalizeSupport 4 {p.val} (F.diagram p).sourcePointClass :=
    fun p => (fundamental p).trans (F.diagram_sourcePointClass p).symm
  have hnrm : ∀ p, originalXAmbientThomEvaluation x d n raw
      ((TopPair.singularHomologyMap (F.diagram p).fibre coeff 4).hom
        (rationalizeSupport 4 _ nativePositiveFour)) = 1 := by
    intro p
    rw [F.diagram_fibre]
    exact originalXAmbient_normal_value x d n raw
      ((originalXNormalBox x d n raw).normalFiberGeometry Y
        (fourPointChart (originalXPhysicalTopForm x d n raw)) (fourPointChart_source (originalXPhysicalTopForm x d n raw))) (a p.val)
  have hs := absolute_rational_signed_sum (TopCat.of S) (TopCat.of (Y × Y))
    (pairCoincidences Y a b) F.finite (actualDiagonal (X:=Y)) (orderedPairMap a b)
    (pairCoincidences_avoids Y a b) F.diagram c hf (originalXAmbientThomEvaluation x d n raw) hnrm
  rw [hs]
  congr 1
  exact Finset.sum_congr rfl (fun p _ => F.diagram_sign p)

#print axioms originalX_absolute_signed_sum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
