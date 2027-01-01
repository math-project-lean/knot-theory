import P040DG11OriginalRelativeSignedSum
import P040DG11AbsoluteSignedSum
import P040DG11OriginalClassPairing
import P040DG11LocalChartCube

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
open Set Metric CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry DG01 DG01.RationalCap DG07 P040DG03 P040DG06 Coefficient TE03.PureAW
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => doubleTop x d n hn
local instance : T2Space Y := GC01.actualAuxiliaryDouble_hausdorff x d n hn

theorem originalDouble_absolute_signed_sum
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    (a b : C(S,Y))
    (C : ∀ p : pairCoincidences Y a b, ActualTransverseChart Y (originalPositiveChart x d n hn) a b p)
    [Fintype (pairCoincidences Y a b)]
    (c : (awQChains (TopCat.of S)).homology 4)
    (fundamental : ∀ p : pairCoincidences Y a b,
      (PD06.absoluteRestriction S 4 {p.val}).hom c =
      chartPointClass 4 (C p).chart p.val (C p).point_source PD04.literalFourClass) :
    originalAmbientThomEvaluation x d n hn raw
      ((PD06.absoluteRestriction (Y × Y) 4 (actualDiagonal (X:=Y))).hom
        ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom (orderedPairMap a b))) 4).hom c)) =
      ((∑ p : pairCoincidences Y a b,
        (SignType.sign (LinearMap.det (C p).derivative.toLinearMap) : ℤ) : ℤ) : ℚ) := by
  classical
  let F := originalDoubleZeroBallFamily x d n hn raw a b C
  have hf : ∀ p : pairCoincidences Y a b,
      (PD06.absoluteRestriction S 4 {p.val}).hom c =
      rationalizeSupport 4 {p.val} (F.diagram p).sourcePointClass :=
    fun p => (fundamental p).trans (F.diagram_sourcePointClass p).symm
  have hnrm : ∀ p, originalAmbientThomEvaluation x d n hn raw
      ((TopPair.singularHomologyMap (F.diagram p).fibre coeff 4).hom
        (rationalizeSupport 4 _ nativePositiveFour)) = 1 := by
    intro p
    rw [F.diagram_fibre]
    exact originalAmbient_normal_value x d n hn raw
      ((originalTubeBoxGeometry x d n hn raw).normalFiberGeometry Y
        (originalPositiveChart x d n hn) (originalPositiveChart_mem x d n hn)) (a p.val)
  have hs := absolute_rational_signed_sum (TopCat.of S) (TopCat.of (Y × Y))
    (pairCoincidences Y a b) F.finite (actualDiagonal (X:=Y)) (orderedPairMap a b)
    (pairCoincidences_avoids Y a b) F.diagram c hf (originalAmbientThomEvaluation x d n hn raw) hnrm
  rw [hs]
  congr 1
  exact Finset.sum_congr rfl (fun p _ => F.diagram_sign p)

def surfacePairLeft {X W V : TopCat.{0}} (a : C(X,V)) : C(X × W,V) :=
  ⟨fun p => a p.1,a.continuous.comp continuous_fst⟩
def surfacePairRight {X W V : TopCat.{0}} (b : C(W,V)) : C(X × W,V) :=
  ⟨fun p => b p.2,b.continuous.comp continuous_snd⟩

include raw in
/-- Closed-source signed count with the actual original cap-inverse
pairing. The original source local orientation obligation is explicit for
the final DG10 and CT09 calls to discharge on their actual surfaces. -/
theorem originalDouble_surface_signed_pairing
    (X W : TopCat.{0}) [T2Space X] [T2Space W] [CompactSpace X] [CompactSpace W]
    (a : C(X,Y)) (b : C(W,Y))
    (C : ∀ p : pairCoincidences Y (surfacePairLeft (W:=W) a) (surfacePairRight (X:=X) b),
      ActualTransverseChart Y (originalPositiveChart x d n hn)
        (surfacePairLeft (W:=W) a) (surfacePairRight (X:=X) b) p)
    [Fintype (pairCoincidences Y (surfacePairLeft (W:=W) a) (surfacePairRight (X:=X) b))]
    (c : (awQChains X).X 2) (e : (awQChains W).X 2)
    (hc : ((awQChains X).d 2 1).hom c = 0) (he : ((awQChains W).d 2 1).hom e = 0)
    (fundamental : ∀ p : pairCoincidences Y (surfacePairLeft (W:=W) a) (surfacePairRight (X:=X) b),
      (PD06.absoluteRestriction (X × W) 4 {p.val}).hom (absoluteShuffleClass22 X W c e hc he) =
      chartPointClass 4 (C p).chart p.val (C p).point_source PD04.literalFourClass) :
    ((∑ p : pairCoincidences Y (surfacePairLeft (W:=W) a) (surfacePairRight (X:=X) b),
        (SignType.sign (LinearMap.det (C p).derivative.toLinearMap) : ℤ) : ℤ) : ℂ) =
      originalIntersectionPairing x d n hn
        ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom a)) 2).hom (absoluteCycleClass X 1 c hc))
        ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom b)) 2).hom (absoluteCycleClass W 1 e he)) := by
  have hs := originalDouble_absolute_signed_sum x d n hn raw (surfacePairLeft (W:=W) a)
    (surfacePairRight (X:=X) b) C (absoluteShuffleClass22 X W c e hc he) fundamental
  have hnat := absoluteShuffleClass22_natural (TopCat.ofHom a) (TopCat.ofHom b) c e hc he
  change (HomologicalComplex.homologyMap
    (qPush (TopCat.ofHom (orderedPairMap (surfacePairLeft (W:=W) a) (surfacePairRight (X:=X) b)))) 4).hom
      (absoluteShuffleClass22 X W c e hc he) = _ at hnat
  rw [hnat] at hs
  have hp := originalAmbientThom_pairing x d n hn raw
    (((originalChainPush (TopCat.ofHom a)).f 2).hom c)
    (((originalChainPush (TopCat.ofHom b)).f 2).hom e)
    (absolute_push_closed (TopCat.ofHom a) 1 c hc) (absolute_push_closed (TopCat.ofHom b) 1 e he)
  have hcast := congrArg (fun q : ℚ => (q:ℂ)) hs
  rw [Rat.cast_intCast] at hcast
  have hfinal := hcast.symm.trans hp
  rw [←absoluteCycleClass_push,←absoluteCycleClass_push] at hfinal
  exact hfinal

#print axioms originalDouble_absolute_signed_sum
#print axioms originalDouble_surface_signed_pairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
