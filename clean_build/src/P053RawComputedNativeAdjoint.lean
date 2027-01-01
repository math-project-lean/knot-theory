import P053RawNativeAdjoint
import P053NativeNormalizedCoefficients

/-! Physical graph transfer with the entire normalized coefficient formula
proved internally from the actual I06 maps. Original G01/G02 packet values
and duality remain literal inputs; no packet/operator equality, local weak
graph or Sobolev gain is a premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option maxErrors 12
open Set Function Filter
open scoped ContDiff Topology BigOperators Matrix.Norms.Elementwise
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets P038Geometry P038NativePacket
open NativePositiveWeights NativeEuclideanL2 NativeFiniteFourier P038.Cutoffs P038.SignedFourier

namespace P053.RawComputedNativeAdjoint
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M)
  (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  (B : NativeAdjointData A F) (metric : NativeMetricData A)
  (C : ∀ i, A.Model → A.Model →L[ℝ] F i →L[ℝ] F i)
  (R0 : NativeOrderedTensorData A F B 0) (Ra : NativeAlternatingTensorData A F B 2)
  (R1 : NativeOrderedTensorData A F B 1) (R2 : NativeOrderedTensorData A F B 2)
  (H : NativeHodgeTwoData A F)
  (hCs : ∀ i, ContDiffOn ℝ ∞ (C i) (A.domain i))
  (hCa : ∀ (a : A.Arrow) (z : A.Model), z ∈ A.arrowDomain a → ∀ w v,
    B.transition a z (C (A.sourceChart a) z w v) =
      fderiv ℝ (fun y => (B.transition a y).toContinuousLinearMap) z w v +
        C (A.targetChart a) (A.arrow a z) (A.derivative a z w) (B.transition a z v))
  (hCd : ∀ (i : A.Chart) (k : ZMod (A.order i)) (z : A.Model), z ∈ A.domain i → ∀ w v,
    B.deck i k (C i z w v) = C i (A.deck i k z) (A.deckDerivative i k z w) (B.deck i k v))
  (hLift : ∀ i j x y, x ∈ A.domain i → y ∈ A.domain j →
    A.projection i x = A.projection j y →
      ∃ a, A.sourceChart a = i ∧ A.targetChart a = j ∧
        x ∈ A.arrowDomain a ∧ A.arrow a x = y)
  {i : A.Chart} {K : Set A.Model} {r : ℕ} (c : NestedCutoffs A i K) (w : BaseWeight A)
  (source : A.Model → NativeOrdered A.dimension 1 (F i) →L[ℝ] NativeE r)
  (sourceInverse : A.Model → NativeE r →L[ℝ] NativeOrdered A.dimension 1 (F i))
  (targetInverse : A.Model → NativeE r →L[ℝ] (F i × NativeAlternating A.dimension 2 (F i)))
  (packetInverse : A.Model → NativeE r →L[ℝ] P038.TargetCoefficientEnergy.Fibre A.dimension (F i))
  (source_inverse : ∀ z ∈ A.domain i, ∀ v, sourceInverse z (source z v) = v)
  (packet_inverse : ∀ z v, P053.DeckReconstruction.pairRead A F i (packetInverse z v) = targetInverse z v)
  (source_smooth : ContDiffOn ℝ ∞ source (A.domain i))
  (target_smooth : ContDiffOn ℝ ∞ targetInverse (A.domain i))
  (packet_smooth : ContDiffOn ℝ ∞ packetInverse (A.domain i))
include target_smooth in
/-- The exact coefficient premise of the generic packet theorem is derived
from the full normalized differential and the unchanged original weight. -/
theorem coefficient_readback (f : (P046.SignedTests.Test A.dimension r)) (z : A.Model) (hz : z ∈ A.domain i) :
    source z (w.val (A.projection i z) • nativeNormalizedAdjoint metric (P053.DeckConnection.actualConnection A F metric C) i
      (fun y => (w.val (A.projection i y))⁻¹ • targetInverse y (f y)) z) =
        P046.Composition.realDifferential (NativeNormalizedCoefficients.realLeading metric i source targetInverse) (NativeNormalizedCoefficients.realZero B metric (P053.DeckConnection.actualConnection A F metric C) i source targetInverse (fun z : A.Model => w.val (A.projection i z))) f z :=
  NativeNormalizedCoefficients.weighted_coefficients B metric (P053.DeckConnection.actualConnection A F metric C) i source targetInverse (fun z : A.Model => w.val (A.projection i z)) f z
    (((w.smooth i).contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp))
    (w.pos (A.projection i z)).ne'
    ((target_smooth.contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp))
    (f.smooth'.contDiffAt.differentiableAt (by simp))

variable
  (sourceReconstruct : (P046.SignedTests.Test A.dimension r) → P038.RawChartCore.Stage R1 i c.outer.carrier)
  (targetReconstruct : (P046.SignedTests.Test A.dimension r) → P038.TargetChartCore.Stage R0 Ra R2 H i c.outer.carrier)
  (source_readback : ∀ f, (sourceReconstruct f).val.val i =
    average A (fun j => NativeOrdered A.dimension 1 (F j)) R1.toNativeLinearTransport i
      (fun z => c.outer.value z • sourceInverse z (f z)))
  (target_readback : ∀ f, (fun z => (((targetReconstruct f).val.1.val i z) Fin.elim0,
    (targetReconstruct f).val.2.val.val i z)) =
      (fun z => P053.DeckReconstruction.pairRead A F i
        (average A (fun j => P038.TargetCoefficientEnergy.Fibre A.dimension (F j))
          (P038.NativeProductTransport.transport A
            (fun j => NativeOrdered A.dimension 0 (F j))
            (fun j => NativeAlternating A.dimension 2 (F j))
            R0.toNativeLinearTransport Ra.toNativeLinearTransport) i
          (fun y => c.outer.value y • packetInverse y (f y)) z)))
  {Source Target : Type*}
  (sourcePair : Source → (ActualNativeCores.Source A F B R1) → ℝ) (targetPair : Target → (ActualNativeCores.Target A F B Ra H R0) → ℝ)
  (s : ℤ) (localizeSource : Source → Chart A.dimension r s)
  (localizeTarget : Target → Chart A.dimension r s)
  (source_duality : ∀ u f, P046.SignedTests.distribution A.dimension r s (localizeSource u) f =
    sourcePair u (sourceReconstruct f).val)
  (target_duality : ∀ u f, P046.SignedTests.distribution A.dimension r s (localizeTarget u) f =
    targetPair u (targetReconstruct f).val)
include hLift source_inverse packet_inverse packet_smooth source_smooth target_smooth
  source_readback target_readback source_duality target_duality

/-- Same E27 chart equation from the full native physical equation. All
lower coefficient terms and the native reconstruction identity are proved. -/
theorem full_physical_graph_to_E27 (u : Source) (Pu : Target)
    (hPu : ∀ a : (ActualNativeCores.Target A F B Ra H R0), sourcePair u
      (RawNativeAdjoint.weightedCoreAdjoint A F B metric C R0 Ra R1 H hCs hCa hCd w a) =
        targetPair Pu a) :
    P053.E27.OriginalGraph (A:=A) (r:=r) c (NativeNormalizedCoefficients.realLeading metric i source targetInverse) (NativeNormalizedCoefficients.realLeading_smooth B metric i source targetInverse source_smooth target_smooth) (NativeNormalizedCoefficients.realZero B metric (P053.DeckConnection.actualConnection A F metric C) i source targetInverse (fun z : A.Model => w.val (A.projection i z))) (NativeNormalizedCoefficients.realZero_smooth B metric (P053.DeckConnection.actualConnection A F metric C) i source targetInverse source_smooth target_smooth (fun z : A.Model => w.val (A.projection i z)) (w.smooth i) (fun z _ => (w.pos (A.projection i z)).ne') (hCs i) (P026LC.nativeLC_smooth A metric i)) s
      (localizeSource u) (localizeTarget Pu) := by
  exact RawNativeAdjoint.full_physical_graph_to_E27
    (A:=A) (F:=F) (B:=B) (metric:=metric) (C:=C)
    (R0:=R0) (Ra:=Ra) (R1:=R1) (H:=H) (hCs:=hCs) (hCa:=hCa) (hCd:=hCd) (R2:=R2)
    (hLift:=hLift)
    (c:=c) (w:=w) (LC:=(NativeNormalizedCoefficients.realLeading metric i source targetInverse)) (hLC:=(NativeNormalizedCoefficients.realLeading_smooth B metric i source targetInverse source_smooth target_smooth)) (LZ:=(NativeNormalizedCoefficients.realZero B metric (P053.DeckConnection.actualConnection A F metric C) i source targetInverse (fun z : A.Model => w.val (A.projection i z)))) (hLZ:=(NativeNormalizedCoefficients.realZero_smooth B metric (P053.DeckConnection.actualConnection A F metric C) i source targetInverse source_smooth target_smooth (fun z : A.Model => w.val (A.projection i z)) (w.smooth i) (fun z _ => (w.pos (A.projection i z)).ne') (hCs i) (P026LC.nativeLC_smooth A metric i)))
    (source:=source) (sourceInverse:=sourceInverse) (targetInverse:=targetInverse)
    (packetInverse:=packetInverse) (source_inverse:=source_inverse) (packet_inverse:=packet_inverse)
    (packet_smooth:=packet_smooth)
    (coefficient_readback:=coefficient_readback (A:=A) (F:=F) (B:=B) (metric:=metric) (C:=C) (w:=w) (source:=source) (targetInverse:=targetInverse) (target_smooth:=target_smooth))
    (sourceReconstruct:=sourceReconstruct) (targetReconstruct:=targetReconstruct)
    (source_readback:=source_readback) (target_readback:=target_readback)
    (sourcePair:=sourcePair) (targetPair:=targetPair) (s:=s)
    (localizeSource:=localizeSource) (localizeTarget:=localizeTarget)
    (source_duality:=source_duality) (target_duality:=target_duality) u Pu hPu

#print axioms coefficient_readback
#print axioms full_physical_graph_to_E27
end P053.RawComputedNativeAdjoint
