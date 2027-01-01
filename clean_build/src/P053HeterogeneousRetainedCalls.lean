import P053E29RetainedI13
import P053RetainedPrincipalSymbol
import P053RetainedOrderedPackets
import P053RawComputedNativeAdjoint
import P053HeterogeneousE27
import P053GuardedWholeFamily

/- Original unverified source: P053RetainedPhysicalCoefficients.lean. Named declarations retained. -/
#check "P053RetainedPhysicalCoefficients_BLOCK_BEGIN"
/-! Original retained reference connection, weighted physical adjoint and
actual E27 leading/zero coefficients. The full original atlas includes the
axis and both metric orientation signs. No graph or ellipticity estimate
is an added premise. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped Topology ContDiff InnerProductSpace Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeFiniteJets NativeEuclideanL2 NativeSobolevCompletion NativePositiveWeights P038.Cutoffs P038.SignedFourier
namespace P053.RetainedPhysicalGraph
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]

/-- Actual original reference coefficient and metric LC. -/
def connection := DeckConnection.actualConnection (originalNativeAtlas S)
  (OriginalNativeColour S) (originalNativeMetric S hS) (originalUnifiedCoefficient S hS)

def weightedAdjoint (w : BaseWeight (originalNativeAtlas S)) :
    E29RetainedI13.targetCore S hS →ₗ[ℝ] E29RetainedI13.sourceCore S :=
  RawNativeAdjoint.weightedCoreAdjoint (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) (originalNativeMetric S hS) (originalUnifiedCoefficient S hS)
    (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 1)
    (RetainedHodge.hodgeTwo S hS) (originalUnifiedCoefficient_smooth S hS)
    (RetainedConnection.original_colour_arrow S hS) (RetainedConnection.original_colour_deck S hS) w

 theorem weightedAdjoint_original (w : BaseWeight (originalNativeAtlas S))
    (a : E29RetainedI13.targetCore S hS) (i : (originalNativeAtlas S).Chart)
    (z : NativeE 4) (hz : z ∈ (originalNativeAtlas S).domain i) :
    (weightedAdjoint S hS w a).val i z =
      w.val ((originalNativeAtlas S).projection i z) •
        P038Geometry.nativeNormalizedAdjoint (originalNativeMetric S hS) (originalNativeConnection S hS) i
          (fun y => (w.val ((originalNativeAtlas S).projection i y))⁻¹ •
            (a.1.val i y Fin.elim0,a.2.val.val i y)) z := by
  have h := RawNativeAdjoint.weightedCoreAdjoint_readback
    (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S)
    (originalNativeMetric S hS) (originalUnifiedCoefficient S hS)
    (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 1)
    (RetainedHodge.hodgeTwo S hS) (originalUnifiedCoefficient_smooth S hS)
    (RetainedConnection.original_colour_arrow S hS) (RetainedConnection.original_colour_deck S hS) w a i z hz
  exact h.trans (congrArg (fun v => w.val ((originalNativeAtlas S).projection i z) • v)
    (ConnectionEquality.nativeNormalizedAdjoint_eq (connection S hS) (originalNativeConnection S hS)
      i z rfl (RetainedConnection.original_tangent S hS i z hz) (originalNativeMetric S hS) _))

abbrev leading (i : (originalNativeAtlas S).Chart) := RetainedPrincipalSymbol.realLeading S hS i

def zero (w : BaseWeight (originalNativeAtlas S)) (i : (originalNativeAtlas S).Chart) :=
  NativeNormalizedCoefficients.realZero (originalNativeAdjoint S) (originalNativeMetric S hS)
    (connection S hS) i (RetainedFrame.originalPhysicalSource S hS i)
    (RetainedFrame.originalPhysicalTargetInverse S hS i)
    (fun z => w.val ((originalNativeAtlas S).projection i z))

 theorem leading_smooth (i : (originalNativeAtlas S).Chart) (j : Fin 4) :
    ContDiffOn ℝ ∞ (leading S hS i j) ((originalNativeAtlas S).domain i) :=
  NativeNormalizedCoefficients.realLeading_smooth (originalNativeAdjoint S) (originalNativeMetric S hS) i
    (RetainedFrame.originalPhysicalSource S hS i) (RetainedFrame.originalPhysicalTargetInverse S hS i)
    (RetainedFrame.originalPhysicalSource_smooth S hS i)
    (RetainedFrame.originalPhysicalTargetInverse_smooth S hS i) j

 theorem zero_smooth (w : BaseWeight (originalNativeAtlas S)) (i : (originalNativeAtlas S).Chart) :
    ContDiffOn ℝ ∞ (zero S hS w i) ((originalNativeAtlas S).domain i) :=
  NativeNormalizedCoefficients.realZero_smooth (originalNativeAdjoint S) (originalNativeMetric S hS)
    (connection S hS) i (RetainedFrame.originalPhysicalSource S hS i)
    (RetainedFrame.originalPhysicalTargetInverse S hS i)
    (RetainedFrame.originalPhysicalSource_smooth S hS i)
    (RetainedFrame.originalPhysicalTargetInverse_smooth S hS i)
    (fun z => w.val ((originalNativeAtlas S).projection i z)) (w.smooth i)
    (fun z _ => (w.pos _).ne') (originalUnifiedCoefficient_smooth S hS i)
    (P026LC.nativeLC_smooth (originalNativeAtlas S) (originalNativeMetric S hS) i)

 theorem principal_det (i : (originalNativeAtlas S).Chart) (z : NativeE 4)
    (hz : z ∈ (originalNativeAtlas S).domain i) (ξ : NativeE 4) (hξ : ξ ≠ 0) :
    IsUnit (I07FourierCore.p1dag (I07FourierCore.complexifyCoefficients (leading S hS i)) z ξ).det :=
  RetainedPrincipalSymbol.principal_det S hS i z hz ξ hξ


#print axioms weightedAdjoint_original
#print axioms leading_smooth
#print axioms zero_smooth
#print axioms principal_det
end P053.RetainedPhysicalGraph

end -- close original noncomputable section

/- Original unverified source: P053HeterogeneousRetainedCalls.lean. Named declarations retained. -/
#check "P053HeterogeneousRetainedCalls_BLOCK_BEGIN"
/-! The actual original full retained atlas, including the axis, supplies
these E27 slots. The original core chi/eta are refined only by the proved
finite guarded partition. No ellipticity or local gain is an input. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000
open Set Function
open scoped Matrix.Norms.Elementwise Topology ContDiff BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativePositiveWeights P038.Cutoffs P038.SignedFourier
namespace P053.RetainedLocalCalls
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
  {i : (originalNativeAtlas S).Chart} {K : Set (NativeE 4)}
  (c : NestedCutoffs (originalNativeAtlas S) i K) (w : BaseWeight (originalNativeAtlas S))

def call : HeterogeneousE27.LocalCall 4 12 :=
  HeterogeneousE27.ofAtlas c
    (RetainedPhysicalGraph.leading S hS i) (RetainedPhysicalGraph.leading_smooth S hS i)
    (RetainedPhysicalGraph.principal_det S hS i)
    (RetainedPhysicalGraph.zero S hS w i) (RetainedPhysicalGraph.zero_smooth S hS w i) rfl

theorem value_same_E27 (s : ℤ) (u f : Chart 4 12 s) :
    (call S hS c w).value s u f =
      E27.localizedValue c (RetainedPhysicalGraph.leading S hS i)
        (RetainedPhysicalGraph.leading_smooth S hS i) (RetainedPhysicalGraph.principal_det S hS i)
        (RetainedPhysicalGraph.zero S hS w i) (RetainedPhysicalGraph.zero_smooth S hS w i) s u f := rfl

theorem inner_same (s : ℤ) (u : Chart 4 12 s) :
    (call S hS c w).inner s u = c.inner.signedMultiplier 12 s u := rfl

#print axioms value_same_E27
#print axioms inner_same
end P053.RetainedLocalCalls

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053WholeLocalCalls
open FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original Geometry.GG41Product
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hn : 0 < n) (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
  (w : BaseWeight (originalNativeAtlas S))

def coreCall (a : P053GuardedWhole.RefinedCoreIndex x d n S hn anchor B) :
    _root_.P053.HeterogeneousE27.LocalCall 4 12 := by
  letI := S.completion.ambientT2
  exact _root_.P053.RetainedLocalCalls.call S hS
    (P053WholeCore.guardedNested x d n S hn anchor B a.1 a.2) w

def coreConstant (s : ℤ) : ℝ := by
  letI := S.completion.ambientT2
  exact _root_.P053.HeterogeneousE27.finiteConstant
    (coreCall x d n S hS hn anchor B w) s

theorem coreConstant_nonneg (s : ℤ) : 0 ≤ coreConstant x d n S hS hn anchor B w s := by
  letI := S.completion.ambientT2
  exact _root_.P053.HeterogeneousE27.finiteConstant_nonneg
    (coreCall x d n S hS hn anchor B w) s

theorem core_actual_bound (s : ℤ)
    (a : P053GuardedWhole.RefinedCoreIndex x d n S hn anchor B) (u f : Chart 4 12 s) :
    ‖(coreCall x d n S hS hn anchor B w a).value s u f‖ ≤
      coreConstant x d n S hS hn anchor B w s * (‖f‖+‖u‖) := by
  letI := S.completion.ambientT2
  exact ((coreCall x d n S hS hn anchor B w a).value_bound s u f).trans
    (mul_le_mul_of_nonneg_right
      (_root_.P053.HeterogeneousE27.le_finiteConstant
        (coreCall x d n S hS hn anchor B w) s a)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)))

#print axioms coreCall
#print axioms core_actual_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053WholeLocalCalls

end -- close original noncomputable section
