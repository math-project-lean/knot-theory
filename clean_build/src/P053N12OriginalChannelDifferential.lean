import P053N12OriginalNativeCompleteness
import P053N12ForwardExtensionUnique
import P053N12RawTargetOriginalTargetNormalization

/-! The fixed original reference differential on any already constructed
physical N01 channel. The positive-trace ordinary core is the accepted I13
producer. Its analytic target convention applies the accepted GG37 map
exactly once; inverse readback recovers the literal ordinary operator.
The whole map is its canonical dense-core extension and is identified
with original material CLMs only through their original complete readback. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalChannelDifferential
open P036OriginalTargetDensity NativeExteriorJets
open P043NativeChannelCores P039OriginalChannelDensity
universe u v
variable (C : OriginalNativeAnalyticChannel.{u,v})
  (BL : NativeAdjointLaws C.atlas C.atlasLaws C.colour C.adjoint)

/-- Literal positive metric trace and unaveraged projected alternation,
    with the original reference connection and weight conjugation. -/
def ordinaryCore : C.SourceCore →ₗ[ℝ] C.TargetCore :=
  I13OriginalNormalizedConjugation.conjugatedOrdinaryCore
    C.atlasLaws BL C.connection C.metric C.reference_smooth C.lc_smooth
    C.actual_first_covariant (C.ordered 0) (C.ordered 1) (C.ordered 2)
    C.alternating2 C.hodge C.hodgeLaws C.weight

/-- The exact analytic genuine target convention used by original A07. -/
def nativeCore : C.SourceCore →ₗ[ℝ] C.TargetCore :=
  I13OriginalNormalizedConjugation.conjugatedNormalizedCore
    C.atlasLaws BL C.connection C.metric C.reference_smooth C.lc_smooth
    C.actual_first_covariant (C.ordered 0) (C.ordered 1) (C.ordered 2)
    C.alternating2 C.hodge C.hodgeLaws C.weight

theorem nativeCore_value (a : C.SourceCore) :
    nativeCore C BL a = normalizeCore (ordinaryCore C BL a) := rfl

/-- Inverse normalization occurs once on the complete pair of core slots. -/
theorem nativeCore_ordinary (a : C.SourceCore) :
    P036OriginalTargetNormalization.toOrdered C.atlas C.colour C.adjoint
      (C.ordered 0) C.alternating2 C.hodge (nativeCore C BL a) = ordinaryCore C BL a :=
  P036OriginalTargetNormalization.toOrdered_normalize
    C.atlas C.colour C.adjoint (C.ordered 0) C.alternating2 C.hodge (ordinaryCore C BL a)

attribute [local instance] P043OriginalCompletionInstances.nativeTargetComplete

/-- Canonical extension of this actual original differential, with no
    arbitrary operator parameter entering the definition. -/
def operator (k : ℕ) : C.SourceSpace k →L[ℝ] C.TargetSpace (k-1) :=
  ((targetInsertionLinear C (k-1)).comp (nativeCore C BL)).extendOfNorm
    (sourceInsertionLinear C k)

/-- An authorized original continuous operator with the literal full-core
    values is this same whole map. Its own operator norm provides the bound. -/
theorem operator_eq_original (k : ℕ)
    (old : C.SourceSpace k →L[ℝ] C.TargetSpace (k-1))
    (readback : ∀ a, old (C.sourceInsertion k a) = C.targetInsertion (k-1) (nativeCore C BL a)) :
    operator C BL k = old :=
  P053.N12ForwardExtensionUnique.extension_eq
    ((targetInsertionLinear C (k-1)).comp (nativeCore C BL)) (sourceInsertionLinear C k)
    (sourceInsertion_denseRange C k) old readback

theorem operator_core_from_original (k : ℕ)
    (old : C.SourceSpace k →L[ℝ] C.TargetSpace (k-1))
    (readback : ∀ a, old (C.sourceInsertion k a) = C.targetInsertion (k-1) (nativeCore C BL a))
    (a : C.SourceCore) :
    operator C BL k (C.sourceInsertion k a) = C.targetInsertion (k-1) (nativeCore C BL a) :=
  P053.N12ForwardExtensionUnique.extension_core
    ((targetInsertionLinear C (k-1)).comp (nativeCore C BL)) (sourceInsertionLinear C k)
    (sourceInsertion_denseRange C k) old readback a

#print axioms ordinaryCore
#print axioms nativeCore
#print axioms nativeCore_ordinary
#print axioms operator
#print axioms operator_eq_original
#print axioms operator_core_from_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalChannelDifferential
