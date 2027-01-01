import EndCriterion036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 13000
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Knot036.Tail
open KnotHolonomy.ContractRevision20261117.SourceForward0306 Knot036.NativeGraph
open P036OriginalTargetDensity NativePositiveWeights P053N12OriginalChannelDifferential
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete

universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
  (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
  (w : ℝ → BaseWeight D.atlas)

theorem rankNil {X : Type*} [TopologicalSpace X] (π : X → D.Base) (r : X → ℝ)
    (onto : Function.Surjective π) (compact : IsCompact {p | r p ≤ 0})
    (cts : ∀ t, Continuous (fun p => (w t).val (π p)))
    (out : ∀ t p, 0 < r p → (w t).val (π p) = Real.exp (t * r p))
    (hh : testEnd D B w (Fin 0 → ℝ)) : hasIndex D B w 0 := by
  have q := index_test D B w π r onto compact cts out (U := (Fin 0 → ℝ)) hh
  rw [zero_real, Nat.cast_zero, neg_zero] at q
  exact q

theorem rankCplx {X : Type*} [TopologicalSpace X] (π : X → D.Base) (r : X → ℝ)
    (onto : Function.Surjective π) (compact : IsCompact {p | r p ≤ 0})
    (cts : ∀ t, Continuous (fun p => (w t).val (π p)))
    (out : ∀ t p, 0 < r p → (w t).val (π p) = Real.exp (t * r p))
    (hh : testEnd D B w (Fin 2 → ℂ)) : hasIndex D B w (-4) := by
  have q := index_test D B w π r onto compact cts out (U := (Fin 2 → ℂ)) hh
  rw [four_real, Nat.cast_ofNat] at q
  exact q

#print axioms rankNil
#print axioms rankCplx
end Knot036.Tail
end
