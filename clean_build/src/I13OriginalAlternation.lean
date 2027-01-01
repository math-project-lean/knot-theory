import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I13ProjectedCoreConjugation

/-! Naturality of the exact (unaveraged) alternation used in chartGaugeCore.
No half factor, new Hodge normalization, or desired core descent is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff BigOperators

namespace KnotHolonomy.P007I13.OriginalAlternation
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeInvariantSmoothing
universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
variable {q : ℕ}

theorem realAlternationLinear_overlap
    (Ro : NativeOrderedTensorData A V B q) (Ra : NativeAlternatingTensorData A V B q)
    (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a)
    (T : NativeOrdered A.dimension q (V (A.sourceChart a))) :
    realAlternationLinear A.dimension q (V (A.targetChart a))
      (Ro.toNativeLinearTransport.overlap a x T) =
      Ra.toNativeLinearTransport.overlap a x
        (realAlternationLinear A.dimension q (V (A.sourceChart a)) T) := by
  ext w
  change ContinuousMultilinearMap.alternatization (Ro.toNativeLinearTransport.overlap a x T) w =
    (Ra.toNativeLinearTransport.overlap a x (ContinuousMultilinearMap.alternatization T)) w
  rw [Ra.overlap_apply a x hx]
  simp only [ContinuousMultilinearMap.alternatization_apply_apply, map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Ro.overlap_apply a x hx]
  simp [Function.comp_def]

theorem realAlternationLinear_deck
    (Ro : NativeOrderedTensorData A V B q) (Ra : NativeAlternatingTensorData A V B q)
    (i : A.Chart) (d : ZMod (A.order i)) (x : A.Model) (hx : x ∈ A.domain i)
    (T : NativeOrdered A.dimension q (V i)) :
    realAlternationLinear A.dimension q (V i) (Ro.toNativeLinearTransport.deck i d x T) =
      Ra.toNativeLinearTransport.deck i d x (realAlternationLinear A.dimension q (V i) T) := by
  ext w
  change ContinuousMultilinearMap.alternatization (Ro.toNativeLinearTransport.deck i d x T) w =
    (Ra.toNativeLinearTransport.deck i d x (ContinuousMultilinearMap.alternatization T)) w
  rw [Ra.deck_apply i d x hx]
  simp only [ContinuousMultilinearMap.alternatization_apply_apply, map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Ro.deck_apply i d x hx]
  simp [Function.comp_def]

include B in
theorem realAlternationLinear_smooth (i : A.Chart)
    (T : A.Model → NativeOrdered A.dimension q (V i))
    (hT : ContDiffOn ℝ ∞ T (A.domain i)) :
    ContDiffOn ℝ ∞ (fun x => realAlternationLinear A.dimension q (V i) (T x))
      (A.domain i) := by
  letI : FiniteDimensional ℝ (V i) := B.finiteDimensional i
  letI := nativeOrderedFiniteDimensional A.dimension q (V i)
  exact (LinearMap.toContinuousLinearMap (realAlternationLinear A.dimension q (V i))).contDiff.comp_contDiffOn hT

theorem selfDualAlternation_overlap
    (Ro : NativeOrderedTensorData A V B 2) (Ra : NativeAlternatingTensorData A V B 2)
    (H : NativeHodgeTwoData A V) (HL : NativeHodgeTwoLaws A V B Ra H)
    (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a)
    (T : NativeOrdered A.dimension 2 (V (A.sourceChart a))) :
    nativeSelfDualProjection A V H (A.targetChart a) (A.arrow a x)
      (realAlternationLinear A.dimension 2 (V (A.targetChart a))
        (Ro.toNativeLinearTransport.overlap a x T)) =
      Ra.toNativeLinearTransport.overlap a x
        (nativeSelfDualProjection A V H (A.sourceChart a) x
          (realAlternationLinear A.dimension 2 (V (A.sourceChart a)) T)) := by
  rw [realAlternationLinear_overlap Ro Ra a x hx]
  exact nativeSelfDualProjection_overlap A V B H Ra HL a x hx _

theorem selfDualAlternation_deck
    (Ro : NativeOrderedTensorData A V B 2) (Ra : NativeAlternatingTensorData A V B 2)
    (H : NativeHodgeTwoData A V) (HL : NativeHodgeTwoLaws A V B Ra H)
    (i : A.Chart) (d : ZMod (A.order i)) (x : A.Model) (hx : x ∈ A.domain i)
    (T : NativeOrdered A.dimension 2 (V i)) :
    nativeSelfDualProjection A V H i (A.deck i d x)
      (realAlternationLinear A.dimension 2 (V i) (Ro.toNativeLinearTransport.deck i d x T)) =
      Ra.toNativeLinearTransport.deck i d x
        (nativeSelfDualProjection A V H i x (realAlternationLinear A.dimension 2 (V i) T)) := by
  rw [realAlternationLinear_deck Ro Ra i d x hx]
  exact nativeSelfDualProjection_deck A V B H Ra HL i d x hx _

include B in
theorem selfDualAlternation_smooth (H : NativeHodgeTwoData A V) (i : A.Chart)
    (T : A.Model → NativeOrdered A.dimension 2 (V i))
    (hT : ContDiffOn ℝ ∞ T (A.domain i)) :
    ContDiffOn ℝ ∞ (fun x => nativeSelfDualProjection A V H i x
      (realAlternationLinear A.dimension 2 (V i) (T x))) (A.domain i) := by
  exact (nativeSelfDualProjectionCLM_smooth A V H i).clm_apply
    (realAlternationLinear_smooth (B := B) i T hT)

#print axioms realAlternationLinear_overlap
#print axioms realAlternationLinear_deck
#print axioms realAlternationLinear_smooth
#print axioms selfDualAlternation_overlap
#print axioms selfDualAlternation_deck
#print axioms selfDualAlternation_smooth
end KnotHolonomy.P007I13.OriginalAlternation
