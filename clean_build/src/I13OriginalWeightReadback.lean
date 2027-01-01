import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I13PhysicalDistributionEquivalences

/-! Exact pointwise and chart-support readback of the retained positive
scalar core equivalences. The same base weight is used in both target slots. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace I13OriginalWeightReadback
open NativeCompactCore NativePositiveWeights
universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
variable {F : A.Chart → Type v} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable (R : NativeLinearTransport A F) (w : BaseWeight A)

theorem core_pointwise (s : Core A F R) (i : A.Chart) (x : A.Model) :
    (coreEquiv R w s).val i x = w.val (A.projection i x) • s.val i x := rfl

theorem core_reciprocal_pointwise (s : Core A F R) (i : A.Chart) (x : A.Model) :
    ((coreEquiv R w).symm s).val i x = (w.val (A.projection i x))⁻¹ • s.val i x := rfl

theorem core_zero_iff (s : Core A F R) (i : A.Chart) (x : A.Model) :
    (coreEquiv R w s).val i x = 0 ↔ s.val i x = 0 := by
  rw [core_pointwise, smul_eq_zero]
  simp only [ne_of_gt (w.pos _), false_or]

theorem core_chart_support (s : Core A F R) (i : A.Chart) :
    Function.support ((coreEquiv R w s).val i) = Function.support (s.val i) := by
  ext x
  exact not_congr (core_zero_iff R w s i x)

theorem core_chart_tsupport (s : Core A F R) (i : A.Chart) :
    tsupport ((coreEquiv R w s).val i) = tsupport (s.val i) := by
  unfold tsupport
  rw [core_chart_support]

theorem core_deck (s : Core A F R) (i : A.Chart) (a : ZMod (A.order i))
    (x : A.Model) (hx : x ∈ A.domain i) :
    (coreEquiv R w s).val i (A.deck i a x) = R.deck i a x ((coreEquiv R w s).val i x) :=
  (coreEquiv R w s).property.2.1.1 i a x hx

theorem core_overlap (s : Core A F R) (a : A.Arrow) (x : A.Model)
    (hx : x ∈ A.arrowDomain a) :
    (coreEquiv R w s).val (A.targetChart a) (A.arrow a x) =
      R.overlap a x ((coreEquiv R w s).val (A.sourceChart a) x) :=
  (coreEquiv R w s).property.2.1.2 a x hx

variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
variable (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2)
  (H : NativeHodgeTwoData A V)

theorem target_pointwise (s : ActualNativeCores.Target A V B Ra H R0)
    (i : A.Chart) (x : A.Model) :
    (targetEquiv R0 Ra H w s).1.val i x = w.val (A.projection i x) • s.1.val i x ∧
    (targetEquiv R0 Ra H w s).2.val.val i x = w.val (A.projection i x) • s.2.val.val i x :=
  ⟨rfl, rfl⟩

theorem target_chart_tsupport (s : ActualNativeCores.Target A V B Ra H R0) (i : A.Chart) :
    tsupport ((targetEquiv R0 Ra H w s).1.val i) = tsupport (s.1.val i) ∧
    tsupport ((targetEquiv R0 Ra H w s).2.val.val i) = tsupport (s.2.val.val i) :=
  ⟨core_chart_tsupport R0.toNativeLinearTransport w s.1 i,
    core_chart_tsupport Ra.toNativeLinearTransport w s.2.val i⟩

#print axioms core_chart_tsupport
#print axioms target_chart_tsupport
end I13OriginalWeightReadback
end KnotHolonomy.ContractRevision20261117.SourceForward0306
