import I06956ActualCoreConsumerV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I06956V2
set_option linter.unusedSectionVars false
open NativeChartLocalization
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
    {A : NativeAtlasData M} {V : A.Chart → Type v}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    {B : NativeAdjointData A V} {H : NativeHodgeTwoData A V} {g : NativeMetricData A}
    (D : I06Data A V B H g)
/-- Both localized representatives recover the same ORIGINAL overlap law;
no new overlap arrow, chart, or matrix is chosen. -/
theorem source_overlap (R1 : NativeOrderedTensorData A V B 1)
    (s : ActualNativeCores.Source A V B R1) (a : A.Arrow)
    (x : A.Model) (hx : x ∈ A.arrowDomain a)
    :
    unlocalizeFibre (I06.density D (A.targetChart a) (A.arrow a x))
      (D.sourceFrame (A.targetChart a) ⟨A.arrow a x,A.arrow_mem a x hx⟩)
      (source D R1 (A.targetChart a) s ⟨A.arrow a x,A.arrow_mem a x hx⟩) =
    R1.overlap a x
      (unlocalizeFibre (I06.density D (A.sourceChart a) x)
        (D.sourceFrame (A.sourceChart a) ⟨x,A.arrowDomain_subset a hx⟩)
        (source D R1 (A.sourceChart a) s ⟨x,A.arrowDomain_subset a hx⟩)) := by
  exact (source_inverse D R1 (A.targetChart a) s ⟨A.arrow a x,A.arrow_mem a x hx⟩).trans
    ((s.property.2.1.2 a x hx).trans
      (congrArg (R1.overlap a x) (source_inverse D R1 (A.sourceChart a) s
        ⟨x,A.arrowDomain_subset a hx⟩).symm))
/-- No norm-preservation assertion: the exact factor is rho times the frame norm. -/
theorem source_density_norm (R1 : NativeOrderedTensorData A V B 1)
    (i : A.Chart) (s : ActualNativeCores.Source A V B R1) (x : A.domain i) :
    ‖source D R1 i s x‖^2 = I06.density D i x * ‖D.sourceFrame i x (s.val i x)‖^2 :=
  localizeFibre_norm_sq _ (le_of_lt (I06956.metricDensity_positive g i x x.property)) _ _
theorem target_roundtrip (i : A.Chart) (x : A.domain i)
    (v : EuclideanSpace ℝ (Fin (D.targetDimension i))) :
    localizeFibre (I06.density D i x) (D.targetFrame i x)
      (unlocalizeFibre (I06.density D i x) (D.targetFrame i x) v) = v :=
  localize_unlocalize _ (I06956.metricDensity_positive g i x x.property) _ _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.I06956V2
