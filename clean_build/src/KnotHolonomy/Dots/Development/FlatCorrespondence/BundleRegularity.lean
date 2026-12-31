import KnotHolonomy.Dots.Development.FlatCorrespondence.BundleConnection

/-!
# Native smoothness of the constant-transition bundle connection

The smoothness conclusion is proved in the native Hom(TM,E) bundle charts.
It uses actual smooth section coordinates and actual smooth differentiation,
with the chart-independence theorem already established for the constructed connection.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Bundle Filter Manifold
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (Z : VectorBundleCore ℝ M F ι) [Z.IsContMDiff I ∞]

attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- Actual native Hom-bundle coordinates of the connection equal actual tangent
coordinates of the differentiated local section on their common open chart. -/
theorem coreChartConnection_hom_coordinates
    (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (σ : (x : M) → Z.Fiber x) (x y : M) (hy : y ∈ Z.baseSet (Z.indexAt x))
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun z => (⟨z, σ z⟩ : Z.TotalSpace)) y) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) F Z.Fiber x y x y
      (coreChartConnection I Z σ y) =
    inTangentCoordinates I 𝓘(ℝ, F) id (sectionCoordinate Z (Z.indexAt x) σ)
      (mfderiv I 𝓘(ℝ, F) (sectionCoordinate Z (Z.indexAt x) σ)) x y := by
  have hc := coreChartConnection_in_chart I Z hZ σ (Z.indexAt x) hy hσ
  apply ContinuousLinearMap.ext
  intro v
  have he := DFunLike.congr_fun hc
    ((trivializationAt E (TangentSpace I) x).symmL ℝ y v)
  have hmap : (trivializationAt F Z.Fiber x).continuousLinearMapAt ℝ y =
      Z.coordChange (Z.indexAt y) (Z.indexAt x) y := by
    ext a
    exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      (Z.localTriv (Z.indexAt x)) hy a
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, id_eq,
    TangentBundle.continuousLinearMapAt_model_space, hmap,
    ContinuousLinearMap.comp_apply]
  exact he


/-- The constructed connection is genuinely C∞ in Mathlib's native sense.
The constant transition germ is a proved geometric hypothesis at applications. -/
theorem coreChartConnection_contMDiff
    (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x) :
    CovariantDerivative.ContMDiffCovariantDerivative (coreChartConnection I Z) ∞ := by
  refine ⟨⟨?_⟩⟩
  intro σ hσ
  have hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, σ y⟩ : Z.TotalSpace)) := contMDiffOn_univ.mp (by simpa using hσ)
  apply ContMDiff.contMDiffOn
  intro x
  rw [Bundle.contMDiffAt_section]
  change ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞
    (fun y => ContinuousLinearMap.inCoordinates E (TangentSpace I) F Z.Fiber x y x y
      (coreChartConnection I Z σ y)) x
  have hf : ContMDiffAt I 𝓘(ℝ, F) ∞ (sectionCoordinate Z (Z.indexAt x) σ) x :=
    (Bundle.contMDiffAt_section (IB := I) (E := Z.Fiber) x).mp (hs x)
  have hd := hf.mfderiv_const (m := ∞) (by simp)
  apply hd.congr_of_eventuallyEq
  filter_upwards [(Z.isOpen_baseSet (Z.indexAt x)).mem_nhds (Z.mem_baseSet_at x)] with y hy
  exact coreChartConnection_hom_coordinates I Z hZ σ x y hy
    ((hs y).mdifferentiableAt (by simp))

end KnotHolonomy.Dots.Development.FlatCorrespondence
