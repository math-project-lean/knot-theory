import KnotHolonomy.Dots.Development.FlatCorrespondence.PullbackConnection
import KnotHolonomy.Dots.Development.FlatCorrespondence.BundleRegularity

/-! Native C-infinity regularity of the constructed connection on the actual pullback bundle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff
open Set Topology Bundle Filter Manifold
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {HN : Type*} [TopologicalSpace HN] (J : ModelWithCorners ℝ V HN)
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (Z : VectorBundleCore ℝ M F ι) [Z.IsContMDiff I ∞]
  (f : ContMDiffMap J I N M ∞)


attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
attribute [local instance] pullbackFlatFiber_addCommGroup pullbackFlatFiber_topologicalAddGroup
  pullbackFlatFiber_continuousSMul pullbackSourceTriv_memAtlas pullbackFlatTriv_memAtlas

/-- Actual Hom-bundle coordinates of the pullback connection equal actual tangent
coordinates of the differentiated pulled-back local coordinate function. -/
theorem pullbackCoreConnection_hom_coordinates
    (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (σ : (x : N) → ((f : N → M) *ᵖ Z.Fiber) x) (x y : N)
    (hy : f y ∈ Z.baseSet (Z.indexAt (f x)))
    (hσ : MDifferentiableAt J (J.prod 𝓘(ℝ, F))
      (fun z => (⟨z, σ z⟩ : TotalSpace F ((f : N → M) *ᵖ Z.Fiber))) y) :
    ContinuousLinearMap.inCoordinates V (TangentSpace J) F ((f : N → M) *ᵖ Z.Fiber) x y x y
      (pullbackCoreConnection I J Z f σ y) =
    inTangentCoordinates J 𝓘(ℝ, F) id (pullbackSectionCoordinate I J Z f (Z.indexAt (f x)) σ)
      (mfderiv J 𝓘(ℝ, F) (pullbackSectionCoordinate I J Z f (Z.indexAt (f x)) σ)) x y := by
  have hc := pullbackCoreConnection_in_chart I J Z f hZ σ (Z.indexAt (f x)) hy hσ
  apply ContinuousLinearMap.ext
  intro v
  have he := DFunLike.congr_fun hc
    ((trivializationAt V (TangentSpace J) x).symmL ℝ y v)
  have hmap : (trivializationAt F ((f : N → M) *ᵖ Z.Fiber) x).continuousLinearMapAt ℝ y =
      Z.coordChange (Z.indexAt (f y)) (Z.indexAt (f x)) (f y) := by
    ext a
    exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      ((Z.localTriv (Z.indexAt (f x))).pullback f) hy a
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, id_eq,
    TangentBundle.continuousLinearMapAt_model_space, hmap, ContinuousLinearMap.comp_apply]
  exact he

/-- The actual pullback connection satisfies the genuine native C-infinity
connection predicate, derived from its actual constant-transition charts. -/
theorem pullbackCoreConnection_contMDiff
    (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x) :
    CovariantDerivative.ContMDiffCovariantDerivative (pullbackCoreConnection I J Z f) ∞ := by
  refine ⟨⟨?_⟩⟩
  intro σ hσ
  have hs : ContMDiff J (J.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, σ y⟩ : TotalSpace F ((f : N → M) *ᵖ Z.Fiber))) :=
    contMDiffOn_univ.mp (by simpa using hσ)
  apply ContMDiff.contMDiffOn
  intro x
  rw [Bundle.contMDiffAt_section]
  change ContMDiffAt J 𝓘(ℝ, V →L[ℝ] F) ∞
    (fun y => ContinuousLinearMap.inCoordinates V (TangentSpace J) F ((f : N → M) *ᵖ Z.Fiber) x y x y
      (pullbackCoreConnection I J Z f σ y)) x
  have hf : ContMDiffAt J 𝓘(ℝ, F) ∞ (pullbackSectionCoordinate I J Z f (Z.indexAt (f x)) σ) x :=
    (Bundle.contMDiffAt_section (IB := J) (E := ((f : N → M) *ᵖ Z.Fiber)) x).mp (hs x)
  have hd := hf.mfderiv_const (m := ∞) (by simp)
  apply hd.congr_of_eventuallyEq
  filter_upwards [f.contMDiff.continuous.continuousAt.preimage_mem_nhds
    ((Z.isOpen_baseSet (Z.indexAt (f x))).mem_nhds (Z.mem_baseSet_at (f x)))] with y hy
  exact pullbackCoreConnection_hom_coordinates I J Z f hZ σ x y hy
    ((hs y).mdifferentiableAt (by simp))

end KnotHolonomy.Dots.Development.FlatCorrespondence
