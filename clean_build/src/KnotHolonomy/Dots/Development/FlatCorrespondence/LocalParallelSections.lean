import KnotHolonomy.Dots.Development.FlatCorrespondence.BundleRegularity

/-! Actual smooth parallel local sections of the constructed connection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Bundle Filter
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (Z : VectorBundleCore ℝ M F ι) [Z.IsContMDiff I ∞]

attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

local instance parallelLocalTriv_memAtlas (i : ι) : MemTrivializationAtlas (Z.localTriv i) :=
  ⟨⟨i, rfl⟩⟩

/-- The actual inverse-chart section with fixed local fiber coordinate.
Its totalization away from the chart is not claimed to be smooth or parallel. -/
def localParallelSection (i : ι) (v : F) (x : M) : Z.Fiber x :=
  Z.coordChange i (Z.indexAt x) x v

theorem sectionCoordinate_localParallelSection (i : ι) (v : F) {x : M}
    (hx : x ∈ Z.baseSet i) : sectionCoordinate Z i (localParallelSection Z i v) x = v := by
  change Z.coordChange (Z.indexAt x) i x (Z.coordChange i (Z.indexAt x) x v) = v
  rw [Z.coordChange_comp i (Z.indexAt x) i x ⟨⟨hx, Z.mem_baseSet_at x⟩, hx⟩,
    Z.coordChange_self i x hx]

/-- The constructed local section is actually smooth on the actual chart domain. -/
theorem localParallelSection_contMDiffAt (i : ι) (v : F) {x : M} (hx : x ∈ Z.baseSet i) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, localParallelSection Z i v y⟩ : Z.TotalSpace)) x := by
  apply ((Z.localTriv i).contMDiffAt_section_iff hx).mpr
  apply contMDiffAt_const.congr_of_eventuallyEq
  filter_upwards [(Z.isOpen_baseSet i).mem_nhds hx] with y hy
  exact sectionCoordinate_localParallelSection Z i v hy

/-- Its actual native covariant derivative vanishes, proved from constant transition germs. -/
theorem coreChartConnection_localParallelSection
    (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (i : ι) (v : F) {x : M} (hx : x ∈ Z.baseSet i) :
    coreChartConnection I Z (localParallelSection Z i v) x = 0 := by
  have he : sectionCoordinate Z (Z.indexAt x) (localParallelSection Z i v) =ᶠ[𝓝 x]
      (fun _ => Z.coordChange i (Z.indexAt x) x v) := by
    filter_upwards [hZ i (Z.indexAt x) x ⟨hx, Z.mem_baseSet_at x⟩,
      ((Z.isOpen_baseSet i).inter (Z.isOpen_baseSet (Z.indexAt x))).mem_nhds
        ⟨hx, Z.mem_baseSet_at x⟩] with y hy hyU
    change Z.coordChange (Z.indexAt y) (Z.indexAt x) y (Z.coordChange i (Z.indexAt y) y v) = _
    rw [Z.coordChange_comp i (Z.indexAt y) (Z.indexAt x) y
      ⟨⟨hyU.1, Z.mem_baseSet_at y⟩, hyU.2⟩, hy]
  change mvfderiv I (sectionCoordinate Z (Z.indexAt x) (localParallelSection Z i v)) x = 0
  rw [mvfderiv_eq_of_eventuallyEq I he, mvfderiv_const]

end KnotHolonomy.Dots.Development.FlatCorrespondence
