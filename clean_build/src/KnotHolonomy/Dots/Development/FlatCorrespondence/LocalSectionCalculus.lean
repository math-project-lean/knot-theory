import KnotHolonomy.Dots.Development.FlatCorrespondence.LocalParallelSections

/-!
# Actual local sections reconstructed from coordinate functions

The carrier is the existing native VectorBundleCore fiber. No global trivialization
is selected. Statements about local sections are restricted to their actual chart.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Bundle Filter
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (Z : VectorBundleCore ℝ M F ι)

attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

local instance sectionLocalTriv_memAtlas (i : ι) : MemTrivializationAtlas (Z.localTriv i) :=
  ⟨⟨i, rfl⟩⟩

/-- The native inverse-chart section with a supplied actual coordinate function. -/
def sectionFromCoordinate (i : ι) (f : M → F) (x : M) : Z.Fiber x :=
  Z.coordChange i (Z.indexAt x) x (f x)

theorem sectionCoordinate_fromCoordinate (i : ι) (f : M → F) {x : M}
    (hx : x ∈ Z.baseSet i) : sectionCoordinate Z i (sectionFromCoordinate Z i f) x = f x := by
  change Z.coordChange (Z.indexAt x) i x (Z.coordChange i (Z.indexAt x) x (f x)) = f x
  rw [Z.coordChange_comp i (Z.indexAt x) i x ⟨⟨hx, Z.mem_baseSet_at x⟩, hx⟩,
    Z.coordChange_self i x hx]

/-- The native derivative of the reconstructed local section is the actual
coordinate derivative transported back to its actual fiber. -/
theorem coreChartConnection_fromCoordinate
    (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (i : ι) (f : M → F) {x : M} (hx : x ∈ Z.baseSet i)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) :
    coreChartConnection I Z (sectionFromCoordinate Z i f) x =
      (Z.coordChange i (Z.indexAt x) x).comp (mvfderiv I f x) := by
  have he : sectionCoordinate Z (Z.indexAt x) (sectionFromCoordinate Z i f) =ᶠ[𝓝 x]
      (fun y => Z.coordChange i (Z.indexAt x) x (f y)) := by
    filter_upwards [hZ i (Z.indexAt x) x ⟨hx, Z.mem_baseSet_at x⟩,
      ((Z.isOpen_baseSet i).inter (Z.isOpen_baseSet (Z.indexAt x))).mem_nhds
        ⟨hx, Z.mem_baseSet_at x⟩] with y hy hyU
    change Z.coordChange (Z.indexAt y) (Z.indexAt x) y
      (Z.coordChange i (Z.indexAt y) y (f y)) = _
    rw [Z.coordChange_comp i (Z.indexAt y) (Z.indexAt x) y
      ⟨⟨hyU.1, Z.mem_baseSet_at y⟩, hyU.2⟩, hy]
  change mvfderiv I (sectionCoordinate Z (Z.indexAt x) (sectionFromCoordinate Z i f)) x = _
  rw [mvfderiv_eq_of_eventuallyEq I he, clm_mvfderiv_comp I _ hf]

/-- Reconstructed sections are genuinely smooth on their actual local chart. -/
theorem sectionFromCoordinate_contMDiffAt [Z.IsContMDiff I ∞]
    (i : ι) (f : M → F) {x : M} (hx : x ∈ Z.baseSet i)
    (hf : ContMDiffAt I 𝓘(ℝ, F) ∞ f x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, sectionFromCoordinate Z i f y⟩ : Z.TotalSpace)) x := by
  apply ((Z.localTriv i).contMDiffAt_section_iff hx).mpr
  apply hf.congr_of_eventuallyEq
  filter_upwards [(Z.isOpen_baseSet i).mem_nhds hx] with y hy
  exact sectionCoordinate_fromCoordinate Z i f hy

end KnotHolonomy.Dots.Development.FlatCorrespondence
