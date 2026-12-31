import KnotHolonomy.Dots.Development.FlatCorrespondence.AdjointBundle
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeHilbertConnection

/-!
# Native connection on the constructed local-system vector bundle

The covariant derivative differentiates actual section coordinates in the chosen
local chart at the point. Locally constant transition germs prove independence
of that chart on differentiable sections. No global trivialization is used.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Bundle Filter Manifold
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (Z : VectorBundleCore ℝ M F ι)

local instance coreFiber_topologicalAddGroup (x : M) : IsTopologicalAddGroup (Z.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup F)

local instance coreFiber_continuousSMul (x : M) : ContinuousSMul ℝ (Z.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ F)

/-- Actual coordinate function of a section in one native bundle chart. -/
def sectionCoordinate (i : ι) (σ : (x : M) → Z.Fiber x) (x : M) : F :=
  (Z.localTriv i (⟨x, σ x⟩ : Z.TotalSpace)).2

@[simp] theorem sectionCoordinate_apply (i : ι) (σ : (x : M) → Z.Fiber x) (x : M) :
    sectionCoordinate Z i σ x = Z.coordChange (Z.indexAt x) i x (show F from σ x) := rfl

@[simp] theorem sectionCoordinate_indexAt (σ : (x : M) → Z.Fiber x) (x : M) :
    sectionCoordinate Z (Z.indexAt x) σ x = (show F from σ x) :=
  Z.coordChange_self _ _ (Z.mem_baseSet_at x) _

theorem sectionCoordinate_add (i : ι) (σ τ : (x : M) → Z.Fiber x) :
    sectionCoordinate Z i (σ + τ) = sectionCoordinate Z i σ + sectionCoordinate Z i τ := by
  funext x
  exact map_add (Z.coordChange (Z.indexAt x) i x) _ _

theorem sectionCoordinate_smul (i : ι) (a : M → ℝ) (σ : (x : M) → Z.Fiber x) :
    sectionCoordinate Z i (a • σ) = a • sectionCoordinate Z i σ := by
  funext x
  exact map_smul (Z.coordChange (Z.indexAt x) i x) _ _

/-- The native section criterion is exactly differentiability in the preferred bundle chart. -/
theorem sectionCoordinate_preferred_mdifferentiable (σ : (x : M) → Z.Fiber x) (x : M)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, σ y⟩ : Z.TotalSpace)) x) :
    MDifferentiableAt I 𝓘(ℝ, F) (sectionCoordinate Z (Z.indexAt x) σ) x :=
  (mdifferentiableAt_section I σ).mp hσ

/-- Native connection on the exact native bundle carrier. Its laws come from
actual manifold differentiation; regularity requires the later constant-transition result. -/
def coreChartConnection : CovariantDerivative I F Z.Fiber where
  toFun σ x := mvfderiv I (sectionCoordinate Z (Z.indexAt x) σ) x
  isCovariantDerivativeOnUniv := {
    add := by
      intro σ τ x hσ hτ _
      change mvfderiv I (sectionCoordinate Z (Z.indexAt x) (σ + τ)) x = _
      rw [sectionCoordinate_add]
      exact mvfderiv_add (sectionCoordinate_preferred_mdifferentiable I Z σ x hσ)
        (sectionCoordinate_preferred_mdifferentiable I Z τ x hτ)
    leibniz := by
      intro σ a x hσ ha _
      change mvfderiv I (sectionCoordinate Z (Z.indexAt x) (a • σ)) x = _
      rw [sectionCoordinate_smul,
        mvfderiv_smul ha (sectionCoordinate_preferred_mdifferentiable I Z σ x hσ),
        sectionCoordinate_indexAt]
      }

/-- Coordinate changes of actual section functions satisfy the native transition law. -/
theorem sectionCoordinate_change (i j : ι) (σ : (x : M) → Z.Fiber x)
    {x : M} (hx : x ∈ Z.baseSet i ∩ Z.baseSet j) :
    Z.coordChange i j x (sectionCoordinate Z i σ x) = sectionCoordinate Z j σ x :=
  Z.coordChange_comp (Z.indexAt x) i j x ⟨⟨Z.mem_baseSet_at x, hx.1⟩, hx.2⟩ _

/-- Vector-valued manifold differentiation depends only on the actual germ. -/
theorem mvfderiv_eq_of_eventuallyEq {f g : M → F} {x : M} (h : f =ᶠ[𝓝 x] g) :
    mvfderiv I f x = mvfderiv I g x := by
  unfold mvfderiv
  rw [h.mfderiv_eq]
  ext v
  rfl

/-- Constant actual transition germs give the exact chart-independence formula.
The section is genuinely differentiable as a section of the constructed bundle. -/
theorem coreChartConnection_in_chart
    (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (σ : (x : M) → Z.Fiber x) {x : M} (i : ι) (hx : x ∈ Z.baseSet i)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, σ y⟩ : Z.TotalSpace)) x) :
    (Z.coordChange (Z.indexAt x) i x).comp (coreChartConnection I Z σ x) =
      mvfderiv I (sectionCoordinate Z i σ) x := by
  have he : sectionCoordinate Z i σ =ᶠ[𝓝 x]
      (fun y => Z.coordChange (Z.indexAt x) i x (sectionCoordinate Z (Z.indexAt x) σ y)) := by
    filter_upwards [hZ (Z.indexAt x) i x ⟨Z.mem_baseSet_at x, hx⟩,
      ((Z.isOpen_baseSet (Z.indexAt x)).inter (Z.isOpen_baseSet i)).mem_nhds
        ⟨Z.mem_baseSet_at x, hx⟩] with y hy hyU
    rw [← sectionCoordinate_change Z (Z.indexAt x) i σ hyU, hy]
  rw [mvfderiv_eq_of_eventuallyEq I he,
    clm_mvfderiv_comp I _ (sectionCoordinate_preferred_mdifferentiable I Z σ x hσ)]
  rfl

end KnotHolonomy.Dots.Development.FlatCorrespondence
