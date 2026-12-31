import KnotHolonomy.Dots.Development.ImmersedCobordism.PositiveHalfspaceCoordinates

/-! # The existing local blow-up as an interior half-space manifold

The old complex model and topology are retained. A second, explicitly compatible
half-space atlas is constructed for later gluing to the old shell. The identity
between these two proved models is then shown to be a genuine Diffeomorph.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def localBlowupEuclideanChart (x : LocalBlowup) : OpenPartialHomeomorph LocalBlowup E4 :=
  (chartAt (ℂ × ℂ) x).trans complexFour.toHomeomorph.toOpenPartialHomeomorph

theorem localBlowupEuclideanChart_mem_source (x : LocalBlowup) : x ∈ (localBlowupEuclideanChart x).source :=
  ⟨mem_chart_source (ℂ × ℂ) x, mem_univ _⟩

theorem localBlowupEuclideanChart_smooth (x : LocalBlowup) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E4) ∞ (localBlowupEuclideanChart x) (localBlowupEuclideanChart x).source :=
  complexFour.contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ × ℂ)) (n := ∞) x)).mono inter_subset_left)

theorem localBlowupEuclideanChart_inverse_smooth (x : LocalBlowup) :
    ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, ℂ × ℂ) ∞ (localBlowupEuclideanChart x).symm (localBlowupEuclideanChart x).target :=
  (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ × ℂ)) (n := ∞) x)).comp
    complexCoordinates.contDiff.contMDiff.contMDiffOn (fun _ hx => hx.2)

/-- Translate the actual Euclidean chart center into the strictly positive half-space. -/
def localBlowupHalfspaceChart (x : LocalBlowup) : OpenPartialHomeomorph LocalBlowup (EuclideanHalfSpace 4) :=
  (localBlowupEuclideanChart x).trans
    (positiveHalfspaceChart (interiorChartShift (localBlowupEuclideanChart x x)))

theorem localBlowupHalfspaceChart_mem_source (x : LocalBlowup) : x ∈ (localBlowupHalfspaceChart x).source :=
  ⟨localBlowupEuclideanChart_mem_source x, mem_positiveHalfspaceChart_at_center _⟩

theorem localBlowupHalfspaceChart_target_positive (x : LocalBlowup) (u : EuclideanHalfSpace 4)
    (hu : u ∈ (localBlowupHalfspaceChart x).target) : 0 < ((𝓡∂ 4) u) 0 := hu.1

theorem localBlowupHalfspaceChart_smooth (x : LocalBlowup) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (localBlowupHalfspaceChart x) (localBlowupHalfspaceChart x).source :=
  (positiveHalfspaceChart_smooth _).comp ((localBlowupEuclideanChart_smooth x).mono inter_subset_left)
    (fun _ hx => hx.2)

theorem localBlowupHalfspaceChart_inverse_smooth (x : LocalBlowup) :
    ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ (localBlowupHalfspaceChart x).symm (localBlowupHalfspaceChart x).target :=
  (localBlowupEuclideanChart_inverse_smooth x).comp (positiveHalfspaceChart_inverse_smooth _).contMDiffOn
    (fun _ hx => hx.2)

theorem localBlowupHalfspace_transition_smooth (x y : LocalBlowup) :
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ ((localBlowupHalfspaceChart x).symm.trans (localBlowupHalfspaceChart y))
      ((localBlowupHalfspaceChart x).symm.trans (localBlowupHalfspaceChart y)).source :=
  (localBlowupHalfspaceChart_smooth y).comp ((localBlowupHalfspaceChart_inverse_smooth x).mono inter_subset_left)
    (fun _ hx => hx.2)

instance localBlowup_halfspaceChartedSpace : ChartedSpace (EuclideanHalfSpace 4) LocalBlowup where
  atlas := range localBlowupHalfspaceChart
  chartAt := localBlowupHalfspaceChart
  mem_chart_source := localBlowupHalfspaceChart_mem_source
  chart_mem_atlas x := ⟨x, rfl⟩

instance localBlowup_halfspaceIsManifold : IsManifold (𝓡∂ 4) ∞ LocalBlowup := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨x, rfl⟩ ⟨y, rfl⟩
  exact halfspace_coordinate_test_of_smooth _ (localBlowupHalfspace_transition_smooth x y)

theorem localBlowupHalfspaceChart_mem_maximalAtlas (x : LocalBlowup) :
    localBlowupHalfspaceChart x ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ LocalBlowup :=
  IsManifold.subset_maximalAtlas ⟨x, rfl⟩

/-- The actual identity map is smooth from the old complex model to the new half-space model. -/
theorem localBlowup_model_forward_smooth :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (id : LocalBlowup → LocalBlowup) := by
  intro x
  let c := localBlowupHalfspaceChart x
  have hx : x ∈ c.source := localBlowupHalfspaceChart_mem_source x
  have hf := (localBlowupHalfspaceChart_smooth x).contMDiffAt (c.open_source.mem_nhds hx)
  have hi := contMDiffAt_symm_of_mem_maximalAtlas (localBlowupHalfspaceChart_mem_maximalAtlas x) (c.map_source hx)
  apply (hi.comp x hf).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  exact (c.left_inv hy).symm

theorem localBlowup_model_inverse_smooth :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ (id : LocalBlowup → LocalBlowup) := by
  intro x
  let c := localBlowupHalfspaceChart x
  have hx : x ∈ c.source := localBlowupHalfspaceChart_mem_source x
  have hf := contMDiffAt_of_mem_maximalAtlas (localBlowupHalfspaceChart_mem_maximalAtlas x) hx
  have hi := (localBlowupHalfspaceChart_inverse_smooth x).contMDiffAt (c.open_target.mem_nhds (c.map_source hx))
  apply (hi.comp x hf).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  exact (c.left_inv hy).symm

def localBlowupModelChange : Diffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) LocalBlowup LocalBlowup ∞ where
  toEquiv := Equiv.refl _
  contMDiff_toFun := localBlowup_model_forward_smooth
  contMDiff_invFun := localBlowup_model_inverse_smooth

end KnotHolonomy.Dots.Development.ImmersedCobordism
