import KnotHolonomy.ProofExecution20261113.OriginalTheActualIsotropyFixesOnlyOneRealLineOnTheAxis
import KnotHolonomy.ProofExecution20261113.OriginalTheAmbientCovectorReadsTheActualComplementTangentOnThePuncturedCover
import KnotHolonomy.FullContracts20261013.ASDSetup

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 1200000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDAdjoint
open KnotHolonomy.ProofExecution20261113.OriginalTheActualIsotropyFixesOnlyOneRealLineOnTheAxis
open private actual_off_axis_source_dense_in_uniformizing_source
  actual_normal_projection_coordinates from
  KnotHolonomy.ProofExecution20261113.OriginalTheAmbientCovectorReadsTheActualComplementTangentOnThePuncturedCover

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoUnitAxisLiftsNeedOnlyContinuityAtThePhysicalCenter

universe u

section Center

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

private theorem physical_center (S : ASDSetup.Raw.{u} disk ν omega)
    (hG : S.GeometryConditions) (s : Completion.Surface disk) :
    let C := (S.atlas.charts s).chart
    let x := C.chart.symm (Completion.surfaceMap disk s)
    x ∈ ASDGeometry.uniformizingSource S.completion ν C ∧
    ASDGeometry.normalProjection x = 0 ∧ deckCoordinates ν 1 x = x := by
  intro C x
  have hC : C = S.metricData.normalCharts s := hG.atlasReduction.1 s
  have hb : Completion.surfaceMap disk s ∈ C.chart.target := by
    rw [hC]
    exact hG.metric.2.1.1 s
  have hx : x ∈ C.chart.source := C.chart.map_target hb
  have hs : C.chart x ∈ range (Completion.surfaceMap disk) :=
    ⟨s, (C.chart.right_inv hb).symm⟩
  have hz := (C.surface_iff x hx).mp hs
  have hn : ASDGeometry.normalProjection x = 0 := by
    rw [actual_normal_projection_coordinates]
    ext i
    fin_cases i <;> simp [hz.1, hz.2]
  have ht : ASDGeometry.tangentialProjection x = x := by
    ext i
    fin_cases i <;>
      simp [ASDGeometry.tangentialProjection, EuclideanSpace.inner_single_left,
        hz.1, hz.2]
  refine ⟨?_, hn, ?_⟩
  · change ASDGeometry.normalUniformizingCoordinates ν x ∈ C.chart.source
    have hzero : NormalCone.coverMap ν (0 : Model 2) = 0 :=
      norm_eq_zero.mp (by rw [NormalCone.coverMap_norm, norm_zero])
    unfold ASDGeometry.normalUniformizingCoordinates
    rw [hn, hzero, map_zero, add_zero, ht]
    exact hx
  · unfold deckCoordinates
    rw [hn, map_zero, map_zero, add_zero, ht]

variable {G : Completion.Geometry disk} {E : FramedSU2Bundle.{u} disk G}

/- The tensor is always read at the zero tuple.  The deck identity is
   applied to a dependent section over the very same complement point. -/
private theorem punctured_equivariance (C : OrbifoldChart E ν omega)
    (n : CovariantTensor E 0) (F : Model 4 → AdjointModel) (z : Model 4)
    (hz : z ∈ OffAxisSource (G := G) ν C.chart)
    (hr : F z = C.fiberIsometry ⟨z, hz⟩
      (n (coverPoint ν C.chart ⟨z, hz⟩) 0))
    (hr' : ∀ hw : deckCoordinates ν 1 z ∈ OffAxisSource (G := G) ν C.chart,
      F (deckCoordinates ν 1 z) = C.fiberIsometry ⟨_, hw⟩
        (n (coverPoint ν C.chart ⟨_, hw⟩) 0)) :
    F (deckCoordinates ν 1 z) = C.isotropy 1 (F z) := by
  have hb := C.deck_base 1 z hz.1
  have hw : deckCoordinates ν 1 z ∈ OffAxisSource (G := G) ν C.chart :=
    ⟨C.deck_source 1 z hz.1, hb.symm ▸ hz.2⟩
  let a : OffAxisSource (G := G) ν C.chart := ⟨z, hz⟩
  let b : OffAxisSource (G := G) ν C.chart := ⟨deckCoordinates ν 1 z, hw⟩
  have hp : coverPoint ν C.chart b = coverPoint ν C.chart a := Subtype.ext hb
  let ξ : ∀ q : ASDGeometry.Complement G, ASDAdjoint.Fiber E q := fun q => n q 0
  have ht {p q : ASDGeometry.Complement G} (e : p = q) : (e ▸ ξ p) = ξ q := by
    cases e
    rfl
  have he := C.deck_fibers 1 a b rfl hp (ξ (coverPoint ν C.chart a))
  rw [ht hp.symm] at he
  rw [hr' hw, hr]
  exact he

private theorem unit_fixed_at_center (C : OrbifoldChart E ν omega)
    (n : CovariantTensor E 0)
    (hn : ∀ p, ‖n p 0‖ = 1) (x : Model 4)
    (hx : x ∈ ASDGeometry.uniformizingSource G ν C.chart)
    (hfix : deckCoordinates ν 1 x = x)
    (F : Model 4 → AdjointModel) (hF : ContinuousAt F x)
    (hr : ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ OffAxisSource (G := G) ν C.chart,
      F z = C.fiberIsometry ⟨z, hz⟩ (n (coverPoint ν C.chart ⟨z, hz⟩) 0)) :
    ‖F x‖ = 1 ∧ F (deckCoordinates ν 1 x) = C.isotropy 1 (F x) := by
  let O := OffAxisSource (G := G) ν C.chart
  have hcl : x ∈ closure O :=
    actual_off_axis_source_dense_in_uniformizing_source C.chart hx
  let _ : NeBot (𝓝[O] x) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hd : Continuous (deckCoordinates ν 1) :=
    ASDGeometry.tangentialProjection.continuous.add
      (ASDGeometry.normalInclusion.continuous.comp
        ((CompatibleCover.normalRotation (deckCircle ν 1)).continuous.comp
          ASDGeometry.normalProjection.continuous))
  have hdx : Tendsto (deckCoordinates ν 1) (𝓝 x) (𝓝 x) := by
    simpa only [hfix] using hd.tendsto x
  have hr₁ := hr.filter_mono (nhdsWithin_le_nhds (s := O))
  have hr₂ := (hdx.eventually hr).filter_mono (nhdsWithin_le_nhds (s := O))
  have hFx : Tendsto F (𝓝[O] x) (𝓝 (F x)) := hF.tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · have he : (fun z => ‖F z‖) =ᶠ[𝓝[O] x] fun _ => (1 : ℝ) := by
      filter_upwards [hr₁, self_mem_nhdsWithin] with z h hz
      rw [h hz, LinearIsometryEquiv.norm_map, hn]
    exact tendsto_nhds_unique hFx.norm (tendsto_const_nhds.congr' he.symm)
  · have he : (fun z => F (deckCoordinates ν 1 z)) =ᶠ[𝓝[O] x]
        fun z => C.isotropy 1 (F z) := by
      filter_upwards [hr₁, hr₂, self_mem_nhdsWithin] with z h h' hz
      exact punctured_equivariance C n F z hz (h hz) h'
    have hl : Tendsto (fun z => F (deckCoordinates ν 1 z)) (𝓝[O] x) (𝓝 (F x)) :=
      (hF.tendsto.comp hdx).mono_left nhdsWithin_le_nhds
    have hright : Tendsto (fun z => C.isotropy 1 (F z)) (𝓝[O] x)
        (𝓝 (C.isotropy 1 (F x))) :=
      ((C.isotropy 1).continuous.tendsto _).comp hFx
    rw [hfix]
    exact tendsto_nhds_unique (hl.congr' he) hright

end Center

theorem the_two_unit_axis_lifts_need_only_continuity_at_the_physical_center :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    0 < omega → omega < 1 / 2 →
    ∀ n j : CovariantTensor S.bundle 0, (∀ p, ‖n p 0‖ = 1 ∧ ‖j p 0‖ = 1) →
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let x := C.chart.chart.symm (Completion.surfaceMap disk s)
      ∃ F J : Model 4 → AdjointModel, ContinuousAt F x ∧ ContinuousAt J x ∧
        (∀ᶠ z in 𝓝 x, ∀ hz : z ∈ OffAxisSource (G := S.completion) ν C.chart,
          F z = C.fiberIsometry ⟨z, hz⟩ (n (coverPoint ν C.chart ⟨z, hz⟩) 0) ∧
          J z = C.fiberIsometry ⟨z, hz⟩ (j (coverPoint ν C.chart ⟨z, hz⟩) 0))) →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let x := C.chart.symm (Completion.surfaceMap disk s)
      ∃ f : Model 4 → ℝ, ContinuousAt f x ∧ (f x = 1 ∨ f x = -1) ∧
        (∀ᶠ z in 𝓝 x, ∀ hz : z ∈ OffAxisSource (G := S.completion) ν C,
          f z = ⟪n (coverPoint ν C ⟨z, hz⟩) 0, j (coverPoint ν C ⟨z, hz⟩) 0⟫_ℝ)) ∧
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let x := C.chart.chart.symm (Completion.surfaceMap disk s)
      ∀ F J : Model 4 → AdjointModel, ContinuousAt F x → ContinuousAt J x →
        (∀ᶠ z in 𝓝 x, ∀ hz : z ∈ OffAxisSource (G := S.completion) ν C.chart,
          F z = C.fiberIsometry ⟨z, hz⟩ (n (coverPoint ν C.chart ⟨z, hz⟩) 0) ∧
          J z = C.fiberIsometry ⟨z, hz⟩ (j (coverPoint ν C.chart ⟨z, hz⟩) 0)) →
        F x = J x ∨ F x = -J x) := by
  intro K disk ν omega S hG hpos hsmall n j hunit hlift
  have hpair : ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let x := C.chart.chart.symm (Completion.surfaceMap disk s)
      ∀ F J : Model 4 → AdjointModel, ContinuousAt F x → ContinuousAt J x →
        (∀ᶠ z in 𝓝 x, ∀ hz : z ∈ OffAxisSource (G := S.completion) ν C.chart,
          F z = C.fiberIsometry ⟨z, hz⟩ (n (coverPoint ν C.chart ⟨z, hz⟩) 0) ∧
          J z = C.fiberIsometry ⟨z, hz⟩ (j (coverPoint ν C.chart ⟨z, hz⟩) 0)) →
        (F x = J x ∨ F x = -J x) ∧
        ContinuousAt (fun z => ⟪F z, J z⟫_ℝ) x ∧
        (⟪F x, J x⟫_ℝ = 1 ∨ ⟪F x, J x⟫_ℝ = -1) := by
    intro s C x F J hF hJ hr
    obtain ⟨hx, hn, hd⟩ := physical_center S hG s
    obtain ⟨huF, heF⟩ := unit_fixed_at_center C n (fun p => (hunit p).1)
      x hx hd F hF (hr.mono fun _ h hz => (h hz).1)
    obtain ⟨huJ, heJ⟩ := unit_fixed_at_center C j (fun p => (hunit p).2)
      x hx hd J hJ (hr.mono fun _ h hz => (h hz).2)
    obtain ⟨hline, hscalar⟩ :=
      the_actual_isotropy_fixes_only_one_real_line_on_the_axis
        S.completion S.bundle C hpos hsmall
    refine ⟨?_, hscalar x hx hn F J hF hJ huF huJ heF heJ⟩
    have hfix : deckCoordinates ν 1 x = x := hd
    rw [hfix] at heF heJ
    exact ((hline (F x) heF.symm).2 (J x) heJ.symm huF huJ).1
  constructor
  · intro s C x
    obtain ⟨F, J, hF, hJ, hr⟩ := hlift s
    obtain ⟨_, hc, hs⟩ := hpair s F J hF hJ hr
    refine ⟨fun z => ⟪F z, J z⟫_ℝ, hc, hs, ?_⟩
    filter_upwards [hr] with z h
    intro hz
    obtain ⟨hf, hj⟩ := h hz
    rw [hf, hj]
    exact ((S.atlas.charts s).fiberIsometry ⟨z, hz⟩).inner_map_map _ _
  · intro s _C _x F J hF hJ hr
    exact (hpair s F J hF hJ hr).1

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    0 < omega → omega < 1 / 2 →
    ∀ n j : CovariantTensor S.bundle 0, (∀ p, ‖n p 0‖ = 1 ∧ ‖j p 0‖ = 1) →
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let x := C.chart.chart.symm (Completion.surfaceMap disk s)
      ∃ F J : Model 4 → AdjointModel, ContinuousAt F x ∧ ContinuousAt J x ∧
        (∀ᶠ z in 𝓝 x, ∀ hz : z ∈ OffAxisSource (G := S.completion) ν C.chart,
          F z = C.fiberIsometry ⟨z, hz⟩ (n (coverPoint ν C.chart ⟨z, hz⟩) 0) ∧
          J z = C.fiberIsometry ⟨z, hz⟩ (j (coverPoint ν C.chart ⟨z, hz⟩) 0))) →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let x := C.chart.symm (Completion.surfaceMap disk s)
      ∃ f : Model 4 → ℝ, ContinuousAt f x ∧ (f x = 1 ∨ f x = -1) ∧
        (∀ᶠ z in 𝓝 x, ∀ hz : z ∈ OffAxisSource (G := S.completion) ν C,
          f z = ⟪n (coverPoint ν C ⟨z, hz⟩) 0, j (coverPoint ν C ⟨z, hz⟩) 0⟫_ℝ)) ∧
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let x := C.chart.chart.symm (Completion.surfaceMap disk s)
      ∀ F J : Model 4 → AdjointModel, ContinuousAt F x → ContinuousAt J x →
        (∀ᶠ z in 𝓝 x, ∀ hz : z ∈ OffAxisSource (G := S.completion) ν C.chart,
          F z = C.fiberIsometry ⟨z, hz⟩ (n (coverPoint ν C.chart ⟨z, hz⟩) 0) ∧
          J z = C.fiberIsometry ⟨z, hz⟩ (j (coverPoint ν C.chart ⟨z, hz⟩) 0)) →
        F x = J x ∨ F x = -J x) := the_two_unit_axis_lifts_need_only_continuity_at_the_physical_center.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoUnitAxisLiftsNeedOnlyContinuityAtThePhysicalCenter
