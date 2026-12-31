import KnotHolonomy.ProofExecution20261113.OriginalASDComplementOrientationFixesItsActualAmbientOrientation
import KnotHolonomy.ProofExecution20261113.SourceAnnulusBoundary
import Mathlib.Topology.DenseEmbedding
import KnotHolonomy.ProofExecution20261113.OriginalOneSmallPhysicalWindowRetainsAllNormalizedLiftsAfterEveryFurtherRestriction

noncomputable section
open Set Filter Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.ProofExecution20261113
open OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure
open OriginalOneSmallPhysicalWindowRetainsAllNormalizedLiftsAfterEveryFurtherRestriction
open private actual_surface_complement_dense from
  KnotHolonomy.ProofExecution20261113.OriginalASDComplementOrientationFixesItsActualAmbientOrientation
open private normalProjection_apply from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 25000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAllAxisLimitsChooseOneSignOnTheWholeCompletedSurface

universe u

-- The inverse of the ordinary adapted chart is fixed by the branched
-- coordinates at the surface. No inverse branch is chosen away from it.
private theorem actual_axis_center
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (s : Completion.Surface disk) :
    let C := (S.atlas.charts s).chart
    let x := C.chart.symm (Completion.surfaceMap disk s)
    ASDGeometry.normalProjection x = 0 ∧
      x ∈ ASDGeometry.uniformizingSource S.completion ν C := by
  intro C x
  have hb : Completion.surfaceMap disk s ∈ C.chart.target := by
    have hC : C = S.metricData.normalCharts s := hG.atlasReduction.1 s
    rw [hC]
    exact hG.metric.2.1.1 s
  have hx : x ∈ C.chart.source := C.chart.map_target hb
  have hproj : C.chart x = Completion.surfaceMap disk s := C.chart.right_inv hb
  have hcoord := (C.surface_iff x hx).mp ⟨s, hproj.symm⟩
  have haxis : ASDGeometry.normalProjection x = 0 := by
    ext i
    fin_cases i
    · exact (normalProjection_apply x).1.trans hcoord.1
    · exact (normalProjection_apply x).2.trans hcoord.2
  have hr := (the_original_axis_centered_windows_keep_their_actual_physical_cover_measure
    S hG s x haxis).1 x
  have hfix : ASDGeometry.normalUniformizingCoordinates ν x = x :=
    dist_eq_zero.mp (hr.trans (dist_self x))
  refine ⟨haxis, ?_⟩
  change ASDGeometry.normalUniformizingCoordinates ν x ∈ C.chart.source
  rwa [hfix]

-- Scale the closed unit ball strictly inside the prescribed chart ball.
private theorem translated_scale
    (x : Model 4) (R : ℝ) (hR : 0 < R) :
    ∃ (t : ℝ) (α : Model 4 ≃ₜ Model 4), 0 < t ∧
      (∀ z, α z = x + t • z) ∧
      α '' Metric.closedBall (0 : Model 4) 1 ⊆ Metric.ball x R := by
  let t := R / 2
  have ht : 0 < t := half_pos hR
  let A : Model 4 ≃L[ℝ] Model 4 :=
    (LinearEquiv.smulOfNeZero ℝ (Model 4) t ht.ne').toContinuousLinearEquiv
  let α := A.toHomeomorph.trans (Homeomorph.addLeft x)
  refine ⟨t, α, ht, fun _ => rfl, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz' : ‖z‖ ≤ 1 := by
    simpa only [dist_zero_right] using Metric.mem_closedBall.mp hz
  change x + t • z ∈ Metric.ball x R
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht]
  exact lt_of_le_of_lt (mul_le_of_le_one_right ht.le hz') (half_lt_self hR)

-- Shrink at the physical point, retaining an actual off-axis preimage
-- in the given neighborhood for every regular point of the smaller set.
private theorem nearby_regular_points_lift
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (hν : 0 < ν) (s : Completion.Surface disk) :
    let C := (S.atlas.charts s).chart
    let b := Completion.surfaceMap disk s
    let x := C.chart.symm b
    let P := ASDGeometry.Complement S.completion
    ∀ V ∈ 𝓝 x, ∀ᶠ p : P in comap Subtype.val (𝓝 b),
      ∃ z ∈ V, ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν C,
        ASDAdjoint.coverPoint ν C ⟨z, hz⟩ = p := by
  intro C b x P V hV
  let G := S.completion
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let U := ASDGeometry.uniformizingSource G ν C
  obtain ⟨haxis, hx⟩ := actual_axis_center S hG s
  have hU : U ∈ 𝓝 x := (ASDGeometry.uniformizingSource_isOpen G ν C).mem_nhds hx
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hU hV)
  obtain ⟨t, α, ht, hα, hball⟩ := translated_scale x R hR
  let O := Metric.ball (0 : Model 4) (1 / 8)
  have hzero : (0 : Model 4) ∈ O := Metric.mem_ball_self (by norm_num)
  let i : P ⊕ Completion.Surface disk := .inr s
  let L := ContinuousLinearEquiv.refl ℝ (Model 4)
  have hvalid : Metric.closedBall x R ⊆ U := fun _ hz => (hsub hz).1
  obtain ⟨Z, hbZ, hZ, _, hcuts, _⟩ :=
    one_small_physical_window_retains_all_normalized_lifts_after_every_further_restriction
      S hG hν i L t R α O (fun _ _ => haxis) hvalid ht hα hball
      Metric.isOpen_ball hzero (Subset.refl O)
  obtain ⟨_, himage, hsmall⟩ := hcuts Z hZ (Subset.refl Z)
  have hnear : ∀ᶠ p : P in comap Subtype.val (𝓝 b), p.val ∈ Z :=
    (tendsto_comap (f := (Subtype.val : P → Completion.Ambient disk)) (x := 𝓝 b)).eventually
      (show ∀ᶠ y in 𝓝 b, y ∈ Z from mem_interior_iff_mem_nhds.mp hbZ)
  filter_upwards [hnear] with p hp
  have hp' : p.val ∈ (ASDGeometry.uniformizingMap G ν C ∘ α) ''
      ((α ⁻¹' U) ∩ (ASDGeometry.uniformizingMap G ν C ∘ α) ⁻¹' Z) :=
    (Set.ext_iff.mp himage p.val).mpr hp
  obtain ⟨w, hw, he⟩ := hp'
  have hwo : w ∈ O := hsmall hw
  have hw1 : w ∈ Metric.closedBall (0 : Model 4) 1 :=
    Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) / 8 ≤ 1)
      (Metric.ball_subset_closedBall hwo)
  have hwV : α w ∈ V := (hsub (Metric.ball_subset_closedBall (hball ⟨w, hw1, rfl⟩))).2
  have heq : ASDGeometry.uniformizingMap G ν C (α w) = p.val := he
  have hoff : α w ∈ ASDAdjoint.OffAxisSource (G := G) ν C := by
    refine ⟨hw.1, ?_⟩
    rw [heq]
    exact p.property
  exact ⟨α w, hwV, hoff, Subtype.ext heq⟩

private theorem local_limit_on_complement
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (hν : 0 < ν) (s : Completion.Surface disk)
    (c : ASDGeometry.Complement S.completion → ℝ) :
    let C := (S.atlas.charts s).chart
    let b := Completion.surfaceMap disk s
    let x := C.chart.symm b
    ∀ f : Model 4 → ℝ, ContinuousAt f x →
      (∀ᶠ z in 𝓝 x, ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν C,
        f z = c (ASDAdjoint.coverPoint ν C ⟨z, hz⟩)) →
      Tendsto c (comap Subtype.val (𝓝 b)) (𝓝 (f x)) := by
  intro C b x f hf hread
  apply tendsto_def.mpr
  intro T hT
  let V := {z | f z ∈ T ∧ ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν C,
    f z = c (ASDAdjoint.coverPoint ν C ⟨z, hz⟩)}
  have hV : V ∈ 𝓝 x := inter_mem (hf.preimage_mem_nhds hT) hread
  filter_upwards [nearby_regular_points_lift S hG hν s V hV] with p hp
  obtain ⟨z, hz, hz', he⟩ := hp
  change c p ∈ T
  rw [← he, ← hz.2 hz']
  exact hz.1

-- A continuous two-valued real function cannot cross zero.
private theorem same_sign {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (f : X → ℝ) (hf : Continuous f)
    (hs : ∀ x, f x = 1 ∨ f x = -1) (x y : X) : f x = f y := by
  have impossible (a b : X) (ha : f a = -1) (hb : f b = 1) : False := by
    have hz : (0 : ℝ) ∈ Icc (f a) (f b) := by rw [ha, hb]; norm_num
    obtain ⟨p, hp⟩ := intermediate_value_univ a b hf hz
    rcases hs p with h | h <;> linarith
  rcases hs x with hx | hx <;> rcases hs y with hy | hy
  · exact hx.trans hy.symm
  · exact (impossible y x hy hx).elim
  · exact (impossible x y hx hy).elim
  · exact hx.trans hy.symm

private theorem core_sign
    {K : Representative} {disk : ImmersedDisk K}
    (f : Completion.Surface disk → ℝ) (hf : Continuous f)
    (hs : ∀ s, f s = 1 ∨ f s = -1) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ p : PuncturedSource disk, f (Completion.surfaceCore disk p) = ε := by
  let H := SourceAnnulusBoundary.actualSourceAnnulus K disk
  have hcore : Continuous (Completion.surfaceCore disk) :=
    Completion.core_continuous (Completion.SourceBoundary disk)
  let F := f ∘ Completion.surfaceCore disk ∘ H.symm
  have hF : Continuous F := hf.comp (hcore.comp H.symm.continuous)
  have hsF : ∀ z, F z = 1 ∨ F z = -1 :=
    fun z => hs (Completion.surfaceCore disk (H.symm z))
  let _ : PreconnectedSpace Completion.ClosedAnnulusTime :=
    Subtype.preconnectedSpace isPreconnected_Icc
  let z₀ : Circle × Completion.ClosedAnnulusTime := (1, Completion.closedAnnulusTimeZero)
  refine ⟨F z₀, hsF z₀, ?_⟩
  intro p
  have h := same_sign F hF hsF (H p) z₀
  change f (Completion.surfaceCore disk (H.symm (H p))) = F z₀ at h
  rwa [H.symm_apply_apply] at h

-- The entire half-line over a boundary point is attached at time zero.
-- This argument does not require the boundary itself to be connected.
private theorem attached_sign
    {K : Representative} {disk : ImmersedDisk K}
    (f : Completion.Surface disk → ℝ) (hf : Continuous f)
    (hs : ∀ s, f s = 1 ∨ f s = -1)
    (a : Completion.SourceBoundary disk) (t : Completion.EndTime) :
    f (Completion.surfaceEnd disk (a, t)) = f (Completion.surfaceCore disk a.val) := by
  have hend : Continuous (Completion.surfaceEnd disk) :=
    Completion.endMap_continuous (Completion.SourceBoundary disk)
  let F := fun u : Completion.EndTime => f (Completion.surfaceEnd disk (a, u))
  have hF : Continuous F :=
    hf.comp (hend.comp (continuous_const.prodMk continuous_id))
  have hsF : ∀ u, F u = 1 ∨ F u = -1 :=
    fun u => hs (Completion.surfaceEnd disk (a, u))
  let _ : PreconnectedSpace Completion.EndTime :=
    Subtype.preconnectedSpace isPreconnected_Ici
  have hseam : Completion.surfaceCore disk a.val =
      Completion.surfaceEnd disk (a, Completion.endTimeZero) :=
    Completion.core_eq_end_zero (Completion.SourceBoundary disk) a
  rw [hseam]
  exact same_sign F hF hsF t Completion.endTimeZero

private theorem whole_surface_sign
    {K : Representative} {disk : ImmersedDisk K}
    (f : Completion.Surface disk → ℝ) (hf : Continuous f)
    (hs : ∀ s, f s = 1 ∨ f s = -1) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s, f s = ε := by
  obtain ⟨ε, hε, hcore⟩ := core_sign f hf hs
  refine ⟨ε, hε, ?_⟩
  intro s
  obtain ⟨w, rfl⟩ := Quotient.exists_rep s
  rcases w with p | ⟨a, t⟩
  · exact hcore p
  · exact (attached_sign f hf hs a t).trans (hcore a.val)

-- Density gives both the values on regular points and uniqueness on
-- the ambient completion. Only surface points need an extra limit.
private theorem extend_from_actual_complement
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (c : ASDGeometry.Complement S.completion → ℝ) (hc : Continuous c)
    (hlim : ∀ s : Completion.Surface disk, ∃ v : ℝ, (v = 1 ∨ v = -1) ∧
      Tendsto c (comap Subtype.val (𝓝 (Completion.surfaceMap disk s))) (𝓝 v)) :
    let P := ASDGeometry.Complement S.completion
    ∃ c₀ : Completion.Ambient disk → ℝ, Continuous c₀ ∧
      (∀ p : P, c₀ p.val = c p) ∧
      (∀ s, c₀ (Completion.surfaceMap disk s) = 1 ∨
        c₀ (Completion.surfaceMap disk s) = -1) ∧
      ∀ g : Completion.Ambient disk → ℝ, Continuous g →
        (∀ p : P, g p.val = c p) → g = c₀ := by
  intro P
  let i : P → Completion.Ambient disk := Subtype.val
  have hd : IsDenseInducing i :=
    (actual_surface_complement_dense S.completion S.metricData
      hG.metric.2.1.1).isDenseInducing_val
  have hall (b : Completion.Ambient disk) :
      ∃ v, Tendsto c (comap i (𝓝 b)) (𝓝 v) := by
    by_cases hb : b ∈ range (Completion.surfaceMap disk)
    · obtain ⟨s, rfl⟩ := hb
      obtain ⟨v, _, hv⟩ := hlim s
      exact ⟨v, hv⟩
    · let p : P := ⟨b, hb⟩
      refine ⟨c p, ?_⟩
      change Tendsto c (comap i (𝓝 (i p))) (𝓝 (c p))
      rw [← hd.nhds_eq_comap p]
      exact hc.continuousAt
  have hext := hd.continuous_extend hall
  have hreg : ∀ p : P, hd.extend c p.val = c p := hd.extend_eq hc
  refine ⟨hd.extend c, hext, hreg, ?_, ?_⟩
  · intro s
    obtain ⟨v, hv, h⟩ := hlim s
    have he : hd.extend c (Completion.surfaceMap disk s) = v :=
      hd.extend_eq_of_tendsto h
    rwa [he]
  · intro g hg hgreg
    exact hd.dense.equalizer hg hext (funext fun p => (hgreg p).trans (hreg p).symm)

theorem all_axis_limits_choose_one_sign_on_the_whole_completed_surface :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions → 0 < ν →
    let P := ASDGeometry.Complement S.completion
    ∀ c : P → ℝ, Continuous c →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let x := C.chart.symm (Completion.surfaceMap disk s)
      ∃ f : Model 4 → ℝ, ContinuousAt f x ∧ (f x = 1 ∨ f x = -1) ∧
        ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν C,
          f z = c (ASDAdjoint.coverPoint ν C ⟨z, hz⟩)) →
    ∃ c₀ : Completion.Ambient disk → ℝ, Continuous c₀ ∧
      (∀ p : P, c₀ p.val = c p) ∧
      (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s, c₀ (Completion.surfaceMap disk s) = ε) ∧
      (∀ g : Completion.Ambient disk → ℝ, Continuous g →
        (∀ p : P, g p.val = c p) → g = c₀) := by
  intro K disk ν omega S hG hν P c hc hlocal
  have hlim (s : Completion.Surface disk) :
      ∃ v : ℝ, (v = 1 ∨ v = -1) ∧
        Tendsto c (comap Subtype.val (𝓝 (Completion.surfaceMap disk s))) (𝓝 v) := by
    obtain ⟨f, hf, hs, hread⟩ := hlocal s
    exact ⟨_, hs, local_limit_on_complement S hG hν s c f hf hread⟩
  obtain ⟨c₀, hc₀, hreg, hs, huniq⟩ := extend_from_actual_complement S hG c hc hlim
  let _ := S.completion.ambientCharts
  let _ := S.completion.surfaceCharts
  have hsurf : Continuous (Completion.surfaceMap disk) :=
    S.completion.surfaceEmbedding.contMDiff.continuous
  exact ⟨c₀, hc₀, hreg, whole_surface_sign (c₀ ∘ Completion.surfaceMap disk)
    (hc₀.comp hsurf) hs, huniq⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions → 0 < ν →
    let P := ASDGeometry.Complement S.completion
    ∀ c : P → ℝ, Continuous c →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let x := C.chart.symm (Completion.surfaceMap disk s)
      ∃ f : Model 4 → ℝ, ContinuousAt f x ∧ (f x = 1 ∨ f x = -1) ∧
        ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν C,
          f z = c (ASDAdjoint.coverPoint ν C ⟨z, hz⟩)) →
    ∃ c₀ : Completion.Ambient disk → ℝ, Continuous c₀ ∧
      (∀ p : P, c₀ p.val = c p) ∧
      (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s, c₀ (Completion.surfaceMap disk s) = ε) ∧
      (∀ g : Completion.Ambient disk → ℝ, Continuous g →
        (∀ p : P, g p.val = c p) → g = c₀) := all_axis_limits_choose_one_sign_on_the_whole_completed_surface.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllAxisLimitsChooseOneSignOnTheWholeCompletedSurface
