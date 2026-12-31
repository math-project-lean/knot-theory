import KnotHolonomy.ProofExecution20261113.OriginalTheAmbientCovectorReadsTheActualComplementTangentOnThePuncturedCover
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter
open scoped Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDGeometry

open private actual_off_axis_source_iff actual_normal_projection_coordinates
    actual_off_axis_source_dense_in_uniformizing_source
    from KnotHolonomy.ProofExecution20261113.OriginalTheAmbientCovectorReadsTheActualComplementTangentOnThePuncturedCover

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoSegmentsAvoidTheActualBranchedAxisWithoutIncreasingTheDistanceBound

/- A line through a nonzero normal vector. Pull back its defining equation
   before selecting a point. The selection must avoid both lines at once. -/
private def normalArea (u : Model 2) : Model 2 →ₗ[ℝ] ℝ where
  toFun v := u 0 * v 1 - u 1 * v 0
  map_add' v w := by
    change u 0 * (v 1 + w 1) - u 1 * (v 0 + w 0) =
      (u 0 * v 1 - u 1 * v 0) + (u 0 * w 1 - u 1 * w 0)
    ring
  map_smul' c v := by
    change u 0 * (c * v 1) - u 1 * (c * v 0) =
      c * (u 0 * v 1 - u 1 * v 0)
    ring

private def areaAt (x : Model 4) : Model 4 →ₗ[ℝ] ℝ :=
  (normalArea (normalProjection x)).comp normalProjection.toLinearMap

private theorem areaAt_apply (x y : Model 4) :
    areaAt x y =
      normalProjection x 0 * normalProjection y 1 -
      normalProjection x 1 * normalProjection y 0 := rfl

private theorem areaAt_self (x : Model 4) :
    areaAt x x = 0 := by
  rw [areaAt_apply, mul_comm, sub_self]

private theorem areaAt_of_axis (x y : Model 4) (hy : normalProjection y = 0) :
    areaAt x y = 0 := by
  rw [areaAt_apply, hy]
  simp

private theorem area_on_first_normal (x : Model 4) :
    areaAt x (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) =
      -(normalProjection x 1) := by
  rw [areaAt_apply, actual_normal_projection_coordinates
    (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))]
  simp

private theorem area_on_second_normal (x : Model 4) :
    areaAt x (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) =
      normalProjection x 0 := by
  rw [areaAt_apply, actual_normal_projection_coordinates
    (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))]
  simp

private theorem area_kernel_proper (x : Model 4) (hx : normalProjection x ≠ 0) :
    (areaAt x).ker ≠ ⊤ := by
  intro htop
  have hvanish (v : Model 4) : areaAt x v = 0 := by
    apply LinearMap.mem_ker.mp
    rw [htop]
    exact Submodule.mem_top
  have h₂ := hvanish (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
  have h₃ := hvanish (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
  rw [area_on_first_normal, neg_eq_zero] at h₂
  rw [area_on_second_normal] at h₃
  apply hx
  ext i
  fin_cases i
  · exact h₃
  · exact h₂

private theorem area_ne_dense (x : Model 4) (hx : normalProjection x ≠ 0) :
    Dense {y : Model 4 | areaAt x y ≠ 0} := by
  let S := (areaAt x).ker
  change Dense (S : Set (Model 4))ᶜ
  apply interior_eq_empty_iff_dense_compl.mp
  by_contra h
  exact area_kernel_proper x hx
    (S.eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.mpr h))

private theorem area_ne_open (x : Model 4) :
    IsOpen {y : Model 4 | areaAt x y ≠ 0} :=
  isOpen_ne_fun (areaAt x).continuous_of_finiteDimensional continuous_const

private theorem nearby_turn {O : Set (Model 4)} (hO : IsOpen O)
    (x z : Model 4) (hx : x ∈ O)
    (hxN : normalProjection x ≠ 0) (hzN : normalProjection z ≠ 0)
    (r : ℝ) (hr : 0 < r) :
    ∃ y ∈ O, areaAt x y ≠ 0 ∧ areaAt z y ≠ 0 ∧ ‖y - x‖ < r := by
  have hd := (area_ne_dense x hxN).inter_of_isOpen_left
    (area_ne_dense z hzN) (area_ne_open x)
  have hU : O ∩ Metric.ball x r ∈ 𝓝 x :=
    inter_mem (hO.mem_nhds hx) (Metric.ball_mem_nhds x hr)
  obtain ⟨y, ⟨hyx, hyz⟩, hyO, hyr⟩ := hd.inter_nhds_nonempty hU
  refine ⟨y, hyO, hyx, hyz, ?_⟩
  rw [← dist_eq_norm]
  exact Metric.mem_ball.mp hyr

/- On the segment starting at x, the area is b times its value at y.
   At b = 0 we use the given normal at x, not the area. -/
private theorem segment_regular (x y : Model 4) (hx : normalProjection x ≠ 0)
    (hy : areaAt x y ≠ 0) :
    ∀ w ∈ segment ℝ x y, normalProjection w ≠ 0 := by
  rintro w ⟨a, b, _, _, hab, rfl⟩ hw
  have hvanish := areaAt_of_axis x (a • x + b • y) hw
  rw [map_add, map_smul, map_smul, areaAt_self, smul_zero, zero_add,
    smul_eq_mul] at hvanish
  have hb := (mul_eq_zero.mp hvanish).resolve_right hy
  subst b
  rw [add_zero] at hab
  subst a
  rw [one_smul, zero_smul, add_zero] at hw
  exact hx hw

section Chart

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    {ν : ℕ} {C : ASDGeometry.AdaptedNormalChart G} {O : Set (Model 4)}

private theorem chart_regular_open (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (hO : IsOpen O) (hU : O ⊆ uniformizingSource G ν C) :
    IsOpen (O ∩ ASDAdjoint.OffAxisSource (G := G) ν C) := by
  have heq : O ∩ ASDAdjoint.OffAxisSource (G := G) ν C =
      O ∩ {x : Model 4 | normalProjection x ≠ 0} := by
    ext x
    change x ∈ O ∧ x ∈ ASDAdjoint.OffAxisSource (G := G) ν C ↔
      x ∈ O ∧ normalProjection x ≠ 0
    rw [actual_off_axis_source_iff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hU h.1, h.2⟩⟩
  rw [heq]
  exact hO.inter (isOpen_ne_fun normalProjection.continuous continuous_const)

private theorem chart_regular_dense (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (hO : IsOpen O) (hU : O ⊆ uniformizingSource G ν C) :
    O ⊆ closure (O ∩ ASDAdjoint.OffAxisSource (G := G) ν C) := by
  intro x hx
  apply hO.inter_closure
  exact ⟨hx, actual_off_axis_source_dense_in_uniformizing_source C (hU hx)⟩

private theorem leg_in_chart (hconv : Convex ℝ O) (hU : O ⊆ uniformizingSource G ν C)
    {x y : Model 4} (hx : x ∈ O) (hxN : normalProjection x ≠ 0)
    (hy : y ∈ O) (hxy : areaAt x y ≠ 0) :
    segment ℝ x y ⊆ O ∩ ASDAdjoint.OffAxisSource (G := G) ν C := by
  intro w hw
  have hwO := hconv.segment_subset hx hy hw
  exact ⟨hwO, (actual_off_axis_source_iff C w).2
    ⟨hU hwO, segment_regular x y hxN hxy w hw⟩⟩

private theorem cost_of_nearby_turn (x y z : Model 4) (ε : ℝ)
    (hdist : ‖y - x‖ < ε / 2) :
    ‖y - x‖ + ‖z - y‖ ≤ ‖z - x‖ + ε := by
  have htri : ‖z - y‖ ≤ ‖z - x‖ + ‖y - x‖ := by
    have h := dist_triangle z x y
    rw [dist_comm x y] at h
    simpa only [dist_eq_norm] using h
  calc
    ‖y - x‖ + ‖z - y‖ ≤ ‖y - x‖ + (‖z - x‖ + ‖y - x‖) :=
      add_le_add le_rfl htri
    _ = ‖z - x‖ + 2 * ‖y - x‖ := by ring
    _ ≤ ‖z - x‖ + ε := add_le_add le_rfl (by linarith)

private theorem short_turn (hO : IsOpen O) (hconv : Convex ℝ O)
    (hU : O ⊆ uniformizingSource G ν C)
    (x : Model 4) (hx : x ∈ O ∩ ASDAdjoint.OffAxisSource (G := G) ν C)
    (z : Model 4) (hz : z ∈ O ∩ ASDAdjoint.OffAxisSource (G := G) ν C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y, segment ℝ x y ⊆ O ∩ ASDAdjoint.OffAxisSource (G := G) ν C ∧
      segment ℝ y z ⊆ O ∩ ASDAdjoint.OffAxisSource (G := G) ν C ∧
      ‖y - x‖ + ‖z - y‖ ≤ ‖z - x‖ + ε := by
  have hxN := ((actual_off_axis_source_iff C x).1 hx.2).2
  have hzN := ((actual_off_axis_source_iff C z).1 hz.2).2
  obtain ⟨y, hy, hyx, hyz, hdist⟩ :=
    nearby_turn hO x z hx.1 hxN hzN (ε / 2) (half_pos hε)
  refine ⟨y, leg_in_chart hconv hU hx.1 hxN hy hyx, ?_, ?_⟩
  · rw [segment_symm ℝ y z]
    exact leg_in_chart hconv hU hz.1 hzN hy hyz
  · exact cost_of_nearby_turn x y z ε hdist

end Chart

section Estimates

variable {V : Set (Model 4)}

private theorem twice_distance
    (hturn : ∀ x ∈ V, ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
      ∃ y, segment ℝ x y ⊆ V ∧ segment ℝ y z ⊆ V ∧
        ‖y - x‖ + ‖z - y‖ ≤ ‖z - x‖ + ε)
    (x : Model 4) (hx : x ∈ V) (z : Model 4) (hz : z ∈ V) :
    ∃ y, segment ℝ x y ⊆ V ∧ segment ℝ y z ⊆ V ∧
      ‖y - x‖ + ‖z - y‖ ≤ 2 * ‖z - x‖ := by
  by_cases heq : z = x
  · subst z
    have hseg : segment ℝ x x ⊆ V := by
      rw [segment_same]
      exact singleton_subset_iff.mpr hx
    exact ⟨x, hseg, hseg, by simp⟩
  · have hp : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    obtain ⟨y, hxy, hyz, hlen⟩ := hturn x hx z hz ‖z - x‖ hp
    exact ⟨y, hxy, hyz, by rw [two_mul]; exact hlen⟩

private theorem remove_length_error {A L D : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → A ≤ L * (D + ε)) :
    A ≤ L * D := by
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun ε : ℝ => L * (D + ε)) (𝓝[>] 0) (𝓝 (L * (D + 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add hid)
  rw [add_zero] at ht
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact h ε hε

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Model 4 → F} {L : ℝ}

private theorem bound_on_leg
    (hf : ∀ x ∈ V, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ L)
    {x y : Model 4} (hxy : segment ℝ x y ⊆ V) :
    ‖f y - f x‖ ≤ L * ‖y - x‖ := by
  have hd : ∀ w ∈ segment ℝ x y, DifferentiableAt ℝ f w :=
    fun w hw => (hf w (hxy hw)).1
  have hb : ∀ w ∈ segment ℝ x y, ‖fderiv ℝ f w‖ ≤ L :=
    fun w hw => (hf w (hxy hw)).2
  exact (convex_segment (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_fderiv_le hd hb
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

private theorem bound_through_turn
    (hf : ∀ x ∈ V, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ L)
    {x y z : Model 4} (hxy : segment ℝ x y ⊆ V) (hyz : segment ℝ y z ⊆ V) :
    ‖f z - f x‖ ≤ L * (‖y - x‖ + ‖z - y‖) := by
  have hxy' := bound_on_leg hf hxy
  have hyz' := bound_on_leg hf hyz
  calc
    ‖f z - f x‖ ≤ ‖f z - f y‖ + ‖f y - f x‖ := by
      simpa only [dist_eq_norm] using dist_triangle (f z) (f y) (f x)
    _ ≤ L * ‖z - y‖ + L * ‖y - x‖ := add_le_add hyz' hxy'
    _ = L * (‖y - x‖ + ‖z - y‖) := by rw [add_comm, mul_add]

private theorem bound_without_turn
    (hturn : ∀ x ∈ V, ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
      ∃ y, segment ℝ x y ⊆ V ∧ segment ℝ y z ⊆ V ∧
        ‖y - x‖ + ‖z - y‖ ≤ ‖z - x‖ + ε)
    (hL : 0 ≤ L)
    (hf : ∀ x ∈ V, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ L)
    (x : Model 4) (hx : x ∈ V) (z : Model 4) (hz : z ∈ V) :
    ‖f z - f x‖ ≤ L * ‖z - x‖ := by
  apply remove_length_error
  intro ε hε
  obtain ⟨y, hxy, hyz, hlen⟩ := hturn x hx z hz ε hε
  exact (bound_through_turn hf hxy hyz).trans (mul_le_mul_of_nonneg_left hlen hL)

end Estimates

/-- On an open convex part of the actual uniformizing chart the deleted
axis does not change the sharp derivative bound. Both legs remain in the
regular source, including their endpoints. -/
theorem two_segments_avoid_the_actual_branched_axis_without_increasing_the_distance_bound :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
      (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (O : Set (Model 4)),
      IsOpen O → Convex ℝ O → O ⊆ ASDGeometry.uniformizingSource G ν C →
      let V := O ∩ ASDAdjoint.OffAxisSource (G := G) ν C
      IsOpen V ∧ O ⊆ closure V ∧
      (∀ x ∈ V, ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
        ∃ y, segment ℝ x y ⊆ V ∧ segment ℝ y z ⊆ V ∧
          ‖y - x‖ + ‖z - y‖ ≤ ‖z - x‖ + ε) ∧
      (∀ x ∈ V, ∀ z ∈ V,
        ∃ y, segment ℝ x y ⊆ V ∧ segment ℝ y z ⊆ V ∧
          ‖y - x‖ + ‖z - y‖ ≤ 2 * ‖z - x‖) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (f : Model 4 → F) (L : ℝ), 0 ≤ L →
        (∀ x ∈ V, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ L) →
        ∀ x ∈ V, ∀ z ∈ V, ‖f z - f x‖ ≤ L * ‖z - x‖ := by
  intro K d G ν C O hO hconv hU V
  have hopen : IsOpen V := chart_regular_open ν C hO hU
  have hdense : O ⊆ closure V := chart_regular_dense ν C hO hU
  have hturn : ∀ x ∈ V, ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
      ∃ y, segment ℝ x y ⊆ V ∧ segment ℝ y z ⊆ V ∧
        ‖y - x‖ + ‖z - y‖ ≤ ‖z - x‖ + ε :=
    short_turn hO hconv hU
  refine ⟨hopen, hdense, hturn, twice_distance hturn, ?_⟩
  intro F instG instR f L hL hf
  exact bound_without_turn hturn hL hf

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
      (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (O : Set (Model 4)),
      IsOpen O → Convex ℝ O → O ⊆ ASDGeometry.uniformizingSource G ν C →
      let V := O ∩ ASDAdjoint.OffAxisSource (G := G) ν C
      IsOpen V ∧ O ⊆ closure V ∧
      (∀ x ∈ V, ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
        ∃ y, segment ℝ x y ⊆ V ∧ segment ℝ y z ⊆ V ∧
          ‖y - x‖ + ‖z - y‖ ≤ ‖z - x‖ + ε) ∧
      (∀ x ∈ V, ∀ z ∈ V,
        ∃ y, segment ℝ x y ⊆ V ∧ segment ℝ y z ⊆ V ∧
          ‖y - x‖ + ‖z - y‖ ≤ 2 * ‖z - x‖) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (f : Model 4 → F) (L : ℝ), 0 ≤ L →
        (∀ x ∈ V, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ L) →
        ∀ x ∈ V, ∀ z ∈ V, ‖f z - f x‖ ≤ L * ‖z - x‖ := two_segments_avoid_the_actual_branched_axis_without_increasing_the_distance_bound

end KnotHolonomy.ProofExecution20261113.OriginalTwoSegmentsAvoidTheActualBranchedAxisWithoutIncreasingTheDistanceBound
