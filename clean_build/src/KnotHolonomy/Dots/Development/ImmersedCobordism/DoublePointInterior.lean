import KnotHolonomy.Dots.Development.ImmersedCobordism.DoubleSheetSigns

/-! # Actual double images lie in the punctured interior, with uniform local coordinate balls -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The second literal coordinate plane uses the Euclidean norm, just as the first.
No max-product norm is substituted for the actual E4 metric. -/
theorem secondPlane_norm (u : E2) : ‖secondPlane u‖ = ‖u‖ := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let B : E4 ≃ₗᵢ[ℝ] E4 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  have hB : B (sourcePlane u) = secondPlane u := by
    rw [sourcePlane_coordinates, secondPlane_coordinates]
    ext i
    fin_cases i <;> rfl
  rw [← hB, B.norm_map, sourcePlane_norm]

theorem puncturedSource_interior_subset (d : ImmersedDisk K) :
    interior (PuncturedSource d) ⊆ interiorD2 := by
  rw [interior_puncturedDomain _ (punctureGeometry d).radius_pos]
  exact sdiff_subset

/-- No preimage of an actual double image lies in the removed closed source patch. -/
theorem double_preimage_mem_punctured_interior (d : ImmersedDisk K) {p : E2}
    (hp : p ∈ interiorD2) (hd : d.map p ∈ doubleImages d.map) :
    p ∈ interior (PuncturedSource d) := by
  rw [interior_puncturedDomain _ (punctureGeometry d).radius_pos]
  exact ⟨hp, fun h => (punctureGeometry d).clean p h hd⟩

/-- Every original actual double image is an interior point of the literal
punctured ambient shell, not just of the original unit four-ball. -/
theorem double_image_mem_punctured_interior (d : ImmersedDisk K) {y : E4}
    (hy : y ∈ doubleImages d.map) : y ∈ interior (PuncturedSpace d) := by
  obtain ⟨p, hp, q, hq, hpq, hpy, hqy⟩ := hy
  have hdp : d.map p ∈ doubleImages d.map := ⟨p, hp, q, hq, hpq, rfl, hqy.trans hpy.symm⟩
  have hpI := double_preimage_mem_punctured_interior d hp hdp
  let x : PuncturedSource d := ⟨p, interior_subset hpI⟩
  have hs : (𝓡∂ 2).IsInteriorPoint x := (puncturedSource_isInteriorPoint_iff d x).mpr hpI
  have ht := (puncturedMap_isInteriorPoint_iff d x).mpr hs
  have hh := (puncturedSpace_isInteriorPoint_iff d (puncturedMap d x)).mp ht
  change d.map p ∈ interior (PuncturedSpace d) at hh
  rwa [hpy] at hh

/-- All-sheet isolation of the original puncture chart excludes every actual
double image from its target, including the entire inner collar. -/
theorem double_image_not_mem_puncture_chart (d : ImmersedDisk K) {y : E4}
    (hy : y ∈ doubleImages d.map) : y ∉ (punctureGeometry d).chart.target := by
  obtain ⟨p, hp, q, hq, hpq, hpy, hqy⟩ := hy
  intro ht
  have hpi := ((punctureGeometry d).isolation p (interiorD2_subset_closedD2 hp) (by rwa [hpy])).2
  have hqi := ((punctureGeometry d).isolation q (interiorD2_subset_closedD2 hq) (by rwa [hqy])).2
  rw [hpy] at hpi
  rw [hqy] at hqi
  have hh := coordinate_planes_injective.1 (hpi.symm.trans hqi)
  apply hpq
  simpa only [sub_add_cancel] using congrArg (fun u : E2 => u + (punctureGeometry d).center) hh

/-- A positive actual coordinate-ball radius can be chosen with the whole closed
ambient image inside the punctured shell interior, and both corresponding closed
source balls inside the punctured source interior and disjoint from each other. -/
theorem exists_double_sheet_coordinate_radius (d : ImmersedDisk K) {p q : E2}
    (hp : p ∈ interiorD2) (hq : q ∈ interiorD2) (hne : p ≠ q) (hpq : d.map p = d.map q)
    (e : OpenPartialHomeomorph E4 E4) (h0 : (0 : E4) ∈ e.source)
    (hfirst : ∀ u, e (sourcePlane u) = d.map (p + u))
    (hsecond : ∀ u, e (secondPlane u) = d.map (q + u)) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : E4) r ⊆ e.source ∧
      e '' Metric.closedBall (0 : E4) r ⊆ interior (PuncturedSpace d) ∧
      Metric.closedBall p r ⊆ interior (PuncturedSource d) ∧
      Metric.closedBall q r ⊆ interior (PuncturedSource d) ∧
      Disjoint (Metric.closedBall p r) (Metric.closedBall q r) := by
  have hdp : d.map p ∈ doubleImages d.map := ⟨p, hp, q, hq, hne, rfl, hpq.symm⟩
  have hdq : d.map q ∈ doubleImages d.map := by rwa [← hpq]
  have hpI := double_preimage_mem_punctured_interior d hp hdp
  have hqI := double_preimage_mem_punctured_interior d hq hdq
  have hyI := double_image_mem_punctured_interior d hdp
  let U : Set E4 := (e.source ∩ e ⁻¹' interior (PuncturedSpace d)) ∩
    ((fun v => p + sourceProjection v) ⁻¹' interior (PuncturedSource d) ∩
      (fun v => q + secondProjection v) ⁻¹' interior (PuncturedSource d))
  have hU : IsOpen U := (e.isOpen_inter_preimage isOpen_interior).inter
    ((isOpen_interior.preimage (continuous_const.add sourceProjection.continuous)).inter
      (isOpen_interior.preimage (continuous_const.add secondProjection.continuous)))
  have he0 : e 0 = d.map p := by simpa using hfirst (0 : E2)
  have h0U : (0 : E4) ∈ U := ⟨⟨h0, by change e 0 ∈ interior (PuncturedSpace d); rwa [he0]⟩,
    by simpa using hpI, by simpa using hqI⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds h0U)
  have hfirstBall : Metric.closedBall p r ⊆ firstSheetPatch e p := by
    intro x hx
    have hv : sourcePlane (x - p) ∈ Metric.closedBall (0 : E4) r := by
      simpa only [Metric.mem_closedBall, dist_zero_right, sourcePlane_norm, dist_eq_norm, sub_zero] using hx
    have hs := (hsub hv).2.1
    change p + sourceProjection (sourcePlane (x - p)) ∈ interior (PuncturedSource d) at hs
    rw [sourceProjection_sourcePlane, show p + (x - p) = x by abel] at hs
    exact ⟨(hsub hv).1.1, puncturedSource_interior_subset d hs⟩
  have hsecondBall : Metric.closedBall q r ⊆ secondSheetPatch e q := by
    intro x hx
    have hv : secondPlane (x - q) ∈ Metric.closedBall (0 : E4) r := by
      simpa only [Metric.mem_closedBall, dist_zero_right, secondPlane_norm, dist_eq_norm, sub_zero] using hx
    have hs := (hsub hv).2.2
    change q + secondProjection (secondPlane (x - q)) ∈ interior (PuncturedSource d) at hs
    rw [secondProjection_secondPlane, show q + (x - q) = x by abel] at hs
    exact ⟨(hsub hv).1.1, puncturedSource_interior_subset d hs⟩
  refine ⟨r, hr, fun v hv => (hsub hv).1.1, ?_, ?_, ?_,
    (double_sheet_patches_disjoint d hne e hfirst hsecond).mono hfirstBall hsecondBall⟩
  · rintro y ⟨v, hv, rfl⟩
    exact (hsub hv).1.2
  · intro x hx
    have hv : sourcePlane (x - p) ∈ Metric.closedBall (0 : E4) r := by
      simpa only [Metric.mem_closedBall, dist_zero_right, sourcePlane_norm, dist_eq_norm, sub_zero] using hx
    have hs := (hsub hv).2.1
    change p + sourceProjection (sourcePlane (x - p)) ∈ interior (PuncturedSource d) at hs
    rwa [sourceProjection_sourcePlane, show p + (x - p) = x by abel] at hs
  · intro x hx
    have hv : secondPlane (x - q) ∈ Metric.closedBall (0 : E4) r := by
      simpa only [Metric.mem_closedBall, dist_zero_right, secondPlane_norm, dist_eq_norm, sub_zero] using hx
    have hs := (hsub hv).2.2
    change q + secondProjection (secondPlane (x - q)) ∈ interior (PuncturedSource d) at hs
    rwa [secondProjection_secondPlane, show q + (x - q) = x by abel] at hs

end KnotHolonomy.Dots.Development.ImmersedCobordism
