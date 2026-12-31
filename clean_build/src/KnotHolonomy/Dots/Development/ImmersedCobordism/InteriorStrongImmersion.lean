import KnotHolonomy.Dots.Development.ImmersedCobordism.BoundaryStrongImmersion

/-! # Actual rank normal forms at every interior point of the punctured source -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The proved intrinsic interior corresponds to the original ambient subtype interior. -/
theorem puncturedSource_isInteriorPoint_iff (d : ImmersedDisk K) (x : PuncturedSource d) :
    (𝓡∂ 2).IsInteriorPoint x ↔ (x : E2) ∈ interior (PuncturedSource d) :=
  HalfspaceAtlas.isInteriorPoint_iff
    (annulusCharts (punctureGeometry d).center (punctureGeometry d).radius_pos (punctureGeometry d).source_ball)
    (annulusCharts_cover (punctureGeometry d).center (punctureGeometry d).radius_pos (punctureGeometry d).source_ball) x

theorem puncturedSpace_isInteriorPoint_iff (d : ImmersedDisk K) (y : PuncturedSpace d) :
    (𝓡∂ 4).IsInteriorPoint y ↔ (y : E4) ∈ interior (PuncturedSpace d) :=
  HalfspaceAtlas.isInteriorPoint_iff
    (shellCharts (punctureGeometry d).chart (punctureGeometry d).smooth (punctureGeometry d).smooth_symm
      (punctureGeometry d).radius_pos (punctureGeometry d).chart_ball (punctureGeometry d).target)
    (shellCharts_cover (punctureGeometry d).chart (punctureGeometry d).smooth (punctureGeometry d).smooth_symm
      (punctureGeometry d).radius_pos (punctureGeometry d).chart_ball (punctureGeometry d).target) y

/-- The finite-dimensional ambient derivative completion supplies actual immersion
charts at interior points. Both parameter charts are restricted into the strictly
positive half-space, so they are genuine charts of the already constructed atlases. -/
theorem puncturedMap_isImmersionAt_interior (d : ImmersedDisk K) (x : PuncturedSource d)
    (hx : (x : E2) ∈ interior (PuncturedSource d)) :
    IsImmersionAtOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ (puncturedMap d) x := by
  have hxD : (x : E2) ∈ interiorD2 := by
    have hh := hx
    rw [interior_puncturedDomain _ (punctureGeometry d).radius_pos] at hh
    exact hh.1
  have hy : d.map x ∈ interior (PuncturedSpace d) :=
    (puncturedSpace_isInteriorPoint_iff d _).mp
      ((puncturedMap_isInteriorPoint_iff d x).mpr ((puncturedSource_isInteriorPoint_iff d x).mpr hx))
  obtain ⟨T, e, he, h0, _, hei, _, _, hplane⟩ := exists_positive_ambient_chart d hxD
  have heg : ContDiff ℝ ∞ e := by
    have hh : (e : E4 → E4) = ambientExtension d x T := funext he
    rw [hh]
    exact ambientExtension_smooth d x T
  let h : E2 := EuclideanSpace.single 0 1
  let a := (Homeomorph.addLeft ((x : E2) - h)).toOpenPartialHomeomorph
  let b := (Homeomorph.addLeft (-sourcePlane h)).toOpenPartialHomeomorph.trans e
  have ha : ContDiff ℝ ∞ a := by change ContDiff ℝ ∞ (fun u => (x : E2) - h + u); fun_prop
  have hai : ContDiff ℝ ∞ a.symm := by change ContDiff ℝ ∞ (fun u => -((x : E2) - h) + u); fun_prop
  have hb : ContDiff ℝ ∞ b := by
    change ContDiff ℝ ∞ (fun v => e (-sourcePlane h + v))
    exact heg.comp (contDiff_const.add contDiff_id)
  have hbi : ContDiffOn ℝ ∞ b.symm b.target := by
    change ContDiffOn ℝ ∞ (fun v => -(-sourcePlane h) + e.symm v) b.target
    exact contDiff_const.contDiffOn.add (hei.mono inter_subset_left)
  have habase : a h = (x : E2) := by change (x : E2) - h + h = x; abel
  have hbbase : b (sourcePlane h) = d.map x := by
    change e (-sourcePlane h + sourcePlane h) = d.map x
    rw [neg_add_cancel]
    simpa using hplane (0 : E2)
  have hbsource : sourcePlane h ∈ b.source := by
    refine ⟨mem_univ _, ?_⟩
    change -sourcePlane h + sourcePlane h ∈ e.source
    simpa using h0
  have hpair : ∀ u, d.map (a u) = b (sourcePlane u) := by
    intro u
    change d.map ((x : E2) - h + u) = e (-sourcePlane h + sourcePlane u)
    rw [← map_neg, ← map_add, hplane]
    congr 1
    abel
  let U₂ : Set E2 := {u | 0 < u 0} ∩ a ⁻¹' interior (PuncturedSource d)
  have hU₂ : IsOpen U₂ := (isOpen_lt continuous_const
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : E2 →L[ℝ] ℝ).continuous).inter
      (isOpen_interior.preimage ha.continuous)
  let U₄ : Set E4 := {v | 0 < v 0} ∩ b ⁻¹' interior (PuncturedSpace d)
  have hU₄ : IsOpen U₄ := (isOpen_lt continuous_const
    (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 : E4 →L[ℝ] ℝ).continuous).inter
      (isOpen_interior.preimage hb.continuous)
  let e₂ := a.restrOpen U₂ hU₂
  let e₄ := b.restrOpen U₄ hU₄
  have h₂source : h ∈ e₂.source := ⟨mem_univ _, by simp [h], by change a h ∈ interior (PuncturedSource d); rwa [habase]⟩
  have h₄source : sourcePlane h ∈ e₄.source := by
    refine ⟨hbsource, ?_, ?_⟩
    · rw [sourcePlane_coordinates]
      simp [h]
    · change b (sourcePlane h) ∈ interior (PuncturedSpace d)
      rwa [hbbase]
  have hcut₂ : ∀ u ∈ e₂.source, e₂ u ∈ PuncturedSource d ↔ 0 ≤ u 0 :=
    fun u hu => iff_of_true (interior_subset hu.2.2) hu.2.1.le
  have hcut₄ : ∀ v ∈ e₄.source, e₄ v ∈ PuncturedSpace d ↔ 0 ≤ v 0 :=
    fun v hv => iff_of_true (interior_subset hv.2.2) hv.2.1.le
  have he₂base : e₂ h = (x : E2) := habase
  have hxt : (x : E2) ∈ e₂.target := he₂base ▸ e₂.map_source h₂source
  have hxplane : sourcePlane (e₂.symm x) ∈ e₄.source := by
    rw [← he₂base, e₂.left_inv h₂source]
    exact h₄source
  apply puncturedMap_isImmersionAt_of_parameterizations d x e₂ e₄ ha.contDiffOn hai.contDiffOn
    hb.contDiffOn (hbi.mono inter_subset_left) hcut₂ hcut₄ hxt hxplane
  intro q hq
  have hh := hpair (e₂.symm q)
  change d.map (e₂ (e₂.symm q)) = e₄ (sourcePlane (e₂.symm q)) at hh
  rw [e₂.right_inv hq] at hh
  exact hh.symm

end KnotHolonomy.Dots.Development.ImmersedCobordism
