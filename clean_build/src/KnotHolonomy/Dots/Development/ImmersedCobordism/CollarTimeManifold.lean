import KnotHolonomy.Dots.Development.ImmersedCobordism.SourceCollarHomeomorphisms

/-! # The actual half-open collar interval as a smooth half-space manifold -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- Actual time in the standard one-dimensional half-space coordinates. -/
def collarTimeCoordinate (δ : ℝ) (t : CollarTime δ) : EuclideanHalfSpace 1 :=
  ⟨WithLp.toLp 2 (fun _ => (t : ℝ)), t.property.1⟩

/-- The entire half-open time interval is homeomorphic to an actual open subset
of the half-line model, with the existing subtype topology. -/
def collarTimeModelHomeomorph (δ : ℝ) :
    CollarTime δ ≃ₜ {t : EuclideanHalfSpace 1 | t.val 0 < δ} where
  toFun t := ⟨collarTimeCoordinate δ t, t.property.2⟩
  invFun t := ⟨t.val.val 0, t.val.property, t.property⟩
  left_inv t := rfl
  right_inv t := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp (continuous_pi (fun _ => continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
      (continuous_subtype_val.comp continuous_subtype_val)

theorem collarTimeCoordinate_isOpenEmbedding (δ : ℝ) : Topology.IsOpenEmbedding (collarTimeCoordinate δ) := by
  have hU : IsOpen {t : EuclideanHalfSpace 1 | t.val 0 < δ} :=
    isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp continuous_subtype_val) continuous_const
  exact hU.isOpenEmbedding_subtypeVal.comp (collarTimeModelHomeomorph δ).isOpenEmbedding

instance collarTime_nonempty (δ : ℝ) [hδ : Fact (0 < δ)] : Nonempty (CollarTime δ) :=
  ⟨⟨0, le_rfl, hδ.out⟩⟩

instance collarTime_chartedSpace (δ : ℝ) [Fact (0 < δ)] :
    ChartedSpace (EuclideanHalfSpace 1) (CollarTime δ) :=
  (collarTimeCoordinate_isOpenEmbedding δ).singletonChartedSpace

instance collarTime_isManifold (δ : ℝ) [Fact (0 < δ)] : IsManifold (𝓡∂ 1) ∞ (CollarTime δ) :=
  (collarTimeCoordinate_isOpenEmbedding δ).isManifold_singleton

theorem collarTimeCoordinate_smooth (δ : ℝ) [Fact (0 < δ)] :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (collarTimeCoordinate δ) :=
  contMDiff_isOpenEmbedding (collarTimeCoordinate_isOpenEmbedding δ)

/-- The literal scalar time is smooth, including the boundary time zero. -/
theorem collarTime_value_smooth (δ : ℝ) [Fact (0 < δ)] :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : CollarTime δ → ℝ) := by
  exact (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0 : (EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ).contMDiff.comp
    ((𝓡∂ 1).contMDiff.comp (collarTimeCoordinate_smooth δ))

/-- Its actual chart normal form also proves the strong immersion of scalar time. -/
theorem collarTime_value_isImmersionOfComplement (δ : ℝ) [Fact (0 < δ)] :
    IsImmersionOfComplement Unit (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : CollarTime δ → ℝ) := by
  intro t
  let h := collarTimeCoordinate_isOpenEmbedding δ
  let e := h.toOpenPartialHomeomorph (collarTimeCoordinate δ)
  let L := (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin 1)) Unit).trans
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ))
  have he : e ∈ IsManifold.maximalAtlas (𝓡∂ 1) ∞ (CollarTime δ) :=
    IsManifold.chart_mem_maximalAtlas t
  apply IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    L e (OpenPartialHomeomorph.refl ℝ) (by simp [e]) (mem_univ _) he
    (IsManifold.chart_mem_maximalAtlas (t : ℝ))
  intro u hu
  have hu' : (𝓡∂ 1).symm u ∈ e.target ∧ u ∈ range (𝓡∂ 1) := by
    rwa [OpenPartialHomeomorph.extend_target] at hu
  have hr := congrArg (fun v : EuclideanHalfSpace 1 => v.val 0) (e.right_inv hu'.1)
  have hcoord : ((𝓡∂ 1).symm u).val = u := (𝓡∂ 1).right_inv hu'.2
  change ((e.symm ((𝓡∂ 1).symm u)) : ℝ) = u 0
  change ((e.symm ((𝓡∂ 1).symm u)) : ℝ) = ((𝓡∂ 1).symm u).val 0 at hr
  rw [hcoord] at hr
  exact hr

instance uniformCollarWidth_fact (d : ImmersedDisk K) : Fact (0 < uniformCollarWidth d) :=
  ⟨(uniformCollarWidth_properties d).1⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
