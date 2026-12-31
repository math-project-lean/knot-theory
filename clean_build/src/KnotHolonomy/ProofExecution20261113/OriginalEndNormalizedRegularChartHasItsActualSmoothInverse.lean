import KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover

noncomputable section
open Set Filter Function Topology Manifold MeasureTheory
open scoped Manifold ContDiff
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open SingularAnalysis SphereIntegration ReferenceConnection

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndNormalizedRegularChartHasItsActualSmoothInverse

def ExpectedWholeB2442 : Prop :=
  ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0),
    let P := Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    ∀ (q : P) (C : OriginalEndConeHasItsActualFiniteRegularAndAxisCover.RegularChartData K n hn q)
      (r : ℝ), 0 < r → Metric.closedBall (0 : E) r ⊆ Metric.ball 0 (C.r / 2) →
      let chart := extChartAt (𝓡 3) q
      let z := fun w : E => chart q + C.L w
      let point := fun w : E => chart.symm (z w)
      let B := Metric.ball (0 : E) r
      ∃ F : OpenPartialHomeomorph E P,
        F.source = B ∧ F.target = point '' B ∧ F 0 = q ∧
        ContMDiffOn 𝓘(ℝ,E) (𝓡 3) ∞ F F.source ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ,E) ∞ F.symm F.target ∧
        ∀ w ∈ B, F w = point w ∧ ∀ v : E,
          HEq (mfderiv 𝓘(ℝ,E) (𝓡 3) F w
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v))
              (mfderiv 𝓘(ℝ,E) (𝓡 3) chart.symm (z w) (C.L v))


open private regular_geometry from
  KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover

/-- The exact normalized chart of the regular primitive has a smooth inverse on its actual ball. -/
theorem the_original_end_normalized_regular_chart_has_its_actual_smooth_inverse :
    ExpectedWholeB2442 := by
  intro K n hn P E q C r hr hSmall chart z point B
  have hAtQ : q ∈ chart.source := (regular_geometry q C).1.1
  have hBig : Metric.ball (0 : E) (C.r / 2) ⊆ Metric.closedBall 0 C.r :=
    Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [C.estimate.1]))
  have hZTarget (w : E) (hw : w ∈ B) : z w ∈ chart.target :=
    (C.estimate.2.2.2.2.2.1 w (hBig (hSmall (Metric.ball_subset_closedBall hw)))).1
  let unnormalize : E → E := fun y => C.L.symm (y - chart q)
  have hZSmooth : ContDiff ℝ ∞ z := contDiff_const.add C.L.contDiff
  have hUnnormalizeSmooth : ContDiff ℝ ∞ unnormalize :=
    C.L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  let affine : E ≃ₜ E :=
    { toFun := z
      invFun := unnormalize
      left_inv := fun w => by
        change C.L.symm (chart q + C.L w - chart q) = w
        rw [add_sub_cancel_left, C.L.symm_apply_apply]
      right_inv := fun y => by
        change chart q + C.L (C.L.symm (y - chart q)) = y
        rw [C.L.apply_symm_apply]
        abel
      continuous_toFun := hZSmooth.continuous
      continuous_invFun := hUnnormalizeSmooth.continuous }
  let localInverse := (chartAt E q).symm
  let G := affine.toOpenPartialHomeomorph.trans localInverse
  let F := G.restrOpen B Metric.isOpen_ball
  have hFCoe : (F : E → P) = point := rfl
  have hFSymmCoe : (F.symm : P → E) = unnormalize ∘ chart := rfl
  have hChartTarget : chart.target = (chartAt E q).target := by
    change (extChartAt (𝓡 3) q).target = (chartAt E q).target
    rw [extChartAt_target]
    simp only [modelWithCornersSelf_coe_symm, modelWithCornersSelf_coe, preimage_id_eq,
      range_id, inter_univ, id_eq]
  have hSourceSub : B ⊆ G.source := by
    intro w hw
    rw [OpenPartialHomeomorph.trans_source]
    change w ∈ (Set.univ : Set E) ∩ z ⁻¹' (chartAt E q).target
    exact ⟨mem_univ w, hChartTarget ▸ hZTarget w hw⟩
  have hFSource : F.source = B := by
    change G.source ∩ B = B
    exact inter_eq_right.mpr hSourceSub
  have hFTarget : F.target = point '' B := by
    rw [← F.image_source_eq_target, hFSource, hFCoe]
  have hFZero : F 0 = q := by
    rw [hFCoe]
    change chart.symm (chart q + C.L 0) = q
    rw [map_zero, add_zero]
    exact chart.left_inv hAtQ
  have hSmooth : ContMDiffOn 𝓘(ℝ,E) (𝓡 3) ∞ F F.source := by
    rw [hFSource, hFCoe]
    exact (contMDiffOn_extChartAt_symm q).comp hZSmooth.contMDiff.contMDiffOn
      (fun w hw => hZTarget w hw)
  have hTargetInSource : F.target ⊆ chart.source := by
    rw [hFTarget]
    rintro _ ⟨w, hw, rfl⟩
    exact chart.map_target (hZTarget w hw)
  have hSmoothInv : ContMDiffOn (𝓡 3) 𝓘(ℝ,E) ∞ F.symm F.target := by
    rw [hFSymmCoe]
    have hForward : ContMDiffOn (𝓡 3) 𝓘(ℝ,E) ∞ chart chart.source := by
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    have hBack : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ unnormalize (Set.univ : Set E) :=
      hUnnormalizeSmooth.contMDiff.contMDiffOn
    exact hBack.comp
      (hForward.mono hTargetInSource) (mapsTo_univ _ _)
  refine ⟨F, hFSource, hFTarget, hFZero, hSmooth, hSmoothInv, fun w hw => ⟨congrFun hFCoe w, ?_⟩⟩
  intro v
  have hChartSmooth : ContMDiffOn 𝓘(ℝ,E) (𝓡 3) ∞ chart.symm chart.target :=
    contMDiffOn_extChartAt_symm q
  have hChartDiff : MDifferentiableAt 𝓘(ℝ,E) (𝓡 3) chart.symm (z w) :=
    ((hChartSmooth (z w) (hZTarget w hw)).contMDiffAt
      (extChartAt_target_mem_nhds' (hZTarget w hw))).mdifferentiableAt (by simp)
  have hZDiff : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) z w :=
    (hZSmooth.contMDiff w).mdifferentiableAt (by simp)
  have hDZ : fderiv ℝ z w = C.L.toContinuousLinearMap :=
    (C.L.toContinuousLinearMap.hasFDerivAt.const_add (chart q)).fderiv
  have hDZApplied :
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) z w ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z w)).symm (C.L v) := by
    rw [mfderiv_eq_fderiv, hDZ]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [hFCoe]
  change HEq (mfderiv 𝓘(ℝ,E) (𝓡 3) (chart.symm ∘ z) w
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v))
    (mfderiv 𝓘(ℝ,E) (𝓡 3) chart.symm (z w)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (z w)).symm (C.L v)))
  rw [mfderiv_comp_apply w hChartDiff hZDiff, hDZApplied]

end KnotHolonomy.ProofExecution20261113.OriginalEndNormalizedRegularChartHasItsActualSmoothInverse
