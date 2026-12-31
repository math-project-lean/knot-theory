import KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductFillsBothBranchCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalActualBranchPoleCancelsInAPositiveCutoffFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Manifold Topology MeasureTheory
open scoped Topology ContDiff Manifold ComplexConjugate unitInterval
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalHasItsFilledPositiveFrameTransition
open KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalCircleReadsItsActualSignedPeriods
open KnotHolonomy.ProofExecution20261113.OriginalUniqueGlobalRegularNormalHasItsActualTwoBranchWinding
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalBlowdownReadsItsActualOrderedCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame

open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod
open KnotHolonomy.ProofExecution20261113.OriginalActualBranchCorrectionHasItsSignedSmallCircleLimit (the_actual_inverse_normal_correction_has_its_signed_small_circle_limit)

open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCorrectionPullsBackToTheActualSmallCircles
open KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductHasItsExactSimpleZeros
open KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductFillsBothBranchCoefficients
open KnotHolonomy.ProofExecution20261113.OriginalActualBranchPoleCancelsInAPositiveCutoffFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductCancelsInItsActualCutoffFrame

private theorem cancelFactor {u V W U : ℂ} (hu : u ≠ 0) (hV : V ≠ 0)
    (hU : U = u * V) :
    U ≠ 0 ∧ W * V / U = u⁻¹ * W ∧ (∀ z : ℂ, W = u * z → W * V = z * U) := by
  have hn : U ≠ 0 := hU.symm ▸ mul_ne_zero hu hV
  refine ⟨hn, (div_eq_iff hn).mpr ?_, ?_⟩
  · rw [hU]
    calc
      _ = (u⁻¹ * u) * (W * V) := by rw [inv_mul_cancel₀ hu, one_mul]
      _ = _ := by ring
  · intro z hz
    rw [hz,hU]
    ring

theorem the_global_sheet_product_cancels_in_its_actual_cutoff_frame :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (side : Bool),
    let c := sourceSheetComplexChart d y side
    let g := orderedBranchInverse d y side
    let f := actualNumerator d y side
    let U := fun p : PuncturedSource d =>
      ∏ a : ActualDoublePoint d × Bool, sourceSheetComplexChart d a.1 a.2 p
    let PT := fun p : PuncturedSource d =>
      LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
    let IT := fun p : PuncturedSource d =>
      LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    ∀ R : ℝ, 0 < R → ∀ B : ℂ → ℂ →L[ℝ] ℂ,
    (∀ᶠ u in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ B u) → 0 < (B 0).det →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ρ < (disjointDoublePointSites d y).radius ∧
    ∀ r : ℝ, 0 < r → r < ρ →
    ∃ (V : PuncturedSource d → ℂ) (C : ℂ → ℂ →L[ℝ] ℂ) (W T : ℂ → ℂ),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ V ∧ (∀ p, U p = c p * V p) ∧
      (∀ u, T u = W u * V (c.symm u)) ∧
      (∀ u, u ≠ 0 → W u = u * C u (u⁻¹ * f u)) ∧
      (∀ u, r ≤ ‖u‖ → C u = B u) ∧
      ∀ u, ‖u‖ < ρ →
        let p := c.symm u
        ContDiffAt ℝ ∞ T u ∧ T u ≠ 0 ∧ ContDiffAt ℝ ∞ C u ∧ 0 < (C u).det ∧
        (u ≠ 0 →
          U p ≠ 0 ∧ T u = C u (u⁻¹ * f u) * U p ∧
          (C u).inverse (T u / U p) = u⁻¹ * f u) ∧
        (r ≤ ‖u‖ →
          let E := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (u,0)
          let v := (B u).inverse (T u / U p)
          T u = B u (u⁻¹ * f u) * U p ∧ v = u⁻¹ * f u ∧
          ∃ hp : d.map (p : E2) ∉ doubleImages d.map,
            g (u,0) = globalProperTransform d p ∧
            (PT p).mkQ (E (0,v)) = actualPositiveNormal d p hp ∧
            normalBlowdown d p hp ((PT p).mkQ (E (0,v))) =
              (IT p).mkQ (F (p : E2) (basis2 0))) := by
  intro K d y side c g f U PT IT F R hR B hB hd
  obtain ⟨V,H,δ,hV,hfac,hH,hδ,_,hfull,_⟩ :=
    the_same_global_sheet_product_fills_both_ordered_branch_coefficients d y side
  obtain ⟨ρ,hρ,hρm,hsite,hselect⟩ :=
    the_actual_branch_numerator_extends_without_zero_in_a_positive_cutoff_frame
      d y side (min R δ) (lt_min hR hδ) B hB hd
  obtain ⟨hρR,hρδ⟩ := lt_min_iff.mp hρm
  refine ⟨ρ,hρ,hρR,hsite,?_⟩
  intro r hr hrρ
  obtain ⟨_,C,W,_,_,_,_,_,_,_,_,hW,hout,_,hs,hquot,_⟩ := hselect r hr hrρ
  let T := fun u => W u * V (c.symm u)
  refine ⟨V,C,W,T,hV,hfac,fun _ => rfl,hW,fun u h => (hout u h).1,?_⟩
  intro u hu p
  have hc : u ∈ c.target := by
    change u ∈ Metric.ball 0 (disjointDoublePointSites d y).radius
    rw [Metric.mem_ball,dist_zero_right]
    exact hu.trans hsite
  have hvs : ContDiffAt ℝ ∞ (fun z => V (c.symm z)) u :=
    contMDiffAt_iff_contDiffAt.mp
      ((hV (c.symm u)).comp u (sourceSheetComplexChart_inverse_smoothAt d y side hc))
  have hvn : V p ≠ 0 := by
    intro he
    apply (hfull u (hu.trans hρδ)).2.1
    exact (hH u).trans (by change V p * f u = 0; rw [he, zero_mul])
  have hprod : U p = u * V p :=
    (hfac p).trans (congrArg (fun z : ℂ => z * V p) (c.right_inv hc))
  obtain ⟨_,_,_,_,_,hC,hdet,_,hWs,hWn⟩ := hs u hu
  refine ⟨hWs.mul hvs, mul_ne_zero hWn hvn, hC, hdet, ?_, ?_⟩
  · intro hn
    obtain ⟨hUn,hdv,hmul⟩ := cancelFactor (W := W u) hn hvn hprod
    obtain ⟨_,_,_,_,_,hi⟩ := hquot u hc hn
    refine ⟨hUn,hmul _ (hW u hn),?_⟩
    exact (congrArg (fun z => (C u).inverse z) hdv).trans (hi (Or.inl hu)).1
  · intro hrn E v
    have hn : u ≠ 0 := norm_pos_iff.mp (hr.trans_le hrn)
    obtain ⟨_,hdv,hmul⟩ := cancelFactor (W := W u) hn hvn hprod
    obtain ⟨hp,hg,_,_,_,hi⟩ := hquot u hc hn
    obtain ⟨hb,hq,hbq⟩ := (hi (Or.inl hu)).2.2.2 hrn
    have hv : v = (B u).inverse (u⁻¹ * W u) :=
      congrArg (fun z => (B u).inverse z) hdv
    refine ⟨hmul _ (hout u hrn).2, hv.trans hb, hp, hg, ?_⟩
    rw [hv]
    exact ⟨hq,hbq⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (side : Bool),
    let c := sourceSheetComplexChart d y side
    let g := orderedBranchInverse d y side
    let f := actualNumerator d y side
    let U := fun p : PuncturedSource d =>
      ∏ a : ActualDoublePoint d × Bool, sourceSheetComplexChart d a.1 a.2 p
    let PT := fun p : PuncturedSource d =>
      LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
    let IT := fun p : PuncturedSource d =>
      LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    ∀ R : ℝ, 0 < R → ∀ B : ℂ → ℂ →L[ℝ] ℂ,
    (∀ᶠ u in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ B u) → 0 < (B 0).det →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ρ < (disjointDoublePointSites d y).radius ∧
    ∀ r : ℝ, 0 < r → r < ρ →
    ∃ (V : PuncturedSource d → ℂ) (C : ℂ → ℂ →L[ℝ] ℂ) (W T : ℂ → ℂ),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ V ∧ (∀ p, U p = c p * V p) ∧
      (∀ u, T u = W u * V (c.symm u)) ∧
      (∀ u, u ≠ 0 → W u = u * C u (u⁻¹ * f u)) ∧
      (∀ u, r ≤ ‖u‖ → C u = B u) ∧
      ∀ u, ‖u‖ < ρ →
        let p := c.symm u
        ContDiffAt ℝ ∞ T u ∧ T u ≠ 0 ∧ ContDiffAt ℝ ∞ C u ∧ 0 < (C u).det ∧
        (u ≠ 0 →
          U p ≠ 0 ∧ T u = C u (u⁻¹ * f u) * U p ∧
          (C u).inverse (T u / U p) = u⁻¹ * f u) ∧
        (r ≤ ‖u‖ →
          let E := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (u,0)
          let v := (B u).inverse (T u / U p)
          T u = B u (u⁻¹ * f u) * U p ∧ v = u⁻¹ * f u ∧
          ∃ hp : d.map (p : E2) ∉ doubleImages d.map,
            g (u,0) = globalProperTransform d p ∧
            (PT p).mkQ (E (0,v)) = actualPositiveNormal d p hp ∧
            normalBlowdown d p hp ((PT p).mkQ (E (0,v))) =
              (IT p).mkQ (F (p : E2) (basis2 0))) := the_global_sheet_product_cancels_in_its_actual_cutoff_frame

end KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductCancelsInItsActualCutoffFrame
