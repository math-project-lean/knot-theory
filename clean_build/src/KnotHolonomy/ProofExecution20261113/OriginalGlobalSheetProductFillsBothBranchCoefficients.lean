import KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductHasItsExactSimpleZeros
import KnotHolonomy.ProofExecution20261113.OriginalProperSourceCorrectionPullsBackToTheActualSmallCircles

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

namespace KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductFillsBothBranchCoefficients

private theorem removeScalarPole {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] (c : OpenPartialHomeomorph M ℂ)
    (U V : M → ℂ) (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (ht : ∀ z : ℂ, ‖z‖ < r → z ∈ c.target)
    (hi : ∀ z ∈ c.target, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ c.symm z)
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ V)
    (he : ∀ p, U p = c p * V p)
    (hn : ∀ᶠ p in 𝓝 (c.symm 0), V p ≠ 0)
    (hf : ∀ z ∈ c.target, ContDiffAt ℝ ∞ f z ∧ f z ≠ 0) :
    let H := fun z => V (c.symm z) * f z
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧
      ∀ z : ℂ, ‖z‖ < δ → ContDiffAt ℝ ∞ H z ∧ H z ≠ 0 ∧
        (z ≠ 0 → U (c.symm z) ≠ 0 ∧ H z = U (c.symm z) * (z⁻¹ * f z)) := by
  intro H
  have h0 := ht 0 (by simpa only [norm_zero] using hr)
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), V (c.symm z) ≠ 0 :=
    (hi 0 h0).continuousAt.eventually hn
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨min ε r,lt_min hε hr,min_le_right _ _,?_⟩
  intro z hz
  have htz := ht z (hz.trans_le (min_le_right _ _))
  have hVz : V (c.symm z) ≠ 0 := hb (by simpa only [dist_zero_right] using (hz.trans_le (min_le_left ε r)))
  have hVs : ContDiffAt ℝ ∞ (fun w => V (c.symm w)) z :=
    contMDiffAt_iff_contDiffAt.mp ((hv (c.symm z)).comp z (hi z htz))
  refine ⟨hVs.mul (hf z htz).1,mul_ne_zero hVz (hf z htz).2,?_⟩
  intro hne
  rw [he,c.right_inv htz]
  refine ⟨mul_ne_zero hne hVz,?_⟩
  dsimp only [H]
  calc
    _ = (z * z⁻¹) * (V (c.symm z) * f z) := by rw [mul_inv_cancel₀ hne,one_mul]
    _ = _ := by ring

private theorem readFixedColumn (T : ℂ → ℂ →L[ℝ] ℂ) (f : ℂ → ℂ) (O : Set ℂ)
    (hO : IsOpen O) (hT : ∀ z ∈ O, ContDiffAt ℝ ∞ T z ∧ T z 1 = f z ∧ f z ≠ 0) :
    ∀ z ∈ O, ContDiffAt ℝ ∞ f z ∧ f z ≠ 0 := by
  intro z hz
  refine ⟨?_,(hT z hz).2.2⟩
  have ht : ContDiffAt ℝ ∞ (fun w => T w 1) z := (hT z hz).1.clm_apply contDiffAt_const
  apply ht.congr_of_eventuallyEq
  filter_upwards [hO.mem_nhds hz] with w hw
  exact (hT w hw).2.1.symm

private theorem scaledCircleNorm (r θ : ℝ) (hr : 0 < r) :
    ‖(r : ℂ) * (Circle.exp θ : ℂ)‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

theorem the_same_global_sheet_product_fills_both_ordered_branch_coefficients :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let c := sourceSheetComplexChart d y b
    let g := orderedBranchInverse d y b
    let U := fun p : PuncturedSource d =>
      ∏ a : ActualDoublePoint d × Bool, sourceSheetComplexChart d a.1 a.2 p
    let PT := fun p : PuncturedSource d =>
      LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
    let IT := fun p : PuncturedSource d =>
      LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    ∃ (V : PuncturedSource d → ℂ) (H : ℂ → ℂ) (δ : ℝ),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ V ∧ (∀ p, U p = c p * V p) ∧
      (∀ u, H u = V (c.symm u) * actualNumerator d y b u) ∧
      0 < δ ∧ δ ≤ (disjointDoublePointSites d y).radius ∧
      (∀ u : ℂ, ‖u‖ < δ → ContDiffAt ℝ ∞ H u ∧ H u ≠ 0 ∧
        (u ≠ 0 → U (c.symm u) ≠ 0 ∧
          H u = U (c.symm u) * (u⁻¹ * actualNumerator d y b u))) ∧
      ∀ r : ℝ, 0 < r → r < δ → ∀ θ : ℝ,
        let u := (r : ℂ) * (Circle.exp θ : ℂ)
        let p := c.symm u
        let E := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (u, 0)
        U p ≠ 0 ∧ H u ≠ 0 ∧ (U p)⁻¹ * H u = u⁻¹ * actualNumerator d y b u ∧
        ∃ hp : d.map (p : E2) ∉ doubleImages d.map,
          g (u, 0) = globalProperTransform d p ∧
          (PT p).mkQ (E (0, (U p)⁻¹ * H u)) = actualPositiveNormal d p hp ∧
          normalBlowdown d p hp ((PT p).mkQ (E (0, (U p)⁻¹ * H u))) =
            (IT p).mkQ (F (p : E2) (basis2 0)) := by
  intro K d y b c g U PT IT F
  obtain ⟨_,_,_,_,_,hfactor⟩ := the_actual_global_sheet_product_has_its_exact_simple_zeros d
  obtain ⟨V,hV,he,_,hn⟩ := hfactor (y,b)
  have hn0 : ∀ᶠ p in 𝓝 (c.symm 0), V p ≠ 0 := by
    rw [show c.symm 0 = globalIncidenceSource d y b from sourceSheetComplexChart_inverse_zero d y b]
    exact hn
  have hf : ∀ z ∈ c.target, ContDiffAt ℝ ∞ (actualNumerator d y b) z ∧
      actualNumerator d y b z ≠ 0 := by
    apply readFixedColumn (filledTransition d y b) _ _ c.open_target
    intro z hz
    obtain ⟨_,_,_,_,_,hs,hcol,hne⟩ :=
      (the_actual_ordered_source_and_ambient_normal_have_their_filled_positive_transition d y b).1 z hz
    exact ⟨hs,hcol,hne⟩
  let zeroForm := fun p : PuncturedSource d => (0 : TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ)
  have hzform : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 2) (PuncturedSource d) => zeroForm z.proj z.2) := by
    change ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun _ : TangentBundle (𝓡∂ 2) (PuncturedSource d) => (0 : ℝ))
    exact contMDiff_const
  obtain ⟨_,_,ρ,_,hρ,hρR,_,_,_,hsmall⟩ :=
    the_proper_source_correction_has_the_same_actual_small_circle_limit
      d y b 0 zeroForm zeroForm hzform hzform
  have ht (z : ℂ) (hz : ‖z‖ < ρ) : z ∈ c.target := by
    change z ∈ Metric.ball 0 (disjointDoublePointSites d y).radius
    rw [Metric.mem_ball,dist_zero_right]
    exact hz.trans_le hρR
  let H := fun z => V (c.symm z) * actualNumerator d y b z
  obtain ⟨δ,hδ,hδρ,hfilled⟩ := removeScalarPole c U V (actualNumerator d y b) ρ hρ ht
    (fun _ hz => sourceSheetComplexChart_inverse_smoothAt d y b hz) hV he hn0 hf
  refine ⟨V,H,δ,hV,he,fun _ => rfl,hδ,hδρ.trans hρR,hfilled,?_⟩
  intro r hr hrδ θ u p E
  have hu : ‖u‖ = r := scaledCircleNorm r θ hr
  have hne : u ≠ 0 := norm_pos_iff.mp (hr.trans_eq hu.symm)
  obtain ⟨_,hH,hread⟩ := hfilled u (hu.trans_lt hrδ)
  obtain ⟨hU,hprod⟩ := hread hne
  have huH : (U p)⁻¹ * H u = u⁻¹ * actualNumerator d y b u := by
    exact (congrArg (fun z : ℂ => (U p)⁻¹ * z) hprod).trans (inv_mul_cancel_left₀ hU _)
  obtain ⟨_,_,_,_,hpoint,_⟩ := hsmall r hr (hrδ.trans_le hδρ)
  obtain ⟨hp,_,_,hg,hq,hd⟩ := hpoint θ
  refine ⟨hU,hH,huH,hp,hg,?_⟩
  rw [huH]
  exact ⟨hq,hd⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let c := sourceSheetComplexChart d y b
    let g := orderedBranchInverse d y b
    let U := fun p : PuncturedSource d =>
      ∏ a : ActualDoublePoint d × Bool, sourceSheetComplexChart d a.1 a.2 p
    let PT := fun p : PuncturedSource d =>
      LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
    let IT := fun p : PuncturedSource d =>
      LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    ∃ (V : PuncturedSource d → ℂ) (H : ℂ → ℂ) (δ : ℝ),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ V ∧ (∀ p, U p = c p * V p) ∧
      (∀ u, H u = V (c.symm u) * actualNumerator d y b u) ∧
      0 < δ ∧ δ ≤ (disjointDoublePointSites d y).radius ∧
      (∀ u : ℂ, ‖u‖ < δ → ContDiffAt ℝ ∞ H u ∧ H u ≠ 0 ∧
        (u ≠ 0 → U (c.symm u) ≠ 0 ∧
          H u = U (c.symm u) * (u⁻¹ * actualNumerator d y b u))) ∧
      ∀ r : ℝ, 0 < r → r < δ → ∀ θ : ℝ,
        let u := (r : ℂ) * (Circle.exp θ : ℂ)
        let p := c.symm u
        let E := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (u, 0)
        U p ≠ 0 ∧ H u ≠ 0 ∧ (U p)⁻¹ * H u = u⁻¹ * actualNumerator d y b u ∧
        ∃ hp : d.map (p : E2) ∉ doubleImages d.map,
          g (u, 0) = globalProperTransform d p ∧
          (PT p).mkQ (E (0, (U p)⁻¹ * H u)) = actualPositiveNormal d p hp ∧
          normalBlowdown d p hp ((PT p).mkQ (E (0, (U p)⁻¹ * H u))) =
            (IT p).mkQ (F (p : E2) (basis2 0)) := the_same_global_sheet_product_fills_both_ordered_branch_coefficients

end KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductFillsBothBranchCoefficients
