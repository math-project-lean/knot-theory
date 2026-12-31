import KnotHolonomy.ProofExecution20261113.OriginalActualBranchCorrectionHasItsSignedSmallCircleLimit
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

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

namespace KnotHolonomy.ProofExecution20261113.OriginalProperSourceCorrectionPullsBackToTheActualSmallCircles

variable {K : Representative}

private theorem clock_norm (r θ : ℝ) (hr : 0 < r) :
    ‖branchClock r θ‖ = r := by
  rw [branchClock, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]

private theorem clock_smooth (r : ℝ) : ContDiff ℝ ∞ (branchClock r) := by
  have hc : ContDiff ℝ ∞ (fun θ : ℝ => (θ : ℂ) * Complex.I) :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  exact (contDiff_const.mul hc.cexp :
    ContDiff ℝ ∞ (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))

private theorem clock_in_target (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (r θ : ℝ) (hr : 0 < r) (hR : r < (disjointDoublePointSites d y).radius) :
    branchClock r θ ∈ (sourceSheetComplexChart d y b).target := by
  change branchClock r θ ∈ Metric.ball 0 (disjointDoublePointSites d y).radius
  rwa [Metric.mem_ball, dist_zero_right, clock_norm r θ hr]

private theorem pullback_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (A : (p : PuncturedSource d) → TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ)
    (hA : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 2) (PuncturedSource d) => A z.proj z.2)) :
    let c := sourceSheetComplexChart d y b
    ContDiffOn ℝ ∞ (fun u : ℂ => (A (c.symm u)).comp
      ((mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) c.symm u).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm.toContinuousLinearMap)) c.target := by
  intro c
  apply contDiffOn_clm_apply.mpr
  intro w
  let J := 𝓘(ℝ, ℂ)
  let V : ℂ → TangentBundle J ℂ := fun u =>
    ⟨u, (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm w⟩
  have hv : ContMDiff J J.tangent ∞ V := by
    have hpair : ContMDiff J 𝓘(ℝ, ℂ × ℂ) ∞ (fun u : ℂ => (u, w)) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm («I» := J)).comp hpair
  have hq : ContMDiffOn J (𝓡∂ 2) ∞ c.symm c.target :=
    sourceSheetComplexChart_inverse_smoothOn d y b
  have ht := hq.contMDiffOn_tangentMapWithin (m := ∞) (by simp) c.open_target.uniqueMDiffOn
  have he := hA.comp_contMDiffOn
    (ht.comp (hv.contMDiffOn (s := c.target)) (fun _ hu => hu))
  apply (contMDiffOn_iff_contDiffOn.mp he).congr
  intro u hu
  change A (c.symm u) (mfderiv J (𝓡∂ 2) c.symm u
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm w)) =
    A (c.symm u) (mfderivWithin J (𝓡∂ 2) c.symm c.target u
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm w))
  rw [mfderivWithin_of_mem_nhds (c.open_target.mem_nhds hu)]

private theorem actual_velocity (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (r θ : ℝ) (hr : 0 < r) (hR : r < (disjointDoublePointSites d y).radius) :
    let c := sourceSheetComplexChart d y b
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (c.symm ∘ branchClock r) θ
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1) =
    mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) c.symm (branchClock r θ)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (branchClock r θ)).symm
        (deriv (branchClock r) θ)) := by
  intro c
  have hq : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ c.symm (branchClock r θ) :=
    (sourceSheetComplexChart_inverse_smoothOn d y b).contMDiffAt
      (c.open_target.mem_nhds (clock_in_target d y b r θ hr hR))
  have hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (branchClock r) θ
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (branchClock r θ)).symm
        (deriv (branchClock r) θ) := by
    rw [mfderiv_eq_fderiv]
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (branchClock r θ)).symm
      (fderiv ℝ (branchClock r) θ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv]
  rw [mfderiv_comp θ (f := branchClock r) (g := c.symm)
    (hq.mdifferentiableAt (by simp)) (((clock_smooth r).contMDiff θ).mdifferentiableAt (by simp))]
  exact congrArg (fun v => mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) c.symm (branchClock r θ) v) hv

/-- The density is evaluated on the actual source curve and its actual
    tangent. The two smooth covectors live on the filled source. -/
theorem the_proper_source_correction_has_the_same_actual_small_circle_limit :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let c := sourceSheetComplexChart d y b
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let PT := fun p : PuncturedSource d =>
      LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
    let IT := fun p : PuncturedSource d =>
      LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
    let g := orderedBranchInverse d y b
    ∀ (freq : ℝ) (bSigma α : (p : PuncturedSource d) → TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ),
    ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 2) (PuncturedSource d) => bSigma z.proj z.2) →
    ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 2) (PuncturedSource d) => α z.proj z.2) →
    let A := fun p => bSigma p - freq • α p
    let h := fun u : ℂ => (A (c.symm u)).comp
      ((mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) c.symm u).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm.toContinuousLinearMap)
    let γ := fun r : ℝ => c.symm ∘ branchClock r
    let V := fun (r θ : ℝ) => mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ r) θ
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1)
    let D := fun (r θ : ℝ) => bSigma (γ r θ) (V r θ) - freq * α (γ r θ) (V r θ)
    let W := fun (r θ : ℝ) => (branchClock r θ)⁻¹ * actualNumerator d y b (branchClock r θ)
    let H := fun (r θ : ℝ) => h (branchClock r θ) (deriv (branchClock r) θ)
    let P := fun r : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), D r θ
    let L := fun r : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), D r θ - freq * angularRate (W r) θ
    ContDiffOn ℝ ∞ h c.target ∧
    (∀ r : ℝ, 0 < r → r < (disjointDoublePointSites d y).radius → ∀ θ, H r θ = D r θ) ∧
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ (disjointDoublePointSites d y).radius ∧ 0 < C ∧
    Tendsto P (𝓝[>] 0) (𝓝 0) ∧ Tendsto L (𝓝[>] 0) (𝓝 (2 * Real.pi * freq)) ∧
    ∀ r : ℝ, 0 < r → r < δ →
      |P r| ≤ C * r ∧ L r = P r + 2 * Real.pi * freq ∧
      let u := fun θ : ℝ => (r : ℂ) * (Circle.exp θ : ℂ)
      let p := fun θ : ℝ => c.symm (u θ)
      let f := fun θ : ℝ => actualNumerator d y b (u θ)
      let w := fun θ : ℝ => (u θ)⁻¹ * f θ
      ContDiff ℝ ∞ w ∧ (∀ θ, w θ ≠ 0) ∧
      (∀ θ,
        let E := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (u θ, 0)
        ∃ hp : d.map (p θ : E2) ∉ doubleImages d.map,
          (p θ : E2) ∈ interior (PuncturedSource d) ∧
          (∀ (side : Bool) (a : ℝ), p θ ≠ properSourceBoundaryCurve d side a) ∧
          g (u θ, 0) = globalProperTransform d (p θ) ∧
          (PT (p θ)).mkQ (E (0, w θ)) = actualPositiveNormal d (p θ) hp ∧
          normalBlowdown d (p θ) hp ((PT (p θ)).mkQ (E (0, w θ))) =
            (IT (p θ)).mkQ (F (p θ : E2) (basis2 0))) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((f θ)⁻¹ * deriv f θ).im) = 0 ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((w θ)⁻¹ * deriv w θ).im) = -(2 * Real.pi) ∧
      ∃ loop : Path (1 : Circle) 1,
        (∀ t : I, let v := w (2 * Real.pi * (t : ℝ))
          (loop t : ℂ) = (‖v‖⁻¹ • v) * (‖w 0‖⁻¹ • w 0)⁻¹) ∧
        circlePi1EquivInt (FundamentalGroup.fromPath ⟦loop⟧) = Multiplicative.ofAdd (-1 : ℤ) := by
  intro K d y b c F PT IT g freq bSigma α hb hα A h γ V D W H P L
  have hh : ContDiffOn ℝ ∞ h c.target := by
    apply pullback_smooth d y b A
    exact hb.sub (contMDiff_const.mul hα)
  have he (r : ℝ) (hr : 0 < r) (hrR : r < (disjointDoublePointSites d y).radius) :
      ∀ θ, H r θ = D r θ := by
    intro θ
    have hv : V r θ = mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) c.symm (branchClock r θ)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (branchClock r θ)).symm
          (deriv (branchClock r) θ)) := actual_velocity d y b r θ hr hrR
    unfold D
    rw [hv]
    rfl
  obtain ⟨δ, C, hδ, hδR, hC, hP, hL, hmain⟩ :=
    the_actual_inverse_normal_correction_has_its_signed_small_circle_limit d y b freq h hh
  let Q := fun r : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), H r θ
  let T := fun r : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), H r θ - freq * angularRate (W r) θ
  have hEq (r : ℝ) (hr : 0 < r) (hrδ : r < δ) : Q r = P r ∧ T r = L r := by
    have hf : H r = D r := funext (he r hr (hrδ.trans_le hδR))
    unfold Q P T L
    rw [hf]
    exact ⟨rfl, rfl⟩
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), Q r = P r ∧ T r = L r := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hδ)] with r hr hrδ
    exact hEq r hr hrδ
  refine ⟨hh, he, δ, C, hδ, hδR, hC, ?_, ?_, ?_⟩
  · exact (show Tendsto Q (𝓝[>] 0) (𝓝 0) from hP).congr' (hev.mono fun _ hx => hx.1)
  · exact (show Tendsto T (𝓝[>] 0) (𝓝 (2 * Real.pi * freq)) from hL).congr'
      (hev.mono fun _ hx => hx.2)
  · intro r hr hrδ
    obtain ⟨hQ, hT⟩ := hEq r hr hrδ
    rw [← hQ, ← hT]
    exact hmain r hr hrδ

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let c := sourceSheetComplexChart d y b
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let PT := fun p : PuncturedSource d =>
      LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
    let IT := fun p : PuncturedSource d =>
      LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
    let g := orderedBranchInverse d y b
    ∀ (freq : ℝ) (bSigma α : (p : PuncturedSource d) → TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ),
    ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 2) (PuncturedSource d) => bSigma z.proj z.2) →
    ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡∂ 2) (PuncturedSource d) => α z.proj z.2) →
    let A := fun p => bSigma p - freq • α p
    let h := fun u : ℂ => (A (c.symm u)).comp
      ((mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) c.symm u).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm.toContinuousLinearMap)
    let γ := fun r : ℝ => c.symm ∘ branchClock r
    let V := fun (r θ : ℝ) => mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ r) θ
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1)
    let D := fun (r θ : ℝ) => bSigma (γ r θ) (V r θ) - freq * α (γ r θ) (V r θ)
    let W := fun (r θ : ℝ) => (branchClock r θ)⁻¹ * actualNumerator d y b (branchClock r θ)
    let H := fun (r θ : ℝ) => h (branchClock r θ) (deriv (branchClock r) θ)
    let P := fun r : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), D r θ
    let L := fun r : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), D r θ - freq * angularRate (W r) θ
    ContDiffOn ℝ ∞ h c.target ∧
    (∀ r : ℝ, 0 < r → r < (disjointDoublePointSites d y).radius → ∀ θ, H r θ = D r θ) ∧
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ (disjointDoublePointSites d y).radius ∧ 0 < C ∧
    Tendsto P (𝓝[>] 0) (𝓝 0) ∧ Tendsto L (𝓝[>] 0) (𝓝 (2 * Real.pi * freq)) ∧
    ∀ r : ℝ, 0 < r → r < δ →
      |P r| ≤ C * r ∧ L r = P r + 2 * Real.pi * freq ∧
      let u := fun θ : ℝ => (r : ℂ) * (Circle.exp θ : ℂ)
      let p := fun θ : ℝ => c.symm (u θ)
      let f := fun θ : ℝ => actualNumerator d y b (u θ)
      let w := fun θ : ℝ => (u θ)⁻¹ * f θ
      ContDiff ℝ ∞ w ∧ (∀ θ, w θ ≠ 0) ∧
      (∀ θ,
        let E := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (u θ, 0)
        ∃ hp : d.map (p θ : E2) ∉ doubleImages d.map,
          (p θ : E2) ∈ interior (PuncturedSource d) ∧
          (∀ (side : Bool) (a : ℝ), p θ ≠ properSourceBoundaryCurve d side a) ∧
          g (u θ, 0) = globalProperTransform d (p θ) ∧
          (PT (p θ)).mkQ (E (0, w θ)) = actualPositiveNormal d (p θ) hp ∧
          normalBlowdown d (p θ) hp ((PT (p θ)).mkQ (E (0, w θ))) =
            (IT (p θ)).mkQ (F (p θ : E2) (basis2 0))) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((f θ)⁻¹ * deriv f θ).im) = 0 ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((w θ)⁻¹ * deriv w θ).im) = -(2 * Real.pi) ∧
      ∃ loop : Path (1 : Circle) 1,
        (∀ t : I, let v := w (2 * Real.pi * (t : ℝ))
          (loop t : ℂ) = (‖v‖⁻¹ • v) * (‖w 0‖⁻¹ • w 0)⁻¹) ∧
        circlePi1EquivInt (FundamentalGroup.fromPath ⟦loop⟧) = Multiplicative.ofAdd (-1 : ℤ) := the_proper_source_correction_has_the_same_actual_small_circle_limit

end KnotHolonomy.ProofExecution20261113.OriginalProperSourceCorrectionPullsBackToTheActualSmallCircles
