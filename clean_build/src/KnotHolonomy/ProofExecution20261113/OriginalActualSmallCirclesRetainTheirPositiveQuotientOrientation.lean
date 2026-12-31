import KnotHolonomy.ProofExecution20261113.OriginalBranchNormalInverseHasItsActualPositiveQuotientDeterminant
import KnotHolonomy.ProofExecution20261113.OriginalProperSourceCorrectionPullsBackToTheActualSmallCircles

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 24000000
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

open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalInverseHasItsActualPositiveQuotientDeterminant
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCorrectionPullsBackToTheActualSmallCircles

namespace KnotHolonomy.ProofExecution20261113.OriginalActualSmallCirclesRetainTheirPositiveQuotientOrientation

private theorem source_quotient {K : Representative} (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) (u : ℂ)
    (hu : u ∈ (sourceSheetComplexChart d y b).target) (hne : u ≠ 0) :
    let c := sourceSheetComplexChart d y b
    let p := c.symm u
    let PT := LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
    let IT := LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
    let g := orderedBranchInverse d y b
    let E := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (u, 0)
    ∀ (hp : d.map (p : E2) ∉ doubleImages d.map) (v : ℂ),
      normalBlowdown d p hp (PT.mkQ (E (0, v))) =
        IT.mkQ (fderiv ℝ (globalBlowdown d ∘ g) (u, 0) (0, v)) := by
  intro c p PT IT g E hp v
  obtain ⟨B, _, hreg, heq, hbranch⟩ :=
    the_unique_actual_global_regular_normal_has_negative_winding_on_both_punctured_branches d
  obtain ⟨_, _, _, _, _, _, hd, _⟩ := (hbranch y b).2.1 u hu hne
  calc
    normalBlowdown d p hp (PT.mkQ (E (0, v))) = B p hp (PT.mkQ (E (0, v))) :=
      by rw [(heq p hp).1]
    _ = IT.mkQ (mvfderiv (𝓡∂ 4) (globalBlowdown d) (globalProperTransform d p)
        (E (0, v))) := (hreg p hp).1 _
    _ = _ := congrArg IT.mkQ (hd (0, v))

/-- Both orientation factors belong to the same circle and quotient.
    The signed integral uses the original parameter, without assigning
    a new global section or extending the inverse coefficient at zero. -/
theorem the_same_actual_small_circles_retain_positive_quotient_orientation :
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
            (IT (p θ)).mkQ (F (p θ : E2) (basis2 0)) ∧
          let Q := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
          let Dsrc := fderiv ℝ (fun v => (c.symm v : E2)) (u θ)
          let U := filledTransition d y b
          let L : ℂ →L[ℝ] ℂ := (u θ)⁻¹ • U (u θ)
          let εt : ℝ := if 0 < Matrix.det
            (fun i j : Fin 2 => (![Dsrc 1, Dsrc Complex.I] j) i) then 1 else -1
          let εn : ℝ := if 0 < LinearMap.det L.toLinearMap then 1 else -1
          Dsrc = Q.toContinuousLinearMap ∧
          ContDiffAt ℝ ∞ U 0 ∧ (U 0).IsInvertible ∧ 0 < LinearMap.det (U 0).toLinearMap ∧
          (∀ t : I, (U ((t : ℝ) • u θ)).IsInvertible) ∧
          Complex.normSq (u θ) * LinearMap.det L.toLinearMap = LinearMap.det (U (u θ)).toLinearMap ∧
          0 < LinearMap.det L.toLinearMap ∧ L.IsInvertible ∧
          εt = 1 ∧ εn = 1 ∧ εt * εn = 1 ∧
          (∀ z v : ℂ, normalBlowdown d (p θ) hp ((PT (p θ)).mkQ (E (0, v))) =
            (IT (p θ)).mkQ (F (p θ : E2) (Q z)) ↔ v = L z) ∧
          L 1 = w θ ∧
          (PT (p θ)).mkQ (E (0, L 1)) = actualPositiveNormal d (p θ) hp ∧
          εt * εn * (∫ a in (0 : ℝ)..(2 * Real.pi), angularRate w a) = -(2 * Real.pi)) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((f θ)⁻¹ * deriv f θ).im) = 0 ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((w θ)⁻¹ * deriv w θ).im) = -(2 * Real.pi) ∧
      ∃ loop : Path (1 : Circle) 1,
        (∀ t : I, let v := w (2 * Real.pi * (t : ℝ))
          (loop t : ℂ) = (‖v‖⁻¹ • v) * (‖w 0‖⁻¹ • w 0)⁻¹) ∧
        circlePi1EquivInt (FundamentalGroup.fromPath ⟦loop⟧) = Multiplicative.ofAdd (-1 : ℤ) := by
  intro K d y b c F PT IT g freq bSigma α hb hα A h γ V D W H P L
  obtain ⟨hh, he, δ, C, hδ, hδR, hC, hP, hL, hsmall⟩ :=
    the_proper_source_correction_has_the_same_actual_small_circle_limit
      d y b freq bSigma α hb hα
  have hm := the_actual_inverse_sheet_coefficient_has_positive_quotient_determinant d y b
  have hc : (0 : ℂ) ∈ c.target := by
    change (0 : ℂ) ∈ Metric.ball 0 (disjointDoublePointSites d y).radius
    exact Metric.mem_ball_self (disjointDoublePointSites d y).radius_pos
  obtain ⟨_, _, hs0, hi0, hd0, _⟩ := hm 0 hc
  refine ⟨hh, he, δ, C, hδ, hδR, hC, hP, hL, ?_⟩
  intro r hr hrδ
  obtain ⟨hbd, hsplit, hw, hn, hpoint, hf, hperiod, hloop⟩ := hsmall r hr hrδ
  refine ⟨hbd, hsplit, ?_⟩
  intro u p f w
  refine ⟨hw, hn, ?_, hf, hperiod, hloop⟩
  intro θ E
  obtain ⟨hp, hint, hrim, hg, hactual, hphysical⟩ := hpoint θ
  have hu : u θ ∈ c.target := by
    change (r : ℂ) * (Circle.exp θ : ℂ) ∈ Metric.ball 0 (disjointDoublePointSites d y).radius
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact hrδ.trans_le hδR
  have hne : u θ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Circle.coe_ne_zero _)
  obtain ⟨hsrc, ht, _, _, _, hradial, hoff⟩ := hm (u θ) hu
  obtain ⟨_, hdet, hpos, hinv, hnorm, hsign, hquot, hfirst⟩ := hoff hne
  refine ⟨hp, hint, hrim, hg, hactual, hphysical, ?_⟩
  intro Q Dsrc U Lθ εt εn
  have h1 : Lθ 1 = w θ := hfirst
  have hsign' : εt * εn = 1 := hsign
  refine ⟨hsrc, hs0, hi0, hd0, hradial, hdet, hpos, hinv, ht, hnorm, hsign', ?_, h1, ?_, ?_⟩
  · intro z v
    have heq : normalBlowdown d (p θ) hp ((PT (p θ)).mkQ (E (0, v))) =
        (IT (p θ)).mkQ (fderiv ℝ (globalBlowdown d ∘ g) (u θ, 0) (0, v)) :=
      source_quotient d y b (u θ) hu hne hp v
    rw [heq]
    exact hquot z v
  · rw [h1]
    exact hactual
  · rw [hsign', one_mul]
    exact hperiod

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
            (IT (p θ)).mkQ (F (p θ : E2) (basis2 0)) ∧
          let Q := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
          let Dsrc := fderiv ℝ (fun v => (c.symm v : E2)) (u θ)
          let U := filledTransition d y b
          let L : ℂ →L[ℝ] ℂ := (u θ)⁻¹ • U (u θ)
          let εt : ℝ := if 0 < Matrix.det
            (fun i j : Fin 2 => (![Dsrc 1, Dsrc Complex.I] j) i) then 1 else -1
          let εn : ℝ := if 0 < LinearMap.det L.toLinearMap then 1 else -1
          Dsrc = Q.toContinuousLinearMap ∧
          ContDiffAt ℝ ∞ U 0 ∧ (U 0).IsInvertible ∧ 0 < LinearMap.det (U 0).toLinearMap ∧
          (∀ t : I, (U ((t : ℝ) • u θ)).IsInvertible) ∧
          Complex.normSq (u θ) * LinearMap.det L.toLinearMap = LinearMap.det (U (u θ)).toLinearMap ∧
          0 < LinearMap.det L.toLinearMap ∧ L.IsInvertible ∧
          εt = 1 ∧ εn = 1 ∧ εt * εn = 1 ∧
          (∀ z v : ℂ, normalBlowdown d (p θ) hp ((PT (p θ)).mkQ (E (0, v))) =
            (IT (p θ)).mkQ (F (p θ : E2) (Q z)) ↔ v = L z) ∧
          L 1 = w θ ∧
          (PT (p θ)).mkQ (E (0, L 1)) = actualPositiveNormal d (p θ) hp ∧
          εt * εn * (∫ a in (0 : ℝ)..(2 * Real.pi), angularRate w a) = -(2 * Real.pi)) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((f θ)⁻¹ * deriv f θ).im) = 0 ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((w θ)⁻¹ * deriv w θ).im) = -(2 * Real.pi) ∧
      ∃ loop : Path (1 : Circle) 1,
        (∀ t : I, let v := w (2 * Real.pi * (t : ℝ))
          (loop t : ℂ) = (‖v‖⁻¹ • v) * (‖w 0‖⁻¹ • w 0)⁻¹) ∧
        circlePi1EquivInt (FundamentalGroup.fromPath ⟦loop⟧) = Multiplicative.ofAdd (-1 : ℤ) := the_same_actual_small_circles_retain_positive_quotient_orientation

end KnotHolonomy.ProofExecution20261113.OriginalActualSmallCirclesRetainTheirPositiveQuotientOrientation
