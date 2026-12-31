import KnotHolonomy.ProofExecution20261113.OriginalBranchNormalHasItsFilledPositiveFrameTransition

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 19000000
set_option maxRecDepth 8192
open Set Function Filter Manifold Topology MeasureTheory
open scoped Topology ContDiff Manifold ComplexConjugate unitInterval
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalBlowdownReadsItsActualOrderedCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalReadsItsActualBlowdownSection
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame

open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalHasItsFilledPositiveFrameTransition
open private det_fixed_tangent_block from KnotHolonomy.ProofExecution20261113.OriginalBranchNormalHasItsFilledPositiveFrameTransition
open private read_eq_iff_mkQ from KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalReadsItsActualBlowdownSection

namespace KnotHolonomy.ProofExecution20261113.OriginalBranchNormalInverseHasItsActualPositiveQuotientDeterminant

private theorem inverse_block (u : ℂ) (hu : u ≠ 0)
    (J : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) (hj : LinearMap.det J.toLinearMap = Complex.normSq u)
    (ht : ∀ z : ℂ, J (z, 0) = (z, 0)) (hn : ∀ z : ℂ, J (0, z) = (0, u * z))
    (U : ℂ →L[ℝ] ℂ) (hU : 0 < LinearMap.det U.toLinearMap) :
    let L : ℂ →L[ℝ] ℂ := u⁻¹ • U
    Complex.normSq u * LinearMap.det L.toLinearMap = LinearMap.det U.toLinearMap ∧
    0 < LinearMap.det L.toLinearMap ∧ L.IsInvertible := by
  intro L
  let V := ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp J).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)
  have hV : LinearMap.det V.toLinearMap = Complex.normSq u :=
    (det_fixed_tangent_block J ht).symm.trans hj
  have hprod : V.toLinearMap.comp L.toLinearMap = U.toLinearMap := by
    apply LinearMap.ext
    intro z
    change (J (0, u⁻¹ * U z)).2 = U z
    rw [hn]
    exact mul_inv_cancel_left₀ hu (U z)
  have he : Complex.normSq u * LinearMap.det L.toLinearMap = LinearMap.det U.toLinearMap := by
    rw [← hV, ← LinearMap.det_comp, hprod]
  have hpos : 0 < LinearMap.det L.toLinearMap := by
    by_contra! hle
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg u) hle))
      (he.symm ▸ hU)
  have hd : IsUnit (LinearMap.det L.toLinearMap) := isUnit_iff_ne_zero.mpr hpos.ne'
  refine ⟨he, hpos, (LinearMap.equivOfIsUnitDet hd).toContinuousLinearEquiv, ?_⟩
  ext v
  exact LinearMap.equivOfIsUnitDet_apply hd v

/-- The filled comparison U and the inverse quotient coefficient L are
    different. Only U is contracted through the center. -/
theorem the_actual_inverse_sheet_coefficient_has_positive_quotient_determinant :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let s := disjointDoublePointSites d y
    let c := sourceSheetComplexChart d y b
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let Q := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let A := fun q : ℂ × ℂ => (sheetFiberCorrection s b q.2, sheetFiberCorrection s b q.1)
    let B := fun q : ℂ × ℂ => if b then A q else q
    let e := ((sheetComplexChart b).subtypeRestr
      ⟨globalExceptionalLocal d y (northSphere 0)⟩).lift_openEmbedding
      (globalLocalSiteInclusion_isOpenEmbedding d y)
    let G := fun q : ℂ × ℂ => globalBlowdown d (e.symm (A q))
    let Z := fun q : ℂ × ℂ => B (complexFour.symm ((normalizedSiteChart s).symm (G q)))
    let U := filledTransition d y b
    ∀ u ∈ c.target,
      let p : E2 := c.symm u
      let T := LinearMap.range (fderiv ℝ d.map p).toLinearMap
      let D := fderiv ℝ (fun v => (c.symm v : E2)) u
      let εt : ℝ := if 0 < Matrix.det (fun i j : Fin 2 => (![D 1, D Complex.I] j) i) then 1 else -1
      D = Q.toContinuousLinearMap ∧ εt = 1 ∧
      ContDiffAt ℝ ∞ U u ∧ (U u).IsInvertible ∧ 0 < LinearMap.det (U u).toLinearMap ∧
      (∀ t : I, (U ((t : ℝ) • u)).IsInvertible) ∧
      (u ≠ 0 →
        let L : ℂ →L[ℝ] ℂ := u⁻¹ • U u
        let εn : ℝ := if 0 < LinearMap.det L.toLinearMap then 1 else -1
        LinearMap.det (fderiv ℝ Z (u, 0)).toLinearMap = Complex.normSq u ∧
        Complex.normSq u * LinearMap.det L.toLinearMap = LinearMap.det (U u).toLinearMap ∧
        0 < LinearMap.det L.toLinearMap ∧ L.IsInvertible ∧ εn = 1 ∧ εt * εn = 1 ∧
        (∀ z v : ℂ, T.mkQ (fderiv ℝ G (u, 0) (0, v)) = T.mkQ (F p (Q z)) ↔ v = L z) ∧
        L 1 = u⁻¹ * actualNumerator d y b u) := by
  intro K d y b s c F Q A B e G Z U u hu p T D εt
  have hfill := the_actual_ordered_source_and_ambient_normal_have_their_filled_positive_transition
    d y b
  obtain ⟨hD, _, hU, hsign, hInv, hsm, hfirst, _⟩ := hfill.1 u hu
  have hplus : 0 < LinearMap.det (U u).toLinearMap := hU
  have ht : εt = 1 := by
    change εt * (if 0 < LinearMap.det (U u).toLinearMap then 1 else -1) = 1 at hsign
    simpa only [ite_eq_left hplus, mul_one] using hsign
  refine ⟨hD, ht, hsm, hInv, hplus, (hfill.2 u hu).2.1, ?_⟩
  intro hne L εn
  have hZ := (the_original_ordered_branch_blowdown_reads_its_physical_normal_differential
    d y b).2.2 u hu
  have hdet : LinearMap.det (fderiv ℝ Z (u, 0)).toLinearMap = Complex.normSq u :=
    hZ.2.2.2.1
  obtain ⟨he, hp, hi⟩ := inverse_block u hne (fderiv ℝ Z (u, 0)) hdet
    (fun z => (hZ.2.2.2.2.1 z).1) (fun z => (hZ.2.2.2.2.1 z).2) (U u) hplus
  have hn : εn = 1 := ite_eq_left (show 0 < LinearMap.det L.toLinearMap from hp)
  refine ⟨hdet, he, hp, hi, hn, by rw [ht, hn, one_mul], ?_, ?_⟩
  · intro z v
    have hread := (the_actual_positive_disk_normal_has_its_unique_inverse_branch_coefficient
      d y b).2 u hu
    let R := targetNormalRead d y b u
    have hker : R.toLinearMap.ker = T := hread.2.2.1
    have hG : R (fderiv ℝ G (u, 0) (0, v)) = u * v := hread.2.2.2.2.2.1 v
    rw [read_eq_iff_mkQ T R hker, hG]
    change u * v = U u z ↔ v = u⁻¹ * U u z
    exact (eq_inv_mul_iff_mul_eq₀ hne).symm
  · change u⁻¹ * U u 1 = u⁻¹ * actualNumerator d y b u
    exact congrArg (fun z : ℂ => u⁻¹ * z) hfirst

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let s := disjointDoublePointSites d y
    let c := sourceSheetComplexChart d y b
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let Q := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let A := fun q : ℂ × ℂ => (sheetFiberCorrection s b q.2, sheetFiberCorrection s b q.1)
    let B := fun q : ℂ × ℂ => if b then A q else q
    let e := ((sheetComplexChart b).subtypeRestr
      ⟨globalExceptionalLocal d y (northSphere 0)⟩).lift_openEmbedding
      (globalLocalSiteInclusion_isOpenEmbedding d y)
    let G := fun q : ℂ × ℂ => globalBlowdown d (e.symm (A q))
    let Z := fun q : ℂ × ℂ => B (complexFour.symm ((normalizedSiteChart s).symm (G q)))
    let U := filledTransition d y b
    ∀ u ∈ c.target,
      let p : E2 := c.symm u
      let T := LinearMap.range (fderiv ℝ d.map p).toLinearMap
      let D := fderiv ℝ (fun v => (c.symm v : E2)) u
      let εt : ℝ := if 0 < Matrix.det (fun i j : Fin 2 => (![D 1, D Complex.I] j) i) then 1 else -1
      D = Q.toContinuousLinearMap ∧ εt = 1 ∧
      ContDiffAt ℝ ∞ U u ∧ (U u).IsInvertible ∧ 0 < LinearMap.det (U u).toLinearMap ∧
      (∀ t : I, (U ((t : ℝ) • u)).IsInvertible) ∧
      (u ≠ 0 →
        let L : ℂ →L[ℝ] ℂ := u⁻¹ • U u
        let εn : ℝ := if 0 < LinearMap.det L.toLinearMap then 1 else -1
        LinearMap.det (fderiv ℝ Z (u, 0)).toLinearMap = Complex.normSq u ∧
        Complex.normSq u * LinearMap.det L.toLinearMap = LinearMap.det (U u).toLinearMap ∧
        0 < LinearMap.det L.toLinearMap ∧ L.IsInvertible ∧ εn = 1 ∧ εt * εn = 1 ∧
        (∀ z v : ℂ, T.mkQ (fderiv ℝ G (u, 0) (0, v)) = T.mkQ (F p (Q z)) ↔ v = L z) ∧
        L 1 = u⁻¹ * actualNumerator d y b u) := the_actual_inverse_sheet_coefficient_has_positive_quotient_determinant

end KnotHolonomy.ProofExecution20261113.OriginalBranchNormalInverseHasItsActualPositiveQuotientDeterminant
