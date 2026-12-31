import KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalReadsItsActualBlowdownSection
import KnotHolonomy.ProofExecution20261113.OriginalBranchNormalBlowdownReadsItsActualOrderedCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
open Set Function Filter Manifold Topology MeasureTheory
open scoped Topology ContDiff Manifold ComplexConjugate unitInterval
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalBlowdownReadsItsActualOrderedCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalReadsItsActualBlowdownSection
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalBranchNormalHasItsFilledPositiveFrameTransition

variable {K : Representative}

private abbrev repr2 : ℂ ≃L[ℝ] E2 :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

abbrev positiveDiskFrame (d : ImmersedDisk K) : E2 → E2 →L[ℝ] E4 :=
  Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)

private abbrev ordered (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (q : ℂ × ℂ) : ℂ × ℂ :=
  if b then (sheetFiberCorrection (disjointDoublePointSites d y) b q.2,
    sheetFiberCorrection (disjointDoublePointSites d y) b q.1) else q

/-- Target chart, not the blowdown and not the proper-transform frame. -/
abbrev targetChart (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (q : ℂ × ℂ) : E4 :=
  normalizedSiteChart (disjointDoublePointSites d y) (complexFour (ordered d y b q))

abbrev targetDerivative (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) (u : ℂ) :
    (ℂ × ℂ) →L[ℝ] E4 :=
  fderiv ℝ (targetChart d y b) (u, 0)

/-- The target-side physical normal-coordinate reader, defined at the center too. -/
abbrev targetNormalRead (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) (u : ℂ) :
    E4 →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (targetDerivative d y b u).inverse

/-- The actual filled comparison from the positive physical disk frame. There is
    no factor of u in this map. Inversion of blowdown occurs separately. -/
def filledTransition (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (u : ℂ) : ℂ →L[ℝ] ℂ :=
  (targetNormalRead d y b u).comp
    ((positiveDiskFrame d ((sourceSheetComplexChart d y b).symm u : E2)).comp
      repr2.toContinuousLinearMap)

abbrev actualNumerator (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (u : ℂ) : ℂ :=
  targetNormalRead d y b u
    (positiveDiskFrame d ((sourceSheetComplexChart d y b).symm u : E2) (basis2 0))

private def orderLinear (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  if b then
    let H := (sheetFiberCorrection (disjointDoublePointSites d y) b).toContinuousLinearMap
    (H.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod
      (H.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
  else ContinuousLinearMap.id ℝ _

private theorem orderLinear_apply (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (q : ℂ × ℂ) : orderLinear d y b q = ordered d y b q := by
  cases b <;> rfl

private theorem target_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    ContDiff ℝ ∞ (targetChart d y b) := by
  have h := (normalizedSiteChart_smooth (disjointDoublePointSites d y)).comp
    (complexFour.contDiff.comp (orderLinear d y b).contDiff)
  have he : ((normalizedSiteChart (disjointDoublePointSites d y) : E4 → E4) ∘
      (complexFour : (ℂ × ℂ) → E4) ∘ orderLinear d y b) = targetChart d y b := by
    funext q
    change normalizedSiteChart (disjointDoublePointSites d y)
      (complexFour (orderLinear d y b q)) = targetChart d y b q
    rw [orderLinear_apply]
  rw [← he]
  exact h

private theorem target_chain (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (u : ℂ) (v : ℂ × ℂ) :
    targetDerivative d y b u v =
      fderiv ℝ (normalizedSiteChart (disjointDoublePointSites d y))
        (complexFour (ordered d y b (u, 0))) (complexFour (ordered d y b v)) := by
  let C := complexFour.toContinuousLinearMap.comp (orderLinear d y b)
  have h := (((normalizedSiteChart_smooth (disjointDoublePointSites d y)).differentiable
    (by simp) (C (u, 0))).hasFDerivAt.comp (u, 0) C.hasFDerivAt)
  have hc : (normalizedSiteChart (disjointDoublePointSites d y) ∘ C) = targetChart d y b :=
    funext (fun q => by
      change normalizedSiteChart (disjointDoublePointSites d y)
        (complexFour (orderLinear d y b q)) = _
      rw [orderLinear_apply])
  rw [hc] at h
  have he := congrArg (fun A : (ℂ × ℂ) →L[ℝ] E4 => A v) h.fderiv
  simpa only [targetDerivative, C, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, orderLinear_apply] using he

private theorem ordered_involutive (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    Involutive (ordered d y b) := by
  intro q
  cases b
  · rfl
  · change (sheetFiberCorrection (disjointDoublePointSites d y) true
        (sheetFiberCorrection (disjointDoublePointSites d y) true q.1),
      sheetFiberCorrection (disjointDoublePointSites d y) true
        (sheetFiberCorrection (disjointDoublePointSites d y) true q.2)) = q
    exact Prod.ext (sheetFiberCorrection_involutive _ true q.1)
      (sheetFiberCorrection_involutive _ true q.2)

private abbrev sourceOrdering (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (q : ℂ × ℂ) : ℂ × ℂ :=
  (sheetFiberCorrection (disjointDoublePointSites d y) b q.2,
    sheetFiberCorrection (disjointDoublePointSites d y) b q.1)

private abbrev localSheet (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :=
  (sheetComplexChart b).subtypeRestr ⟨globalExceptionalLocal d y (northSphere 0)⟩

private abbrev liftedSheet (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :=
  (localSheet d y b).lift_openEmbedding (globalLocalSiteInclusion_isOpenEmbedding d y)

private abbrev physicalMap (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (q : ℂ × ℂ) : E4 :=
  globalBlowdown d ((liftedSheet d y b).symm (sourceOrdering d y b q))

private abbrev coordinateMap (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (q : ℂ × ℂ) : ℂ × ℂ :=
  ordered d y b (complexFour.symm ((normalizedSiteChart (disjointDoublePointSites d y)).symm
    (physicalMap d y b q)))

private theorem recover_physical_chart (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (q : ℂ × ℂ) :
    targetChart d y b (coordinateMap d y b q) = physicalMap d y b q := by
  let s := disjointDoublePointSites d y
  let x := (localSheet d y b).symm (sourceOrdering d y b q)
  have hx : realBlowdown x.val ∈ (normalizedSiteChart s).source := globalLocal_real_mem_chart d y x
  have hG : physicalMap d y b q = normalizedSiteChart s (realBlowdown x.val) := rfl
  change normalizedSiteChart s (complexFour (ordered d y b (ordered d y b
    (complexFour.symm ((normalizedSiteChart s).symm (physicalMap d y b q)))))) = _
  rw [ordered_involutive, complexFour.apply_symm_apply, hG,
    (normalizedSiteChart s).left_inv hx]

private theorem source_is_affine_germ (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    (fun v : ℂ => ((sourceSheetComplexChart d y b).symm v : E2)) =ᶠ[𝓝 u]
      siteSheetParameter (disjointDoublePointSites d y) b := by
  filter_upwards [(sourceSheetComplexChart d y b).open_target.mem_nhds hu] with v hv
  change v ∈ Metric.ball 0 (disjointDoublePointSites d y).radius at hv
  exact sourceSheetComplexInverse_val d y b (by simpa only [Metric.mem_ball, dist_zero_right] using hv)

private theorem source_actual_derivative (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    HasFDerivAt (fun v : ℂ => ((sourceSheetComplexChart d y b).symm v : E2))
      repr2.toContinuousLinearMap u := by
  have ha : HasFDerivAt (siteSheetParameter (disjointDoublePointSites d y) b)
      repr2.toContinuousLinearMap u :=
    repr2.toContinuousLinearMap.hasFDerivAt.const_add (siteSheetCenter (disjointDoublePointSites d y) b)
  exact ha.congr_of_eventuallyEq (source_is_affine_germ d y b u hu)

private theorem target_reads_actual_source (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) (w : ℂ) :
    targetDerivative d y b u (w, 0) =
      fderiv ℝ d.map ((sourceSheetComplexChart d y b).symm u : E2) (repr2 w) := by
  let c := sourceSheetComplexChart d y b
  have hparent :=
    (the_original_ordered_branch_blowdown_reads_its_physical_normal_differential d y b).2.2
  have heq : (fun v : ℂ => d.map (c.symm v : E2)) =ᶠ[𝓝 u]
      (fun v : ℂ => targetChart d y b (v, 0)) := by
    filter_upwards [c.open_target.mem_nhds hu] with v hv
    have hG : coordinateMap d y b (v, 0) = (v, v * 0) :=
      (hparent v hv).2.1.eq_of_nhds
    rw [mul_zero] at hG
    have hc := recover_physical_chart d y b (v, 0)
    rw [hG] at hc
    have hlocal : (liftedSheet d y b).symm (sourceOrdering d y b (v, 0)) =
        globalProperTransform d (c.symm v) := (hparent v hv).1
    change targetChart d y b (v, 0) =
      globalBlowdown d ((liftedSheet d y b).symm (sourceOrdering d y b (v, 0))) at hc
    rw [hlocal] at hc
    have hbd := congrArg (fun q : PuncturedSpace d => (q : E4))
      (globalProperTransform_blowdown d (c.symm v))
    exact hbd.symm.trans hc.symm
  have hs := source_actual_derivative d y b u hu
  have hl := ((d.smooth.differentiable (by simp) (c.symm u : E2)).hasFDerivAt.comp u hs).fderiv
  have hr := (((target_smooth d y b).differentiable (by simp) (u, 0)).hasFDerivAt.comp u
    (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt).fderiv
  have hleft : (fderiv ℝ (fun v : ℂ => d.map (c.symm v : E2)) u) w =
      fderiv ℝ d.map (c.symm u : E2) (repr2 w) :=
    congrArg (fun L : ℂ →L[ℝ] E4 => L w) hl
  have hright : (fderiv ℝ (fun v : ℂ => targetChart d y b (v, 0)) u) w =
      targetDerivative d y b u (w, 0) :=
    congrArg (fun L : ℂ →L[ℝ] E4 => L w) hr
  rw [← hright, ← hleft, heq.fderiv_eq]

private abbrev axes : Fin 4 → ℂ × ℂ := ![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)]

-- Literal physical determinant in the same columns and orientation as B4465M.
private def ambientDet (v : Fin 4 → E4) : ℝ :=
  Matrix.det (fun i j => v j i)

private abbrev B4 : Module.Basis (Fin 4) ℝ E4 :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

private def pairBasis : Module.Basis (Fin 4) ℝ (ℂ × ℂ) :=
  B4.map complexFour.symm.toLinearEquiv

private theorem ambientDet_map (L : E4 →L[ℝ] E4) (v : Fin 4 → E4) :
    ambientDet (L ∘ v) = LinearMap.det L.toLinearMap * ambientDet v := by
  have hB : ∀ z : Fin 4 → E4, ambientDet z = B4.det z := by
    intro z
    rw [ambientDet, Module.Basis.det_apply]
    rfl
  rw [hB, hB]
  exact B4.det_comp L.toLinearMap v

private theorem ambientDet_complexFour (v : Fin 4 → ℂ × ℂ) :
    ambientDet (complexFour ∘ v) = pairBasis.det v := by
  rw [ambientDet, Module.Basis.det_apply]
  congr 1

private theorem target_volume_pos (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    0 < ambientDet (targetDerivative d y b u ∘ axes) := by
  have hP := the_original_ordered_branch_blowdown_reads_its_physical_normal_differential d y b
  have hBvol : ambientDet (complexFour ∘ (ordered d y b ∘ axes)) = 1 := hP.2.1
  have hD : 0 < LinearMap.det (fderiv ℝ (normalizedSiteChart (disjointDoublePointSites d y))
      (complexFour (ordered d y b (u, 0)))).toLinearMap := by
    have hd := (hP.2.2 u hu).2.2.1
    cases b
    · exact hd
    · simpa only [ordered, ite_true, map_zero] using hd
  have he : (targetDerivative d y b u ∘ axes) =
      fderiv ℝ (normalizedSiteChart (disjointDoublePointSites d y))
        (complexFour (ordered d y b (u, 0))) ∘
          (complexFour ∘ (ordered d y b ∘ axes)) := by
    funext i
    exact target_chain d y b u (axes i)
  rw [he, ambientDet_map, hBvol, mul_one]
  exact hD

private theorem physical_basis_volume_pos (d : ImmersedDisk K) (p : E2) (hp : p ∈ closedD2) :
    let A := fderiv ℝ d.map p
    let F := positiveDiskFrame d p
    0 < ambientDet ![A (repr2 1), A (repr2 Complex.I),
      F (repr2 1), F (repr2 Complex.I)] := by
  have h0 : repr2 1 = basis2 0 := by
    ext i
    fin_cases i <;> norm_num [repr2, basis2, Complex.orthonormalBasisOneI_repr_apply]
  have h1 : repr2 Complex.I = basis2 1 := by
    ext i
    fin_cases i <;> norm_num [repr2, basis2, Complex.orthonormalBasisOneI_repr_apply]
  have hF := Classical.choose_spec (Classical.choose_spec
    (original_immersed_disk_has_its_actual_positive_radial_normal_frame d))
  dsimp only
  rw [h0, h1, ambientDet]
  exact (hF p hp).2.2.2.2.2

private theorem det_fixed_tangent_block (U : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ))
    (hU : ∀ w : ℂ, U (w, 0) = (w, 0)) :
    LinearMap.det U.toLinearMap =
      LinearMap.det (((ContinuousLinearMap.snd ℝ ℂ ℂ).comp U).comp
        (ContinuousLinearMap.inr ℝ ℂ ℂ)).toLinearMap := by
  let B := Complex.basisOneI
  let H := ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp U).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)
  let T := ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp U).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)
  have he : LinearMap.toMatrix (B.prod B) (B.prod B) U.toLinearMap =
      Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (LinearMap.toMatrix B B H.toLinearMap) 0 (LinearMap.toMatrix B B T.toLinearMap) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [LinearMap.toMatrix_apply, hU, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    · simp [LinearMap.toMatrix_apply, H]
    · simp [LinearMap.toMatrix_apply, hU]
    · simp [LinearMap.toMatrix_apply, T]
  change LinearMap.det U.toLinearMap = LinearMap.det T.toLinearMap
  rw [← LinearMap.det_toMatrix (B.prod B), he, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul, LinearMap.det_toMatrix]

private def tangentThenNormal (d : ImmersedDisk K) (p : E2) : (ℂ × ℂ) →L[ℝ] E4 :=
  ((fderiv ℝ d.map p).comp repr2.toContinuousLinearMap).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    ((positiveDiskFrame d p).comp repr2.toContinuousLinearMap).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

private theorem actual_block_det (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target)
    (hJ : (targetDerivative d y b u).IsInvertible) :
    ambientDet (tangentThenNormal d ((sourceSheetComplexChart d y b).symm u : E2) ∘ axes) =
      ambientDet (targetDerivative d y b u ∘ axes) *
        LinearMap.det (filledTransition d y b u).toLinearMap := by
  let p : E2 := (sourceSheetComplexChart d y b).symm u
  let J := targetDerivative d y b u
  let P := tangentThenNormal d p
  let U := J.inverse.comp P
  have hcompose : ∀ x : ℂ × ℂ, J (U x) = P x := fun x => hJ.self_apply_inverse (P x)
  have hinl : ∀ w : ℂ, U (w, 0) = (w, 0) := by
    intro w
    have hpw : P (w, 0) = J (w, 0) := by
      rw [target_reads_actual_source d y b u hu w]
      simp [P, tangentThenNormal, p]
    change J.inverse (P (w, 0)) = (w, 0)
    rw [hpw, hJ.inverse_apply_self]
  have hbottom : (((ContinuousLinearMap.snd ℝ ℂ ℂ).comp U).comp
      (ContinuousLinearMap.inr ℝ ℂ ℂ)) = filledTransition d y b u := by
    ext w
    simp [U, P, tangentThenNormal, filledTransition, targetNormalRead, J, p]
  have hdet := det_fixed_tangent_block U hinl
  rw [hbottom] at hdet
  have he : (P ∘ axes) = J ∘ (U ∘ axes) := by
    funext i
    exact (hcompose (axes i)).symm
  have hid : ambientDet (J ∘ (U ∘ axes)) =
      LinearMap.det U.toLinearMap * ambientDet (J ∘ axes) := by
    let D := J.comp complexFour.symm.toContinuousLinearMap
    have hd : ∀ q : ℂ × ℂ, D (complexFour q) = J q := by
      intro q
      change J (complexFour.symm (complexFour q)) = J q
      rw [complexFour.symm_apply_apply]
    have hg : ∀ v : Fin 4 → ℂ × ℂ,
        ambientDet (J ∘ v) = LinearMap.det D.toLinearMap * pairBasis.det v := by
      intro v
      have hfun : (J ∘ v) = D ∘ (complexFour ∘ v) := funext fun i => (hd (v i)).symm
      rw [hfun, ambientDet_map, ambientDet_complexFour]
    have hpair : pairBasis.det (U ∘ axes) =
        LinearMap.det U.toLinearMap * pairBasis.det axes :=
      pairBasis.det_comp U.toLinearMap axes
    rw [hg (U ∘ axes), hg axes, hpair]
    ring
  change ambientDet (P ∘ axes) =
    ambientDet (J ∘ axes) * LinearMap.det (filledTransition d y b u).toLinearMap
  rw [he, hid, hdet, mul_comm]

private theorem smooth_transition_at (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target)
    (hJ : (targetDerivative d y b u).IsInvertible) :
    ContDiffAt ℝ ∞ (filledTransition d y b) u := by
  let c := sourceSheetComplexChart d y b
  let R := fun v : ℂ => (c.symm v : E2)
  have hR : ContDiffAt ℝ ∞ R u := by
    let q := siteSheetParameter (disjointDoublePointSites d y) b
    have hq : ContDiff ℝ ∞ q := contDiff_const.add repr2.contDiff
    exact hq.contDiffAt.congr_of_eventuallyEq
      (source_is_affine_germ d y b u hu)
  have hF := Classical.choose_spec (Classical.choose_spec
    (original_immersed_disk_has_its_actual_positive_radial_normal_frame d))
  have hFR : ContDiffAt ℝ ∞ (fun v : ℂ => positiveDiskFrame d (R v)) u :=
    ((hF (R u) (c.symm u).property.1).1.comp u hR)
  have hJs : ContDiff ℝ ∞ (targetDerivative d y b) :=
    ((target_smooth d y b).fderiv_right (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hInv : ContDiffAt ℝ ∞ (fun v : ℂ => (targetDerivative d y b v).inverse) u :=
    (hJ.contDiffAt_map_inverse.comp u hJs.contDiffAt)
  exact (contDiffAt_const.clm_comp hInv).clm_comp (hFR.clm_comp contDiffAt_const)

private theorem contraction_mem (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) (t : I) :
    (t : ℝ) • u ∈ (sourceSheetComplexChart d y b).target := by
  change dist u 0 < (disjointDoublePointSites d y).radius at hu
  change dist ((t : ℝ) • u) 0 < (disjointDoublePointSites d y).radius
  rw [dist_zero_right] at hu ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg u) t.property.2).trans_lt hu

/-- Full original source and normal orientation, and the filled transition
    whose first column is the exact numerator of the inverse blowdown. -/
theorem the_actual_ordered_source_and_ambient_normal_have_their_filled_positive_transition :
    ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let s := disjointDoublePointSites d y
    let c := sourceSheetComplexChart d y b
    let F0 := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let C := fun q : ℂ × ℂ => normalizedSiteChart s (complexFour
      (if b then (sheetFiberCorrection s b q.2, sheetFiberCorrection s b q.1) else q))
    let R := fun u : ℂ => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ C (u, 0)).inverse
    let U := fun u : ℂ => (R u).comp ((F0 (c.symm u : E2)).comp
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap)
    let h := fun u : ℂ => R u (F0 (c.symm u : E2) (basis2 0))
    let volume := fun v : Fin 4 → E4 => Matrix.det (fun i j => v j i)
    (∀ u ∈ c.target,
      let p : E2 := c.symm u
      let J := fderiv ℝ C (u, 0)
      let F := F0 p
      let A := fderiv ℝ d.map p
      let Q := fderiv ℝ (fun v => (c.symm v : E2)) u
      let εt : ℝ := if 0 < Matrix.det (fun i j : Fin 2 => (![Q 1, Q Complex.I] j) i) then 1 else -1
      let εn : ℝ := if 0 < LinearMap.det (U u).toLinearMap then 1 else -1
      Q = Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap ∧
      volume ![A (Q 1), A (Q Complex.I), F (Q 1), F (Q Complex.I)] =
        volume (J ∘ (![ (1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] :
          Fin 4 → ℂ × ℂ)) * LinearMap.det (U u).toLinearMap ∧
      0 < LinearMap.det (U u).toLinearMap ∧ εt * εn = 1 ∧
      (U u).IsInvertible ∧ ContDiffAt ℝ ∞ U u ∧
      U u 1 = h u ∧ h u ≠ 0) ∧
    (∀ u ∈ c.target,
      Continuous (fun t : I => U ((t : ℝ) • u)) ∧
      (∀ t : I, (U ((t : ℝ) • u)).IsInvertible) ∧
      U ((0 : ℝ) • u) = U 0 ∧ U ((1 : ℝ) • u) = U u) := by
  intro K d y b s c F0 C R U h volume
  have hcoeff := the_actual_positive_disk_normal_has_its_unique_inverse_branch_coefficient d y b
  have hj : ∀ u ∈ c.target, (targetDerivative d y b u).IsInvertible :=
    fun u hu => (hcoeff.2 u hu).2.1
  have hpoint : ∀ u ∈ c.target, 0 < LinearMap.det (U u).toLinearMap := by
    intro u hu
    have hd := actual_block_det d y b u hu (hj u hu)
    have hp := physical_basis_volume_pos d (c.symm u : E2) (c.symm u).property.1
    have he : (tangentThenNormal d (c.symm u : E2) ∘ axes) =
        ![fderiv ℝ d.map (c.symm u : E2) (repr2 1),
          fderiv ℝ d.map (c.symm u : E2) (repr2 Complex.I),
          positiveDiskFrame d (c.symm u : E2) (repr2 1),
          positiveDiskFrame d (c.symm u : E2) (repr2 Complex.I)] := by
      funext i
      fin_cases i <;> simp [tangentThenNormal, axes, Function.comp_apply]
    rw [he] at hd
    have hvol := target_volume_pos d y b u hu
    by_contra! hn
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hvol.le hn
    change ambientDet (targetDerivative d y b u ∘ axes) *
      LinearMap.det (filledTransition d y b u).toLinearMap ≤ 0 at hnonpos
    rw [← hd] at hnonpos
    exact (not_lt_of_ge hnonpos) hp
  have hInv : ∀ u ∈ c.target, (U u).IsInvertible := by
    intro u hu
    have hdet : IsUnit (LinearMap.det (U u).toLinearMap) :=
      isUnit_iff_ne_zero.mpr (hpoint u hu).ne'
    refine ⟨(LinearMap.equivOfIsUnitDet hdet).toContinuousLinearEquiv, ?_⟩
    ext v
    exact LinearMap.equivOfIsUnitDet_apply hdet v
  have hsmooth : ∀ u ∈ c.target, ContDiffAt ℝ ∞ U u :=
    fun u hu => smooth_transition_at d y b u hu (hj u hu)
  refine ⟨?_, ?_⟩
  · intro u hu p J F A Q εt εn
    have hQ : Q = repr2.toContinuousLinearMap :=
      (source_actual_derivative d y b u hu).fderiv
    have hsource : Matrix.det (fun i j : Fin 2 => (![Q 1, Q Complex.I] j) i) = 1 := by
      have h0 : repr2 1 = basis2 0 := by
        ext i
        fin_cases i <;> norm_num [repr2, basis2, Complex.orthonormalBasisOneI_repr_apply]
      have h1 : repr2 Complex.I = basis2 1 := by
        ext i
        fin_cases i <;> norm_num [repr2, basis2, Complex.orthonormalBasisOneI_repr_apply]
      change Matrix.det (fun i j : Fin 2 => (![Q 1, Q Complex.I] j) i) = 1
      rw [hQ]
      change Matrix.det (fun i j : Fin 2 => (![repr2 1, repr2 Complex.I] j) i) = 1
      rw [h0, h1]
      have hb : (fun i j : Fin 2 => (![basis2 0, basis2 1] j) i) =
          (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [basis2, Matrix.one_apply]
      rw [hb, Matrix.det_one]
    have hdet := actual_block_det d y b u hu (hj u hu)
    have he : (tangentThenNormal d p ∘ axes) =
        ![A (Q 1), A (Q Complex.I), F (Q 1), F (Q Complex.I)] := by
      change (tangentThenNormal d p ∘ axes) =
        ![fderiv ℝ d.map p (Q 1), fderiv ℝ d.map p (Q Complex.I),
          positiveDiskFrame d p (Q 1), positiveDiskFrame d p (Q Complex.I)]
      rw [hQ]
      funext i
      fin_cases i <;> simp [tangentThenNormal, axes, Function.comp_apply]
    rw [he] at hdet
    have hh : U u 1 = h u := by
      have h0 : repr2 1 = basis2 0 := by
        ext i
        fin_cases i <;> norm_num [repr2, basis2, Complex.orthonormalBasisOneI_repr_apply]
      change targetNormalRead d y b u (F (repr2 1)) = h u
      rw [h0]
    refine ⟨hQ, hdet, hpoint u hu, ?_, hInv u hu, hsmooth u hu, hh, (hcoeff.2 u hu).1⟩
    dsimp only [εt, εn]
    simp [hsource, hpoint u hu]
  · intro u hu
    have hm := contraction_mem d y b u hu
    have hc : Continuous (fun t : I => (t : ℝ) • u) := continuous_subtype_val.smul continuous_const
    have hcu : Continuous (fun t : I => U ((t : ℝ) • u)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have ht : ContinuousAt U ((t : ℝ) • u) := (hsmooth _ (hm t)).continuousAt
      have hct : ContinuousAt (fun t : I => (t : ℝ) • u) t := hc.continuousAt
      exact ContinuousAt.comp' (f := fun t : I => (t : ℝ) • u) (g := U) ht hct
    refine ⟨hcu, fun t => hInv _ (hm t), by rw [zero_smul], by rw [one_smul]⟩

end KnotHolonomy.ProofExecution20261113.OriginalBranchNormalHasItsFilledPositiveFrameTransition
