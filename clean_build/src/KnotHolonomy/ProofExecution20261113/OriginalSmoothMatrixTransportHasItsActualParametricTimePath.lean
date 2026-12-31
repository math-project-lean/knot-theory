import KnotHolonomy.Dots.Development.FlatCorrespondence.RadialVolterraSolution

noncomputable section
open Set Metric _root_.Topology unitInterval
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothMatrixTransportHasItsActualParametricTimePath

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

universe u v

def ExpectedActualCompactTimeFamilyHasItsSameSmoothParameter : Prop :=
  ∀ (E : Type u) (F : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set E) (W : Set (E × ℝ)) (f : E × ℝ → F) (P : E → C(I, F)),
    IsOpen S → IsOpen W → S ×ˢ Icc (0 : ℝ) 1 ⊆ W →
    ContDiffOn ℝ ∞ f W →
    (∀ x ∈ S, ∀ t : I, P x t = f (x, t)) →
    ContDiffOn ℝ ∞ P S

def ExpectedActualSmallVolterraSolutionHasItsSameSmoothCoefficientPath : Prop :=
  ContDiffOn ℝ ∞ matrixVolterraSolution {B : MatrixCoefficientPath | ‖B‖ < 1}

def ExpectedActualRadialTransportHasItsSameSmoothNonflatEndpoint : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set E) (A : E → E →L[ℝ] Matrix2)
    (_hW : IsOpen W) (hA : ContDiffOn ℝ ∞ A W)
    (_hsu : ∀ y ∈ W, ∀ v : E, A y v ∈ su2) (a : E), a ∈ W →
    ∃ (r : ℝ) (hr : 0 < r) (hrW : ball a r ⊆ W),
      let P := radialOperatorPath A hA.continuousOn a r hr hrW
      let U := radialVolterraSolution A hA.continuousOn a r hr hrW
      (∀ x ∈ ball a r, ‖P x‖ ≤ 1 / 2) ∧
      ContDiffOn ℝ ∞ P (ball a r) ∧ ContDiffOn ℝ ∞ U (ball a r) ∧
      ContDiffOn ℝ ∞ (fun x => U x (1 : I)) (ball a r) ∧
      (∀ x ∈ ball a r, U x (0 : I) = 1) ∧
      (∀ x ∈ ball a r, ∀ t : I, U x t ∈ SU2) ∧
      ∀ x ∈ ball a r, ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (matrixTimeExtend (U x))
          (-(radialCoefficient A a x t * matrixTimeExtend (U x) t)) (Icc (0 : ℝ) 1) t


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem continuousTimeDerivative_isBoundedLinear
    {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsBoundedLinearMap ℝ (fun D : C(I, E →L[ℝ] F) => continuousTimeDerivative D) := by
  refine ⟨⟨?_, ?_⟩, ⟨1, zero_lt_one, ?_⟩⟩
  · intro D G
    apply ContinuousLinearMap.ext
    intro e
    exact ContinuousMap.ext fun t => rfl
  · intro r D
    apply ContinuousLinearMap.ext
    intro e
    exact ContinuousMap.ext fun t => rfl
  · intro D
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D)
    intro e
    apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg D) (norm_nonneg e))).mpr
    intro t
    exact ((D t).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right (D.norm_coe_le_norm t) (norm_nonneg e))

-- Choose a codomain universe closed under forming E →L[ℝ] F for the induction.
private theorem compactTimeFamily_contDiffOn_nat (n : ℕ) :
    ∀ {E : Type u} {F : Type (max u v)} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      {S : Set E} {W : Set (E × ℝ)} {f : E × ℝ → F} {P : E → C(I, F)},
      IsOpen S → IsOpen W → S ×ˢ Icc (0 : ℝ) 1 ⊆ W →
      ContDiffOn ℝ ∞ f W → (∀ x ∈ S, ∀ t : I, P x t = f (x, t)) →
      ContDiffOn ℝ n P S := by
  induction n with
  | zero =>
    intro E F _ _ _ _ S W f P hS hW hSW hf hP
    have hEmbed : Continuous (fun p : E × I => (p.1, (p.2 : ℝ))) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have hUncurry : ContinuousOn (fun p : E × I => f (p.1, p.2)) (S ×ˢ univ) :=
      hf.continuousOn.comp hEmbed.continuousOn (fun p hp => hSW ⟨hp.1, p.2.property⟩)
    exact contDiffOn_zero.mpr (ContinuousMap.continuousOn_of_continuousOn_uncurry P
      (hUncurry.congr fun p hp => hP p.1 hp.1 p.2))
  | succ n ih =>
    intro E F _ _ _ _ S W f P hS hW hSW hf hP
    classical
    let inl : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
    let g : E × ℝ → E →L[ℝ] F := fun p => (fderiv ℝ f p).comp inl
    have hg : ContDiffOn ℝ ∞ g W :=
      (hf.fderiv_of_isOpen (m := ∞) hW (by simp)).clm_comp contDiffOn_const
    let D (x : E) : C(I, E →L[ℝ] F) :=
      if hx : x ∈ S then
        ⟨fun t => g (x, t), hg.continuousOn.comp_continuous
          (continuous_const.prodMk continuous_subtype_val) (fun t => hSW ⟨hx, t.property⟩)⟩
      else 0
    have hD (x : E) (hx : x ∈ S) (t : I) : D x t = g (x, t) := by
      simp only [D, dite_eq_left hx]
      rfl
    have hDSmooth : ContDiffOn ℝ n D S := ih hS hW hSW hg hD
    have hPoint (x : E) (hx : x ∈ S) (t : I) :
        HasFDerivAt (fun y => P y t) (D x t) x := by
      have hxW : (x, (t : ℝ)) ∈ W := hSW ⟨hx, t.property⟩
      have hAt := ((hf.differentiableOn (by simp)) _ hxW).differentiableAt (hW.mem_nhds hxW)
      have hInl : HasFDerivAt (fun y : E => (y, (t : ℝ))) inl x :=
        hasFDerivAt_prodMk_left x (t : ℝ)
      rw [hD x hx t]
      apply (hAt.hasFDerivAt.comp x hInl).congr_of_eventuallyEq
      filter_upwards [hS.mem_nhds hx] with y hy
      exact hP y hy t
    have hActual (x : E) (hx : x ∈ S) :
        HasFDerivAt P (continuousTimeDerivative (D x)) x :=
      hasFDerivAt_continuousTimeFamily P D hS hPoint hx
        (hDSmooth.continuousOn.continuousAt (hS.mem_nhds hx))
    have hDerivativeCLM : ContDiff ℝ n
        (fun d : C(I, E →L[ℝ] F) => continuousTimeDerivative d) :=
      (continuousTimeDerivative_isBoundedLinear (E := E) (F := F)).contDiff
    have hDerivative : ContDiffOn ℝ n (fun x => continuousTimeDerivative (D x)) S :=
      hDerivativeCLM.comp_contDiffOn hDSmooth
    rw [Nat.cast_succ]
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hS).mpr ⟨
      fun x hx => (hActual x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hDerivative.congr fun x hx => (hActual x hx).fderiv

theorem the_actual_compact_time_family_has_its_same_smooth_parameter :
    ExpectedActualCompactTimeFamilyHasItsSameSmoothParameter.{u, v} := by
  intro E F _ _ _ _ S W f P hS hW hSW hf hP
  let down : ULift.{u} F ≃L[ℝ] F := ContinuousLinearEquiv.ulift
  let up := down.symm.toContinuousLinearMap
  let liftPath := ContinuousLinearMap.compLeftContinuous ℝ I up
  let lowerPath := ContinuousLinearMap.compLeftContinuous ℝ I down.toContinuousLinearMap
  have hfUp : ContDiffOn ℝ ∞ (fun p => up (f p)) W := up.contDiff.comp_contDiffOn hf
  have hPUp (x : E) (hx : x ∈ S) (t : I) : liftPath (P x) t = up (f (x, t)) := by
    change up (P x t) = up (f (x, t))
    rw [hP x hx t]
  have hLift : ContDiffOn ℝ ∞ (fun x => liftPath (P x)) S :=
    contDiffOn_infty.mpr fun n => compactTimeFamily_contDiffOn_nat n hS hW hSW hfUp hPUp
  refine (lowerPath.contDiff.comp_contDiffOn hLift).congr fun x _ => ?_
  apply ContinuousMap.ext
  intro t
  change P x t = down (down.symm (P x t))
  exact (down.apply_symm_apply _).symm

theorem the_actual_small_volterra_solution_has_its_same_smooth_coefficient_path :
    ExpectedActualSmallVolterraSolutionHasItsSameSmoothCoefficientPath := by
  intro B hB
  obtain ⟨u, hu⟩ := matrixVolterra_one_sub_isUnit B hB
  have hi : ContDiffAt ℝ ∞ Ring.inverse (1 - matrixVolterra B) := by
    rw [← hu]
    exact contDiffAt_ringInverse (R := MatrixTimePath →L[ℝ] MatrixTimePath) ℝ u
  have hVol : ContDiff ℝ ∞ (fun C : MatrixCoefficientPath => matrixVolterra C) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := MatrixCoefficientPath)
      (F := MatrixTimePath →L[ℝ] MatrixTimePath) matrixVolterra
  have ha : ContDiffAt ℝ ∞
      (fun C : MatrixCoefficientPath => (1 : MatrixTimePath →L[ℝ] MatrixTimePath) - matrixVolterra C) B :=
    contDiffAt_const.sub hVol.contDiffAt
  exact ((hi.comp B ha).clm_apply
    (contDiffAt_const (c := ContinuousMap.const I (1 : Matrix2)))).contDiffWithinAt

theorem the_actual_radial_transport_has_its_same_smooth_nonflat_endpoint :
    ExpectedActualRadialTransportHasItsSameSmoothNonflatEndpoint.{u} := by
  intro E _ _ W A hW hA hsu a ha
  obtain ⟨r, hr, hrW, hsmall⟩ := exists_uniformlySmall_radialBall A hW hA.continuousOn ha
  refine ⟨r, hr, hrW, ?_⟩
  intro P U
  let D : Set (E × ℝ) := {q | radialPoint a q.1 q.2 ∈ W}
  let B (q : E × ℝ) := matrixLeftMultiplication (radialCoefficient A a q.1 q.2)
  have hD : IsOpen D := radialCoefficient_domain_isOpen hW a
  have hSub : ball a r ×ˢ Icc (0 : ℝ) 1 ⊆ D :=
    fun q hq => hrW (radialPoint_mem_ball hr hq.1 hq.2)
  have hJoint : ContDiffOn ℝ ∞ B D :=
    matrixLeftMultiplication.contDiff.comp_contDiffOn (radialCoefficient_uncurry_contDiffOn A hA a)
  have hP : ContDiffOn ℝ ∞ P (ball a r) :=
    the_actual_compact_time_family_has_its_same_smooth_parameter E
      (Matrix2 →L[ℝ] Matrix2) (ball a r) D B P isOpen_ball hD hSub hJoint
      (fun _ hx t => radialOperatorPath_apply A hA.continuousOn a r hr hrW hx t)
  have hNorm (x : E) (hx : x ∈ ball a r) : ‖P x‖ ≤ 1 / 2 :=
    radialOperatorPath_norm_le A hA.continuousOn a r hr hrW hsmall hx
  have hStrict (x : E) (hx : x ∈ ball a r) : ‖P x‖ < 1 :=
    (hNorm x hx).trans_lt (by norm_num)
  have hCoefficients : ContDiffOn ℝ ∞ matrixVolterraSolution {B : MatrixCoefficientPath | ‖B‖ < 1} :=
    the_actual_small_volterra_solution_has_its_same_smooth_coefficient_path
  have hU : ContDiffOn ℝ ∞ U (ball a r) := hCoefficients.comp hP hStrict
  have hEval : ContDiff ℝ ∞ (fun u : MatrixTimePath => u (1 : I)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := MatrixTimePath) (F := Matrix2)
      (ContinuousMap.evalCLM ℝ (1 : I))
  refine ⟨hNorm, hP, hU, hEval.comp_contDiffOn hU,
    fun x hx => matrixVolterraSolution_initial (P x) (hStrict x hx), ?_, ?_⟩
  · exact fun _ hx t => radialVolterraSolution_mem_SU2 A hA.continuousOn a r hr hrW hsmall hsu hx t
  · exact fun _ hx _ ht => radialVolterraSolution_hasDerivWithinAt A hA.continuousOn a r hr hrW hsmall hx ht


end KnotHolonomy.ProofExecution20261113.OriginalSmoothMatrixTransportHasItsActualParametricTimePath
