import KnotHolonomy.ProofExecution20261113.S3ActualIncomingUnknotComplexCoordinate
import KnotHolonomy.ProofExecution20261113.S3OriginalIncomingMeridionalHessianSupply
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.ProofExecution20261113.S3ActualIncomingUnknotComplexCoordinate

namespace KnotHolonomy.ProofExecution20261113.OriginalIncomingUnknotComplementHasItsLiteralDiskAndPositiveCircle

universe u

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private def firstCoordinate (p : E4) : ℂ :=
  (p 0 : ℂ) + (p 1 : ℂ) * Complex.I

private def lastCoordinate (p : E4) : ℂ :=
  (p 2 : ℂ) + (p 3 : ℂ) * Complex.I

private def joinCoordinates (z w : ℂ) : E4 :=
  WithLp.toLp 2 ![z.re, z.im, w.re, w.im]

private theorem firstCoordinate_join (z w : ℂ) :
    firstCoordinate (joinCoordinates z w) = z := by
  change (z.re : ℂ) + (z.im : ℂ) * Complex.I = z
  exact Complex.re_add_im z

private theorem lastCoordinate_join (z w : ℂ) :
    lastCoordinate (joinCoordinates z w) = w := by
  change (w.re : ℂ) + (w.im : ℂ) * Complex.I = w
  exact Complex.re_add_im w

private theorem join_split (p : E4) :
    joinCoordinates (firstCoordinate p) (lastCoordinate p) = p := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change (firstCoordinate p).re = p 0
    simp [firstCoordinate]
  · change (firstCoordinate p).im = p 1
    simp [firstCoordinate]
  · change (lastCoordinate p).re = p 2
    simp [lastCoordinate]
  · change (lastCoordinate p).im = p 3
    simp [lastCoordinate]

private theorem split_norm_sq (p : E4) :
    ‖firstCoordinate p‖ ^ 2 + ‖lastCoordinate p‖ ^ 2 = ‖p‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    EuclideanSpace.real_norm_sq_eq]
  simp [Complex.normSq_apply, firstCoordinate, lastCoordinate, Fin.sum_univ_succ, pow_two]
  ring

private theorem continuous_firstCoordinate : Continuous firstCoordinate := by
  exact (Complex.continuous_ofReal.comp
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0)).add
    ((Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1)).mul continuous_const)

private theorem continuous_joinCoordinates :
    Continuous (fun zw : ℂ × ℂ => joinCoordinates zw.1 zw.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Complex.continuous_re.comp continuous_fst
  · exact Complex.continuous_im.comp continuous_fst
  · exact Complex.continuous_re.comp continuous_snd
  · exact Complex.continuous_im.comp continuous_snd

private theorem normalRead_circle (a : Circle) :
    normalComplexCLM (circleCoordinates a) = (a : ℂ) := by
  rw [KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.normalComplexCLM_coordinates,
    circleCoordinates_eq_re_im]
  change ((a : ℂ).re : ℂ) + ((a : ℂ).im : ℂ) * Complex.I = (a : ℂ)
  exact Complex.re_add_im (a : ℂ)

theorem the_original_incoming_complement_is_the_open_disk_times_its_actual_meridian_phase :
  let U : Representative := unknotRepresentative
  let D := ↥(Metric.ball (0 : ℂ) 1)
  let ζ := fun x : Complement U => (x.val.val 2 : ℂ) + (x.val.val 3 : ℂ) * Complex.I
  let z₁ := fun x : Complement U => (x.val.val 0 : ℂ) + (x.val.val 1 : ℂ) * Complex.I
  ∃ h : Complement U ≃ₜ D × Circle,
    (∀ x : Complement U, ζ x ≠ 0 ∧ ((h x).1 : ℂ) = z₁ x ∧
      ((h x).2 : ℂ) = ζ x / (‖ζ x‖ : ℂ)) ∧
    (∀ y : D × Circle, z₁ (h.symm y) = y.1.val ∧
      ζ (h.symm y) = (Real.sqrt (1 - ‖y.1.val‖ ^ 2) : ℂ) * y.2.val) ∧
    ∀ (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius U) (s : Circle),
      let m := positiveNormalMeridianLoop U r hr hrR s
      ∀ t : unitInterval, (h (m t)).2 = (h (m 0)).2 * Circle.exp (2 * Real.pi * (t : ℝ)) := by
  intro U D ζ z₁
  obtain ⟨hSmooth, hZero, _, hPhase, hTube, _⟩ :=
    the_original_round_incoming_unknot_has_the_positive_complex_normal_and_its_actual_tube_phase
  have hEmbed : Continuous (fun p : Complement U => p.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hz₁Cont : Continuous z₁ := continuous_firstCoordinate.comp hEmbed
  have hζCont : Continuous ζ := hSmooth.continuous.comp continuous_subtype_val
  have hZero' (p : S3) : lastCoordinate p.val = 0 ↔
      p ∈ Set.range (fun s : Circle => U s) := hZero p
  have hζ (p : Complement U) : ζ p ≠ 0 :=
    fun hz => point_not_mem_image p ((hZero' p.val).mp hz)
  have hSphere (p : Complement U) : ‖z₁ p‖ ^ 2 + ‖ζ p‖ ^ 2 = 1 := by
    change ‖firstCoordinate p.val.val‖ ^ 2 + ‖lastCoordinate p.val.val‖ ^ 2 = 1
    rw [split_norm_sq, norm_eq_of_mem_sphere p.val, one_pow]
  let ρ : D → ℝ := fun z => Real.sqrt (1 - ‖z.val‖ ^ 2)
  have hρ (z : D) : 0 < ρ z := by
    have hzBall : z.val ∈ Metric.ball (0 : ℂ) 1 := z.property
    rw [Metric.mem_ball, dist_zero_right] at hzBall
    exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg z.val])
  have hρsq (z : D) : ρ z ^ 2 = 1 - ‖z.val‖ ^ 2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp (hρ z)).le
  let F : Complement U → D × Circle := fun p =>
    (⟨z₁ p, by
      rw [Metric.mem_ball, dist_zero_right]
      nlinarith [hSphere p, norm_pos_iff.mpr (hζ p), norm_nonneg (z₁ p)]⟩,
     ⟨ζ p / (‖ζ p‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr (hζ p))])⟩)
  let w : D × Circle → ℂ := fun y => (ρ y.1 : ℂ) * y.2.val
  have hw (y : D × Circle) : ‖w y‖ = ρ y.1 := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ y.1).le, Circle.norm_coe, mul_one]
  let J : D × Circle → E4 := fun y => joinCoordinates y.1.val (w y)
  have hJ₁ (y : D × Circle) : firstCoordinate (J y) = y.1.val := firstCoordinate_join _ _
  have hJ₂ (y : D × Circle) : lastCoordinate (J y) = w y := lastCoordinate_join _ _
  let spherePoint : D × Circle → S3 := fun y => ⟨J y, mem_sphere_zero_iff_norm.mpr (by
    have hs := split_norm_sq (J y)
    rw [hJ₁, hJ₂, hw, hρsq] at hs
    nlinarith [norm_nonneg (J y)])⟩
  let G : D × Circle → Complement U := fun y => ⟨spherePoint y, by
    change spherePoint y ∉ Set.range (fun s : Circle => U s)
    rw [← hZero' (spherePoint y)]
    change lastCoordinate (J y) ≠ 0
    rw [hJ₂, ← norm_ne_zero_iff, hw]
    exact (hρ y.1).ne'⟩
  have hF₁ (p : Complement U) : (F p).1.val = z₁ p := rfl
  have hF₂ (p : Complement U) : (F p).2.val = ζ p / (‖ζ p‖ : ℂ) := rfl
  have hG₁ (y : D × Circle) : z₁ (G y) = y.1.val := hJ₁ y
  have hG₂ (y : D × Circle) : ζ (G y) = w y := hJ₂ y
  have hGF (p : Complement U) : G (F p) = p := by
    have hR : ρ (F p).1 = ‖ζ p‖ := by
      have hh := hρsq (F p).1
      rw [hF₁] at hh
      nlinarith [hSphere p, (hρ (F p).1).le, norm_nonneg (ζ p)]
    have hwF : w (F p) = ζ p := by
      change (ρ (F p).1 : ℂ) * (F p).2.val = _
      rw [hR, hF₂, mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
        (norm_ne_zero_iff.mpr (hζ p)))]
    apply Subtype.ext
    apply Subtype.ext
    change joinCoordinates (F p).1.val (w (F p)) = p.val.val
    rw [hF₁, hwF]
    exact join_split p.val.val
  have hFG (y : D × Circle) : F (G y) = y := by
    apply Prod.ext
    · exact Subtype.ext (hG₁ y)
    · apply Subtype.ext
      rw [hF₂, hG₂, hw]
      change (ρ y.1 : ℂ) * y.2.val / (ρ y.1 : ℂ) = y.2.val
      rw [mul_comm, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (hρ y.1).ne')]
  have hFcont : Continuous F :=
    (hz₁Cont.subtype_mk _).prodMk
      ((hζCont.div (Complex.continuous_ofReal.comp hζCont.norm)
        (fun p => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hζ p)))).subtype_mk _)
  have hDcont : Continuous (fun y : D × Circle => y.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hwCont : Continuous w := by
    apply (Complex.continuous_ofReal.comp
      ((continuous_const.sub (hDcont.norm.pow 2)).sqrt)).mul
    exact continuous_subtype_val.comp continuous_snd
  have hGcont : Continuous G :=
    ((continuous_joinCoordinates.comp (hDcont.prodMk hwCont)).subtype_mk _).subtype_mk _
  let h : Complement U ≃ₜ D × Circle :=
    { toFun := F
      invFun := G
      left_inv := hGF
      right_inv := hFG
      continuous_toFun := hFcont
      continuous_invFun := hGcont }
  refine ⟨h, fun p => ⟨hζ p, hF₁ p, hF₂ p⟩, fun y => ⟨hG₁ y, hG₂ y⟩, ?_⟩
  intro r hr hrR s m t
  let phase : Circle := ⟨lastCoordinate (KnotHolonomy.Family.KnotNormalFrame.unitNormal U s),
    mem_sphere_zero_iff_norm.mpr (hPhase s).1⟩
  have hMeridian (t' : unitInterval) :
      (F (m t')).2 = phase * Circle.exp (2 * Real.pi * (t' : ℝ)) := by
    let a : Circle := Circle.exp (2 * Real.pi * (t' : ℝ))
    let v := r • circleCoordinates a
    have hm : (m t' : S3) = tubeMap U (s, v) :=
      positiveNormalMeridianLoop_actual U r hr hrR s t'
    have hzVal : ζ (m t') = (scale v : ℂ) * (r : ℂ) * (phase : ℂ) * (a : ℂ) := by
      change lastCoordinate ((m t' : S3).val) = _
      rw [hm]
      have hz := (hTube s v).1
      change lastCoordinate (tubeMap U (s, v)).val =
        scale v • ((phase : ℂ) * normalComplexCLM v) at hz
      rw [hz, show normalComplexCLM v = (r : ℂ) * (a : ℂ) by
        dsimp only [v]
        rw [map_smul, normalRead_circle, Complex.real_smul],
        Complex.real_smul]
      ring
    have hn : ‖ζ (m t')‖ = scale v * r := by
      change ‖lastCoordinate ((m t' : S3).val)‖ = _
      rw [hm]
      have hn := (hTube s v).2
      change ‖lastCoordinate (tubeMap U (s, v)).val‖ = scale v * ‖v‖ at hn
      rw [hn, show ‖v‖ = r by
        dsimp only [v]
        rw [norm_smul, Real.norm_of_nonneg hr.le, circleCoordinates_norm, mul_one]]
    have hScale : ((scale v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos v).ne'
    have hRadius : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    apply Subtype.ext
    change (F (m t')).2.val = (phase * a).val
    rw [hF₂, hn, hzVal, Complex.ofReal_mul, Circle.coe_mul]
    field_simp [hScale, hRadius]
  change (F (m t)).2 = (F (m 0)).2 * Circle.exp (2 * Real.pi * (t : ℝ))
  rw [hMeridian t, hMeridian (0 : unitInterval)]
  simp

end KnotHolonomy.ProofExecution20261113.OriginalIncomingUnknotComplementHasItsLiteralDiskAndPositiveCircle

