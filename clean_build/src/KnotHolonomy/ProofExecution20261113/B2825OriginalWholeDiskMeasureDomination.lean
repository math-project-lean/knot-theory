import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyToriHaveTheirActualSheetJacobians
import KnotHolonomy.Dots.Development.SphereIntegration.FrameRegularity
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCoordinateL2

/-!
# Actual original full disk finite-sheet measure domination

No interior support hypothesis on the signed density and no assumption of a
globally smooth chart inverse across the disk boundary. Forward area formula
uses the actual derivative at every point of the closed compact carrier.
-/
noncomputable section
open Set Function Filter Topology MeasureTheory Manifold Bundle Matrix KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.FullContracts20261013.FloerPerturbations
open scoped Manifold ContDiff BigOperators Matrix ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.B2825OriginalWholeDiskMeasureDomination

private def jacDet (f : R3 → R3) (x : R3) : ℝ :=
  |(fderiv ℝ f x).toLinearMap.det|

private theorem extendOnCompact_measurable (f : R3 → R3) (S : Set R3)
    (hs : IsCompact S) (hf : ContinuousOn f S) :
    ∃ g : R3 → R3, Measurable g ∧ EqOn g f S := by
  let e : S → R3 := Subtype.val
  let u : S → R3 := fun x => f x.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe hs.measurableSet
  let g : R3 → R3 := e.extend u (fun _ => 0)
  refine ⟨g, he.measurable_extend hf.domRestrict.measurable measurable_const, ?_⟩
  intro x hx
  exact he.injective.extend_apply u (fun _ => 0) ⟨x,hx⟩

private theorem forward_one_compact_sheet_bound (f g : R3 → R3) (S : Set R3)
    (hS : IsCompact S) (hg : Measurable g) (hfg : EqOn g f S)
    (hF : ∀ x ∈ S, DifferentiableAt ℝ f x) (hInj : InjOn f S)
    (a : ℝ) (ha : 0 < a) (hDet : ∀ x ∈ S, a ≤ jacDet f x) :
    Measure.map g ((volume : Measure R3).restrict S) ≤
      ENNReal.ofReal (a⁻¹) • (volume : Measure R3).restrict (f '' S) := by
  let μ := (volume : Measure R3).restrict S
  let J := fun x => ENNReal.ofReal (jacDet f x)
  let b := ENNReal.ofReal (a⁻¹)
  have hp : ∀ᵐ x ∂μ, (1 : ℝ≥0∞) ≤ (b • J) x := (ae_restrict_mem hS.measurableSet).mono <| by
    intro x hx
    have he : (1 : ℝ) ≤ a⁻¹ * jacDet f x := by
      rw [← inv_mul_cancel₀ ha.ne']
      exact mul_le_mul_of_nonneg_left (hDet x hx) (inv_nonneg.mpr ha.le)
    change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (a⁻¹) * ENNReal.ofReal (jacDet f x)
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
    exact_mod_cast ENNReal.ofReal_le_ofReal he
  have hcomp : μ ≤ b • μ.withDensity J := calc
    μ = μ.withDensity (1 : R3 → ℝ≥0∞) := by rw [withDensity_one]
    _ ≤ μ.withDensity (b • J) := withDensity_mono hp
    _ = _ := withDensity_smul' _ _ ENNReal.ofReal_ne_top
  have harea : Measure.map f (μ.withDensity J) = (volume : Measure R3).restrict (f '' S) :=
    map_withDensity_abs_det_fderiv_eq_addHaar volume hS.measurableSet.nullMeasurableSet
      (fun x hx => (hF x hx).hasFDerivAt.hasFDerivWithinAt) hInj
  have hgEq : g =ᵐ[μ] f := (ae_restrict_mem hS.measurableSet).mono (fun _ hx => hfg hx)
  have hgEqJ : g =ᵐ[μ.withDensity J] f :=
    (withDensity_absolutelyContinuous μ J).ae_eq hgEq
  have hm : Measure.map g (b • μ.withDensity J) = b • Measure.map g (μ.withDensity J) :=
    Measure.map_smul b hg.aemeasurable
  have h := Measure.map_mono hcomp hg
  rw [hm, Measure.map_congr hgEqJ, harea] at h
  exact h

private theorem point_has_small_invertible_compact_patch (f : R3 → R3) (S : Set R3)
    (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x)
    (hi : ∀ x ∈ S, Function.Injective (fderiv ℝ f x)) (x : S) :
    ∃ (r a : ℝ), 0 < r ∧ 0 < a ∧
      InjOn f (S ∩ Metric.closedBall x.val r) ∧
      ∀ y ∈ S ∩ Metric.closedBall x.val r, a ≤ jacDet f y := by
  have hInj := hi x.val x.property
  have hSurj : Function.Surjective (fderiv ℝ f x.val) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (fderiv ℝ f x.val).toLinearMap)).mp hInj
  let L : R3 ≃L[ℝ] R3 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x.val)
    (LinearMap.ker_eq_bot.mpr hInj) (LinearMap.range_eq_top.mpr hSurj)
  have hDer : HasFDerivAt f (L : R3 →L[ℝ] R3) x.val := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact ((hf x.val x.property).differentiableAt (by simp)).hasFDerivAt
  have hN : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := (hf x.val x.property).toOpenPartialHomeomorph f hDer hN
  have hxe : x.val ∈ e.source := (hf x.val x.property).mem_toOpenPartialHomeomorph_source hDer hN
  have hdet : 0 < jacDet f x.val := by
    unfold jacDet
    have hEq : (fderiv ℝ f x.val).toLinearMap = L.toLinearEquiv.toLinearMap :=
      congrArg (fun f : R3 →L[ℝ] R3 => f.toLinearMap) hDer.fderiv
    rw [hEq]
    exact abs_pos.mpr L.toLinearEquiv.isUnit_det'.ne_zero
  let a := jacDet f x.val / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : ContinuousAt (jacDet f) x.val :=
    ((ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hf x.val x.property).continuousAt_fderiv (by simp)))).abs
  have hb : {y : R3 | a ≤ jacDet f y} ∈ 𝓝 x.val :=
    (continuousAt_const.eventually_lt hc (show a < jacDet f x.val from by dsimp [a]; linarith)).mono
      fun y hy => hy.le
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_source.mem_nhds hxe) hb)
  have hsub : S ∩ Metric.closedBall x.val (ε/2) ⊆ e.source ∩ {y | a ≤ jacDet f y} :=
    inter_subset_right.trans ((Metric.closedBall_subset_ball (by linarith)).trans he)
  exact ⟨ε/2,a,by positivity,ha,e.injOn.mono (hsub.trans inter_subset_left),
    fun y hy => (hsub hy).2⟩

theorem actual_compact_native_injective_differential_controls_forward_volume :
  ∀ (f : R3 → R3) (S : Set R3), IsCompact S →
      (∀ x ∈ S, ContDiffAt ℝ ∞ f x) →
      (∀ x ∈ S, Function.Injective (fderiv ℝ f x)) →
      ∃ C : ℝ, 0 ≤ C ∧ Measure.map f ((volume : Measure R3).restrict S) ≤
        ENNReal.ofReal C • (volume : Measure R3).restrict (f '' S) := by
  classical
  intro f S hs hf hi
  have hFs : ContinuousOn f S :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  obtain ⟨g,hg,hEq⟩ := extendOnCompact_measurable f S hs hFs
  choose r a hr ha hInj hdet using point_has_small_invertible_compact_patch f S hf hi
  let O (x : S) := Metric.ball x.val (r x)
  let C (x : S) := S ∩ Metric.closedBall x.val (r x)
  have hcov : S ⊆ ⋃ x : S, O x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨T,hT⟩ := hs.elim_finite_subcover O (fun _ => Metric.isOpen_ball) hcov
  have hcover : S ⊆ ⋃ x ∈ T, C x := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hT hx)
    obtain ⟨hjT,hxj⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hjT,hx,Metric.ball_subset_closedBall hxj⟩⟩
  have hCompact (j : S) : IsCompact (C j) :=
    hs.of_isClosed_subset (hs.isClosed.inter Metric.isClosed_closedBall) inter_subset_left
  have hp (j : S) : Measure.map g ((volume : Measure R3).restrict (C j)) ≤
      ENNReal.ofReal ((a j)⁻¹) • (volume : Measure R3).restrict (f '' S) :=
    (forward_one_compact_sheet_bound f g (C j) (hCompact j) hg (hEq.mono inter_subset_left)
      (fun x hx => (hf x hx.1).differentiableAt (by simp)) (hInj j) (a j) (ha j) (hdet j)).trans
      (by
        refine Measure.le_iff.mpr fun V hV => ?_
        simp only [Measure.smul_apply,smul_eq_mul]
        have hInc : f '' C j ⊆ f '' S := image_mono (inter_subset_left : C j ⊆ S)
        have hRestr : (volume : Measure R3).restrict (f '' C j) ≤
            (volume : Measure R3).restrict (f '' S) :=
          Measure.restrict_mono_set _ hInc
        have hh := Measure.le_iff.mp hRestr V hV
        gcongr)
  let M := ∑ j ∈ T, (a j)⁻¹
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => inv_nonneg.mpr (ha j).le
  refine ⟨M,hM,?_⟩
  refine Measure.le_iff.mpr fun V hV => ?_
  have hGeq : g =ᵐ[(volume : Measure R3).restrict S] f :=
    (ae_restrict_mem hs.measurableSet).mono (fun _ hx => hEq hx)
  rw [← Measure.map_congr hGeq, Measure.map_apply_of_aemeasurable hg.aemeasurable hV,
    Measure.restrict_apply' hs.measurableSet, Measure.smul_apply, smul_eq_mul]
  calc
    volume (g ⁻¹' V ∩ S) ≤ ∑ j ∈ T, volume (g ⁻¹' V ∩ C j) := by
      apply (measure_mono (t := ⋃ j ∈ T, g ⁻¹' V ∩ C j) ?_).trans (measure_biUnion_finset_le T _)
      intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover hx.2)
      obtain ⟨hjT,hxj⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hjT,hx.1,hxj⟩⟩
    _ ≤ ∑ j ∈ T, ENNReal.ofReal ((a j)⁻¹) * ((volume : Measure R3).restrict (f '' S)) V := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hh := Measure.le_iff.mp (hp j) V hV
      rw [Measure.map_apply_of_aemeasurable hg.aemeasurable hV, Measure.restrict_apply' (hCompact j).measurableSet,
        Measure.smul_apply,smul_eq_mul] at hh
      exact hh
    _ = ENNReal.ofReal M * ((volume : Measure R3).restrict (f '' S)) V := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => inv_nonneg.mpr (ha j).le)]

private theorem actual_holonomy_coordinate_derivative_injective
    (K : Representative) (P : IntrinsicGenerator K) (i : Fin P.arity)
    (L : (ℝ × ℂ) ≃L[ℝ] R3) (x : R3) (hx : ‖(L.symm x).2‖ ≤ 1) :
    let f := complementCoordinates K 1 ∘ P.tori.q i ∘ L.symm
    ContDiffAt ℝ ∞ f x ∧ Function.Injective (fderiv ℝ f x) := by
  intro f
  let ID := 𝓘(ℝ, ℝ × ℂ)
  let IR := 𝓘(ℝ, R3)
  let q := P.tori.q i
  let e := complementCoordinates K 1
  have hL : ContMDiff IR ID ∞ L.symm := L.symm.contDiff.contMDiff
  have hq : ContMDiffAt ID (𝓡 3) ∞ q (L.symm x) := P.tori.smooth_at i _ _ hx
  have he := (complementCoordinates_contMDiff K 1).contMDiffAt (x := q (L.symm x))
  have hqr : ContMDiffAt IR (𝓡 3) ∞ (q ∘ L.symm) x := hq.comp x hL.contMDiffAt
  have hf : ContMDiffAt IR IR ∞ f x := he.comp x hqr
  refine ⟨hf.contDiffAt,?_⟩
  have hLi : (mfderiv IR ID L.symm x).IsInvertible := by
    have hd : fderiv ℝ (⇑L.symm) x = L.symm.toContinuousLinearMap :=
      L.symm.toContinuousLinearMap.fderiv
    rw [mfderiv_eq_fderiv, hd]
    simp only [ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv,
      ContinuousLinearMap.isInvertible_equiv]
  obtain ⟨A,hA⟩ := complementCoordinates_mfderiv_isInvertible K 1 (q (L.symm x))
  obtain ⟨T,hT⟩ := hLi
  have hn : Function.Injective (mfderiv IR IR f x) := by
    change Function.Injective (mfderiv IR IR (e ∘ (q ∘ L.symm)) x)
    rw [mfderiv_comp x (he.mdifferentiableAt (by simp)) (hqr.mdifferentiableAt (by simp)),
      mfderiv_comp x (hq.mdifferentiableAt (by simp)) (hL.mdifferentiableAt (by simp))]
    simp only [Function.comp_apply]
    rw [← hA, ← hT]
    exact A.injective.comp ((P.tori.immersion i _ _ hx).comp T.injective)
  intro u v huv
  let T₀ := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  apply T₀.symm.injective
  apply hn
  rw [mfderiv_eq_fderiv]
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm
      ((fderiv ℝ f x) (T₀ (T₀.symm u))) =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm
      ((fderiv ℝ f x) (T₀ (T₀.symm v)))
  simp only [ContinuousLinearEquiv.apply_symm_apply, huv]

theorem each_original_full_disk_holonomy_tube_has_actual_physical_volume_domination :
  ∀ (K : Representative) (P : IntrinsicGenerator K) (ν : ℝ), ν ≠ 0 →
      ∀ (i : Fin P.arity),
        let Q : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
        let q := P.tori.q i
        ∃ C : ℝ, 0 ≤ C ∧
          AEMeasurable q ((volume : Measure (ℝ × ℂ)).restrict Q) ∧
          Measure.map q ((volume : Measure (ℝ × ℂ)).restrict Q) ≤
            ENNReal.ofReal C • patchedConeMeasure K ν := by
  classical
  intro K P ν hν i Q q
  obtain ⟨L,_,_,hL,_⟩ :=
    OriginalBoundaryHolonomyToriHaveTheirActualSheetJacobians.the_same_original_boundary_holonomy_tori_have_their_actual_sheet_jacobians
  let S := L '' Q
  let e := complementCoordinates K 1
  let f := e ∘ q ∘ L.symm
  let μ := (volume : Measure (ℝ × ℂ)).restrict Q
  let phys := patchedConeMeasure K ν
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hS : IsCompact S := hQ.image L.continuous
  have hD (a : ℝ × ℂ) (ha : a ∈ Q) : ‖a.2‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using ha.2
  have hqC : ContinuousOn q Q :=
    fun y hy => (P.tori.smooth_at i _ _ (hD y hy)).continuousAt.continuousWithinAt
  have hqm : AEMeasurable q μ := hqC.aemeasurable hQ.measurableSet
  have hFS (x : R3) (hx : x ∈ S) :
      ContDiffAt ℝ ∞ f x ∧ Function.Injective (fderiv ℝ f x) := by
    obtain ⟨z,hz,rfl⟩ := hx
    exact actual_holonomy_coordinate_derivative_injective K P i L (L z) (by
      rw [L.symm_apply_apply]
      exact hD z hz)
  obtain ⟨C,hC,hMap⟩ := actual_compact_native_injective_differential_controls_forward_volume f S hS
    (fun y hy => (hFS y hy).1) (fun y hy => (hFS y hy).2)
  have hf : ContinuousOn f S := fun x hx => (hFS x hx).1.continuousAt.continuousWithinAt
  have hV : IsCompact (f '' S) := hS.image_of_continuousOn hf
  have hVO : f '' S ⊆ complementCoordinateOpen K 1 := by
    rintro _ ⟨x,_,rfl⟩
    exact complementCoordinates_mem K 1 _
  obtain ⟨B,hB,hPhys,_⟩ := nativeCoordinateMeasure_compact_bounds_exists K hν 1 hV hVO
  have hLm : Measure.map L μ = (volume : Measure R3).restrict S := by
    have hLmp := (hL.restrict_preimage_emb L.toHomeomorph.measurableEmbedding S).map_eq
    simpa only [S,L.injective.preimage_image] using hLmp
  have eEmb : MeasurableEmbedding e := complementCoordinates_measurableEmbedding K 1
  have hfμ : AEMeasurable f (Measure.map L μ) := hLm.symm ▸ hf.aemeasurable hS.measurableSet
  have hqmap : Measure.map e (Measure.map q μ) = Measure.map f ((volume : Measure R3).restrict S) := by
    have hComp : e ∘ q = f ∘ L := by
      funext z
      change e (q z) = e (q (L.symm (L z)))
      rw [L.symm_apply_apply]
    rw [AEMeasurable.map_map_of_aemeasurable eEmb.measurable.aemeasurable hqm,hComp,
      ← AEMeasurable.map_map_of_aemeasurable hfμ L.continuous.measurable.aemeasurable,hLm]
  refine ⟨C*B,mul_nonneg hC (zero_le_one.trans hB),hqm,?_⟩
  have hBmap : nativeCoordinateMeasure K ν 1 = Measure.map e phys :=
    (nativeCoordinates_measurePreserving K ν 1).map_eq.symm
  apply Measure.le_iff.mpr
  intro V hVm
  have heV : MeasurableSet (e '' V) := eEmb.measurableSet_image.mpr hVm
  have hBig := Measure.le_iff.mp hMap (e '' V) heV
  have hSmall := Measure.le_iff.mp hPhys (e '' V) heV
  rw [Measure.smul_apply, smul_eq_mul] at hBig hSmall
  have hLeft : Measure.map f ((volume : Measure R3).restrict S) (e '' V) = Measure.map q μ V := by
    rw [← hqmap,eEmb.map_apply,eEmb.injective.preimage_image]
  have hRight : nativeCoordinateMeasure K ν 1 (e '' V) = phys V := by
    rw [hBmap,eEmb.map_apply,eEmb.injective.preimage_image]
  rw [hLeft] at hBig
  rw [hRight] at hSmall
  rw [Measure.smul_apply,smul_eq_mul, ENNReal.ofReal_mul hC]
  calc
    _ ≤ ENNReal.ofReal C * ((volume : Measure R3).restrict (f '' S)) (e '' V) := hBig
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal B * phys V) := by gcongr
    _ = _ := by rw [mul_assoc]

end KnotHolonomy.ProofExecution20261113.B2825OriginalWholeDiskMeasureDomination
