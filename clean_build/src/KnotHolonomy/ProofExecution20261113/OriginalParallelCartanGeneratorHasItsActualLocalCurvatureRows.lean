import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

noncomputable section
open Set Bundle Manifold ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalParallelCartanGeneratorHasItsActualLocalCurvatureRows

universe u

def ExpectedOriginalParallelCartanGeneratorHasItsActualLocalCurvatureRows : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
      (J : ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] E.Fiber q)
      (B : ASDClosedGraph.TwoForm E)
      (b : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (fun q => J q (s q))) →
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ∀ q v, A.val.val (fun p => J p (s p)) q v = J q (A.val.val s q v)) →
      ASDClosedGraph.CurvatureRepresents E A.val.val B →
      (∀ q v,
        b q v = -(LinearMap.trace ℂ (E.Fiber q)
          ((J q).comp (ASDAdjoint.AdjointFiber.toEnd _ (B q v))).toLinearMap).re / 2) →
      ∀ a : ASDGeometry.Complement G,
        let c := extChartAt (𝓡 4) a
        let φ := c.symm
        let W := fun z : Model 4 => HermitianLocalUnitaryFrame.localUnitaryFrame E a.val (φ z).val
        let D := fun z : Model 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z
        ∃ (U : Set (Model 4)) (Γ : Model 4 → Model 4 →L[ℝ] ASDAdjoint.EndModel)
          (Jc : Model 4 → ASDAdjoint.EndModel),
          IsOpen U ∧ c a ∈ U ∧ U ⊆ c.target ∧
          (∀ z ∈ U, (D z).IsInvertible) ∧
          ContDiffOn ℝ ∞ Γ U ∧ ContDiffOn ℝ ∞ Jc U ∧
          (∀ z ∈ U, ∀ e : SU2Model, Jc z e = W z (J (φ z) ((W z).symm e))) ∧
          (∀ z ∈ U, ∀ v, fderiv ℝ Jc z v + Γ z v * Jc z - Jc z * Γ z v = 0) ∧
          (∀ z ∈ U, ∀ v (s : ASDAdjoint.OriginalSection E),
            ASDAdjoint.SmoothOriginalSection E s →
            W z (A.val.val s (φ z) (D z v)) =
              fderiv ℝ (fun y => W y (s (φ y))) z v + Γ z v (W z (s (φ z)))) ∧
          (∀ z ∈ U, ∀ v w (e : SU2Model),
            let F := fun (x v' w' : Model 4) =>
              (fderiv ℝ Γ x v') w' - (fderiv ℝ Γ x w') v' +
                Γ x v' * Γ x w' - Γ x w' * Γ x v'
            W z (ASDAdjoint.AdjointFiber.toEnd _ (B (φ z) ![D z v,D z w]) ((W z).symm e)) =
              F z v w e ∧
            b (φ z) ![D z v,D z w] =
              -(LinearMap.trace ℂ SU2Model ((Jc z) * F z v w).toLinearMap).re / 2)


open scoped Bundle

open private originalFiberSmooth frameSet frameSet_self frameSet_open actualFrame
  frameColumn frameColumn_smoothOn frameForward_smoothAt operatorFromColumns operatorFromColumns_basis
  smoothOriginalSection_surjective_at
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

open private referenceFrameCoefficient referenceFrameRealCoefficient reference_frame_coefficients_smooth
  reference_native_connection_in_frame frameRead coordinateConnection smooth_test_through globalize_section_germ
  frameReferenceTwoForm frameReferenceTwoForm_represents_at frameComplexCartan_is_adjoint
  modelFrameTwoForm modelFrameTwoForm_apply modelAdjointRecover_realEnd
  complexCartanCoefficient coordinateCurvature restrict_complex_cartan_coefficient
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

set_option maxHeartbeats 2200000 in
/-- The original parallel generator, connection, and curvature in the same
centred inverse chart and the actual local unitary frame. -/
theorem the_original_parallel_cartan_generator_has_its_actual_local_curvature_rows :
    ExpectedOriginalParallelCartanGeneratorHasItsActualLocalCurvatureRows.{u} := by
  unfold ExpectedOriginalParallelCartanGeneratorHasItsActualLocalCurvatureRows
  intro K disk nu omega S G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := originalFiberSmooth E
  intro A J B b hJSmooth hJParallel hB hb a
  let c := extChartAt (𝓡 4) a
  let φ := c.symm
  let W := fun z : Model 4 => actualFrame E a (φ z)
  let D := fun z : Model 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z
  let U := c.target ∩ φ ⁻¹' frameSet E a
  let Γ := referenceFrameCoefficient E A a φ
  let F := complexCartanCoefficient Γ
  let Jc : Model 4 → ASDAdjoint.EndModel := fun z =>
    (W z).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((J (φ z)).comp (W z).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hc : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ φ c.target := contMDiffOn_extChartAt_symm a
  have hU : IsOpen U :=
    hc.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_target a) (frameSet_open E a)
  have hCenter : φ (c a) = a := extChartAt_to_inv a
  have hFrameCenter : φ (c a) ∈ frameSet E a := by
    rw [hCenter]
    exact frameSet_self E a
  have hCenterMem : c a ∈ U := ⟨mem_extChartAt_target a, hFrameCenter⟩
  have hφ : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ φ U := hc.mono inter_subset_left
  have hInto : MapsTo φ U (frameSet E a) := inter_subset_right
  have hInv (z : Model 4) (hz : z ∈ U) : (D z).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) (x := a) hz.1
    simpa only [D, φ, c, ModelWithCorners.range_eq_univ, mfderivWithin_univ] using h
  have hΓ : ContDiffOn ℝ ∞ Γ U := reference_frame_coefficients_smooth E A a φ U hU hφ hInto
  have hJRead (z : Model 4) (e : SU2Model) :
      Jc z e = W z (J (φ z) ((W z).symm e)) := rfl
  have hColumns :
      ContDiffOn ℝ ∞ (fun z i => W z (J (φ z) (frameColumn E a i (φ z)))) U := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    rw [← contMDiffAt_iff_contDiffAt]
    apply contMDiffAt_pi_space.mpr
    intro i
    obtain ⟨s, hs, hGerm⟩ :=
      globalize_section_germ (frameSet E a) (frameSet_open E a) (frameColumn E a i)
        (frameColumn_smoothOn E a i) (φ z) (hInto hz)
    have hJσ : ASDAdjoint.SmoothOriginalSection E (fun x => J x (s x)) := hJSmooth s hs
    have hSmoothCol : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, J x (frameColumn E a i x)⟩ : TotalSpace SU2Model E.Fiber)) (φ z) := by
      apply (hJσ (φ z)).congr_of_eventuallyEq
      filter_upwards [hGerm] with x hx
      rw [hx]
    have hRead := frameForward_smoothAt E a (φ z) (hInto hz) _ ∞ le_rfl hSmoothCol
    exact hRead.comp z ((hφ z hz).contMDiffAt (hU.mem_nhds hz))
  have hSmoothJ : ContDiffOn ℝ ∞ Jc U := by
    have hLinear := operatorFromColumns.contDiff.comp_contDiffOn hColumns
    apply hLinear.congr
    intro z _
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
    intro i
    exact ((operatorFromColumns_basis (fun j => W z (J (φ z) (frameColumn E a j (φ z)))) i)).symm
  have hConnection (z : Model 4) (hz : z ∈ U) (v : Model 4)
      (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s) :
      W z (A.val.val s (φ z) (D z v)) =
        fderiv ℝ (fun y => W y (s (φ y))) z v + Γ z v (W z (s (φ z))) := by
    obtain ⟨V, _, hV⟩ := smooth_test_through (F := Model 4)
      (E := TangentSpace (𝓡 4)) (φ z) (D z v)
    have h := reference_native_connection_in_frame E A a φ z (hInto hz)
      (((hφ z hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))
      (hInv z hz) V s hs.contMDiffOn
    have hPull : _root_.VectorField.mpullback 𝓘(ℝ, Model 4) (𝓡 4) φ V z = v := by
      change (D z).inverse (V (φ z)) = v
      rw [hV, (hInv z hz).inverse_apply_self]
    unfold coordinateConnection at h
    rw [hV, hPull] at h
    exact h
  have hParallel (z : Model 4) (hz : z ∈ U) (v : Model 4) :
      fderiv ℝ Jc z v + Γ z v * Jc z - Jc z * Γ z v = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
    intro i
    let e := EuclideanSpace.basisFun (Fin 2) ℂ i
    obtain ⟨s, hs, hGerm⟩ :=
      globalize_section_germ (frameSet E a) (frameSet_open E a) (frameColumn E a i)
        (frameColumn_smoothOn E a i) (φ z) (hInto hz)
    have hφAt := (hφ z hz).contMDiffAt (hU.mem_nhds hz)
    have hReadGerm : (fun y => W y (s (φ y))) =ᶠ[𝓝 z] fun _ => e := by
      filter_upwards [hφAt.continuousAt.tendsto.eventually hGerm] with y hy
      rw [hy]
      exact (W y).apply_symm_apply e
    have hReadAt : W z (s (φ z)) = e := hReadGerm.self_of_nhds
    have hReadD : fderiv ℝ (fun y => W y (s (φ y))) z v = 0 := by
      rw [hReadGerm.fderiv_eq]
      simp
    have hJGerm : (fun y => W y (J (φ y) (s (φ y)))) =ᶠ[𝓝 z] fun y => Jc y e := by
      filter_upwards [hReadGerm] with y hy
      rw [hJRead, ← hy, (W y).symm_apply_apply]
    have hJAt : W z (J (φ z) (s (φ z))) = Jc z e := hJGerm.self_of_nhds
    have hJD : fderiv ℝ (fun y => W y (J (φ y) (s (φ y)))) z v = (fderiv ℝ Jc z v) e := by
      rw [hJGerm.fderiv_eq]
      let L := (ContinuousLinearMap.apply ℂ SU2Model e).restrictScalars ℝ
      have hdiff := ((hSmoothJ z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      have h := (L.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
      exact congrArg (fun T : Model 4 →L[ℝ] SU2Model => T v) h
    have hsConn := hConnection z hz v s hs
    rw [hReadD, hReadAt, zero_add] at hsConn
    have hJsConn := hConnection z hz v (fun p => J p (s p)) (hJSmooth s hs)
    rw [hJD, hJAt] at hJsConn
    have hExact : W z (A.val.val (fun p => J p (s p)) (φ z) (D z v)) =
        Jc z (W z (A.val.val s (φ z) (D z v))) := by
      rw [hJParallel s hs (φ z) (D z v), hJRead, (W z).symm_apply_apply]
    change (fderiv ℝ Jc z v) e + Γ z v (Jc z e) - Jc z (Γ z v e) = 0
    exact sub_eq_zero.mpr (hJsConn.symm.trans (hExact.trans (congrArg (Jc z) hsConn)))
  have hCurvature (z : Model 4) (hz : z ∈ U) (v w : Model 4) :
      ∀ e : SU2Model,
        W z (ASDAdjoint.AdjointFiber.toEnd _ (B (φ z) ![D z v,D z w]) ((W z).symm e)) =
          F z v w e := by
    obtain ⟨V, hV, hVq⟩ := smooth_test_through (F := Model 4)
      (E := TangentSpace (𝓡 4)) (φ z) (D z v)
    obtain ⟨Y, hY, hYq⟩ := smooth_test_through (F := Model 4)
      (E := TangentSpace (𝓡 4)) (φ z) (D z w)
    have hNative : B (φ z) ![D z v,D z w] = frameReferenceTwoForm E A a φ z ![D z v,D z w] := by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro ξ
      obtain ⟨s, hs, hsq⟩ := smoothOriginalSection_surjective_at E (φ z) ξ
      have h₁ := hB V Y s hV hY hs (φ z)
      have h₂ := frameReferenceTwoForm_represents_at E A a φ U hU hφ hInto hInv
        z hz V Y s hV hY hs
      simpa only [hVq, hYq, hsq, ASDAdjoint.AdjointFiber.toEnd] using h₁.symm.trans h₂
    let C : ASDAdjoint.AdjointModel :=
      ⟨F z v w, frameComplexCartan_is_adjoint E A a φ U hU hφ hInto z hz v w⟩
    have hΓDiff := ((hΓ z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hC : coordinateCurvature (referenceFrameRealCoefficient E A a φ) z v w =
        ASDAdjoint.AdjointFiber.realEndInclusion SU2Model C :=
      (restrict_complex_cartan_coefficient Γ z v w hΓDiff).symm
    have hForm :
        frameReferenceTwoForm E A a φ z ![D z v,D z w] =
          (AdjointUnitaryConjugation.adjointConjugation E (φ z) (W z)).symm C := by
      unfold frameReferenceTwoForm
      rw [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      change (AdjointUnitaryConjugation.adjointConjugation E (φ z) (W z)).symm
        (modelFrameTwoForm (referenceFrameRealCoefficient E A a φ) z
          ![(D z).inverse (D z v),(D z).inverse (D z w)]) = _
      rw [(hInv z hz).inverse_apply_self v, (hInv z hz).inverse_apply_self w,
        modelFrameTwoForm_apply, hC, modelAdjointRecover_realEnd]
    intro e
    rw [hNative, hForm]
    have hConj := congrFun (AdjointUnitaryConjugation.adjointConjugation_symm_full_value E (φ z) (W z)) C
    rw [hConj]
    change W z ((W z).symm ((F z v w) (W z ((W z).symm e)))) = _
    simp only [LinearIsometryEquiv.apply_symm_apply]
  refine ⟨U, Γ, Jc, hU, hCenterMem, inter_subset_left, hInv, hΓ, hSmoothJ,
    fun z _ => hJRead z, hParallel, hConnection, ?_⟩
  intro z hz v w e
  refine ⟨hCurvature z hz v w e, ?_⟩
  let T := ASDAdjoint.AdjointFiber.toEnd _ (B (φ z) ![D z v,D z w])
  let L := (W z).toLinearEquiv
  have hConj : L.conj ((J (φ z)).comp T).toLinearMap =
      (Jc z * F z v w).toLinearMap := by
    apply LinearMap.ext
    intro e'
    change W z (J (φ z) (T ((W z).symm e'))) = Jc z (F z v w e')
    rw [← hCurvature z hz v w e', hJRead, (W z).symm_apply_apply]
  have hTrace := LinearMap.trace_conj' ((J (φ z)).comp T).toLinearMap L
  rw [hConj] at hTrace
  exact (hb (φ z) ![D z v,D z w]).trans (congrArg (fun r : ℂ => -r.re / 2) hTrace.symm)


end KnotHolonomy.ProofExecution20261113.OriginalParallelCartanGeneratorHasItsActualLocalCurvatureRows
