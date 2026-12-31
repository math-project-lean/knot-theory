import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherTensorDeckReconstruction
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisTranslation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
open OriginalASDRegularSourcePRO002HigherTensorDeckReconstruction
open OriginalASDRegularSourcePRO002HigherFullAxisTranslation
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisCenteredNativeClosure
universe u

/-- Centered weak jets return through their same translated compact smooth
approximants before descent into the original native closure. The actual
center is fixed by the actual deck action; only the translated ball is
required to lie in the original chart. The native core supplier remains
explicit and may only be supplied independently of the first parametrix. -/
theorem same_actual_centered_full_axis_jets_return_to_the_original_native_closure
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (p k r : ℕ),
      let C := S.atlas.charts s
      let V := Model 4
      let U := ASDGeometry.uniformizingSource S.completion nu C.chart
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      let Ar := EuclideanSpace ℝ (Fin r)
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k
      ∀ (coord : Fc ≃L[ℝ] A) (e : A ≃ₗᵢ[ℝ] Ar)
        (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (Ar ≃ₗᵢ[ℝ] Ar))) [Fintype Gamma]
        (center : V),
        (∀ h : Gamma, h.val.1 center = center) →
        (∀ j : ℤ, ∃ (h : Gamma)
          (rho : ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel),
          (∀ z, h.val.1 z = ASDAdjoint.deckCoordinates nu j z) ∧
          (∀ a, rho a = C.isotropy j a) ∧
          ∀ T : Fc, h.val.2 (e (coord T)) = e (coord
            (rho.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
              (T.compContinuousLinearMap (fun _ =>
                h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap))))) →
        (∀ Q : Set V, IsCompact Q → Q ⊆ U →
          (∀ (j : ℤ) (z : V), z ∈ Q → ASDAdjoint.deckCoordinates nu j z ∈ Q) →
          ∃ N : ENNReal, N ≠ ⊤ ∧
            ∀ theta : V → Fc, ContDiff ℝ ∞ theta → tsupport theta ⊆ Q →
              (∀ (j : ℤ) (z : V) (v : Fin p → V),
                theta (ASDAdjoint.deckCoordinates nu j z)
                  (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
                    C.isotropy j (theta z v)) →
              ∃ a : Core, a.val.val = actualOriginalCoverTensorDescend S hGeom s p theta ∧
                ∀ l : Fin (k+1),
                  eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
                    S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
                    (fun _ => 1) a.val.val l.val) 2 S.measure ≤
                    N * ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4,
                      eLpNorm (axisOrdered (List.ofFn a) (coord ∘ theta)) 2
                        ((volume : Measure V).restrict Q)) →
        ∀ (radius : ℝ), 0 < radius →
          Metric.closedBall 0 radius ⊆
            {z : V | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
          (fun z : V => center+z) '' Metric.ball 0 radius ⊆ U →
        ∀ (Q : Set V), IsCompact Q → Q ⊆ Metric.ball 0 radius →
          (∀ h : Gamma, MapsTo (h.val.1 : V → V) Q Q) →
        let flat := (volume : Measure V).restrict (Metric.ball 0 radius)
        let originalQ := (fun z : V => center+z) '' Q
        let nativeRho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s)
        let coverQ := (Measure.comap (Subtype.val : Z → V)
          ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (nativeRho z)))).restrict
            (Subtype.val ⁻¹' originalQ)
        ∀ jets : List (Fin 4) → Lp Ar 2 flat,
          (∀ h : Gamma, (fun z => h.val.2 (jets [] (h.val.1.symm z))) =ᵐ[flat]
            fun z => jets [] z) →
          OrderedWeakJets (Metric.ball 0 radius) k jets →
          ∃ (Kc : Set V) (theta : ℕ → V → Fc),
            IsCompact Kc ∧ Kc ⊆ U ∧
            (∀ n, ContDiff ℝ ∞ (theta n) ∧ tsupport (theta n) ⊆ Kc) ∧
            (∀ (n : ℕ) (j : ℤ) (z : V) (v : Fin p → V),
              theta n (ASDAdjoint.deckCoordinates nu j z)
                (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
                  C.isotropy j (theta n z v)) ∧
            ∃ a : ℕ → Core,
              (∀ n, (a n).val.val = actualOriginalCoverTensorDescend S hGeom s p (theta n)) ∧
              ∃ x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
                S.measure S.reference.val.val S.nativeAdjoint p k,
                Tendsto (fun n => ASDDomains.ofCore S.bundle S.adjoint S.atlas
                  S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k (a n))
                  atTop (𝓝 x) ∧
                ((fun z : Z => (x : ASDDomains.JetSpace S.measure p k) 0 (pc z))
                  =ᵐ[coverQ] fun z => CFCMetricReadout.originalTensorReadout
                    ASDAdjoint.AdjointModel S.metricData.metric (pc z)
                    ASDDomains.coefficientBasis
                    (actualOriginalCoverTensorReturnAt S hGeom s z p
                      (coord.symm (e.symm (jets [] (z.val-center)))))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s p k r C V U Fc A Ar Z pc Core coord e Gamma _ center hFix hCoding hNative
    radius hradius hBox hBallU Q hQ hQB hQInv flat originalQ nativeRho coverQ jets hEquiv hWeak
  letI : NormedAddCommGroup Fc := ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedSpace ℝ Fc := ContinuousMultilinearMap.normedSpace
  obtain ⟨K0,thetaA,limitA,approxA,localPhys,approxPhys,
    hK0,hK0B,hK0Inv,hThetaA,hWordsA⟩ :=
    same_given_inverse_coordinates_return_full_axis_smooth_approximants r
      e.toContinuousLinearEquiv Gamma radius hradius hBox Q hQ hQB hQInv
      (fun _ => 1) continuousOn_const (fun _ _ => zero_lt_one) (fun _ _ _ => rfl)
      k jets hEquiv hWeak
  let theta0 : ℕ → V → Fc := fun n => coord.symm ∘ thetaA n
  let theta : ℕ → V → Fc := fun n z => theta0 n (z-center)
  let Kc := (fun z : V => center+z) '' K0
  let shiftedSet := (fun z : V => z-center) ⁻¹' Metric.ball 0 radius
  let shifted := (volume : Measure V).restrict shiftedSet
  have hTheta0 (n : ℕ) : ContDiff ℝ ∞ (theta0 n) := by
    change ContDiff ℝ ∞ (coord.symm ∘ thetaA n)
    exact (ContinuousLinearEquiv.contDiff coord.symm).comp (hThetaA n).1
  have hSupport0 (n : ℕ) : tsupport (theta0 n) ⊆ K0 :=
    (tsupport_comp_subset (map_zero coord.symm) (thetaA n)).trans (hThetaA n).2.2.1
  have hTheta (n : ℕ) : ContDiff ℝ ∞ (theta n) ∧ tsupport (theta n) ⊆ Kc := by
    obtain ⟨hs,hc,ht⟩ := same_translation_returns_the_actual_smooth_compact_support
      center K0 hK0 (theta0 n) (hTheta0 n) (hSupport0 n)
    exact ⟨hs,ht⟩
  have hKc : IsCompact Kc := hK0.image (continuous_const.add continuous_id)
  have hKcU : Kc ⊆ U := (Set.image_mono hK0B).trans hBallU
  have hShiftImage (L : Set V) (hLB : L ⊆ Metric.ball 0 radius) :
      (fun z : V => center+z) '' L ⊆ shiftedSet := by
    rintro z ⟨w,hw,rfl⟩
    change center+w-center ∈ Metric.ball 0 radius
    simpa using hLB hw
  have hShiftK : Kc ⊆ shiftedSet := hShiftImage K0 hK0B
  have hShiftQ : originalQ ⊆ shiftedSet := hShiftImage Q hQB
  have hTranslatedInv (L : Set V)
      (hL : ∀ h : Gamma, MapsTo (h.val.1 : V → V) L L) :
      ∀ (j : ℤ) (z : V), z ∈ (fun z : V => center+z) '' L →
        ASDAdjoint.deckCoordinates nu j z ∈ (fun z : V => center+z) '' L := by
    intro j z hz
    obtain ⟨w,hw,rfl⟩ := hz
    obtain ⟨h,rho,hD,hRho,hAction⟩ := hCoding j
    refine ⟨h.val.1 w,hL h hw,?_⟩
    rw [← hD,map_add,hFix]
  have hDeck (n : ℕ) (j : ℤ) (z : V) (v : Fin p → V) :
      theta n (ASDAdjoint.deckCoordinates nu j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
          C.isotropy j (theta n z v) := by
    obtain ⟨h,rho,hD,hRho,hAction⟩ := hCoding j
    have hCenterDeck (z : V) (v : Fin p → V) :
        theta0 n (h.val.1 z) (fun o => h.val.1 (v o)) = rho (theta0 n z v) := by
      have he := same_inverse_tensor_coordinates_restore_literal_covariant_equivariance
        coord e h.val.1 rho h.val.2 hAction (fun z => e (thetaA n z))
        (fun z => (hThetaA n).2.2.2 h z) z v
      simpa only [theta0,Function.comp_apply,e.symm_apply_apply] using he
    have he := same_translation_keeps_the_actual_covariant_deck_law
      p center h.val.1 rho (hFix h) (theta0 n) hCenterDeck z v
    have hDeriv := same_literal_linear_deck_function_has_its_actual_source_derivative
      h.val.1 (ASDAdjoint.deckCoordinates nu j) hD
    have hArgs : (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z (v o)) =
        (fun o => h.val.1 (v o)) := funext (fun o => hDeriv z (v o))
    rw [hArgs,← hD z]
    simpa only [theta,hRho] using he
  have hCoord (n : ℕ) : coord ∘ theta n = fun z => thetaA n (z-center) := by
    funext z
    exact coord.apply_symm_apply (thetaA n (z-center))
  have hReadA (word : List (Fin 4)) (hw : word.length ≤ k) (n : ℕ) :
      (fun z => approxA word n z) =ᵐ[flat] axisOrdered word (thetaA n) :=
    (hWordsA word hw).2.2.1 n
  have hLimA (word : List (Fin 4)) (hw : word.length ≤ k) :
      Tendsto (approxA word) atTop (𝓝 (limitA word)) := (hWordsA word hw).2.2.2.1
  obtain ⟨limitJets,approx,hOut,hWords⟩ :=
    same_translation_returns_the_same_ordered_L2_approximants_and_limits
      center (Metric.ball 0 radius) measurableSet_ball k thetaA limitA approxA hReadA hLimA
  have hRead (word : List (Fin 4)) (hw : word.length ≤ k) (n : ℕ) :
      (fun z => approx word n z) =ᵐ[shifted] axisOrdered word (coord ∘ theta n) := by
    rw [hCoord]
    exact (hWords word hw).1 n
  have hLim (word : List (Fin 4)) (hw : word.length ≤ k) :
      Tendsto (approx word) atTop (𝓝 (limitJets word)) := (hWords word hw).2
  obtain ⟨limitK,approxK,hLiteralK,hWordsK⟩ :=
    same_actual_smooth_approximants_restrict_to_their_native_support
      shiftedSet Kc hShiftK k (fun n => coord ∘ theta n)
      limitJets approx hRead hLim
  obtain ⟨N,hN,hCores⟩ := hNative Kc hKc hKcU (hTranslatedInv K0 hK0Inv)
  obtain ⟨a,hSame,x,hx,hNorm⟩ :=
    same_uniform_actual_core_bounds_close_full_axis_coordinate_approximations
      S hGeom s p k Kc coord N hN hCores theta (fun n => (hTheta n).1)
      (fun n => (hTheta n).2) hDeck approxK limitK
      (fun word hw => (hWordsK word hw).1) (fun word hw => (hWordsK word hw).2)
  have hOriginalQ : IsCompact originalQ := hQ.image (continuous_const.add continuous_id)
  have hOriginalQU : originalQ ⊆ U := (Set.image_mono hQB).trans hBallU
  have hQSat := same_actual_deck_invariant_cover_support_is_saturated S s originalQ
    hOriginalQU (hTranslatedInv Q hQInv)
  obtain ⟨hMeasure,hCover,hSubQ⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s originalQ hOriginalQ hOriginalQU hQSat
  have hSub : Measure.QuasiMeasurePreserving (Subtype.val : Z → V) coverQ shifted :=
    hSubQ.mono_right (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono hShiftQ le_rfl))
  obtain ⟨ret,hRet⟩ := same_cover_coordinates_have_the_actual_pointwise_native_zero_return
    S hGeom s p coord
  have hLiteral (n : ℕ) (z : Z) (v : Fin p → V) : theta n z.val v =
      C.fiberIsometry z ((a n).val.val (pc z)
        (fun i => ASDAdjoint.coverTangent nu C.chart z (v i))) := by
    rw [hSame n]
    exact (actual_original_descended_tensor_cover_read S hGeom s p (theta n)
      (hDeck n) z v).symm
  have hNativeZero := same_actual_native_core_limit_has_the_return_of_its_coordinate_zero_limit
    S hGeom s p k coord ret hRet shifted coverQ hCover hSub a x theta hLiteral hx
      (approx []) (limitJets []) (hRead [] (by simp)) (hLim [] (by simp))
  have hQTranslate : (fun z : V => z-center) ⁻¹' Q = originalQ := by
    ext z
    constructor
    · intro hz
      refine ⟨z-center,hz,?_⟩
      exact (add_comm center (z-center)).trans (sub_add_cancel z center)
    · rintro ⟨w,hw,rfl⟩
      simpa using hw
  have hQMP : MeasurePreserving (fun z : V => z-center)
      ((volume : Measure V).restrict originalQ) ((volume : Measure V).restrict Q) := by
    rw [← hQTranslate]
    exact same_translation_preserves_the_exact_restricted_flat_measure center Q hQ.measurableSet
  refine ⟨Kc,theta,hKc,hKcU,hTheta,hDeck,a,hSame,x,hx,?_⟩
  filter_upwards [hNativeZero,hSub.ae (hOut []),
    hSubQ.ae (hQMP.quasiMeasurePreserving.ae ((hWordsA [] (by simp)).1))] with z hn ho hq
  rw [hn,ho,hq,hRet]
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisCenteredNativeClosure
