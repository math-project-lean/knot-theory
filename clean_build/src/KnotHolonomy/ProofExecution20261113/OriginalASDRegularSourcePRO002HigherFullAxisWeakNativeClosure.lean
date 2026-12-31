import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherTensorDeckReconstruction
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
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 140000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisWeakNativeClosure
universe u

/-- Actual finite-coordinate weak jets supply their own compact smooth tensor
approximants and hence a limit in the original native high-order closure,
once the original native core return and its uniform bounds are supplied.
The native return is kept explicit: this theorem does not use any consequence
of a right parametrix to construct that same initial return. -/
theorem same_full_axis_weak_jets_return_through_the_actual_uniform_native_cores
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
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
      let U := ASDGeometry.uniformizingSource S.completion ν C.chart
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      let Ar := EuclideanSpace ℝ (Fin r)
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
      let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k
      ∀ (coord : Fc ≃L[ℝ] A) (e : A ≃ₗᵢ[ℝ] Ar)
        (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (Ar ≃ₗᵢ[ℝ] Ar))) [Fintype Gamma],
        (∀ j : ℤ, ∃ (h : Gamma)
          (rho : ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel),
          (∀ z, h.val.1 z = ASDAdjoint.deckCoordinates ν j z) ∧
          (∀ a, rho a = C.isotropy j a) ∧
          ∀ T : Fc, h.val.2 (e (coord T)) = e (coord
            (rho.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
              (T.compContinuousLinearMap (fun _ =>
                h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap))))) →
        (∀ Q : Set V, IsCompact Q → Q ⊆ U →
          (∀ (j : ℤ) (z : V), z ∈ Q → ASDAdjoint.deckCoordinates ν j z ∈ Q) →
          ∃ N : ENNReal, N ≠ ⊤ ∧
            ∀ theta : V → Fc, ContDiff ℝ ∞ theta → tsupport theta ⊆ Q →
              (∀ (j : ℤ) (z : V) (v : Fin p → V),
                theta (ASDAdjoint.deckCoordinates ν j z)
                  (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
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
          Metric.ball 0 radius ⊆ U →
        ∀ (Q : Set V), IsCompact Q → Q ⊆ Metric.ball 0 radius →
          (∀ h : Gamma, MapsTo (h.val.1 : V → V) Q Q) →
        ∀ (ρ : V → ℝ), ContinuousOn ρ (Metric.closedBall 0 radius) →
          (∀ z ∈ Metric.closedBall 0 radius, 0 < ρ z) →
          (∀ h : Gamma, ∀ z ∈ Metric.ball 0 radius, ρ (h.val.1 z) = ρ z) →
        let μ := (volume : Measure V).restrict (Metric.ball 0 radius)
        let nativeRho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s)
        let coverQ := (Measure.comap (Subtype.val : Z → V)
          ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (nativeRho z)))).restrict
            (Subtype.val ⁻¹' Q)
        ∀ jets : Word → Lp Ar 2 μ,
          (∀ h : Gamma, (fun z => h.val.2 (jets [] (h.val.1.symm z))) =ᵐ[μ]
            fun z => jets [] z) →
          OrderedWeakJets (Metric.ball 0 radius) k jets →
          ∃ (Kc : Set V) (theta : ℕ → V → Fc)
            (limitJets : Word → Lp A 2 μ) (approx : Word → ℕ → Lp A 2 μ),
            IsCompact Kc ∧ Kc ⊆ U ∧
            (∀ n, ContDiff ℝ ∞ (theta n) ∧ tsupport (theta n) ⊆ Kc) ∧
            (∀ (n : ℕ) (j : ℤ) (z : V) (v : Fin p → V),
              theta n (ASDAdjoint.deckCoordinates ν j z)
                (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
                  C.isotropy j (theta n z v)) ∧
            (∀ word, word.length ≤ k →
              ((fun z => limitJets word z) =ᵐ[(volume : Measure V).restrict Q]
                fun z => e.symm (jets word z)) ∧
              (∀ n, (fun z => approx word n z) =ᵐ[μ]
                axisOrdered word (coord ∘ theta n)) ∧
              Tendsto (approx word) atTop (𝓝 (limitJets word))) ∧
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
                      (coord.symm (e.symm (jets [] z.val))))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s p k r C V U Fc A Ar Z pc Core coord e Gamma _ hDeckCoding hNative
    radius hradius hBox hBU Q hQ hQB hQInv ρ hρ hρpos hρinv μ nativeRho coverQ jets hEquiv hWeak
  letI : NormedAddCommGroup Fc := ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedSpace ℝ Fc := ContinuousMultilinearMap.normedSpace
  obtain ⟨Kc,thetaA,limitJets,approx,localPhys,approxPhys,
    hKc,hKcB,hKcInv,hThetaA,hWords⟩ :=
    same_given_inverse_coordinates_return_full_axis_smooth_approximants r
      e.toContinuousLinearEquiv Gamma radius hradius hBox Q hQ hQB hQInv
      ρ hρ hρpos hρinv k jets hEquiv hWeak
  let theta : ℕ → V → Fc := fun n => coord.symm ∘ thetaA n
  have hCoord (n : ℕ) : coord ∘ theta n = thetaA n := by
    funext z
    exact coord.apply_symm_apply (thetaA n z)
  have hTheta (n : ℕ) : ContDiff ℝ ∞ (theta n) := by
    change ContDiff ℝ ∞ (coord.symm ∘ thetaA n)
    exact (ContinuousLinearEquiv.contDiff coord.symm).comp (hThetaA n).1
  have hSupport (n : ℕ) : tsupport (theta n) ⊆ Kc :=
    (tsupport_comp_subset (map_zero coord.symm) (thetaA n)).trans (hThetaA n).2.2.1
  have hInv (j : ℤ) (z : V) (hz : z ∈ Kc) :
      ASDAdjoint.deckCoordinates ν j z ∈ Kc := by
    obtain ⟨h,rho,hD,hRho,hAction⟩ := hDeckCoding j
    rw [← hD z]
    exact hKcInv h hz
  have hDeck (n : ℕ) (j : ℤ) (z : V) (v : Fin p → V) :
      theta n (ASDAdjoint.deckCoordinates ν j z)
        (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
          C.isotropy j (theta n z v) := by
    obtain ⟨h,rho,hD,hRho,hAction⟩ := hDeckCoding j
    have he := same_inverse_tensor_coordinates_restore_literal_covariant_equivariance
      coord e h.val.1 rho h.val.2 hAction (fun z => e (thetaA n z))
      (fun z => (hThetaA n).2.2.2 h z) z v
    have hDeriv := same_literal_linear_deck_function_has_its_actual_source_derivative
      h.val.1 (ASDAdjoint.deckCoordinates ν j) hD
    have hArgs : (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
        (fun o => h.val.1 (v o)) := funext (fun o => hDeriv z (v o))
    rw [hArgs,← hD z]
    simpa only [theta,Function.comp_apply,e.symm_apply_apply,hRho] using he
  have hRead (word : Word) (hword : word.length ≤ k) (n : ℕ) :
      (fun z => approx word n z) =ᵐ[μ] axisOrdered word (coord ∘ theta n) := by
    rw [hCoord]
    exact (hWords word hword).2.2.1 n
  have hLim (word : Word) (hword : word.length ≤ k) :
      Tendsto (approx word) atTop (𝓝 (limitJets word)) :=
    (hWords word hword).2.2.2.1
  obtain ⟨limitQ,approxQ,hLiteralQ,hWordsQ⟩ :=
    same_actual_smooth_approximants_restrict_to_their_native_support
      (Metric.ball 0 radius) Kc hKcB k (fun n => coord ∘ theta n)
      limitJets approx hRead hLim
  obtain ⟨N,hN,hCores⟩ := hNative Kc hKc (hKcB.trans hBU) hInv
  obtain ⟨a,hSame,x,hx,hNorm⟩ :=
    same_uniform_actual_core_bounds_close_full_axis_coordinate_approximations
      S hGeom s p k Kc coord N hN hCores theta hTheta hSupport hDeck approxQ limitQ
      (fun word hword => (hWordsQ word hword).1)
      (fun word hword => (hWordsQ word hword).2)
  have hQDeck (j : ℤ) (z : V) (hz : z ∈ Q) :
      ASDAdjoint.deckCoordinates ν j z ∈ Q := by
    obtain ⟨h,rho,hD,hRho,hAction⟩ := hDeckCoding j
    rw [← hD z]
    exact hQInv h hz
  have hQSat := same_actual_deck_invariant_cover_support_is_saturated S s Q
    (hQB.trans hBU) hQDeck
  obtain ⟨hMeasure,hCover,hSubQ⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ (hQB.trans hBU) hQSat
  have hSub : Measure.QuasiMeasurePreserving (Subtype.val : Z → V) coverQ μ :=
    hSubQ.mono_right (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono hQB le_rfl))
  obtain ⟨ret,hRet⟩ := same_cover_coordinates_have_the_actual_pointwise_native_zero_return
    S hGeom s p coord
  have hLiteral (n : ℕ) (z : Z) (v : Fin p → V) : theta n z.val v =
      C.fiberIsometry z ((a n).val.val (pc z)
        (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := by
    rw [hSame n]
    exact (actual_original_descended_tensor_cover_read S hGeom s p (theta n)
      (hDeck n) z v).symm
  have hNativeZero := same_actual_native_core_limit_has_the_return_of_its_coordinate_zero_limit
    S hGeom s p k coord ret hRet μ coverQ hCover hSub a x theta hLiteral hx
      (approx []) (limitJets []) (hRead [] (by simp)) (hLim [] (by simp))
  refine ⟨Kc,theta,limitJets,approx,hKc,hKcB.trans hBU,
    fun n => ⟨hTheta n,hSupport n⟩,hDeck,?_,a,hSame,x,hx,?_⟩
  · intro word hword
    exact ⟨(hWords word hword).1,hRead word hword,hLim word hword⟩
  · filter_upwards [hNativeZero,hSubQ.ae ((hWords [] (by simp)).1)] with z hn hz
    rw [hn,hz,hRet]
    rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisWeakNativeClosure
