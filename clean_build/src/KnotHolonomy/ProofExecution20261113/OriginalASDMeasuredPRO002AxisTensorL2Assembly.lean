import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisBodyNativeAssembly
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/- BEGIN preserved draft OriginalASDMeasuredPRO002AffineBodyZeroReads.lean -/
section

noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
open OriginalASDMeasuredPRO002AffineBodyFirstReads
open scoped Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

open private cubeP cubeP_lifts cubeP_symmetric cubeP_coeff some_mode_bound fcRead fcRead_separates from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
open private affine_chart_transfers_ae from
  KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisBodyNativeAssembly

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AffineBodyZeroReads

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

abbrev V := Model 4

def actualBodyZeroCoefficients : BodyDenseCoefficients →ₗ[ℝ] PeriodicBodyL2 :=
  actualRieszFirstBodyValue.toLinearMap.comp actualBodyFourierCoefficients

/-- The very same finite Fourier representatives are dense in the original
periodic L2 target, as well as in the first graph used by the body inverse. -/
theorem same_actual_body_zero_fourier_coefficients_are_dense :
    DenseRange actualBodyZeroCoefficients := by
  have hValue : DenseRange actualRieszFirstBodyValue := by
    change Dense (LinearMap.range actualRieszFirstBodyValue.toLinearMap : Set PeriodicBodyL2)
    apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
    apply Submodule.topologicalClosure_eq_top_iff.mpr
    apply (Submodule.eq_bot_iff _).mpr
    intro w hw
    have hInner (R : ℕ) (hR : 0 < R) (f : PeriodicBodyL2) :
        inner ℝ w (cubeP R hR f) = 0 := by
      obtain ⟨v,hv⟩ := cubeP_lifts R hR f
      apply (LinearMap.range actualRieszFirstBodyValue.toLinearMap).inner_left_of_mem_orthogonal
        (show cubeP R hR f ∈ LinearMap.range actualRieszFirstBodyValue.toLinearMap from ⟨v,hv⟩) hw
    have hZero (R : ℕ) (hR : 0 < R) : cubeP R hR w = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [cubeP_symmetric]
      exact hInner R hR (cubeP R hR w)
    apply fcRead_separates
    intro r k
    obtain ⟨R,hR,hK⟩ := some_mode_bound k
    have h := congrArg (fun z => fcRead r k z) (hZero R hR)
    rw [cubeP_coeff,if_pos hK,map_zero] at h
    exact h
  exact hValue.comp same_actual_body_fourier_coefficients_are_dense
    actualRieszFirstBodyValue.continuous

section Coefficient
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A literal smooth compact matrix family acts on L2 by its same pointwise
matrix. This supplies the target restoration multiplier without any new
coefficient or frame. -/
def compactMatrixL2 (mu : Measure V) (A : V → BodyValue →L[ℝ] F)
    (hA : Continuous A) (hCompact : HasCompactSupport A) :
    Lp BodyValue 2 mu →L[ℝ] Lp F 2 mu := by
  letI : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  let app : (BodyValue →L[ℝ] F) →L[ℝ] BodyValue →L[ℝ] F :=
    (ContinuousLinearMap.apply ℝ F).flip
  exact app.holderL mu ∞ 2 2 ((hA.memLp_top_of_hasCompactSupport hCompact mu).toLp A)

theorem compactMatrixL2_value (mu : Measure V) (A : V → BodyValue →L[ℝ] F)
    (hA : Continuous A) (hCompact : HasCompactSupport A) (u : Lp BodyValue 2 mu) :
    (fun x => compactMatrixL2 mu A hA hCompact u x) =ᵐ[mu] fun x => A x (u x) := by
  letI : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  let app : (BodyValue →L[ℝ] F) →L[ℝ] BodyValue →L[ℝ] F :=
    (ContinuousLinearMap.apply ℝ F).flip
  let h := hA.memLp_top_of_hasCompactSupport hCompact mu
  filter_upwards [app.coeFn_holder (r := 2) (h.toLp A) u,h.coeFn_toLp] with x hx hAx
  change app.holder 2 (h.toLp A) u x = _
  rw [hx,hAx]
  rfl

/-- The actual affine chart and compact matrix family give bounded zero reads
on the original whole periodic L2 space, with the original dense Fourier
representatives and their exact support. -/
theorem same_actual_affine_matrix_has_bounded_dense_zero_reads
    (x0 : V) (L : V ≃L[ℝ] V)
    (hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap|)
    (hMap : Measure.map (fun x : V => x0 + L x) (volume : Measure V) =
      ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume)
    (Q : Set V) (hQ : IsCompact Q)
    (hBox : Q ⊆ (fun x : V => x0 + L x) ''
      {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi})
    (A : V → BodyValue →L[ℝ] F) (hA : ContDiff ℝ ∞ A)
    (hACompact : HasCompactSupport A) (hASupport : tsupport A ⊆ Q) :
    let flat := (volume : Measure V).restrict Q
    let back := fun x : V => L.symm (x-x0)
    let theta := fun (c : BodyDenseCoefficients) (x : V) => A x (bodyDenseSmooth c (back x))
    ∃ J : PeriodicBodyL2 →L[ℝ] Lp F 2 flat,
      (∀ c, ContDiff ℝ ∞ (theta c)) ∧
      (∀ c, tsupport (theta c) ⊆ Q) ∧
      (∀ c, (fun x => J (actualBodyZeroCoefficients c) x) =ᵐ[flat] theta c) ∧
      (∀ u, (fun x => J u x) =ᵐ[flat]
        fun x => A x (u (physicalToTorus (back x)))) := by
  classical
  intro flat back theta
  let coord := fun x : V => x0 + L x
  let chart := coord ∘ physicalBoxRead
  let chartInv := fun x : V => physicalToTorus (back x)
  let mass : ℝ := ((2 * Real.pi)^4)⁻¹ * |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹
  obtain ⟨hEmb,hMP,hLeft,hRight,read,ret,hRead,hRet,hRetNorm,hReadNorm,hReadRet,hRetRead⟩ :=
    OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2.the_same_affine_physical_Haar_chart_has_its_exact_measured_read_and_return
      BodyValue x0 L hJac hMap Q hQ hBox
  have hMass : 0 < mass := mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num)
    Real.pi_pos) _)) (inv_pos.mpr hJac)
  have hPull {P : PeriodicBodyTorus → Prop} (hP : ∀ᵐ z ∂(volume : Measure PeriodicBodyTorus), P z) :
      ∀ᵐ x ∂flat, P (chartInv x) :=
    affine_chart_transfers_ae volume Q chart chartInv hEmb (ENNReal.ofReal mass)
      (ne_of_gt (ENNReal.ofReal_pos.mpr hMass)) hMP hLeft P hP
  have hBoxRead (x : V) (hx : x ∈ Q) : physicalBoxRead (chartInv x) = back x := by
    have h := congrArg (fun y : V => L.symm (y-x0)) (hRight x hx)
    change L.symm (x0 + L (physicalBoxRead (chartInv x)) - x0) = back x at h
    simpa only [add_sub_cancel_left,ContinuousLinearEquiv.symm_apply_apply] using h
  let J := (compactMatrixL2 flat A hA.continuous hACompact).comp read
  have hJ (u : PeriodicBodyL2) :
      (fun x => J u x) =ᵐ[flat] fun x => A x (u (chartInv x)) := by
    filter_upwards [compactMatrixL2_value flat A hA.continuous hACompact (read u),hRead u]
      with x hm hr
    change compactMatrixL2 flat A hA.continuous hACompact (read u) x = _
    rw [hm,hr]
    rfl
  refine ⟨J,?_,?_,?_,hJ⟩
  · intro c
    exact hA.clm_apply ((bodyDenseSmooth_smooth c).comp
      (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)))
  · intro c
    apply (closure_mono (show Function.support (theta c) ⊆ Function.support A from ?_)).trans hASupport
    intro x hx
    by_contra hAx
    have hz : A x = 0 := by
      change ¬ A x ≠ 0 at hAx
      exact not_not.mp hAx
    exact hx (by simp only [theta,hz,zero_apply])
  · intro c
    filter_upwards [hJ (actualBodyZeroCoefficients c),hPull (bodyDenseSmooth_zero_read c),
      ae_restrict_mem hQ.measurableSet] with x hJx hcx hx
    rw [hJx]
    change A x (actualRieszFirstBodyValue (actualBodyFourierCoefficients c) (chartInv x)) = _
    rw [hcx,hBoxRead x hx]

end Coefficient
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AffineBodyZeroReads

end -- original noncomputable section
end -- isolated fragment
/- END preserved draft OriginalASDMeasuredPRO002AffineBodyZeroReads.lean -/

/- BEGIN preserved draft OriginalASDMeasuredPRO002ActualAxisGraphZeroLiteral.lean -/
section

noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
open OriginalASDMeasuredPRO002AffineBodyFirstReads
open OriginalASDMeasuredPRO002AffineBodyZeroReads
open OriginalASDMeasuredPRO002FiniteDeckFirstReads
open scoped Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisGraphZeroLiteral

/-- The bounded zero reader already returned by the actual native graph
constructor has its literal affine deck-average value on every graph vector.
The equality is extended from the original Fourier cores by continuity;
the native return and its source carrier are not reselected. -/
theorem same_given_dense_affine_deck_read_is_literal_on_every_original_body_graph
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group G] [Fintype G]
    (x0 : Model 4) (L : Model 4 ≃L[ℝ] Model 4)
    (hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap|)
    (hMap : Measure.map (fun x : Model 4 => x0 + L x) (volume : Measure (Model 4)) =
      ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume)
    (Q : Set (Model 4)) (hQ : IsCompact Q)
    (hBox : Q ⊆ (fun x : Model 4 => x0 + L x) ''
      {x : Model 4 | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi})
    (matrix : Model 4 → BodyValue →L[ℝ] F) (hMatrix : ContDiff ℝ ∞ matrix)
    (hMatrixCompact : HasCompactSupport matrix) (hSupport : tsupport matrix ⊆ Q)
    (D : G →* (Model 4 ≃ₗᵢ[ℝ] Model 4)) (Rho : G →* (F ≃ₗᵢ[ℝ] F))
    (hMP : ∀ g : G, MeasurePreserving ((D g).symm : Model 4 → Model 4)
      ((volume : Measure (Model 4)).restrict Q) ((volume : Measure (Model 4)).restrict Q))
    (J : actualRieszFirstBodyGraph →L[ℝ] Lp F 2 ((volume : Measure (Model 4)).restrict Q))
    (hDense : ∀ c : BodyDenseCoefficients,
      (fun x => J (actualBodyFourierCoefficients c) x) =ᵐ[(volume : Measure (Model 4)).restrict Q]
        deckSmoothAverage D Rho
          (fun x => matrix x (bodyDenseSmooth c (L.symm (x-x0))))) :
    ∀ u : actualRieszFirstBodyGraph,
      (fun x => J u x) =ᵐ[(volume : Measure (Model 4)).restrict Q]
        deckSmoothAverage D Rho (fun x =>
          matrix x (actualRieszFirstBodyValue u (physicalToTorus (L.symm (x-x0))))) := by
  classical
  let flat := (volume : Measure (Model 4)).restrict Q
  obtain ⟨J0,_hSmooth,_hSupport,hJ0Dense,hJ0All⟩ :=
    same_actual_affine_matrix_has_bounded_dense_zero_reads
      x0 L hJac hMap Q hQ hBox matrix hMatrix hMatrixCompact hSupport
  let Jall : actualRieszFirstBodyGraph →L[ℝ] Lp F 2 flat :=
    ((deckL2Average D Rho flat hMP).comp J0).comp actualRieszFirstBodyValue
  have hLiteral (u : actualRieszFirstBodyGraph) : (fun x => Jall u x) =ᵐ[flat]
      deckSmoothAverage D Rho (fun x =>
        matrix x (actualRieszFirstBodyValue u (physicalToTorus (L.symm (x-x0))))) := by
    filter_upwards [deckL2Average_value D Rho flat hMP (J0 (actualRieszFirstBodyValue u)),
      ae_all_iff.mpr (fun g : G => (hMP g).quasiMeasurePreserving.ae
        (hJ0All (actualRieszFirstBodyValue u)))] with x hx hg
    change deckL2Average D Rho flat hMP (J0 (actualRieszFirstBodyValue u)) x = _
    rw [hx]
    simp only [deckSmoothAverage,deckSmoothAction,hg]
  have hEqual : (J : actualRieszFirstBodyGraph → Lp F 2 flat) = Jall := by
    apply same_actual_body_fourier_coefficients_are_dense.equalizer J.continuous Jall.continuous
    funext c
    apply Lp.ext
    filter_upwards [hDense c,
      deckL2Average_value D Rho flat hMP (J0 (actualBodyZeroCoefficients c)),
      ae_all_iff.mpr (fun g : G => (hMP g).quasiMeasurePreserving.ae (hJ0Dense c))]
      with x hx ha hg
    change J (actualBodyFourierCoefficients c) x =
      deckL2Average D Rho flat hMP (J0 (actualBodyZeroCoefficients c)) x
    rw [hx,ha]
    simp only [deckSmoothAverage,deckSmoothAction,hg]
  intro u
  rw [congrFun hEqual u]
  exact hLiteral u

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisGraphZeroLiteral

end -- original noncomputable section
end -- isolated fragment
/- END preserved draft OriginalASDMeasuredPRO002ActualAxisGraphZeroLiteral.lean -/

/- BEGIN preserved draft OriginalASDMeasuredPRO002ActualAxisTensorL2Return.lean -/
section

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002DenseTensorNativeReturn
open OriginalASDMeasuredPRO002NativeCoordinateReturnCompletion
open OriginalASDMeasuredPRO002AffineBodyFirstReads
open OriginalASDMeasuredPRO002AffineBodyZeroReads
open OriginalASDMeasuredPRO002FiniteDeckFirstReads
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
open OriginalASDRegularSourcePRO002HigherTensorDeckCoordinates
open OriginalASDRegularSourcePRO002HigherTensorDeckReconstruction
open OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisTensorL2Return
universe u

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance (p : ℕ) : NormedAddCommGroup (ContinuousMultilinearMap ℝ
    (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (ContinuousMultilinearMap ℝ
    (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

/-- The same actual finite deck group and retained affine chart return every
whole periodic L2 vector through a smooth compact matrix family to the original
native tensor Sobolev space at order zero. The matrix family is kept literally,
its actual deck average is explicit, and native admission is proved. -/
theorem actual_frames_return_the_same_affine_tensor_L2_rows_to_the_native_space
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let V := Model 4
      let U := ASDGeometry.uniformizingSource S.completion ν C.chart
      let x0 := C.chart.chart.symm (Completion.surfaceMap disk s)
      ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
        (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (_ : Fintype Gamma),
        let IsActual := fun (g : Gamma) (j : ℤ) =>
          (∀ z : V, g.val.1 z = ASDAdjoint.deckCoordinates ν j z) ∧
          (∀ a : ASDAdjoint.AdjointModel, g.val.2 a = C.isotropy j a)
        (∀ g : Gamma, ∃ j : ℤ, IsActual g j) ∧
        (∀ j : ℤ, ∃ g : Gamma, IsActual g j) ∧
        ∀ p : ℕ,
        let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
        let A := EuclideanSpace ℝ
          (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
        ∃ (coord : Fc ≃L[ℝ] A)
          (lift : ((V ≃ₗᵢ[ℝ] V) ×
            (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)) →* (A ≃ₗᵢ[ℝ] A)),
          (∀ (T : Fc) (i : TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p),
            (coord T).ofLp i = ((stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
              (T (fun j => EuclideanSpace.single (i.1 j) (1 : ℝ)))).ofLp i.2) ∧
          (∀ (g : (V ≃ₗᵢ[ℝ] V) ×
              (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)) (T : Fc),
            lift g (coord T) = coord
              (g.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
                (T.compContinuousLinearMap (fun _ =>
                  g.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) ∧
          ∀ (radius : ℝ), 0 < radius →
          ∀ (L : V ≃L[ℝ] V),
            0 < |LinearMap.det L.toLinearEquiv.toLinearMap| →
            Measure.map (fun x : V => x0 + L x) (volume : Measure V) =
              ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume →
            let Q := Metric.closedBall x0 radius
            Q ⊆ U →
            Q ⊆ (fun x : V => x0 + L x) ''
              {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} →
          ∀ (matrix : V → BodyValue →L[ℝ] A),
            ContDiff ℝ ∞ matrix → HasCompactSupport matrix → tsupport matrix ⊆ Q →
            let flat := (volume : Measure V).restrict Q
            let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
              (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
            let Rho := lift.comp Gamma.subtype
            let base := fun (c : BodyDenseCoefficients) (x : V) =>
              matrix x (bodyDenseSmooth c (L.symm (x-x0)))
            let averaged := fun c => deckSmoothAverage D Rho (base c)
            let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
            let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
            let phi := ASDGeometry.uniformizingMap S.completion ν C.chart
            let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
              (S.metricData.normalConnections s)
            let cover := (Measure.comap (Subtype.val : Z → V)
              ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
                (Subtype.val ⁻¹' Q)
            let Native := originalNativeSobolevSubmodule S p 0
            ∃ (J : PeriodicBodyL2 →L[ℝ] Lp A 2 flat)
              (R : PeriodicBodyL2 →L[ℝ] Native),
              (∀ c : BodyDenseCoefficients,
                (fun x => J (actualBodyZeroCoefficients c) x) =ᵐ[flat] averaged c) ∧
              (∀ u : PeriodicBodyL2, (fun x => J u x) =ᵐ[flat]
                deckSmoothAverage D Rho (fun x =>
                  matrix x (u (physicalToTorus (L.symm (x-x0)))))) ∧
              (∀ (u : PeriodicBodyL2) (j : Fin 1), ∀ᵐ q ∂S.measure,
                q.val ∉ phi '' Q → (R u : ASDDomains.JetSpace S.measure p 0) j q = 0) ∧
              (∀ u : PeriodicBodyL2,
                ((fun z : Z => (R u : ASDDomains.JetSpace S.measure p 0) 0 (pc z)) =ᵐ[cover]
                  fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
                    S.metricData.metric (pc z) ASDDomains.coefficientBasis
                    (actualOriginalCoverTensorReturnAt S hGeom s z p (coord.symm (J u z.val))))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro s C V U x0
  obtain ⟨_,_,_,Gamma,hFinite,hOriginal,hIntegers,hCenter,hFree,hBalls⟩ :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck S s
  letI : Fintype Gamma := hFinite
  refine ⟨Gamma,hFinite,hOriginal,hIntegers,?_⟩
  intro p Fc A
  obtain ⟨coord,hCoord,hComplete⟩ :=
    actual_source_frames_complete_the_same_dense_tensor_reads_in_the_native_source
      S hFrame hGeom hP s p
  have hTensorCoord := same_literal_full_cover_coordinates_equal_the_standard_tensor_readout
    (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) coord hCoord
  obtain ⟨lift,hLift⟩ := same_given_tensor_coordinates_carry_the_literal_frame_group_action
    (EuclideanSpace.basisFun (Fin 4) ℝ)
    (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) coord hTensorCoord
  refine ⟨coord,lift,hCoord,hLift,?_⟩
  intro radius hRadius L hJac hMap Q hQU hBox matrix hMatrix hMatrixCompact hMatrixSupport
  intro flat D Rho base averaged Z pc phi rho cover Native
  obtain ⟨hQ,hGroupQ⟩ := hBalls radius hRadius
  have hInv (j : ℤ) (z : V) (hz : z ∈ Q) : ASDAdjoint.deckCoordinates ν j z ∈ Q := by
    obtain ⟨g,hg,_⟩ := hIntegers j
    rw [← hg]
    exact (hGroupQ g).1 hz
  have hMP (g : Gamma) : MeasurePreserving ((D g).symm : V → V) flat flat :=
    (hGroupQ g).2
  have hGroupInv (g : Gamma) : MapsTo (D g : V → V) Q Q := (hGroupQ g).1
  obtain ⟨Jbase,hBaseSmooth,hBaseSupport,hBaseZero,hBaseLiteral⟩ :=
    same_actual_affine_matrix_has_bounded_dense_zero_reads
      x0 L hJac hMap Q hQ hBox matrix hMatrix hMatrixCompact hMatrixSupport
  let J := (deckL2Average D Rho flat hMP).comp Jbase
  have hAverage (c : BodyDenseCoefficients) :
      (fun x => J (actualBodyZeroCoefficients c) x) =ᵐ[flat] averaged c := by
    filter_upwards [deckL2Average_value D Rho flat hMP (Jbase (actualBodyZeroCoefficients c)),
      ae_all_iff.mpr (fun g : Gamma =>
        (hMP g).quasiMeasurePreserving.ae (hBaseZero c))] with x hx hread
    change deckL2Average D Rho flat hMP (Jbase (actualBodyZeroCoefficients c)) x = _
    rw [hx]
    change (Fintype.card Gamma : ℝ)⁻¹ •
        (∑ g : Gamma, Rho g (Jbase (actualBodyZeroCoefficients c) ((D g).symm x))) =
      (Fintype.card Gamma : ℝ)⁻¹ • (∑ g : Gamma, Rho g (base c ((D g).symm x)))
    apply congrArg (fun a : A => (Fintype.card Gamma : ℝ)⁻¹ • a)
    apply Finset.sum_congr rfl
    intro g _
    exact congrArg (fun a : A => Rho g a) (hread g)
  have hAverageAll (u : PeriodicBodyL2) : (fun x => J u x) =ᵐ[flat]
      deckSmoothAverage D Rho (fun x => matrix x (u (physicalToTorus (L.symm (x-x0))))) := by
    filter_upwards [deckL2Average_value D Rho flat hMP (Jbase u),
      ae_all_iff.mpr (fun g : Gamma =>
        (hMP g).quasiMeasurePreserving.ae (hBaseLiteral u))] with x hx hread
    change deckL2Average D Rho flat hMP (Jbase u) x = _
    rw [hx]
    change (Fintype.card Gamma : ℝ)⁻¹ •
        (∑ g : Gamma, Rho g (Jbase u ((D g).symm x))) =
      (Fintype.card Gamma : ℝ)⁻¹ •
        (∑ g : Gamma, Rho g (matrix ((D g).symm x)
          (u (physicalToTorus (L.symm ((D g).symm x - x0))))))
    apply congrArg (fun a : A => (Fintype.card Gamma : ℝ)⁻¹ • a)
    apply Finset.sum_congr rfl
    intro g _
    exact congrArg (fun a : A => Rho g a) (hread g)
  let theta : BodyDenseCoefficients → V → Fc := fun c x => coord.symm (averaged c x)
  have hThetaSmooth (c : BodyDenseCoefficients) : ContDiff ℝ ∞ (theta c) :=
    coord.symm.contDiff.comp (deckSmoothAverage_smooth D Rho (base c) (hBaseSmooth c))
  have hThetaSupport (c : BodyDenseCoefficients) : tsupport (theta c) ⊆ Q := by
    exact (tsupport_comp_subset (map_zero coord.symm) (averaged c)).trans
      (deckSmoothAverage_support D Rho Q hQ.isClosed hGroupInv (base c) (hBaseSupport c))
  have hThetaDeck (c : BodyDenseCoefficients) (j : ℤ) (z : V) (v : Fin p → V) :
      theta c (ASDAdjoint.deckCoordinates ν j z)
          (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
        C.isotropy j (theta c z v) := by
    obtain ⟨g,hDg,hRhog⟩ := hIntegers j
    have hDer := same_literal_linear_deck_function_has_its_actual_source_derivative
      g.val.1 (ASDAdjoint.deckCoordinates ν j) hDg
    have hCov := same_inverse_tensor_coordinates_restore_literal_covariant_equivariance
      coord (LinearIsometryEquiv.refl ℝ A) g.val.1 g.val.2 (Rho g)
      (fun T => hLift g.val T) (averaged c)
      (fun x => deckSmoothAverage_equivariant D Rho g (base c) x) z v
    change theta c (g.val.1 z) (fun o => g.val.1 (v o)) =
      g.val.2 (theta c z v) at hCov
    simpa only [hDg,hRhog,hDer] using hCov
  let jets : List (Fin 4) → PeriodicBodyL2 →L[ℝ] Lp A 2 flat := fun _ => J
  have hReads (word : List (Fin 4)) (hw : word.length ≤ 0)
      (c : BodyDenseCoefficients) :
      (fun z => jets word (actualBodyZeroCoefficients c) z) =ᵐ[flat]
        axisOrdered word (coord ∘ theta c) := by
    have hNil : word = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
    subst word
    simpa only [jets,axisOrdered,List.foldr_nil,Function.comp_def,theta,
      coord.apply_symm_apply] using hAverage c
  obtain ⟨N,hN,hNtop,hCompletion⟩ := hComplete 0 Q hQ hQU hInv
  let scale : ℝ := ((0+1 : ℕ) : ℝ) * N.toReal
  let bound : ℝ := scale *
    ∑ j : Fin 1, ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖
  have hScale : 0 ≤ scale := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hAdmission (u : PeriodicBodyL2) :
      ∃ x : Native,
        ‖x‖ ≤ bound * ‖u‖ ∧
        (∀ l : Fin 1, ∀ᵐ q ∂S.measure, q.val ∉ phi '' Q →
          (x : ASDDomains.JetSpace S.measure p 0) l q = 0) ∧
        ((fun z : Z => (x : ASDDomains.JetSpace S.measure p 0) 0 (pc z)) =ᵐ[cover]
          fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (pc z) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z p (coord.symm (J u z.val)))) := by
    obtain ⟨x,hNorm,hOutside,hZero⟩ := hCompletion BodyDenseCoefficients
      PeriodicBodyL2 actualBodyZeroCoefficients
      same_actual_body_zero_fourier_coefficients_are_dense theta hThetaSmooth
      hThetaSupport hThetaDeck jets hReads u
    refine ⟨x,?_,hOutside,hZero⟩
    calc
      ‖(x : ASDDomains.JetSpace S.measure p 0)‖ ≤
          scale * ∑ j : Fin 1, ∑ i : Fin j.val → Fin 4,
            ‖jets (List.ofFn i) u‖ := hNorm
      _ ≤ scale * ∑ j : Fin 1, ∑ i : Fin j.val → Fin 4,
          ‖jets (List.ofFn i)‖ * ‖u‖ := by
        apply mul_le_mul_of_nonneg_left _ hScale
        exact Finset.sum_le_sum (fun j _ => Finset.sum_le_sum
          (fun i _ => (jets (List.ofFn i)).le_opNorm u))
      _ = bound * ‖u‖ := by simp only [bound,Finset.sum_mul,mul_assoc]
  obtain ⟨R,hRBound,hROutside,hRZero⟩ :=
    same_supported_native_coordinate_values_define_the_bounded_return
      S hGeom hP s p 0 Q hQ hQU hInv coord PeriodicBodyL2 J bound hAdmission
  exact ⟨J,R,hAverage,hAverageAll,hROutside,hRZero⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisTensorL2Return

end -- original noncomputable section
end -- isolated fragment
/- END preserved draft OriginalASDMeasuredPRO002ActualAxisTensorL2Return.lean -/

