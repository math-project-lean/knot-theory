import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisBodyNativeAssembly

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodySupportAndWeakJets
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDMeasuredPRO002ActualAffineBodySourceRead
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 120000

open private emptyWord from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineSupportedForward
universe u v
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev V := Model 4

/-- The same actual source coefficient reads enter the original Fourier graph
with every periodic slot and its global zero extension retained explicitly.
This stronger supplier is used when identifying the whole local operator,
where equality only on the physical window would be insufficient. -/
theorem same_original_source_has_its_actual_supported_affine_periodic_body_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1),
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
      (s : Completion.Surface disk) (x0 : V) (L : V ≃L[ℝ] V),
      0 < |LinearMap.det L.toLinearEquiv.toLinearMap| →
      Measure.map (fun x : V => x0+L x) (volume : Measure V) =
        ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume →
    ∀ (Q O : Set V), IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
      IsOpen O → O ⊆ physicalOpenBox →
      (fun x : V => L.symm (x-x0)) '' Q ⊆ O →
    ∀ (chi : V → ℝ), ContDiff ℝ ∞ chi → tsupport chi ⊆ Q →
      let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1
      let dense := actualOriginalSourceCoefficientMap S 1 SX hSX X IX
      let fiberRead : BodyValue →L[ℝ] BodyValue := tensorBodyRead.comp
        ((ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin 1 => L.toContinuousLinearMap)).comp tensorBodyReturn)
      ∃ (J : X →L[ℝ] Lp BodyValue 2 (volume : Measure V))
        (Ds : Fin 4 → X →L[ℝ] Lp BodyValue 2 volume)
        (periodize : Lp BodyValue 2 ((volume : Measure V).restrict O) →L[ℝ] PeriodicBodyL2)
        (read : PeriodicBodyL2 →L[ℝ] Lp BodyValue 2 ((volume : Measure V).restrict O))
        (B : X →L[ℝ] actualRieszFirstBodyGraph),
        IsCompactOperator (J : X → Lp BodyValue 2 (volume : Measure V)) ∧
        (∀ x, FullBodyWeak (J x) (fun i => Ds i x)) ∧
        (∀ f, (fun z => periodize f z) =ᵐ[volume]
          fun z => O.indicator (fun q => f q) (physicalBoxRead z)) ∧
        (∀ x (a : BodyWords 1),
          (actualFirstBodyGraphEquiv.symm (B x) : PeriodicWordSpace 1).ofLp a =
            periodize (firstBodyJets O (J x) (fun i => Ds i x) (List.ofFn a.2))) ∧
        (∀ x, actualRieszFirstBodyValue (B x) = periodize (restrictBodyL2 O (J x))) ∧
        (∀ x, read (actualRieszFirstBodyValue (B x)) = restrictBodyL2 O (J x)) ∧
        (∀ f : PeriodicBodyL2,
          (fun x => read f x) =ᵐ[(volume : Measure V).restrict O]
            fun x => f (physicalToTorus x)) ∧
        ∀ c : Core →₀ ℝ,
          let T := actualOriginalCoreCoefficientHigherChartTensor S 1 1 hGeom hP 0 s c
          let theta := fun z => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) 1
            T.val T.property z
          let f := fun x : V => fiberRead (chi (x0+L x) • tensorBodyRead (theta (x0+L x)))
          ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
          tsupport f ⊆ (fun x : V => L.symm (x-x0)) '' Q ∧
          ((fun z => J (dense c) z) =ᵐ[volume] f) ∧
          ∀ i : Fin 4, (fun z => Ds i (dense c) z) =ᵐ[volume]
            fun z => fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro SX hSX X _ _ IX s x0 L hJac hMap Q O hQ hQU hO hOBox hKO chi hChi hChiQ
  intro Core dense fiberRead
  obtain ⟨J,Ds,_oldRead,_oldB,hCompact,hWeak,_oldBack,_oldReadValue,hReads⟩ :=
    same_original_source_has_its_actual_affine_periodic_body_read
      S hGeom hP SX hSX X IX s x0 L hJac hMap Q O hQ hQU hO hOBox hKO chi hChi hChiQ
  let back := fun x : V => L.symm (x-x0)
  let Kc := back '' Q
  have hKc : IsCompact Kc := hQ.image (L.symm.continuous.comp (continuous_id.sub continuous_const))
  have hDense := actual_original_source_coefficient_denseRange S 1 SX hSX X IX
  have hSupport (x : X) : ∀ᵐ q ∂(volume : Measure V), q ∉ Kc →
      J x q = 0 ∧ ∀ i, Ds i x q = 0 := by
    have hz := same_continuous_L2_read_retains_the_dense_core_support volume dense hDense
      J J.continuous Kc (fun c => by
        obtain ⟨_hf,_hc,hs,hz,_hd⟩ := hReads c
        let T := actualOriginalCoreCoefficientHigherChartTensor S 1 1 hGeom hP 0 s c
        let theta := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) 1 T.val T.property
        let f : V → BodyValue := fun x =>
          fiberRead (chi (x0+L x) • tensorBodyRead (theta (x0+L x)))
        change tsupport f ⊆ Kc at hs
        filter_upwards [hz] with q hq
        intro hn
        change J (dense c) q = f q at hq
        rw [hq]
        exact image_eq_zero_of_notMem_tsupport (f := f) (fun h => hn (hs h))) x
    have hd (i : Fin 4) := same_continuous_L2_read_retains_the_dense_core_support volume dense hDense
      (Ds i) (Ds i).continuous Kc (fun c => by
        obtain ⟨_hf,_hc,hs,_hz,hd⟩ := hReads c
        filter_upwards [hd i] with q hq
        intro hn
        rw [hq,fderiv_of_notMem_tsupport ℝ (fun h => hn (hs h)),zero_apply]) x
    filter_upwards [hz,ae_all_iff.mpr hd] with q hq hdq
    intro hn
    exact ⟨hq hn,fun i => hdq i hn⟩
  obtain ⟨periodize,read,B,hPeriod,hRead,hPeriodRead,hSlots,hNorm,hBack⟩ :=
    same_completed_full_body_read_is_bounded_into_the_original_periodic_graph
      O Kc hO hOBox hKc hKO J Ds hWeak hSupport
  let Bfirst := actualFirstBodyGraphEquiv.toContinuousLinearMap.comp B
  refine ⟨J,Ds,periodize,read,Bfirst,hCompact,hWeak,hPeriod,?_,?_,?_,hRead,hReads⟩
  · intro x a
    change (actualFirstBodyGraphEquiv.symm (actualFirstBodyGraphEquiv (B x)) :
      PeriodicWordSpace 1).ofLp a = _
    rw [actualFirstBodyGraphEquiv.symm_apply_apply]
    exact hSlots x a
  · intro x
    change actualRieszFirstBodyValue (actualFirstBodyGraphEquiv (B x)) = _
    rw [actualFirstBodyGraphEquiv_apply,actualWordToFirstBody_zero]
    have hz := hSlots x (emptyWord 1)
    have he : List.ofFn (emptyWord 1).2 = [] := List.ofFn_zero
    change actualPeriodicBodyValue 1 (B x) =
      periodize (firstBodyJets O (J x) (fun i => Ds i x) (List.ofFn (emptyWord 1).2)) at hz
    rw [he] at hz
    exact hz
  · intro x
    change read (actualRieszFirstBodyValue (actualFirstBodyGraphEquiv (B x))) = _
    rw [actualFirstBodyGraphEquiv_apply,actualWordToFirstBody_zero]
    exact hBack x

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineSupportedForward
