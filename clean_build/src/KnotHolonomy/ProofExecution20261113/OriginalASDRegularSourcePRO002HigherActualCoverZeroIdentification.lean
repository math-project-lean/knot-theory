import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open scoped Topology ContDiff Manifold ENNReal BigOperators
open private ae_eq_iff_after_pushforward from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompletedFullCoverReadIdentifiesItsActualPhysicalZeroJet
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
universe u

/-- The actual normalized physical cover measure supplies both pullbacks
needed for the two-Lp-limit identification. No additional measurability
condition on the original frame enters either pullback. -/
theorem same_actual_cover_measure_supplies_native_and_flat_quasi_measure_preserving_maps
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C
      let pc := fun z : Z => ASDAdjoint.coverPoint ν C z
      let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let flat := (volume : Measure (Model 4))
      let cover := Measure.comap (Subtype.val : Z → Model 4)
        (flat.withDensity (fun z => ENNReal.ofReal (rho z)))
      MeasurePreserving pc cover (S.measure.restrict
        (actualNativeNormalCoordinates S.completion C hP).source) ∧
      Measure.QuasiMeasurePreserving pc cover S.measure ∧
      Measure.QuasiMeasurePreserving (Subtype.val : Z → Model 4) cover flat := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s C Z pc rho flat cover
  let muc := flat.withDensity (fun z => ENNReal.ofReal (rho z))
  have hmp : MeasurePreserving pc cover (S.measure.restrict
      (actualNativeNormalCoordinates S.completion C hP).source) :=
    actual_raw_original_cover_point_measurePreserving S hGeom hP s
  have hZ : MeasurableSet Z :=
    (actual_original_off_axis_source_open S.completion ν C).measurableSet
  have hsub : MeasurePreserving (Subtype.val : Z → Model 4) cover (muc.restrict Z) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe hZ muc⟩
  refine ⟨hmp, hmp.quasiMeasurePreserving.mono_right Measure.absolutelyContinuous_restrict, ?_⟩
  exact hsub.quasiMeasurePreserving.mono_right
    (Measure.absolutelyContinuous_restrict.trans
      (withDensity_absolutelyContinuous flat (fun z => ENNReal.ofReal (rho z))))

/-- Equality of the original native zero slots on the actual physical
cover, together with their equality off the actual physical chart,
identifies the same original Lp zero slots in the global measure. -/
theorem same_actual_cover_zero_equality_identifies_the_same_global_native_zero_slot
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (p k l : ℕ),
      let C := (S.atlas.charts s).chart
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C
      let pc := fun z : Z => ASDAdjoint.coverPoint ν C z
      let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := Measure.comap (Subtype.val : Z → Model 4)
        ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z)))
      let chartSource := (actualNativeNormalCoordinates S.completion C hP).source
      ∀ (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k)
        (y : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p l),
        ((fun z : Z => (x : ASDDomains.JetSpace S.measure p k) 0 (pc z)) =ᵐ[cover]
          fun z => (y : ASDDomains.JetSpace S.measure p l) 0 (pc z)) →
        (∀ᵐ q ∂S.measure, q ∉ chartSource →
          (x : ASDDomains.JetSpace S.measure p k) 0 q =
            (y : ASDDomains.JetSpace S.measure p l) 0 q) →
        (x : ASDDomains.JetSpace S.measure p k) 0 =
          (y : ASDDomains.JetSpace S.measure p l) 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s p k l C Z pc rho cover chartSource x y hCover hOutside
  have hmp : MeasurePreserving pc cover (S.measure.restrict chartSource) :=
    actual_raw_original_cover_point_measurePreserving S hGeom hP s
  have hInside :
      (fun q => (x : ASDDomains.JetSpace S.measure p k) 0 q) =ᵐ[S.measure.restrict chartSource]
        fun q => (y : ASDDomains.JetSpace S.measure p l) 0 q :=
    (ae_eq_iff_after_pushforward hmp
      ((Lp.aestronglyMeasurable ((x : ASDDomains.JetSpace S.measure p k) 0)).aemeasurable.mono_ac
        Measure.absolutelyContinuous_restrict)
      ((Lp.aestronglyMeasurable ((y : ASDDomains.JetSpace S.measure p l) 0)).aemeasurable.mono_ac
        Measure.absolutelyContinuous_restrict)).mp hCover
  apply Lp.ext
  filter_upwards [ae_imp_of_ae_restrict hInside, hOutside] with q hq hqo
  by_cases h : q ∈ chartSource
  · exact hq h
  · exact hqo h

/-- On a compact saturated actual cover support, the same physical cover
measure pushes forward exactly to the original physical support. Its
coordinate projection is quasi-measure-preserving for the same restricted
flat measure used in the all-order native closure estimates. -/
theorem same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (Q : Set (Model 4)),
      IsCompact Q → Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
      let C := (S.atlas.charts s).chart
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C
      let pc := fun z : Z => ASDAdjoint.coverPoint ν C z
      let phi := ASDGeometry.uniformizingMap S.completion ν C
      let Phys : Set (ASDGeometry.Complement S.completion) := Subtype.val ⁻¹' (phi '' Q)
      (∀ z : Z, pc z ∈ Phys ↔ z.val ∈ Q) →
      let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let flat := (volume : Measure (Model 4))
      let cover := Measure.comap (Subtype.val : Z → Model 4)
        (flat.withDensity (fun z => ENNReal.ofReal (rho z)))
      let coverQ := cover.restrict (Subtype.val ⁻¹' Q)
      MeasurePreserving pc coverQ (S.measure.restrict Phys) ∧
      Measure.QuasiMeasurePreserving pc coverQ S.measure ∧
      Measure.QuasiMeasurePreserving (Subtype.val : Z → Model 4) coverQ (flat.restrict Q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro s Q hQ hQU C Z pc phi Phys hSat rho flat cover coverQ
  obtain ⟨hmp,_,hsub⟩ :=
    same_actual_cover_measure_supplies_native_and_flat_quasi_measure_preserving_maps S hGeom hP s
  have hImage : IsCompact (phi '' Q) := hQ.image_of_continuousOn
    (fun z hz => (actual_original_uniformizing_map_continuousAt S.completion ν C
      z (hQU hz)).continuousWithinAt)
  have hPhysClosed : IsClosed Phys := hImage.isClosed.preimage continuous_subtype_val
  have hPhys : MeasurableSet Phys := hPhysClosed.measurableSet
  have hSource : Phys ⊆ (actualNativeNormalCoordinates S.completion C hP).source := by
    rw [actual_native_normal_coordinates_source]
    intro q hq
    obtain ⟨z,hz,hzq⟩ := hq
    change q.val ∈ C.chart.target
    rw [← hzq]
    exact C.chart.map_source (hQU hz)
  have hPreimage : pc ⁻¹' Phys = (Subtype.val : Z → Model 4) ⁻¹' Q := by
    ext z
    exact hSat z
  have hmpQ : MeasurePreserving pc coverQ (S.measure.restrict Phys) := by
    have h := hmp.restrict_preimage hPhys
    rw [Measure.restrict_restrict_of_subset hSource,hPreimage] at h
    exact h
  refine ⟨hmpQ,hmpQ.quasiMeasurePreserving.mono_right Measure.absolutelyContinuous_restrict,?_⟩
  exact hsub.restrict (fun _ hz => hz)

/-- The zero-slot equality obtained on the same compact full-axis cover
and its complement identifies the original global Lp values exactly. -/
theorem same_original_zero_reads_on_saturated_cover_and_complement_are_equal
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (Q : Set (Model 4)),
      IsCompact Q → Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
      let C := (S.atlas.charts s).chart
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C
      let pc := fun z : Z => ASDAdjoint.coverPoint ν C z
      let phi := ASDGeometry.uniformizingMap S.completion ν C
      let Phys : Set (ASDGeometry.Complement S.completion) := Subtype.val ⁻¹' (phi '' Q)
      (∀ z : Z, pc z ∈ Phys ↔ z.val ∈ Q) →
      let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → Model 4)
        ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
      ∀ (p : ℕ)
        (x y : Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0)
          2 S.measure),
        ((fun z : Z => x (pc z)) =ᵐ[cover] fun z => y (pc z)) →
        (∀ᵐ q ∂S.measure, q ∉ Phys → x q = y q) → x = y := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s Q hQ hQU C Z pc phi Phys hSat rho cover p x y hCover hOutside
  obtain ⟨hmp,_,_⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  have hInside : (fun q => x q) =ᵐ[S.measure.restrict Phys] fun q => y q :=
    (ae_eq_iff_after_pushforward hmp
      ((Lp.aestronglyMeasurable x).aemeasurable.mono_ac Measure.absolutelyContinuous_restrict)
      ((Lp.aestronglyMeasurable y).aemeasurable.mono_ac Measure.absolutelyContinuous_restrict)).mp hCover
  apply Lp.ext
  filter_upwards [ae_imp_of_ae_restrict hInside,hOutside] with q hq hqo
  by_cases h : q ∈ Phys
  · exact hq h
  · exact hqo h

/-- A continuous completed cover read with the actual core values returns
the literal native zero slot for every element of the original Sobolev
closure. This uses density of the original core, so the element need not
have any smooth representative. -/
theorem same_continuous_completed_cover_read_returns_each_original_native_zero_slot
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (s : Completion.Surface disk) (p k : ℕ),
      let V := Model 4
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart
      let pc := fun z : Z => ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z
      let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0
      let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k
      let Native := ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k
      let ofCore := ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k
      ∀ (coord : Fc ≃L[ℝ] A) (ret : Z → A →L[ℝ] J0),
        (∀ (z : Z) (v : A), ret z v = CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z p (coord.symm v))) →
        ∀ (flat : Measure V) (cover : Measure Z),
          Measure.QuasiMeasurePreserving pc cover S.measure →
          Measure.QuasiMeasurePreserving (Subtype.val : Z → V) cover flat →
          ∀ (J : Native → Lp A 2 flat), Continuous J →
            (∀ a : Core, ∃ theta : V → Fc,
              (∀ (z : Z) (v : Fin p → V), theta z.val v =
                (S.atlas.charts s).fiberIsometry z
                  (a.val.val (pc z) (fun i =>
                    ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) ∧
              ((fun z => J (ofCore a) z) =ᵐ[flat] coord ∘ theta)) →
            ∀ x : Native,
              (fun z : Z => (x : ASDDomains.JetSpace S.measure p k) 0 (pc z)) =ᵐ[cover]
                fun z => ret z (J x z.val) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s p k V Fc A Z pc J0 Core Native ofCore coord ret hRet flat cover hCover hSub J hJ hCore x
  let embed := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k
  have hx : (x : ASDDomains.JetSpace S.measure p k) ∈ closure (Set.range embed) := x.property
  obtain ⟨seq,hMem,hSeq⟩ := mem_closure_iff_seq_limit.mp hx
  choose a ha using hMem
  have hCoreLim : Tendsto (fun n => ofCore (a n)) atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => embed (a n)) atTop (𝓝 x.val)
    have heq : (fun n => embed (a n)) = seq := funext ha
    rw [heq]
    exact hSeq
  choose theta hLiteral hRead using fun n => hCore (a n)
  exact same_actual_native_core_limit_has_the_return_of_its_coordinate_zero_limit
    S hGeom s p k coord ret hRet flat cover hCover hSub a x theta hLiteral hCoreLim
      (fun n => J (ofCore (a n))) (J x) hRead
      (hJ.continuousAt.tendsto.comp hCoreLim)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
