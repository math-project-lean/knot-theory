import KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
import KnotHolonomy.ProofExecution20261113.OriginalPerturbationGradientsConvergeOnTheirActualTwoEnds
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
open Set Filter Function Bundle MeasureTheory Manifold
open scoped _root_.Topology ENNReal BigOperators ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalPerturbationGradientBochnerBridge
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open Pro002Resume.OriginalEndSmoothMap

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDRegularSourcePRO002NativeEndTensorFrameNorm
open OriginalASDRegularSourcePRO002NativeEndSpatialTangent
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDPerturbedCoreHasItsActualEndRestrictions
open Pro002Resume.OriginalEndJointRankOneCoefficients

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreHasItsActualUncutSpatialDifference

universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

abbrev OriginalEndRestriction (S : ASDSetup.Raw.{u} disk ν omega) (a : ActualCore S) :=
  EndRestrictionOutput S (CobordismPerturbations.coreConnection S a)

/-- On the half-line this is the physical spatial connection minus the
restriction of the original reference, in the same finite native frame. -/
def actualCoreSpatialDifference (S : ASDSetup.Raw.{u} disk ν omega) (a : ActualCore S)
    (R : OriginalEndRestriction S a) (e : Bool) (z : ℝ × EndBase K e) : Triples :=
  if ht : 1 < z.1 then
    formRows ν (R.connection e ⟨z.1,zero_lt_one.trans ht⟩ ht) z.2 -
      formRows ν (S.boundary e) z.2
  else 0

private theorem actual_uncut_cylinder_preserves_measure
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)) :
    letI : MeasurableSpace (NativeP S) := borel _
    ActualUncutEndRead S e c →
    MeasurePreserving (fun z : ℝ × EndBase K e => (c (endTimeCylinder K e z)).val)
      (uncutRealTimeProduct K ν e) (S.measure.restrict (nativeEndRegion S.completion e)) := by
  letI : MeasurableSpace (NativeP S) := borel _
  rintro ⟨_, ht, hj, hTmap, hJmap⟩
  let u₀ (r : ℝ) : ℝ := if 1 < r then r else 2
  have hU : Measurable u₀ :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const
  let t₀ (r : ℝ) : NativeEndTime := ⟨u₀ r, by
    by_cases hr : 1 < r <;> simp [u₀,hr]⟩
  have hInvM : Measurable (endTimeCylinder K e) := by
    rw [show endTimeCylinder K e = (fun z => (z.2,t₀ z.1)) from funext fun z => by
      refine Prod.ext rfl (Subtype.ext ?_)
      by_cases hr : 1 < z.1 <;> simp [endTimeCylinder,t₀,u₀,hr]]
    exact measurable_snd.prodMk ((hU.subtype_mk : Measurable t₀).comp measurable_fst)
  have hInv : MeasurePreserving (endTimeCylinder K e)
      (uncutRealTimeProduct K ν e) (nativeEndCylinderVolume K ν e) := by
    refine ⟨hInvM,?_⟩
    rw [← hTmap, Measure.map_map hInvM ht.measurable]
    rw [show endTimeCylinder K e ∘ endTimeProduct K e = id from
      funext fun z => endTimeCylinder_endTimeProduct z, Measure.map_id]
  exact (show MeasurePreserving (fun x : NativeEndCylinder K e => (c x).val)
      (nativeEndCylinderVolume K ν e) (S.measure.restrict (nativeEndRegion S.completion e))
    from ⟨hj.measurable,hJmap⟩).comp hInv

private def insertedTraceColour (i : Fin 3) : SU2HilbertTrace.HilbertSU2 →L[ℝ] Triples :=
  (show SU2HilbertTrace.HilbertSU2 →ₗ[ℝ] Triples from
    { toFun := fun x => WithLp.toLp 2 fun j =>
        if j.1 = i then (Real.sqrt 2)⁻¹ • (SU2HilbertTrace.toMatrix x) j.2.1 j.2.2 else 0
      map_add' := by
        intro x y
        apply PiLp.ext
        intro j
        by_cases h : j.1 = i
        · change (if j.1 = i then (Real.sqrt 2)⁻¹ •
                (SU2HilbertTrace.toMatrix (x + y)) j.2.1 j.2.2 else 0) =
              (if j.1 = i then (Real.sqrt 2)⁻¹ •
                (SU2HilbertTrace.toMatrix x) j.2.1 j.2.2 else 0) +
              (if j.1 = i then (Real.sqrt 2)⁻¹ •
                (SU2HilbertTrace.toMatrix y) j.2.1 j.2.2 else 0)
          simp only [ite_eq_left h, map_add, Matrix.add_apply, smul_add]
        · simp [h]
      map_smul' := by
        intro t x
        apply PiLp.ext
        intro j
        by_cases h : j.1 = i
        · change (if j.1 = i then (Real.sqrt 2)⁻¹ •
                (SU2HilbertTrace.toMatrix (t • x)) j.2.1 j.2.2 else 0) =
              t • (if j.1 = i then (Real.sqrt 2)⁻¹ •
                (SU2HilbertTrace.toMatrix x) j.2.1 j.2.2 else 0)
          simp only [ite_eq_left h, map_smul, Matrix.smul_apply]
          exact smul_comm _ _ _
        · simp [h] }).toContinuousLinearMap

private theorem insertedTraceColour_sum (v : Fin 3 → SU2HilbertTrace.HilbertSU2) :
    (∑ i, insertedTraceColour i (v i)) = traceRows (fun i => SU2HilbertTrace.toMatrix (v i)) := by
  apply PiLp.ext
  intro j
  let ev : Triples →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin 3 × Fin 2 × Fin 2 => ℂ) j
  change ev (∑ i, insertedTraceColour i (v i)) = _
  rw [map_sum]
  change (∑ i : Fin 3,
    if j.1 = i then (Real.sqrt 2)⁻¹ • (SU2HilbertTrace.toMatrix (v i)) j.2.1 j.2.2 else 0) = _
  simp [traceRows, Finset.sum_ite_eq]

private theorem traceRows_difference (v w : Fin 3 → Matrix2) :
    traceRows (fun i => v i - w i) = traceRows v - traceRows w := by
  apply PiLp.ext
  intro j
  simp [traceRows, PiLp.sub_apply, smul_sub]

open private matrixAction from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open private original_color_eq_of_all_original_fiber_actions from
  KnotHolonomy.ProofExecution20261113.OriginalBodyAxialGeometryGerms

private theorem actualNativeColourFromSameFramedAction
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
      let q := ASDGeometry.endPoint G side p hp
      ∀ (T : ASDAdjoint.Fiber E q) (B : su2),
        (∀ z : E.Fiber q,
          matrixAction (B : Matrix2) (ASDReference.endCoefficient E side q z) =
          ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ T z)) →
        AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficientLinear E side q T) = SU2HilbertTrace.toActual.symm B := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  dsimp only
  intro p hp T B hAction
  let q := ASDGeometry.endPoint G side p hp
  have hb : q.val ∈ (if side then E.outer else E.inner).baseSet := by
    let ep : UnitS3 × Completion.EndTime := (p.1,Completion.positiveTimeToEndTime p.2)
    cases side
    · exact E.inner_end ⟨ep,rfl⟩
    · exact E.outer_end ⟨ep,rfl⟩
  obtain ⟨U,hU⟩ := original_actual_end_framing_is_unitary E side p hp
  obtain ⟨V,hV⟩ := original_actual_end_adjoint_framing_from_existing_unitary_conjugation E side p hp
  have hConj : ASDAdjoint.AdjointFiber.realEndInclusion SU2Model (V T) =
      (originalActualEndomorphismCoefficient E side q T).restrictScalars ℝ := by
    change (ASDAdjoint.AdjointFiber.toEnd SU2Model (V T)).restrictScalars ℝ = _
    rw [hV T]
  have hTV : originalActualAdjointEndCoefficientLinear E side q T = V T := by
    rw [original_actual_adjoint_end_coefficient_linear_full_value]
    change originalModelAdjointCoefficientRetraction
      ((originalActualEndomorphismCoefficient E side q T).restrictScalars ℝ) = V T
    rw [← hConj,original_model_adjoint_coefficient_retraction_full_value]
  rw [hTV]
  apply original_color_eq_of_all_original_fiber_actions
  intro x
  let z := U.symm x
  have hRead : ASDReference.endCoefficient E side q z = x :=
    (hU z).symm.trans (U.apply_symm_apply x)
  have hz : (if side then E.outer.symmL ℂ q.val x else E.inner.symmL ℂ q.val x) = z := by
    have hr := original_actual_end_framing_inverse_value E side q hb z
    rw [hRead] at hr
    exact hr
  have hs := original_actual_endomorphism_coefficient_full_value E side q hb T x
  change originalActualEndomorphismCoefficient E side q T x =
    ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ T ((if side then E.outer.symmL ℂ q.val x else E.inner.symmL ℂ q.val x))) at hs
  rw [hz] at hs
  rw [hConj]
  exact hs.trans ((hAction z).symm.trans (congrArg (matrixAction (B : Matrix2)) hRead))

theorem the_same_actual_smooth_core_has_its_uncut_spatial_L2_difference :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (a : ActualCore S) (R : EndRestrictionOutput S (CobordismPerturbations.coreConnection S a))
      (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      MemLp (fun z : ℝ × EndBase K e => if ht : 1 < z.1 then
        formRows ν (R.connection e ⟨z.1,zero_lt_one.trans ht⟩ ht) z.2 -
          formRows ν (S.boundary e) z.2 else 0) 2 (uncutRealTimeProduct K ν e) ∧
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (1 : ℝ))), ∀ ht : 1 < t,
        MemLp (fun y => formRows ν (R.connection e ⟨t,zero_lt_one.trans ht⟩ ht) y -
          formRows ν (S.boundary e) y) 2 (endBaseVolume K ν e) := by
  classical
  intro K disk ν omega S hGeom a R e c hc
  let G := S.completion
  let P := NativeP S
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let Y := EndBase K e
  let μ := endBaseVolume K ν e
  let τ := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
  let m := uncutRealTimeProduct K ν e
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hGeom.metric.1
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite _ hν
  let H := SU2HilbertTrace.HilbertSU2
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : MeasurableSpace Triples := borel Triples
  letI : BorelSpace Triples := ⟨rfl⟩
  let r (t : ℝ) (ht : 1 < t) : Completion.PositiveTime := ⟨t,zero_lt_one.trans ht⟩
  let off (y : Y) (t : Completion.PositiveTime) :=
    actual_boundary_cylinder_is_off_surface G e (y,t)
  let q (z : ℝ × Y) : P := (c (endTimeCylinder K e z)).val
  have hq (z : ℝ × Y) (ht : 1 < z.1) : q z = ASDGeometry.endPoint G e (z.2.val,r z.1 ht)
      (off z.2 (r z.1 ht)) := by
    apply Subtype.ext
    simpa only [q,canonicalEndPoint,endTimeCylinder,dite_eq_left ht,r,ASDGeometry.endPoint] using
      hc.1 (endTimeCylinder K e z)
  have hMP := actual_uncut_cylinder_preserves_measure S e c hc
  let T : ASDAdjoint.CovariantTensor S.bundle 1 := a.val.val
  let Z (x : P) := CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) (p := 1) ASDAdjoint.AdjointModel
    S.metricData.metric x ASDDomains.coefficientBasis (T x)
  have hZ : MemLp Z 2 S.measure := by
    have hz : MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T 0) 2 S.measure :=
      a.val.property.2 (0 : Fin ((S.order - 1) + 1))
    refine hz.ae_eq (Filter.Eventually.of_forall fun x => ?_)
    have hjet : CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val T 0 x = fun v => T x v := by
      funext v
      simp only [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,
        FiberBundle.extend_apply_self]
    calc
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T 0 x =
          (1 : ℝ) • Z x :=
        LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
          ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) T 0 x (T x) hjet
      _ = Z x := one_smul ℝ _
  let row (z : Y × Completion.PositiveTime) :=
    actualEndRankOneCoefficients S.bundle e (ν : ℝ) 1 T z
  have hColour (y : Y) (t : Completion.PositiveTime) (i : Fin 3) :
      row (y,t) i.succ = AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear S.bundle e
          (ASDGeometry.endPoint G e (y.val,t) (off y t))
          (T (ASDGeometry.endPoint G e (y.val,t) (off y t))
            (fun _ : Fin 1 => actualEndMetricFrame S e (y.val,t) (off y t) 1 i.succ))) := by
    let I : ASDAdjoint.AdjointModel → H := AdjointModelIdentification.modelIdentification.val
    let x := ASDGeometry.endPoint S.completion e (y.val,t) (off y t)
    let v : Fin 1 → TangentSpace (𝓡 4) x :=
      fun _ => actualEndMetricFrame S e (y.val,t) (off y t) 1 i.succ
    change row (y,t) i.succ = I (originalActualAdjointEndCoefficientLinear S.bundle e x (T x v))
    calc
      row (y,t) i.succ = I (originalActualAdjointEndCoefficient S.bundle e x (T x v)) :=
        actualEndRankOneCoefficients_apply S.bundle e (ν : ℝ) 1 T (y,t) i.succ
      _ = I (originalActualAdjointEndCoefficientLinear S.bundle e x (T x v)) :=
        (congrArg I (original_actual_adjoint_end_coefficient_linear_full_value
          S.bundle e x (T x v))).symm
  let f (i : Fin 3) (z : ℝ × Y) : H :=
    if ht : 1 < z.1 then row (z.2,r z.1 ht) i.succ else 0
  have hClock : ∀ᵐ z : ℝ × Y ∂m, 1 < z.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := τ) (ν := μ)).ae
      (ae_restrict_mem measurableSet_Ioi)
  have hfmeas (i : Fin 3) : AEStronglyMeasurable (f i) m := by
    let t (s : ℝ) : Completion.PositiveTime := ⟨max 1 s,zero_lt_one.trans_le (le_max_left 1 s)⟩
    have hT : Continuous t := (continuous_const.max continuous_id).subtype_mk _
    have hT' (s : ℝ) (hs : 1 < s) : t s = r s hs := Subtype.ext (max_eq_right hs.le)
    have hc : Continuous row :=
      (original_rank_one_end_coefficients_are_jointly_smooth
        S.bundle S.adjoint e hν.ne' 1 T a.val.property.1).continuous
    have hm := ((PiLp.continuous_apply 2 _ i.succ).comp
      (hc.comp (continuous_snd.prodMk (hT.comp continuous_fst)))).aestronglyMeasurable (μ := m)
    apply hm.congr
    filter_upwards [hClock] with z hz
    have hz' : 1 < z.1 := hz
    change row (z.2,t z.1) i.succ = f i z
    calc
      row (z.2,t z.1) i.succ = row (z.2,r z.1 hz') i.succ :=
        congrArg (fun s : Completion.PositiveTime => row (z.2,s) i.succ) (hT' z.1 hz')
      _ = f i z := (show f i z = row (z.2,r z.1 hz') i.succ from dite_eq_left hz').symm
  have hfbound (i : Fin 3) : ∀ᵐ z : ℝ × Y ∂m, ‖f i z‖ ≤ ‖Z (q z)‖ := by
    filter_upwards [hClock] with z hz
    let p : UnitS3 × Completion.PositiveTime := (z.2.val,r z.1 hz)
    let hp := off z.2 (r z.1 hz)
    let x := ASDGeometry.endPoint G e p hp
    obtain ⟨iso,hIso,_,_⟩ := same_original_end_fiber_coefficient_has_its_actual_isometric_inverse S e p hp
    rw [hq z hz, show f i z = row (z.2,r z.1 hz) i.succ by simp only [f,dite_eq_left hz],
      hColour,← hIso,LinearIsometryEquiv.norm_map]
    change ‖T x (fun _ : Fin 1 => actualEndMetricFrame S e p hp 1 i.succ)‖ ≤ ‖Z x‖
    exact (same_original_all_rank_end_frame_has_exact_native_energy_and_component_bounds
      S hGeom hν e p hz hp 1 1 (T x)).2 (fun _ => i.succ)
  have hZEnd := (hZ.mono_measure (Measure.restrict_le_self :
    S.measure.restrict (nativeEndRegion G e) ≤ S.measure)).comp_measurePreserving hMP
  have hf (i : Fin 3) : MemLp (f i) 2 m := hZEnd.mono (hfmeas i) (hfbound i)
  have hp : MemLp (fun z : ℝ × Y => ∑ i : Fin 3, insertedTraceColour i (f i z)) 2 m :=
    memLp_finsetSum Finset.univ fun i _ =>
    (insertedTraceColour i).comp_memLp' (hf i)
  obtain ⟨R₀,hR₀⟩ :=
    the_original_perturbed_core_has_its_actual_end_restrictions S hGeom a
  have hMatrix (y : Y) (t : Completion.PositiveTime) (ht : 1 < t.val) (i : Fin 3) :
      SU2HilbertTrace.toMatrix (row (y,t) i.succ) =
        (R.connection e t ht).val y (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y i) -
        (S.boundary e).val y (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y i) := by
    let p : UnitS3 × Completion.PositiveTime := (y.val,t)
    let hp := off y t
    let x := ASDGeometry.endPoint G e p hp
    let w := patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y i
    let v : TangentSpace Completion.ambientEndModel p := (w,0)
    let T₀ := T x ![ASDGeometry.endVector G e p hp v]
    have hY : ASDGeometry.endBoundaryPoint G e p hp = y := Subtype.ext rfl
    have hYslot : ASDGeometry.endSpatialVector G e p hp v = w :=
      same_original_end_spatial_tangent_is_the_actual_product_projection G e p hp v
    have hUnique : R₀.connection e t ht = R.connection e t ht := by
      cases e
      · exact R.unique false t ht (R₀.connection false t ht) (R₀.equation false t ht)
      · exact (KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreConsumesItsActualZeroTrace.same_core_outgoing_normalized_slice_is_independent_of_original_restriction_output
          S a R R₀ t ht).1
    letI : LieRing Matrix2 := LieRing.ofAssociativeRing
    let D : su2 := ⟨(R.connection e t ht).val y w - (S.boundary e).val y w,
      su2.sub_mem ((R.connection e t ht).property.1 y w) ((S.boundary e).property.1 y w)⟩
    have hAct (z : S.bundle.Fiber x) :
        matrixAction (D : Matrix2) (ASDReference.endCoefficient S.bundle e x z) =
          ASDReference.endCoefficient S.bundle e x (ASDAdjoint.AdjointFiber.toEnd _ T₀ z) := by
      have h₀ := hR₀ e t ht p rfl hp v rfl z
      dsimp only at h₀
      rw [hYslot,hY,hUnique] at h₀
      exact h₀
    have hLiteral : (fun _ : Fin 1 => actualEndMetricFrame S e p hp 1 i.succ) =
        ![ASDGeometry.endVector G e p hp v] := by
      funext j
      fin_cases j
      simp only [actualEndMetricFrame,Fin.cons_succ,v,w]
      rfl
    have hColor := actualNativeColourFromSameFramedAction S.bundle e p hp T₀ D hAct
    rw [hColour]
    change SU2HilbertTrace.toMatrix (AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle e x
        (T x (fun _ : Fin 1 => actualEndMetricFrame S e p hp 1 i.succ)))) = _
    rw [hLiteral,show T x ![ASDGeometry.endVector G e p hp v] = T₀ from rfl,
      hColor,SU2HilbertTrace.toMatrix_symm]
  have hrow : (fun z : ℝ × Y => ∑ i, insertedTraceColour i (f i z)) =
      actualCoreSpatialDifference S a R e := by
    funext z
    rw [insertedTraceColour_sum]
    by_cases hz : 1 < z.1
    · let A := R.connection e (r z.1 hz) hz
      let B := S.boundary e
      let w (i : Fin 3) := patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 z.2 i
      have hF (i : Fin 3) : f i z = row (z.2,r z.1 hz) i.succ := dite_eq_left hz
      have hRight : actualCoreSpatialDifference S a R e z = formRows ν A z.2 - formRows ν B z.2 :=
        dite_eq_left hz
      calc
        traceRows (fun i => SU2HilbertTrace.toMatrix (f i z)) =
            traceRows (fun i => A.val z.2 (w i) - B.val z.2 (w i)) :=
          congrArg traceRows (funext fun i =>
            (congrArg SU2HilbertTrace.toMatrix (hF i)).trans (hMatrix z.2 (r z.1 hz) hz i))
        _ = formRows ν A z.2 - formRows ν B z.2 :=
          traceRows_difference (fun i => A.val z.2 (w i)) (fun i => B.val z.2 (w i))
        _ = actualCoreSpatialDifference S a R e z := hRight.symm
    · simp only [f,dite_eq_right hz,actualCoreSpatialDifference,map_zero]
      apply PiLp.ext
      intro j
      simp [traceRows]
  have hprod : MemLp (actualCoreSpatialDifference S a R e) 2 m := by
    rw [← hrow]
    exact hp
  refine ⟨show MemLp (actualCoreSpatialDifference S a R e) 2 m from hprod,?_⟩
  obtain ⟨L,_,hL,_,_⟩ := square_product_read_has_measurable_spatial_l2_slices
    (show MemLp (actualCoreSpatialDifference S a R e) 2 (τ.prod μ) from hprod)
  filter_upwards [hL] with t ht
  intro ht'
  exact (Lp.memLp (L t)).ae_eq (ht.mono fun y hy => by
    simpa only [actualCoreSpatialDifference,dite_eq_left ht'] using hy)

end KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreHasItsActualUncutSpatialDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreHasItsActualUncutSpatialDifference

universe u

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (a : ActualCore S) (R : EndRestrictionOutput S (CobordismPerturbations.coreConnection S a))
      (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      MemLp (fun z : ℝ × EndBase K e => if ht : 1 < z.1 then
        formRows ν (R.connection e ⟨z.1,zero_lt_one.trans ht⟩ ht) z.2 -
          formRows ν (S.boundary e) z.2 else 0) 2 (uncutRealTimeProduct K ν e) ∧
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (1 : ℝ))), ∀ ht : 1 < t,
        MemLp (fun y => formRows ν (R.connection e ⟨t,zero_lt_one.trans ht⟩ ht) y -
          formRows ν (S.boundary e) y) 2 (endBaseVolume K ν e) := the_same_actual_smooth_core_has_its_uncut_spatial_L2_difference.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreHasItsActualUncutSpatialDifference
