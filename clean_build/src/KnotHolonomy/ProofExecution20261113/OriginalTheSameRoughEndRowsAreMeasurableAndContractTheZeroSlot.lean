import KnotHolonomy.ProofExecution20261113.OriginalOneFixedQuaternionReadIsIsometricOnAllFourActualEndRows
import KnotHolonomy.ProofExecution20261113.OriginalTheFourEndRowsMeasureExactlyTheSameZeroSlotDifference

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Function Bundle Manifold
open scoped Manifold BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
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
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open OriginalOneFixedQuaternionReadIsIsometricOnAllFourActualEndRows

open Filter MeasureTheory
open scoped _root_.Topology ENNReal
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalTheFourEndRowsMeasureExactlyTheSameZeroSlotDifference
open private actual_uncut_cylinder_preserves_measure from
  KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreHasItsActualUncutSpatialDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameRoughEndRowsAreMeasurableAndContractTheZeroSlot

universe u

/-- A restriction before and after transport does not enlarge the zero-slot cost. -/
private theorem strip_cost {A B D F : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup D] [NormedAddCommGroup F]
    {m m₀ : Measure A} {μ μ₀ : Measure B} {q : A → B}
    (hm : m ≤ m₀) (hq : MeasurePreserving q m₀ μ₀) (hμ : μ₀ ≤ μ)
    (y x : Lp D 2 μ) (f : A → F) (hf : AEStronglyMeasurable f m)
    (he : ∀ᵐ p ∂m, ‖f p‖ = ‖y (q p) - x (q p)‖) :
    eLpNorm f 2 m ≤ ENNReal.ofReal (dist y x) := by
  have hmeas : AEStronglyMeasurable (⇑y - ⇑x) μ₀ :=
    ((Lp.memLp y).sub (Lp.memLp x)).aestronglyMeasurable.mono_measure hμ
  calc
    eLpNorm f 2 m ≤ eLpNorm ((⇑y - ⇑x) ∘ q) 2 m :=
      eLpNorm_mono_ae hf (he.mono fun _ hp => hp.le)
    _ ≤ eLpNorm ((⇑y - ⇑x) ∘ q) 2 m₀ := eLpNorm_mono_measure _ hm
    _ = eLpNorm (⇑y - ⇑x) 2 μ₀ := eLpNorm_comp_measurePreserving hmeas hq
    _ ≤ eLpNorm (⇑y - ⇑x) 2 μ := eLpNorm_mono_measure _ hμ
    _ = edist y x := (Lp.edist_def y x).symm
    _ = ENNReal.ofReal (dist y x) := Lp.edist_dist y x

/-- The subsequence belongs only to the measurability proof. The target function
is the specified physical representative everywhere. -/
private theorem measurable_from_rows {A B D F : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup D] [NormedAddCommGroup F]
    {m : Measure A} {μ : Measure B} (q : A → B)
    (hlift : ∀ R : B → Prop, (∀ᵐ z ∂μ, R z) → ∀ᵐ p ∂m, R (q p))
    (x : Lp D 2 μ) (v : ℕ → Lp D 2 μ) (hv : Tendsto v atTop (𝓝 x))
    (f : A → F) (w : ℕ → A → F) (hw : ∀ j, AEStronglyMeasurable (w j) m)
    (he : ∀ j, ∀ᵐ p ∂m, ‖w j p - f p‖ = ‖v j (q p) - x (q p)‖) :
    AEStronglyMeasurable f m := by
  obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n => w (k n)) (fun n => hw (k n))
  filter_upwards [hlift _ hk, ae_all_iff.mpr he] with p hp hrow
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact (tendsto_iff_norm_sub_tendsto_zero.mp hp).congr'
    (Eventually.of_forall fun n => (hrow (k n)).symm)

theorem the_same_rough_end_rows_are_measurable_and_contract_the_zero_slot :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (_hν : 0 < (ν : ℝ)) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (_hψ : ∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement G
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let η := ψ.comp SU2HilbertTrace.toMatrix
    let Y := EndBase K e
    let r (t : ℝ) : Completion.PositiveTime :=
      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
    let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
      actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
    let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
    letI : MeasurableSpace P := borel P
    let Z (T : ASDAdjoint.CovariantTensor E 1) (q : P) :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (T q)
    ∀ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
      ActualUncutEndRead S e c →
    ∀ a b : ℝ, 1 < a →
    let m := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
    ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor E 1),
      ((fun q => x.val 0 q) =ᵐ[S.measure] Z T) →
    MemLp (X T) 2 m ∧
    ∀ (y : S.Configuration) (U : ASDAdjoint.CovariantTensor E 1),
      ((fun q => y.val 0 q) =ᵐ[S.measure] Z U) →
      eLpNorm (fun p => X U p - X T p) 2 m ≤ ENNReal.ofReal (dist y x) := by
  intro K disk ν omega S hGeom hν e ψ hψ
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement G
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let η := ψ.comp SU2HilbertTrace.toMatrix
  let Y := EndBase K e
  let r (t : ℝ) : Completion.PositiveTime :=
    ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
  let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
    actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
  let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
      PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
    WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
  letI : MeasurableSpace P := borel P
  let Z (T : ASDAdjoint.CovariantTensor E 1) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
      ASDDomains.coefficientBasis (T q)
  refine fun c hc a b ha => ?_
  let m := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
  let μ := endBaseVolume K ν e
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite _ hν
  let m₀ := uncutRealTimeProduct K ν e
  have hm : m ≤ m₀ := by
    change ((volume : Measure ℝ).restrict (Icc a b)).prod μ ≤
      ((volume : Measure ℝ).restrict (Ioi 1)).prod μ
    exact Measure.prod_mono (Measure.restrict_mono
      (show Icc a b ⊆ Ioi (1 : ℝ) from fun _ ht => ha.trans_le ht.1) le_rfl) le_rfl
  have hClock : ∀ᵐ p : ℝ × Y ∂m, 1 < p.1 := by
    apply ae_mono hm
    exact (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))) (ν := μ)).ae
        (ae_restrict_mem measurableSet_Ioi)
  let q (p : ℝ × Y) : P := (c (endTimeCylinder K e p)).val
  have hq (p : ℝ × Y) (ht : 1 < p.1) :
      q p = ASDGeometry.endPoint G e (p.2.val, r p.1)
        (actual_boundary_cylinder_is_off_surface G e (p.2, r p.1)) := by
    apply Subtype.ext
    simpa only [q, canonicalEndPoint, endTimeCylinder, dite_eq_left ht,
      r, max_eq_right ht.le, ASDGeometry.endPoint] using hc.1 (endTimeCylinder K e p)
  have hMP : MeasurePreserving q m₀ (S.measure.restrict (nativeEndRegion G e)) :=
    actual_uncut_cylinder_preserves_measure S e c hc
  have hμ : S.measure.restrict (nativeEndRegion G e) ≤ S.measure :=
    Measure.restrict_le_self
  have hlift (R : P → Prop) (hR : ∀ᵐ z ∂S.measure, R z) :
      ∀ᵐ p ∂m, R (q p) :=
    ae_mono hm (hMP.quasiMeasurePreserving.ae (ae_mono hμ hR))
  have hM := one_fixed_quaternion_read_is_isometric_on_all_four_actual_end_rows
    S hGeom hν e ψ hψ
  have hN := the_four_end_rows_measure_exactly_the_same_zero_slot_difference
    S hGeom hν e ψ hψ
  have hdiff (y : S.Configuration) (U : ASDAdjoint.CovariantTensor E 1)
      (hy : (fun z => y.val 0 z) =ᵐ[S.measure] Z U)
      (x : S.Configuration) (T : ASDAdjoint.CovariantTensor E 1)
      (hx : (fun z => x.val 0 z) =ᵐ[S.measure] Z T) :
      ∀ᵐ p ∂m, ‖X U p - X T p‖ = ‖y.val 0 (q p) - x.val 0 (q p)‖ := by
    filter_upwards [hClock, hlift _ hy, hlift _ hx] with p ht hy' hx'
    change y.val 0 (q p) = Z U (q p) at hy'
    change x.val 0 (q p) = Z T (q p) at hx'
    rw [hy', hx', hq p ht]
    exact (hN U T p ht).2.1
  have hcore (s : ActualCore S) :
      (fun z => (actualCoreOf S s).val 0 z) =ᵐ[S.measure] Z s.val.val := by
    filter_upwards [(s.val.property.2 (0 : Fin ((S.order - 1) + 1))).coeFn_toLp]
      with z hz
    refine hz.trans ?_
    let T := s.val.val
    have hjet : CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val T 0 z = fun v => T z v := by
      funext v
      simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
        FiberBundle.extend_apply_self]
    calc
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T 0 z =
          (1 : ℝ) • Z T z :=
        LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
          ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) T 0 z (T z) hjet
      _ = Z T z := one_smul ℝ _
  have hmeas (x : S.Configuration) (T : ASDAdjoint.CovariantTensor E 1)
      (hx : (fun z => x.val 0 z) =ᵐ[S.measure] Z T) :
      AEStronglyMeasurable (X T) m := by
    obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp x.property
    choose s hs using hv
    have ht : Tendsto (fun j => (actualCoreOf S (s j)).val) atTop (𝓝 x.val) :=
      hlim.congr' (Eventually.of_forall fun j => (hs j).symm)
    have ht₀ : Tendsto (fun j => (actualCoreOf S (s j)).val 0) atTop (𝓝 (x.val 0)) :=
      ((PiLp.continuous_apply 2 _ 0).tendsto x.val).comp ht
    apply measurable_from_rows q hlift (x.val 0) _ ht₀ (X T)
      (fun j => X (s j).val.val)
    · intro j
      exact ((hM.2 _).1 (s j).val.property.1).aestronglyMeasurable
    · intro j
      exact hdiff _ _ (hcore (s j)) x T hx
  refine fun x T hx => ⟨?_, ?_⟩
  · have hbound : ∀ᵐ p ∂m, ‖X T p‖ ≤ ‖x.val 0 (q p)‖ := by
      filter_upwards [hClock, hlift _ hx] with p ht hz
      change x.val 0 (q p) = Z T (q p) at hz
      rw [hz, hq p ht]
      exact ((hM.2 T).2 p ht).1.le
    have hpull := (((Lp.memLp (x.val 0)).mono_measure hμ).comp_measurePreserving
      hMP).mono_measure hm
    exact hpull.mono (hmeas x T hx) hbound
  · intro y U hy
    have hsub := (hmeas y U hy).sub (hmeas x T hx)
    exact (strip_cost hm hMP hμ (y.val 0) (x.val 0)
      (fun p => X U p - X T p) hsub (hdiff y U hy x T hx)).trans
        (ENNReal.ofReal_le_ofReal (PiLp.dist_apply_le y.val x.val 0))

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (_hν : 0 < (ν : ℝ)) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (_hψ : ∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement G
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let η := ψ.comp SU2HilbertTrace.toMatrix
    let Y := EndBase K e
    let r (t : ℝ) : Completion.PositiveTime :=
      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
    let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
      actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
    let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
    letI : MeasurableSpace P := borel P
    let Z (T : ASDAdjoint.CovariantTensor E 1) (q : P) :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (T q)
    ∀ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
      ActualUncutEndRead S e c →
    ∀ a b : ℝ, 1 < a →
    let m := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
    ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor E 1),
      ((fun q => x.val 0 q) =ᵐ[S.measure] Z T) →
    MemLp (X T) 2 m ∧
    ∀ (y : S.Configuration) (U : ASDAdjoint.CovariantTensor E 1),
      ((fun q => y.val 0 q) =ᵐ[S.measure] Z U) →
      eLpNorm (fun p => X U p - X T p) 2 m ≤ ENNReal.ofReal (dist y x) := the_same_rough_end_rows_are_measurable_and_contract_the_zero_slot.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameRoughEndRowsAreMeasurableAndContractTheZeroSlot
