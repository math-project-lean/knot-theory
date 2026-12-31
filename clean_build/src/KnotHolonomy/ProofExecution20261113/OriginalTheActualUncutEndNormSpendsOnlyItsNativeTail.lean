import KnotHolonomy.ProofExecution20261113.OriginalOneFixedQuaternionReadIsIsometricOnAllFourActualEndRows
import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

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

open MeasureTheory Filter
open scoped _root_.Topology ENNReal
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualUncutEndNormSpendsOnlyItsNativeTail

universe u

/-- Restrict the cylinder exactly once, on the common source of the two embeddings.
The resulting physical measure is bounded by the prescribed tail even if the
physical region does not exhaust that tail. -/
private theorem restricted_pushforwards
    {C W P : Type*} [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace P]
    (ρ : Measure C) (σ : Measure W) (m : Measure P)
    (τ : C → W) (j : C → P)
    (hτ : MeasurableEmbedding τ) (hj : MeasurableEmbedding j)
    (hσ : ρ.map τ = σ) (hm : ρ.map j ≤ m)
    (B : Set W) (D : Set P) (hsub : τ ⁻¹' B ⊆ j ⁻¹' D) :
    let ρ₀ := ρ.restrict (τ ⁻¹' B)
    ρ₀.map τ = σ.restrict B ∧ ρ₀.map j ≤ m.restrict D := by
  constructor
  · rw [← hσ, hτ.restrict_map]
  · calc
      _ ≤ (ρ.restrict (j ⁻¹' D)).map j :=
        Measure.map_mono (Measure.restrict_mono_set ρ hsub) hj.measurable
      _ = (ρ.map j).restrict D := (hj.restrict_map ρ D).symm
      _ ≤ m.restrict D := Measure.restrict_mono_measure hm D

/-- Transfer the exact scalar readout first. The comparison with the L²
representative is only almost everywhere on the physical side. -/
private theorem transport_readout
    {C W P : Type*} [MeasurableSpace C] [MeasurableSpace W] [MeasurableSpace P]
    (ρ : Measure C) (σ : Measure W) (m : Measure P)
    (τ : C → W) (j : C → P)
    (hτ : MeasurableEmbedding τ) (hj : MeasurableEmbedding j)
    (hσ : ρ.map τ = σ) (hm : ρ.map j ≤ m)
    (f : W → ℝ) (g z F : P → ℝ)
    (hread : ∀ x, f (τ x) = g (j x))
    (hz : AEMeasurable z m) (heq : g =ᵐ[m] z)
    (hle : ∀ p, z p ^ 2 ≤ F p)
    (hnn : ∀ p, 0 ≤ F p) (hi : Integrable F m) :
    AEMeasurable f σ ∧
    (∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂σ) ≤ ENNReal.ofReal (∫ q, F q ∂m) := by
  have hg : AEMeasurable g m := hz.congr heq.symm
  rw [← hσ]
  constructor
  · apply hτ.aemeasurable_map_iff.mpr
    have he : f ∘ τ = g ∘ j := funext hread
    rw [he]
    exact hj.aemeasurable_map_iff.mp (hg.mono_measure hm)
  · rw [hτ.lintegral_map, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn)]
    calc
      _ = ∫⁻ x, ENNReal.ofReal (g (j x) ^ 2) ∂ρ := by
        apply lintegral_congr
        intro x
        rw [hread]
      _ = ∫⁻ q, ENNReal.ofReal (g q ^ 2) ∂ρ.map j :=
        (hj.lintegral_map (μ := ρ) (fun q => ENNReal.ofReal (g q ^ 2))).symm
      _ ≤ ∫⁻ q, ENNReal.ofReal (g q ^ 2) ∂m := lintegral_mono' hm le_rfl
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [heq] with q hq
        exact ENNReal.ofReal_le_ofReal ((congrArg (fun t : ℝ => t ^ 2) hq).le.trans (hle q))

private theorem slab_restriction
    (K : Representative) (ν : ℕ) (e : Bool) (a b : ℝ) (ha : 1 < a) :
    (uncutRealTimeProduct K ν e).restrict (Icc a b ×ˢ (univ : Set (EndBase K e))) =
      ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e) := by
  letI : SFinite (endBaseVolume K ν e) := by dsimp [endBaseVolume]; infer_instance
  have hsub : Icc a b ⊆ Ioi (1 : ℝ) := fun _ hp => ha.trans_le hp.1
  unfold uncutRealTimeProduct
  rw [← Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict_of_subset hsub]

private theorem physical_slab
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c)
    (a b r₀ : ℝ) (ha : 1 < a) (hr : r₀ ≤ a) :
    letI : MeasurableSpace (NativeP S) := borel _
    let ρ := (nativeEndCylinderVolume K ν e).restrict
      (endTimeProduct K e ⁻¹' (Icc a b ×ˢ (univ : Set (EndBase K e))))
    ρ.map (endTimeProduct K e) =
      ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e) ∧
    ρ.map (fun x => (c x).val) ≤
      S.measure.restrict {q : NativeP S | r₀ ≤ actualCompletedHeight disk q.val} := by
  letI : MeasurableSpace (NativeP S) := borel _
  let j := fun x : NativeEndCylinder K e => (c x).val
  let B := Icc a b ×ˢ (univ : Set (EndBase K e))
  let D := {q : NativeP S | r₀ ≤ actualCompletedHeight disk q.val}
  obtain ⟨hp, ht, hj, htime, hphys⟩ := hc
  have hsub : endTimeProduct K e ⁻¹' B ⊆ j ⁻¹' D := by
    intro x hx
    have hax : a ≤ x.2.val := hx.1.1
    have hpoint : (j x).val = canonicalEndPoint (disk := disk) e x := hp x
    change r₀ ≤ actualCompletedHeight disk (j x).val
    rw [hpoint]
    exact (hr.trans hax).trans_eq (actualCompletedHeight_openEnd disk e
      (x.1.val, ⟨x.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) x.2.property⟩)).symm
  have hdom : (nativeEndCylinderVolume K ν e).map j ≤ S.measure :=
    hphys.le.trans Measure.restrict_le_self
  obtain ⟨htime', hphys'⟩ := restricted_pushforwards
    (nativeEndCylinderVolume K ν e) (uncutRealTimeProduct K ν e) S.measure
    (endTimeProduct K e) j ht hj htime hdom B D hsub
  exact ⟨htime'.trans (slab_restriction K ν e a b ha), hphys'⟩

theorem the_actual_uncut_end_norm_spends_only_its_native_tail :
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
    letI : MeasurableSpace P := borel _
    ∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e)),
      ActualUncutEndRead S e c →
    ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor E 1),
      ASDDomains.PhysicalRealization E S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x T →
    ∀ (a b r₀ : ℝ), 1 < a → r₀ ≤ a →
      let μ := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
      let F := fun q : P => ∑ j, ‖x.val j q‖ ^ 2
      AEMeasurable (fun p => ‖X T p‖) μ ∧
      (∫⁻ p, ENNReal.ofReal (‖X T p‖ ^ 2) ∂μ) ≤
        ENNReal.ofReal (∫ q in {q : P | r₀ ≤ actualCompletedHeight disk q.val}, F q ∂S.measure) := by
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
  letI : MeasurableSpace P := borel _
  refine fun c hc x T hx a b r₀ ha hr => ?_
  let μ := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
  let F := fun q : P => ∑ j, ‖x.val j q‖ ^ 2
  let D := {q : P | r₀ ≤ actualCompletedHeight disk q.val}
  let j := fun y : NativeEndCylinder K e => (c y).val
  let ρ := (nativeEndCylinderVolume K ν e).restrict
    (endTimeProduct K e ⁻¹' (Icc a b ×ˢ (univ : Set Y)))
  let R := fun q : P => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := 1) ASDAdjoint.AdjointModel S.metricData.metric q
    ASDDomains.coefficientBasis (T q)
  let g := fun q : P => ‖R q‖
  let z := fun q : P => ‖x.val 0 q‖
  have hnorm := ((one_fixed_quaternion_read_is_isometric_on_all_four_actual_end_rows
    S hGeom hν e ψ hψ).2 T).2
  have hread : ∀ y : NativeEndCylinder K e, ‖X T (endTimeProduct K e y)‖ = g (j y) := by
    intro y
    let p := endTimeProduct K e y
    have ht : 1 < p.1 := y.2.property
    let hp := actual_boundary_cylinder_is_off_surface G e (p.2, r p.1)
    let q := ASDGeometry.endPoint G e (p.2.val, r p.1) hp
    have hq : q = j y := by
      apply Subtype.ext
      have hpoint : (j y).val = canonicalEndPoint (disk := disk) e y := hc.1 y
      rw [hpoint]
      have hrp : r p.1 =
          (⟨y.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) y.2.property⟩ :
            Completion.PositiveTime) := Subtype.ext (max_eq_right ht.le)
      change ASDGeometry.openEndMap (d := disk) e (p.2.val, r p.1) = _
      rw [hrp]
      rfl
    exact ((hnorm p ht).1 : ‖X T p‖ = g q).trans (congrArg g hq)
  have hR : R =ᵐ[S.measure] (fun q => x.val 0 q) := by
    let U := CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
      S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T
    have hU : U =ᵐ[S.measure] (fun q => (1 : ℝ) • x.val 0 q) := hx
    filter_upwards [hU] with q hq
    have hval : U q = R q := by
      apply PiLp.ext
      intro i
      simp only [U, CovariantWeakSobolev.weightedTensor, R,
        CFCMetricReadout.originalTensorReadout_full_value, one_mul]
      rfl
    exact hval.symm.trans (hq.trans (one_smul ℝ _))
  have hgz : g =ᵐ[S.measure] z := by
    filter_upwards [hR] with q hq
    exact congrArg norm hq
  have hz : AEMeasurable z S.measure :=
    (Lp.aestronglyMeasurable (x.val 0)).norm.aemeasurable
  have hnonneg : ∀ q, 0 ≤ F q := by
    intro q
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hle : ∀ q, z q ^ 2 ≤ F q := by
    intro q
    exact Finset.single_le_sum (f := fun i => ‖x.val i q‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
  have hint : Integrable F S.measure := by
    apply integrable_finsetSum (f := fun i q => ‖x.val i q‖ ^ 2) Finset.univ
    intro i _
    have hi : MemLp (fun q => x.val i q) (↑(2 : ℕ) : ℝ≥0∞) S.measure := by
      rw [Nat.cast_ofNat]
      exact Lp.memLp (x.val i)
    exact hi.integrable_norm_pow (by decide)
  obtain ⟨hσ, hm⟩ := physical_slab S e c hc a b r₀ ha hr
  exact transport_readout ρ μ (S.measure.restrict D) (endTimeProduct K e) j
    hc.2.1 hc.2.2.1 hσ hm (fun p => ‖X T p‖) g z F hread
    (hz.mono_measure Measure.restrict_le_self)
    (hgz.filter_mono (ae_mono Measure.restrict_le_self)) hle hnonneg hint.integrableOn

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
    letI : MeasurableSpace P := borel _
    ∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e)),
      ActualUncutEndRead S e c →
    ∀ (x : S.Configuration) (T : ASDAdjoint.CovariantTensor E 1),
      ASDDomains.PhysicalRealization E S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x T →
    ∀ (a b r₀ : ℝ), 1 < a → r₀ ≤ a →
      let μ := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
      let F := fun q : P => ∑ j, ‖x.val j q‖ ^ 2
      AEMeasurable (fun p => ‖X T p‖) μ ∧
      (∫⁻ p, ENNReal.ofReal (‖X T p‖ ^ 2) ∂μ) ≤
        ENNReal.ofReal (∫ q in {q : P | r₀ ≤ actualCompletedHeight disk q.val}, F q ∂S.measure) := the_actual_uncut_end_norm_spends_only_its_native_tail.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualUncutEndNormSpendsOnlyItsNativeTail
