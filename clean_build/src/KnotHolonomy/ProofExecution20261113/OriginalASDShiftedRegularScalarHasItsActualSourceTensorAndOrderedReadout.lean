import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart
import KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedRegularEndHasTheSameFullReadAndOrderedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularHighChartReturnsAllNativeSlotsToItsActualShiftedEnd

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped InnerProductSpace _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6000000
set_option linter.style.haveILetI false

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ProofExecution20261113.OriginalASDShiftedRegularScalarHasItsActualSourceTensorAndOrderedReadout

universe u

open private exists_constant_val_model_vector read_isometry_on_region
  read_apply_const_measurable_indicator from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart
open private canonicalAdjointToW0 ae_linear_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedRegularEndHasTheSameFullReadAndOrderedWeakJets

private abbrev NativeValue :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0

-- The zero-slot coefficients and Hilbert end model represent the same adjoint fiber.
private theorem native_value_finrank :
    Module.finrank ℝ NativeValue = Module.finrank ℝ SU2HilbertTrace.HilbertSU2 := by
  let e : NativeValue ≃ₗᵢ[ℝ] SU2HilbertTrace.HilbertSU2 :=
    canonicalAdjointToW0.symm.trans AdjointModelIdentification.modelIdentification.val
  exact e.toLinearEquiv.finrank_eq

private def readEquiv {Z H : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (hDim : Module.finrank ℝ Z = Module.finrank ℝ H)
    (C : Z →L[ℝ] H) (hIso : Isometry C) : Z ≃ₗᵢ[ℝ] H :=
  let lin : Z →ₗᵢ[ℝ] H :=
    { toLinearMap := C.toLinearMap
      norm_map' := fun x => by
        change ‖C x‖ = ‖x‖
        simpa only [dist_zero_right, map_zero] using hIso.dist_eq x 0 }
  LinearIsometryEquiv.ofSurjective lin
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hIso.injective)

private theorem readEquiv_apply {Z H : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (hDim : Module.finrank ℝ Z = Module.finrank ℝ H)
    (C : Z →L[ℝ] H) (hIso : Isometry C) (x : Z) :
    readEquiv hDim C hIso x = C x := by
  simp only [readEquiv, LinearIsometryEquiv.coe_ofSurjective]
  rfl

-- Invert the pointwise reading isometry using its forward columns in the fixed native basis.
private theorem inverse_read_in_basis {J Z H : Type*} [Fintype J]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : OrthonormalBasis J ℝ Z) (C : Z ≃ₗᵢ[ℝ] H) (y : H) :
    (∑ j, inner ℝ (C (b j)) y • b j) = C.symm y := by
  calc
    (∑ j, inner ℝ (C (b j)) y • b j) =
        ∑ j, inner ℝ (b j) (C.symm y) • b j := by
      simp only [C.inner_map_eq_flip]
    _ = _ := b.sum_repr' (C.symm y)

private theorem pull_actual_read {P Z H : Type*} [MeasurableSpace P]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (hDim : Module.finrank ℝ Z = Module.finrank ℝ H) (μ : Measure P)
    (s tail : Set P) (hs : MeasurableSet s) (ht : tail ⊆ s) (f : P → P)
    (hf : MapsTo f s tail) (Read : P → Z →L[ℝ] H)
    (hIso : ∀ q ∈ s, Isometry (Read q))
    (hColumns : ∀ x : Z, AEStronglyMeasurable (s.indicator (fun q => Read q x)) μ)
    (push : P → P) (hPushEq : EqOn push f s)
    (hPush : MeasurePreserving push (μ.restrict s) (μ.restrict tail))
    (x : Lp Z 2 μ) :
    ∃ z : P → Z, MemLp z 2 μ ∧ (∀ q ∉ s, z q = 0) ∧
      (∀ q ∈ s, Read q (z q) = Read (f q) (x (f q))) ∧
      (∀ q ∈ s, ‖z q‖ = ‖x (f q)‖) ∧
      (∫ q, ‖z q‖ ^ 2 ∂μ) = ∫ q in tail, ‖x q‖ ^ 2 ∂μ := by
  classical
  let C (q : P) : Z →L[ℝ] H := if q ∈ s then Read q else 0
  have hColumn (a : Z) : AEStronglyMeasurable (fun q => C q a) μ := by
    apply (hColumns a).congr
    filter_upwards [] with q
    by_cases hq : q ∈ s <;> simp [C, hq]
  have hxTail : MemLp (x : P → Z) 2 (μ.restrict tail) :=
    (Lp.memLp x).mono_measure Measure.restrict_le_self
  have hReadTail : AEStronglyMeasurable (fun q => C q (x q)) (μ.restrict tail) :=
    ae_linear_read C hxTail.aestronglyMeasurable
      (fun a => (hColumn a).mono_measure Measure.restrict_le_self)
  have hReadPush : AEStronglyMeasurable (fun q => C (push q) (x (push q))) (μ.restrict s) :=
    (hPush.map_eq.symm ▸ hReadTail).comp_aemeasurable hPush.measurable.aemeasurable
  let pulled (q : P) : H := Read (f q) (x (f q))
  have hPulledMeas : AEStronglyMeasurable pulled (μ.restrict s) := by
    apply hReadPush.congr
    filter_upwards [ae_restrict_mem hs] with q hq
    simp only [hPushEq hq, C, ite_eq_left (ht (hf hq)), pulled]
  let b := stdOrthonormalBasis ℝ Z
  let back (q : P) : Z := ∑ j, inner ℝ (C q (b j)) (pulled q) • b j
  have hBackMeas : AEStronglyMeasurable back (μ.restrict s) := by
    have hTerms (j : Fin (Module.finrank ℝ Z)) :
        AEStronglyMeasurable (fun q => inner ℝ (C q (b j)) (pulled q) • b j) (μ.restrict s) :=
      (((hColumn (b j)).mono_measure Measure.restrict_le_self).inner hPulledMeas).smul
        aestronglyMeasurable_const
    exact (Finset.aestronglyMeasurable_sum Finset.univ (fun j _ => hTerms j)).congr
      (Eventually.of_forall (fun q => Finset.sum_apply q Finset.univ _))
  have hBack (q : P) (hq : q ∈ s) :
      back q = (readEquiv hDim (Read q) (hIso q hq)).symm (pulled q) := by
    simpa only [back, C, ite_eq_left hq, readEquiv_apply] using
      inverse_read_in_basis b (readEquiv hDim (Read q) (hIso q hq)) (pulled q)
  have hBackRead (q : P) (hq : q ∈ s) : Read q (back q) = pulled q := by
    rw [hBack q hq, ← readEquiv_apply hDim (Read q) (hIso q hq)]
    exact (readEquiv hDim (Read q) (hIso q hq)).apply_symm_apply (pulled q)
  have hBackNorm (q : P) (hq : q ∈ s) : ‖back q‖ = ‖x (f q)‖ := by
    rw [hBack q hq, LinearIsometryEquiv.norm_map]
    simpa only [pulled, dist_zero_right, map_zero] using (hIso (f q) (ht (hf hq))).dist_eq (x (f q)) 0
  have hPushMem : MemLp ((x : P → Z) ∘ push) 2 (μ.restrict s) :=
    (memLp_map_measure_iff (hPush.map_eq.symm ▸ hxTail.aestronglyMeasurable)
      hPush.measurable.aemeasurable).mp (hPush.map_eq.symm ▸ hxTail)
  have hBackMem : MemLp back 2 (μ.restrict s) := by
    apply hPushMem.congr_norm hBackMeas
    filter_upwards [ae_restrict_mem hs] with q hq
    change ‖x (push q)‖ = ‖back q‖
    rw [hPushEq hq, hBackNorm q hq]
  let z := s.indicator back
  have hzMem : MemLp z 2 μ := (memLp_indicator_iff_restrict hs).mpr hBackMem
  have hzRead (q : P) (hq : q ∈ s) : Read q (z q) = pulled q := by
    rw [show z q = back q from Set.indicator_of_mem hq _, hBackRead q hq]
  have hzNorm (q : P) (hq : q ∈ s) : ‖z q‖ = ‖x (f q)‖ := by
    rw [show z q = back q from Set.indicator_of_mem hq _, hBackNorm q hq]
  have hSqMeas : AEStronglyMeasurable (fun q => ‖x q‖ ^ 2) (μ.restrict tail) :=
    hxTail.aestronglyMeasurable.norm.pow 2
  refine ⟨z, hzMem, fun q hq => Set.indicator_of_notMem hq _, hzRead, hzNorm, ?_⟩
  calc
    (∫ q, ‖z q‖ ^ 2 ∂μ) = ∫ q in s, ‖back q‖ ^ 2 ∂μ := by
      rw [← integral_indicator hs]
      apply congrArg (fun F : P → ℝ => ∫ q, F q ∂μ)
      funext q
      by_cases hq : q ∈ s <;> simp [z, hq]
    _ = ∫ q in s, ‖x (push q)‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hs] with q hq
      rw [hBackNorm q hq, hPushEq hq]
    _ = ∫ q, ‖x q‖ ^ 2 ∂(Measure.map push (μ.restrict s)) :=
      (integral_map hPush.measurable.aemeasurable (hPush.map_eq.symm ▸ hSqMeas)).symm
    _ = _ := by rw [hPush.map_eq]

-- Reconstruct a rank-zero tensor using the actual trivialization of each native fiber.
private theorem realize_native_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (z : ASDGeometry.Complement G → NativeValue),
      ∃ T : ASDAdjoint.CovariantTensor E 0, ∀ q,
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
          ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q) = z q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g z
  let model (q : ASDGeometry.Complement G) := (exists_constant_val_model_vector E J g (z q)).choose
  let T : ASDAdjoint.CovariantTensor E 0 := fun q =>
    ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) q)
      ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).symmL ℝ q (model q))
  exact ⟨T, fun q => (exists_constant_val_model_vector E J g (z q)).choose_spec q⟩

private abbrev WeakSlots {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (W : Set (Model 4)) (k : ℕ)
    (jets : List (Fin 4) → Lp F 2 ((volume : Measure (Model 4)).restrict W)) : Prop :=
  ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
    ∀ v : Model 4 → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
      (∫ z, inner ℝ (jets (i :: word) z) (v z) ∂((volume : Measure (Model 4)).restrict W)) =
        -(∫ z, inner ℝ (jets word z) (fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ)))
          ∂((volume : Measure (Model 4)).restrict W))

-- A constant linear isometry acts on the weak tests and every ordered slot.
private theorem transport_weak_slots {F A : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    (U : F ≃ₗᵢ[ℝ] A) (W : Set (Model 4)) (k : ℕ)
    (jets : List (Fin 4) → Lp F 2 ((volume : Measure (Model 4)).restrict W))
    (hWeak : WeakSlots W k jets) :
    ∃ out : List (Fin 4) → Lp A 2 ((volume : Measure (Model 4)).restrict W),
      WeakSlots W k out ∧ (∀ word, ‖out word‖ = ‖jets word‖) ∧
      ∀ word, (fun z : Model 4 => out word z) =ᵐ[(volume : Measure (Model 4)).restrict W]
        fun z => U (jets word z) := by
  let μ : Measure (Model 4) := (volume : Measure (Model 4)).restrict W
  let out (word : List (Fin 4)) : Lp A 2 μ := U.toContinuousLinearMap.compLpL 2 μ (jets word)
  have hOut (word : List (Fin 4)) :
      (fun z : Model 4 => out word z) =ᵐ[μ] fun z => U (jets word z) :=
    U.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μ) (jets word)
  refine ⟨out, ?_, ?_, hOut⟩
  · intro word i hi v hv hvCompact hvSupp
    let w : Model 4 → F := fun z => U.symm (v z)
    have hw : ContDiff ℝ ∞ w := U.symm.toContinuousLinearMap.contDiff.comp hv
    have hwCompact : HasCompactSupport w := hvCompact.comp_left (map_zero U.symm)
    have hwSupp : tsupport w ⊆ W := (tsupport_comp_subset (map_zero U.symm) v).trans hvSupp
    let d : Model 4 := EuclideanSpace.single i 1
    have hd (z : Model 4) : fderiv ℝ w z d = U.symm (fderiv ℝ v z d) :=
      congrArg (fun L : Model 4 →L[ℝ] F => L d)
        (U.symm.toContinuousLinearMap.hasFDerivAt.comp z
          (hv.differentiable (by simp) z).hasFDerivAt).fderiv
    have hFirst : (∫ z, inner ℝ (out (i :: word) z) (v z) ∂μ) =
        ∫ z, inner ℝ (jets (i :: word) z) (w z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hOut (i :: word)] with z hz
      rw [hz]
      exact U.inner_map_eq_flip _ _
    have hSecond : (∫ z, inner ℝ (out word z) (fderiv ℝ v z d) ∂μ) =
        ∫ z, inner ℝ (jets word z) (fderiv ℝ w z d) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hOut word] with z hz
      rw [hz, hd]
      exact U.inner_map_eq_flip _ _
    change (∫ z, inner ℝ (out (i :: word) z) (v z) ∂μ) =
      -(∫ z, inner ℝ (out word z) (fderiv ℝ v z d) ∂μ)
    rw [hFirst, hSecond]
    exact hWeak word i hi w hw hwCompact hwSupp
  · intro word
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [hOut word] with z hz
    rw [hz, U.norm_map]

private theorem source_tensor_and_slots :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let AdjMap := Adj →L[ℝ] Adj;
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a)) →
  ∀ (region : Bool → Set P),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      let Z := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0;
      let H := SU2HilbertTrace.HilbertSU2;
      let I := AdjointModelIdentification.modelIdentification.val;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let val := fun (T : Tensor) (q : P) =>
        (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
          ad g q ASDDomains.coefficientBasis (T q) : Z);
      ∀ (e : Bool) (tail : Set P), tail ⊆ region e →
        ∀ (f : OpenPartialHomeomorph P P) (Read : P → Z →L[ℝ] H),
          f.source = region e → f.target = tail →
          (∀ q ∈ region e, ∀ T : Tensor,
            Read q (val T q) = I (originalActualAdjointEndCoefficient E e q (T q 0))) →
          let push : P → P := by classical exact (region e).piecewise f id;
          MeasurePreserving push (μ.restrict (region e)) (μ.restrict tail) →
          ∀ x0 : Lp Z 2 μ,
            ∃ T : Tensor,
              MemLp (val T) 2 μ ∧
              (∀ q ∉ region e, val T q = 0) ∧
              (∀ q ∈ region e, Read q (val T q) = Read (f q) (x0 (f q))) ∧
              (∫ q : P, ‖val T q‖ ^ 2 ∂μ) = (∫ q in tail, ‖x0 q‖ ^ 2 ∂μ) ∧
              ∀ anchor : P,
                let V := Model 4;
                let c := extChartAt (𝓡 4) anchor;
                let W0 := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0);
                let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
                let A := EuclideanSpace ℝ (Fin (Fintype.card
                  (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0)));
                let b := stdOrthonormalBasis ℝ ad;
                let lith := b.repr;
                let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g anchor b;
                let vol := (volume : Measure V);
                let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
                ∀ (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] ad) (Ra : W0 ≃ₗᵢ[ℝ] A)
                  (restore : F ≃ₗᵢ[ℝ] F) (W : Set V) (Dread : V → H →L[ℝ] ad),
                  let coord := fun z : V => c anchor + L z;
                  let qMap := fun z : V => c.symm (coord z);
                  let flat := vol.restrict W;
                  IsOpen W → qMap '' W ⊆ region e →
                  (∀ z ∈ W, ∀ v : Tensor,
                    Dread z (Read (qMap z) (val v (qMap z))) = R (read0 v (coord z))) →
                  ∀ (k : ℕ) (jets : List (Fin 4) → Lp F 2 flat),
                    ((fun z : V => jets [] z) =ᵐ[flat] (fun z =>
                      restore (lith (Dread z (Read (f (qMap z)) (x0 (f (qMap z)))))))) →
                    (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                      ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                        (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂flat) =
                          -(∫ z : V, inner ℝ (jets word z) (fderiv ℝ v z (d i)) ∂flat)) →
                    ∃ out : List (Fin 4) → Lp A 2 flat,
                      ((fun z : V => out [] z) =ᵐ[flat] (fun z => Ra (read0 T (coord z)))) ∧
                      (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                        ∀ v : V → A, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                          (∫ z : V, inner ℝ (out (i :: word) z) (v z) ∂flat) =
                            -(∫ z : V, inner ℝ (out word z) (fderiv ℝ v z (d i)) ∂flat)) ∧
                      (∀ word, ‖out word‖ = ‖jets word‖) ∧
                      (∀ word, (fun z : V => out word z) =ᵐ[flat] fun z =>
                        Ra (R.symm (lith.symm (restore.symm (jets word z))))) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : MeasurableSpace SU2HilbertTrace.HilbertSU2 := borel _
  letI : BorelSpace SU2HilbertTrace.HilbertSU2 := ⟨rfl⟩
  intro E J g μ ad endMap Adj AdjV AdjMap fixedAdj hFixedAdj region hOpen hRegion
    Z H I Tensor val e tail hTail f Read hSource hTarget hRead push hPush x0
  have hMaps : MapsTo f (region e) tail := by
    intro q hq
    rw [← hTarget]
    exact f.map_source (hSource.symm ▸ hq)
  have hIso : ∀ q ∈ region e, Isometry (Read q) :=
    read_isometry_on_region E J g e (region e) (hRegion e) Read hRead
  have hReadConst (x : Z) :
      @Measurable P H (borel P) (borel H) ((region e).indicator (fun q => Read q x)) :=
    read_apply_const_measurable_indicator E J hFixedAdj
      g e (region e) (hOpen e) (hRegion e) Read hRead x
  have hEqPush : EqOn push f (region e) := by
    intro q hq
    exact Set.piecewise_eq_of_mem _ _ _ hq
  obtain ⟨z, hzMem, hzZero, hzRead, _hzNorm, hzEnergy⟩ :=
    pull_actual_read native_value_finrank μ (region e) tail (hOpen e).measurableSet hTail f
      hMaps Read hIso (fun x => (hReadConst x).aestronglyMeasurable) push hEqPush hPush x0
  obtain ⟨T, hT⟩ := realize_native_value E J g z
  have hVal : val T = z := funext hT
  have hMem : MemLp (val T) 2 μ := hVal ▸ hzMem
  have hValRead (q : P) (hq : q ∈ region e) :
      Read q (val T q) = Read (f q) (x0 (f q)) := by
    rw [hVal]
    exact hzRead q hq
  refine ⟨T, hMem, ?_, hValRead, ?_, ?_⟩
  · rw [hVal]
    exact hzZero
  · rw [hVal]
    exact hzEnergy
  · intro anchor V c W0 F A b lith read0 vol d L R Ra restore W Dread
      coord qMap flat hOpenW hChartRegion hChartRead k jets hZero hWeak
    let changeBasis : F ≃ₗᵢ[ℝ] A :=
      restore.symm.trans (lith.symm.trans (R.symm.trans Ra))
    obtain ⟨out, hOutWeak, hOutNorm, hOut⟩ := transport_weak_slots changeBasis W k jets hWeak
    have hZeroOut : (fun z : V => out [] z) =ᵐ[flat] fun z => Ra (read0 T (coord z)) := by
      filter_upwards [hOut [], hZero, ae_restrict_mem hOpenW.measurableSet] with z hz hJet hzW
      have hq : qMap z ∈ region e := hChartRegion (mem_image_of_mem qMap hzW)
      have hPhys := hValRead (qMap z) hq
      have hLocal := hChartRead z hzW T
      rw [hz, hJet, ← hPhys, hLocal]
      simp only [changeBasis, LinearIsometryEquiv.trans_apply, restore.symm_apply_apply]
      rw [lith.symm_apply_apply, R.symm_apply_apply]
    exact ⟨out, hZeroOut, hOutWeak, hOutNorm, hOut⟩

-- Index all ordered words through order k, including the empty word.
private abbrev OrderedSlot (k : ℕ) := Σ j : Fin (k + 1), Fin j.val → Fin 4

private theorem ordered_slot_count_pos (k : ℕ) : 0 < (Fintype.card (OrderedSlot k) : ℝ) := by
  have hSlot : Nonempty (OrderedSlot k) := ⟨⟨0, fun _ => 0⟩⟩
  exact_mod_cast (Fintype.card_pos_iff.mpr hSlot)

private theorem ordered_sum_le_card_mul {k : ℕ} (values : List (Fin 4) → ℝ) {E : ℝ}
    (hBound : ∀ word, word.length ≤ k → values word ≤ E) :
    (∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, values (List.ofFn i)) ≤
      (Fintype.card (OrderedSlot k) : ℝ) * E := by
  calc
    (∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, values (List.ofFn i)) =
        ∑ s : OrderedSlot k, values (List.ofFn s.2) := by rw [Fintype.sum_sigma]
    _ ≤ ∑ _ : OrderedSlot k, E := by
      apply Finset.sum_le_sum
      intro s _
      apply hBound
      rw [List.length_ofFn]
      exact Nat.le_of_lt_succ s.1.isLt
    _ = _ := by simp [nsmul_eq_mul]

private theorem cutoff_eq_tail_indicator {P : Type*} (tail : Set P)
    (α β : P → ℝ) (back : P → P)
    (hTail : ∀ q ∈ tail, α q = β (back q)) (hZero : ∀ q ∉ tail, α q = 0) :
    α = tail.indicator (fun q => β (back q)) := by
  classical
  funext q
  by_cases hq : q ∈ tail
  · rw [Set.indicator_of_mem hq, hTail q hq]
  · rw [Set.indicator_of_notMem hq, hZero q hq]

theorem the_same_original_high_scalar_supplies_the_shifted_native_strip_window :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let E := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => E e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q).symmL ℝ q);
  S.GeometryConditions →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a)) →
  ∀ reducible : Bool → Prop, S.EndWeightConditions reducible →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        ∀ (e : Bool) (a : ℝ) (ha : 0 ≤ a)
          (p0 : UnitS3 × Completion.PositiveTime)
          (hp0 : endMap e p0 ∉ Set.range (Completion.surfaceMap disk)),
          let κ := @ite ℝ (reducible e) (Classical.propDecidable _) (-(S.delta e)) 0;
          let μ := (S.measure : Measure P);
          let tail := {q : P | q ∈ region e ∧ 1 + a < readTime e q};
          ∃ f : OpenPartialHomeomorph P P,
            f.source = region e ∧ f.target = tail ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target ∧
            (∀ q ∈ region e, ∀ (v w : TangentSpace (𝓡 4) q),
              S.metricData.metric.tensor q v w =
                S.metricData.metric.tensor (f q)
                  (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) ∧
            (∀ z : Cyl e, f (cyl e z).val =
              (cyl e (z.1,⟨z.2.val + a,lt_of_lt_of_le z.2.property (le_add_of_nonneg_right ha)⟩)).val) ∧
            (∀ q ∈ region e, readTime e (f q) = readTime e q + a ∧
               0 < S.weight q ∧ S.weight (f q) = Real.exp (κ * a) * S.weight q ∧
                 (S.weight (f q))⁻¹ = Real.exp (-κ * a) * (S.weight q)⁻¹) ∧
            let push : P → P := by classical exact (region e).piecewise f id;
            let pull : P → P := by classical exact tail.piecewise f.symm id;
            MeasurePreserving push (μ.restrict (region e)) (μ.restrict tail) ∧
            MeasurePreserving pull (μ.restrict tail) (μ.restrict (region e)) ∧
            (∀ A : Set ℝ, MeasurableSet A →
              let src := {q : P | q ∈ region e ∧ readTime e q ∈ A};
              let dst := {q : P | q ∈ tail ∧ readTime e q - a ∈ A};
              MeasurableSet src ∧ MeasurableSet dst ∧
              MeasurePreserving push (μ.restrict src) (μ.restrict dst) ∧
              MeasurePreserving pull (μ.restrict dst) (μ.restrict src)) ∧
            let Adj := ASDAdjoint.Fiber S.bundle;
            let ad := ASDAdjoint.AdjointModel;
            let b := ASDDomains.coefficientBasis;
            let I := AdjointModelIdentification.modelIdentification.val;
            let Z := CovariantSobolev.JetValue (n := 4)
              (r := ASDDomains.coefficientDimension) 0 0;
            let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
            let Zero := fun (q : P) (a : Tensor) =>
              CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad
                S.metricData.metric q b (a q);
            let J := S.adjoint;
            let Xs := fun k : ℕ => ASDDomains.SobolevJetSet S.bundle J S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 0 k;
            let Js := fun k : ℕ => ASDDomains.JetSpace S.measure 0 k;
            ∃ Read : P → Z →L[ℝ] SU2HilbertTrace.HilbertSU2,
              (∀ q ∈ region e, Function.Injective (Read q)) ∧
              (∀ q ∈ region e, ∀ (a : Tensor),
                Read q (Zero q a) = I (originalActualAdjointEndCoefficient S.bundle e q (a q 0))) ∧
              ∀ (anchor : P),
                let V := Model 4;
                let c := extChartAt (𝓡 4) anchor;
                let U := AdjointTensorChartReadout.chartDomain S.bundle J anchor;
                let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0;
                let W0 := EuclideanSpace ℝ I0;
                let bF := stdOrthonormalBasis ℝ ad;
                let read0 := AdjointTensorChartReadout.localReadout S.bundle J (p := 0) S.metricData.metric anchor bF;
                let r := Fintype.card I0;
                let A := EuclideanSpace ℝ (Fin r);
                let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
                let lith := bF.repr;
                let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
                let vol := (volume : Measure V);
                let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
                ∀ (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] ad) (Ra : W0 ≃ₗᵢ[ℝ] A)
                  (restore : F ≃ₗᵢ[ℝ] F) (Dread : V → SU2HilbertTrace.HilbertSU2 →L[ℝ] ad)
                  (radius : ℝ), 0 < radius →
                  let coord := fun z : V => c anchor + L z;
                  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
                  0 < jac → Measure.map coord vol = ENNReal.ofReal (jac⁻¹) • vol →
                  let W := Metric.ball (0 : V) radius;
                  Metric.closedBall (0 : V) radius ⊆ box →
                  coord '' Metric.closedBall (0 : V) radius ⊆ U →
                  ContDiffOn ℝ ∞ (fun z : V => S.weight (c.symm (coord z))) W →
                  let qMap := fun z : V => c.symm (coord z);
                  (∀ z ∈ W, ∀ T : Tensor,
                    Dread z (Read (qMap z) (Zero (qMap z) T)) = R (read0 T (coord z))) →
                  ∀ ATime : Set ℝ, MeasurableSet ATime →
                    qMap '' W ⊆ {q : P | q ∈ region e ∧ readTime e q ∈ ATime} →
                  ∀ Q : Set V, IsCompact Q → Q ⊆ W →
                    let PhQ := qMap '' Q;
                    ∀ (β : P → ℝ) (χ : V → ℝ),
                      Measurable β → (∀ q ∉ PhQ, β q = 0) →
                      ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
                      (∀ z ∈ W, χ z = β (qMap z)) →
                    let flat := vol.restrict W;
                    ∀ (α : P → ℝ),
                      (∀ q ∈ tail, α q = β (f.symm q)) → (∀ q ∉ tail, α q = 0) →
                    ∀ (k : ℕ) (X : Submodule ℝ (Js k)), (X : Set (Js k)) = Xs k →
                      ∃ Q' : Set V, IsCompact Q' ∧ Q ⊆ Q' ∧ Q' ⊆ W ∧
                        let physicalSupport := f '' (qMap '' Q');
                        ∃ (Dsum Dslot : ℝ), 0 < Dsum ∧ 0 < Dslot ∧
                          ∀ (x0 : Lp Z 2 μ) (jets : List (Fin 4) → Lp F 2 flat),
                            ((fun z : V => jets [] z) =ᵐ[flat] (fun z =>
                              restore (lith (Dread z (Read (f (qMap z)) (x0 (f (qMap z)))))))) →
                            (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                              ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                                (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂flat) =
                                  -(∫ z : V, inner ℝ (jets word z) (fderiv ℝ v z (d i)) ∂flat)) →
                            ∃ (T : Tensor) (seed moved : X),
                              MemLp (fun q => Zero q T) 2 μ ∧
                              (∀ q ∉ region e, Zero q T = 0) ∧
                              (∀ q ∈ region e, Read q (Zero q T) = Read (f q) (x0 (f q))) ∧
                              (∫ q : P, ‖Zero q T‖ ^ 2 ∂μ) = (∫ q in tail, ‖x0 q‖ ^ 2 ∂μ) ∧
                              ((fun q : P => seed.val.ofLp 0 q) =ᵐ[μ] fun q => β q • Zero q T) ∧
                              ‖moved‖ = ‖seed‖ ∧
                              ((fun q : P => moved.val.ofLp 0 q) =ᵐ[μ] fun q => α q • x0 q) ∧
                              physicalSupport ⊆ {q : P | q ∈ tail ∧ readTime e q - a ∈ ATime} ∧
                              (∀ j : Fin (k + 1), ∀ᵐ q ∂μ,
                                q ∉ qMap '' Q' → seed.val.ofLp j q = 0) ∧
                              (∀ j : Fin (k + 1), ∀ᵐ q ∂μ,
                                q ∉ physicalSupport → moved.val.ofLp j q = 0) ∧
                              (∀ j : Fin (k + 1),
                                (∫ q in {q : P | q ∈ tail ∧ readTime e q - a ∈ ATime},
                                  ‖moved.val.ofLp j q‖ ^ 2 ∂μ) =
                                ∫ q in {q : P | q ∈ region e ∧ readTime e q ∈ ATime},
                                  ‖seed.val.ofLp j q‖ ^ 2 ∂μ) ∧
                              (‖moved‖ ^ 2 ≤ Dsum *
                                ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4,
                                  ‖jets (List.ofFn i)‖ ^ 2) ∧
                              (∀ E : ℝ, 0 ≤ E → (∀ word, word.length ≤ k → ‖jets word‖ ^ 2 ≤ E) →
                                ‖moved‖ ^ 2 ≤ Dslot * E) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap Tan AdjMap TanMap adjPreferred tanFixed fixedAdj
    hGeometry hAdj hTan hFixedAdj reducible hWeights region readTime hOpen hRegion hTime
  have hNativeReturn :=
    OriginalASDRegularHighChartReturnsAllNativeSlotsToItsActualShiftedEnd.the_actual_shift_returns_the_same_cutoff_solution_with_all_native_slots_and_local_energy
      S hGeometry hAdj hTan reducible hWeights region readTime hOpen hRegion hTime
  refine Exists.elim hNativeReturn fun cyl hCyl => ?_
  refine ⟨cyl, hCyl.1, hCyl.2.1, hCyl.2.2.1, ?_⟩
  intro e a ha p0 hp0 κ μ tail
  refine Exists.elim (hCyl.2.2.2 e a ha p0 hp0) fun f hShift => ?_
  obtain ⟨hSource, hTarget, hSmooth, hSmoothInv, hMetric, hCylShift, hWeightShift, hRest⟩ := hShift
  refine ⟨f, hSource, hTarget, hSmooth, hSmoothInv, hMetric, hCylShift, hWeightShift, ?_⟩
  intro push pull
  have hPush := hRest.1
  refine ⟨hPush, hRest.2.1, hRest.2.2.1, ?_⟩
  intro Adj ad b I Z Tensor Zero J Xs Js
  refine Exists.elim hRest.2.2.2 fun Read hRead => ?_
  have hActualRead := hRead.2.1
  refine ⟨Read, hRead.1, hActualRead, ?_⟩
  intro anchor V c U I0 W0 bF read0 r A F lith d vol box L R Ra restore Dread radius hRadius
    coord jac hJac hMap W hBox hChart hChartWeight qMap hChartRead ATime hATime hChartStrip
    Q hQ hQW PhQ β χ hβ hβSupp hχ hχSupp hχβ flat α hαTail hαZero k X hX
  have hReturn :=
    hRead.2.2 anchor L Ra radius hRadius hJac hMap hBox hChart hChartWeight
      ATime hATime hChartStrip Q hQ hQW β χ hβ hβSupp hχ hχSupp hχβ k X hX
  obtain ⟨Q', hQ'Compact, hQQ', hQ'W, Dsum, hDsum, hWindow⟩ := hReturn
  refine ⟨Q', hQ'Compact, hQQ', hQ'W, ?_⟩
  intro physicalSupport
  let Dslot := Dsum * (Fintype.card (OrderedSlot k) : ℝ)
  refine ⟨Dsum, Dslot, hDsum, mul_pos hDsum (ordered_slot_count_pos k), ?_⟩
  intro x0 jets hHighZero hHighWeak
  have hTailSub : tail ⊆ region e := fun _ hq => hq.1
  obtain ⟨T, hTensorMem, hTensorZero, hPhysicalRead, hTensorEnergy, hSlots⟩ :=
    source_tensor_and_slots S hFixedAdj region hOpen hRegion e tail hTailSub f Read
      hSource hTarget hActualRead hPush x0
  have hInput : (fun q : P => Read q (Zero q T)) =ᵐ[μ.restrict (region e)]
      (fun q => Read (f q) (x0 (f q))) := by
    filter_upwards [ae_restrict_mem (hOpen e).measurableSet] with q hq
    exact hPhysicalRead q hq
  have hChartRegion : qMap '' W ⊆ region e := fun _ hq => (hChartStrip hq).1
  obtain ⟨out, hOutZero, hOutWeak, hOutNorm, _hOutSlots⟩ :=
    hSlots anchor L R Ra restore W Dread Metric.isOpen_ball hChartRegion hChartRead k jets
      hHighZero hHighWeak
  obtain ⟨seed, moved, hSeedZero, hMovedNorm, hMovedCut, hSupport, hSeedSupport,
    hMovedSupport, hSlotEnergy, hOutSum⟩ := hWindow T x0 hTensorMem hInput out hOutZero hOutWeak
  have hMovedZero : (fun q : P => moved.val.ofLp 0 q) =ᵐ[μ] fun q => α q • x0 q := by
    rw [cutoff_eq_tail_indicator tail α β f.symm hαTail hαZero]
    exact hMovedCut
  have hSum : ‖moved‖ ^ 2 ≤ Dsum *
      ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖ ^ 2 := by
    simpa only [hOutNorm] using hOutSum
  refine ⟨T, seed, moved, hTensorMem, hTensorZero, hPhysicalRead, hTensorEnergy,
    hSeedZero, hMovedNorm, hMovedZero, hSupport, hSeedSupport, hMovedSupport, hSlotEnergy, hSum, ?_⟩
  intro E _hE hEach
  calc
    ‖moved‖ ^ 2 ≤ Dsum * ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, ‖jets (List.ofFn i)‖ ^ 2 := hSum
    _ ≤ Dsum * ((Fintype.card (OrderedSlot k) : ℝ) * E) :=
      mul_le_mul_of_nonneg_left (ordered_sum_le_card_mul (fun word => ‖jets word‖ ^ 2) hEach) hDsum.le
    _ = Dslot * E := (mul_assoc _ _ _).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDShiftedRegularScalarHasItsActualSourceTensorAndOrderedReadout
