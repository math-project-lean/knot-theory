import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeakHighSolutionReturnsItsActualNativePatch
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftSendsTheSupportedNativePatchForward

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2000000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularHighChartReturnsAllNativeSlotsToItsActualShiftedEnd

universe u

/-- Division takes place only where the chart weight is smooth and positive.
Outside the compact cutoff, the new cutoff vanishes on an open neighborhood. -/
private theorem smooth_cutoff_div_weight
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W Q : Set V} {χ weight : V → ℝ}
    (hW : IsOpen W) (hQ : IsCompact Q) (hQW : Q ⊆ W)
    (hχ : ContDiff ℝ ∞ χ) (hχQ : tsupport χ ⊆ Q)
    (hweight : ContDiffOn ℝ ∞ weight W) (hpos : ∀ z ∈ W, 0 < weight z) :
    ContDiff ℝ ∞ (fun z => χ z / weight z) ∧
      tsupport (fun z => χ z / weight z) ⊆ Q := by
  have hzero (z : V) (hz : z ∉ Q) : χ z = 0 := by
    by_contra h
    exact hz (hχQ (subset_closure h))
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ W
    · exact hχ.contDiffAt.div (hweight.contDiffAt (hW.mem_nhds hz)) (hpos z hz).ne'
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hnQ : z ∉ Q := fun h => hz (hQW h)
      filter_upwards [hQ.isClosed.isOpen_compl.mem_nhds hnQ] with x hx
      simp [hzero x hx]
  · apply closure_minimal _ hQ.isClosed
    intro z hz
    by_contra hnQ
    exact hz (by simp [hzero z hnQ])

/-- Equality between the full L² norm and its restriction leaves no energy on the
complement. The finiteness of the full energy permits cancellation in ENNReal. -/
private theorem slot_zero_on_complement
    {M F : Type*} [MeasurableSpace M] [NormedAddCommGroup F]
    {μ : Measure M} {B : Set M} (hB : MeasurableSet B)
    (y : Lp F 2 μ)
    (hNorm : eLpNorm (fun q => y q) 2 (μ.restrict B) = eLpNorm (fun q => y q) 2 μ) :
    ∀ᵐ q ∂μ.restrict Bᶜ, y q = 0 := by
  let energy : M → ℝ≥0∞ := fun q => ‖y q‖ₑ ^ (2 : ℕ)
  have hFormula {ν : Measure M} (hν : ν ≤ μ) :
      (∫⁻ q, energy q ∂ν) = eLpNorm (fun q => y q) 2 ν ^ (2 : ℝ) := by
    symm
    simpa only [energy, NNReal.coe_two, ENNReal.coe_two, ENNReal.rpow_two] using
      eLpNorm_nnreal_pow_eq_lintegral (μ := ν) (p := (2 : NNReal))
        (by norm_num) ((Lp.aestronglyMeasurable y).mono_measure hν)
  have hEnergy : (∫⁻ q in B, energy q ∂μ) = ∫⁻ q, energy q ∂μ := by
    rw [hFormula Measure.restrict_le_self, hFormula le_rfl, hNorm]
  have hFinite : (∫⁻ q in B, energy q ∂μ) ≠ ⊤ := by
    rw [hEnergy, hFormula le_rfl]
    exact (ENNReal.rpow_lt_top_of_nonneg zero_le_two (Lp.eLpNorm_ne_top y)).ne
  have hSplit := lintegral_add_compl (μ := μ) energy hB
  have hCompl : (∫⁻ q in Bᶜ, energy q ∂μ) = 0 :=
    (ENNReal.add_right_inj hFinite).mp (hSplit.trans (hEnergy.symm.trans (add_zero _).symm))
  have hMeas : AEMeasurable energy (μ.restrict Bᶜ) :=
    ((Lp.aestronglyMeasurable y).mono_measure
      (Measure.restrict_le_self : μ.restrict Bᶜ ≤ μ)).enorm.pow_const 2
  have hZero := (lintegral_eq_zero_iff' hMeas).mp hCompl
  filter_upwards [hZero] with q hq
  simpa [energy] using hq

/-- A shifted native slot keeps the support of the source slot. Its norm is
transported inside the end, and the full norm rules out any exterior part. -/
private theorem shifted_slot_support
    {M F : Type*} [MeasurableSpace M] [NormedAddCommGroup F]
    {μ : Measure M} {region tail compact : Set M} {f push pull : M → M}
    (hRegion : MeasurableSet region) (hTail : MeasurableSet tail)
    (hPush : MeasurePreserving push (μ.restrict region) (μ.restrict tail))
    (hPull : MeasurePreserving pull (μ.restrict tail) (μ.restrict region))
    (hPushEq : ∀ q ∈ region, push q = f q)
    (hRightInv : ∀ q ∈ tail, f (pull q) = q) (hCompactRegion : compact ⊆ region)
    (x y : Lp F 2 μ) (hSupport : ∀ᵐ q ∂μ, q ∉ compact → x q = 0)
    (hRead : (fun q => ‖y (f q)‖) =ᵐ[μ.restrict region] fun q => ‖x q‖)
    (hFull : eLpNorm (fun q => y q) 2 μ = eLpNorm (fun q => x q) 2 μ) :
    ∀ᵐ q ∂μ, q ∉ f '' compact → y q = 0 := by
  have hxIndicator : (fun q => x q) =ᵐ[μ] region.indicator (fun q => x q) := by
    filter_upwards [hSupport] with q hq
    by_cases hqR : q ∈ region
    · rw [indicator_of_mem hqR]
    · rw [indicator_of_notMem hqR]
      exact hq (fun hc => hqR (hCompactRegion hc))
  have hxNorm : eLpNorm (fun q => x q) 2 (μ.restrict region) = eLpNorm (fun q => x q) 2 μ := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hRegion, ← eLpNorm_congr_ae hxIndicator]
  have hyMeas : AEStronglyMeasurable (fun q => y q) (μ.restrict tail) :=
    (Lp.aestronglyMeasurable y).mono_measure Measure.restrict_le_self
  have hxMeas : AEStronglyMeasurable (fun q => x q) (μ.restrict region) :=
    (Lp.aestronglyMeasurable x).mono_measure Measure.restrict_le_self
  have hMap : eLpNorm (fun q => y (push q)) 2 (μ.restrict region) =
      eLpNorm (fun q => y q) 2 (μ.restrict tail) := by
    have hyMap : AEStronglyMeasurable (fun q => y q) (Measure.map push (μ.restrict region)) :=
      hPush.map_eq.symm ▸ hyMeas
    rw [← hPush.map_eq]
    exact (eLpNorm_map_measure hyMap hPush.measurable.aemeasurable).symm
  have hComp : eLpNorm (fun q => y (push q)) 2 (μ.restrict region) =
      eLpNorm (fun q => x q) 2 (μ.restrict region) := by
    apply eLpNorm_congr_norm_ae (hyMeas.comp_quasiMeasurePreserving hPush.quasiMeasurePreserving) hxMeas
    filter_upwards [ae_restrict_mem hRegion, hRead] with q hq h
    change ‖y (push q)‖ = ‖x q‖
    rw [hPushEq q hq, h]
  have hTailNorm : eLpNorm (fun q => y q) 2 (μ.restrict tail) = eLpNorm (fun q => y q) 2 μ :=
    hMap.symm.trans (hComp.trans (hxNorm.trans hFull.symm))
  have hOffTail := slot_zero_on_complement hTail y hTailNorm
  apply ae_of_ae_restrict_of_ae_restrict_compl tail
  · have hSource : ∀ᵐ q ∂μ.restrict region, q ∉ compact → y (f q) = 0 := by
      filter_upwards [ae_restrict_of_ae hSupport, hRead] with q hx hxy hn
      exact norm_eq_zero.mp (hxy.trans (by rw [hx hn, norm_zero]))
    have hTarget : ∀ᵐ q ∂μ.restrict tail, pull q ∉ compact → y (f (pull q)) = 0 :=
      hPull.quasiMeasurePreserving.ae hSource
    filter_upwards [ae_restrict_mem hTail, hTarget] with q hq h hn
    rw [hRightInv q hq] at h
    exact h (fun hm => hn ⟨pull q, hm, hRightInv q hq⟩)
  · exact hOffTail.mono fun _ hz _ => hz

/-- The target coefficient readout is faithful on the same end. Pulling the
source identity through the inverse map preserves the exact cutoff value. -/
private theorem shifted_zero_read
    {M F H : Type*} [MeasurableSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure M} {region tail support : Set M} {f pull : M → M}
    (hRegion : MeasurableSet region) (hTail : MeasurableSet tail)
    (hPull : MeasurePreserving pull (μ.restrict tail) (μ.restrict region))
    (hRightInv : ∀ q ∈ tail, f (pull q) = q)
    {g : M → M}
    (hImageRegion : ∀ q ∈ region, f q ∈ region)
    (hLeftInv : ∀ q ∈ region, g (f q) = q)
    (hImageTail : ∀ q ∈ region, f q ∈ tail) (hSupportTail : support ⊆ tail)
    (Read : M → F →L[ℝ] H) (hInj : ∀ q ∈ region, Injective (Read q))
    (β : M → ℝ) (tensor0 x0 x y : M → F)
    (hInput : (fun q => Read q (tensor0 q)) =ᵐ[μ.restrict region] fun q => Read (f q) (x0 (f q)))
    (hSeed : x =ᵐ[μ] fun q => β q • tensor0 q)
    (hMoved : (fun q => Read (f q) (y (f q))) =ᵐ[μ.restrict region] fun q => Read q (x q))
    (hMovedSupport : ∀ᵐ q ∂μ, q ∉ support → y q = 0) :
    let cutoff : M → ℝ := by classical exact tail.indicator (fun q => β (g q));
    y =ᵐ[μ] fun q => cutoff q • x0 q := by
  classical
  intro cutoff
  have hSource : ∀ᵐ q ∂μ.restrict region, y (f q) = cutoff (f q) • x0 (f q) := by
    filter_upwards [ae_restrict_mem hRegion, hInput, ae_restrict_of_ae hSeed, hMoved] with q hq hi hx hy
    have hCut : cutoff (f q) = β q := by
      change tail.indicator (fun q => β (g q)) (f q) = β q
      rw [indicator_of_mem (hImageTail q hq), hLeftInv q hq]
    apply hInj (f q) (hImageRegion q hq)
    rw [hy, hx, hCut, map_smul, map_smul, hi]
  have hTarget : ∀ᵐ q ∂μ.restrict tail, y (f (pull q)) = cutoff (f (pull q)) • x0 (f (pull q)) :=
    hPull.quasiMeasurePreserving.ae hSource
  apply ae_of_ae_restrict_of_ae_restrict_compl tail
  · filter_upwards [ae_restrict_mem hTail, hTarget] with q hq h
    rwa [hRightInv q hq] at h
  · filter_upwards [ae_restrict_mem hTail.compl, ae_restrict_of_ae hMovedSupport] with q hq h
    have hn : q ∉ tail := hq
    have hCut : cutoff q = 0 := indicator_of_notMem hn _
    rw [hCut, zero_smul]
    exact h (fun hs => hn (hSupportTail hs))

private theorem ordered_sum_square_bound
    (k : ℕ) (v : (j : Fin (k + 1)) → (Fin j.val → Fin 4) → ℝ)
    (C t : ℝ) (ht : 0 ≤ t)
    (hBound : t ≤ C * ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, v j i) :
    t ^ 2 ≤ (C ^ 2 * (Fintype.card (Σ j : Fin (k + 1), Fin j.val → Fin 4) : ℝ)) *
      ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, (v j i) ^ 2 := by
  let Order := Σ j : Fin (k + 1), Fin j.val → Fin 4
  let w (ji : Order) := v ji.1 ji.2
  have hSum : (∑ ji : Order, w ji) = ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, v j i :=
    Fintype.sum_sigma w
  have hSqSum : (∑ ji : Order, w ji ^ 2) =
      ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, (v j i) ^ 2 :=
    Fintype.sum_sigma (fun ji => w ji ^ 2)
  have hCS : (∑ ji : Order, w ji) ^ 2 ≤ (Fintype.card Order : ℝ) * ∑ ji : Order, w ji ^ 2 := by
    simpa [nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Order => (1 : ℝ)) w
  rw [hSum, hSqSum] at hCS
  calc
    t ^ 2 ≤ (C * ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, v j i) ^ 2 :=
      pow_le_pow_left₀ ht hBound 2
    _ = C ^ 2 * (∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, v j i) ^ 2 := mul_pow _ _ _
    _ ≤ (C ^ 2 * (Fintype.card Order : ℝ)) *
        ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, (v j i) ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hCS (sq_nonneg C)

set_option linter.style.haveILetI false in
theorem the_actual_shift_returns_the_same_cutoff_solution_with_all_native_slots_and_local_energy :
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
  S.GeometryConditions →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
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
                let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
                let vol := (volume : Measure V);
                let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
                let δ := fun (i : Fin 4) (f : V → A) x => fderiv ℝ f x (d i);
                ∀ (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] A) (radius : ℝ), 0 < radius →
                  let coord := fun z : V => c anchor + L z;
                  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
                  0 < jac → Measure.map coord vol = ENNReal.ofReal (jac⁻¹) • vol →
                  let W := Metric.ball (0 : V) radius;
                  Metric.closedBall (0 : V) radius ⊆ box →
                  coord '' Metric.closedBall (0 : V) radius ⊆ U →
                  ContDiffOn ℝ ∞ (fun z : V => S.weight (c.symm (coord z))) W →
                  let qMap := fun z : V => c.symm (coord z);
                  ∀ ATime : Set ℝ, MeasurableSet ATime →
                    qMap '' W ⊆ {q : P | q ∈ region e ∧ readTime e q ∈ ATime} →
                  ∀ Q : Set V, IsCompact Q → Q ⊆ W →
                    let PhQ := qMap '' Q;
                    ∀ (β : P → ℝ) (χ : V → ℝ),
                      Measurable β → (∀ q ∉ PhQ, β q = 0) →
                      ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
                      (∀ z ∈ W, χ z = β (qMap z)) →
                    let flat := vol.restrict W;
                    let pulledCut : P → ℝ := by classical exact tail.indicator (fun q => β (f.symm q));
                    ∀ (k : ℕ) (X : Submodule ℝ (Js k)), (X : Set (Js k)) = Xs k →
                      ∃ Q' : Set V, IsCompact Q' ∧ Q ⊆ Q' ∧ Q' ⊆ W ∧
                        let physicalSupport := f '' (qMap '' Q');
                        ∃ D > (0 : ℝ), ∀ (T : Tensor) (x0 : Lp Z 2 μ),
                          MemLp (fun q => Zero q T) 2 μ →
                          (fun q : P => Read q (Zero q T)) =ᵐ[μ.restrict (region e)]
                            (fun q => Read (f q) (x0 (f q))) →
                          ∀ jets : List (Fin 4) → Lp A 2 flat,
                            (fun z : V => jets [] z) =ᵐ[flat] (fun z => R (read0 T (coord z))) →
                            (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                              ∀ v : V → A, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                                (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂flat) =
                                  -(∫ z : V, inner ℝ (jets word z) (δ i v z) ∂flat)) →
                            ∃ (seed moved : X),
                              ((fun q : P => seed.val.ofLp 0 q) =ᵐ[μ] fun q => β q • Zero q T) ∧
                              ‖moved‖ = ‖seed‖ ∧
                              ((fun q : P => moved.val.ofLp 0 q) =ᵐ[μ] fun q => pulledCut q • x0 q) ∧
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
                              ‖moved‖ ^ 2 ≤ D *
                                ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4,
                                  ‖jets (List.ofFn i)‖ ^ 2 := by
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
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap Tan AdjMap TanMap adjPreferred tanFixed
    hGeometry hAdj hTan reducible hWeights region readTime hOpen hRegion hTime
  have hShiftSupply :=
    OriginalASDActualRegularEndShiftSendsTheSupportedNativePatchForward.the_actual_end_shift_transports_the_same_compact_regular_native_jet_in_both_directions
      S hGeometry hAdj hTan reducible hWeights region readTime hOpen hRegion hTime
  refine Exists.elim hShiftSupply fun cyl hCylSpec => ?_
  refine ⟨cyl, hCylSpec.1, hCylSpec.2.1, hCylSpec.2.2.1, ?_⟩
  intro e a ha p0 hp0 κ μ tail
  refine Exists.elim (hCylSpec.2.2.2 e a ha p0 hp0) fun f hFSpec => ?_
  have hSource := hFSpec.1
  have hTarget := hFSpec.2.1
  have hf := hFSpec.2.2.1
  have hfi := hFSpec.2.2.2.1
  have hMetric := hFSpec.2.2.2.2.1
  have hCylShift := hFSpec.2.2.2.2.2.1
  have hWeightShift := hFSpec.2.2.2.2.2.2.1
  have hF8 := hFSpec.2.2.2.2.2.2.2
  clear hFSpec
  refine ⟨f, hSource, hTarget, hf, hfi, hMetric, hCylShift, hWeightShift, ?_⟩
  intro push pull
  have hPush := hF8.1
  have hPull := hF8.2.1
  have hSlabs := hF8.2.2.1
  have hReadEx := hF8.2.2.2
  clear hF8
  refine ⟨hPush, hPull, hSlabs, ?_⟩
  intro Adj ad b I Z Tensor Zero J Xs Js
  refine Exists.elim hReadEx fun Read hReadSpec => ?_
  have hReadInjective := hReadSpec.1
  have hActualRead := hReadSpec.2.1
  have hForwardSupply := hReadSpec.2.2
  clear hReadSpec
  refine ⟨Read, hReadInjective, hActualRead, ?_⟩
  have hRegionMeas : MeasurableSet (region e) := (hOpen e).measurableSet
  have hTailMeas : MeasurableSet tail := by
    change MeasurableSet {q : P | q ∈ region e ∧ 1 + a < readTime e q}
    rw [← hTarget]
    exact f.open_target.measurableSet
  have hPushEq : ∀ q ∈ region e, push q = f q :=
    fun q hq => Set.piecewise_eq_of_mem _ _ _ hq
  have hPullEq : ∀ q ∈ tail, pull q = f.symm q :=
    fun q hq => Set.piecewise_eq_of_mem _ _ _ hq
  have hImageTail (q : P) (hq : q ∈ region e) : f q ∈ tail := by
    change f q ∈ {p : P | p ∈ region e ∧ 1 + a < readTime e p}
    rw [← hTarget]
    exact f.map_source (hSource.symm ▸ hq)
  have hImageRegion (q : P) (hq : q ∈ region e) : f q ∈ region e := (hImageTail q hq).1
  have hLeftInv (q : P) (hq : q ∈ region e) : f.symm (f q) = q :=
    f.left_inv (hSource.symm ▸ hq)
  have hRightInv (q : P) (hq : q ∈ tail) : f (pull q) = q := by
    rw [hPullEq q hq]
    exact f.right_inv (hTarget.symm ▸ hq)
  have hMeasWeight : Measurable S.weight := hWeights.1.1.continuous.measurable
  intro anchor V c U I0 W0 bF read0 r A d vol box δ L R radius hRadius coord jac
    hJac hMap W hBox hChart hChartWeight qMap ATime hATime hChartStrip Q hCompact hQW PhQ
    β χ hβ hβSupp hχ hχSupp hχβ flat pulledCut k X hX
  have hNestedImage (B : Set V) : qMap '' B = c.symm '' (coord '' B) :=
    (Set.image_image _ _ _).symm
  have hChartRegion (z : V) (hz : z ∈ W) : qMap z ∈ region e :=
    (hChartStrip ⟨z, hz, rfl⟩).1
  have hChartPositive (z : V) (hz : z ∈ W) : 0 < S.weight (qMap z) :=
    (hWeightShift (qMap z) (hChartRegion z hz)).2.1
  let β' (q : P) := β q / S.weight q
  let χ' (z : V) := χ z / S.weight (qMap z)
  have hβ'Meas : Measurable β' := hβ.div hMeasWeight
  have hβ'Supp (q : P) (hn : q ∉ c.symm '' (coord '' Q)) : β' q = 0 := by
    have hq : q ∉ PhQ := by
      change q ∉ qMap '' Q
      rwa [hNestedImage]
    simp [β', hβSupp q hq]
  obtain ⟨hχ'Smooth, hχ'Supp⟩ :=
    smooth_cutoff_div_weight Metric.isOpen_ball hCompact hQW hχ hχSupp hChartWeight hChartPositive
  have hχ'β' (z : V) (hz : z ∈ W) : χ' z = β' (c.symm (coord z)) := by
    change χ z / S.weight (qMap z) = β (qMap z) / S.weight (qMap z)
    rw [hχβ z hz]
  have hCancel (q : P) : β' q * S.weight q = β q := by
    by_cases hq : q ∈ PhQ
    · obtain ⟨z, hz, rfl⟩ := hq
      exact div_mul_cancel₀ (β (qMap z)) (hChartPositive z (hQW hz)).ne'
    · simp [β', hβSupp q hq]
  have hSeedSupply :=
    OriginalASDRegularWeakHighSolutionReturnsItsActualNativePatch.the_same_cutoff_regular_high_scalar_solution_returns_its_actual_native_patch
      S hGeometry hAdj hTan anchor L R radius hRadius hJac hMap hBox hChart hChartWeight
      Q hCompact hQW β' χ' hβ'Meas hβ'Supp hχ'Smooth hχ'Supp hχ'β' k X hX
  obtain ⟨Q', hQ'Compact, hQQ', hQ'W, C, hC, hSeed⟩ := hSeedSupply
  refine ⟨Q', hQ'Compact, hQQ', hQ'W, ?_⟩
  intro physicalSupport
  let physicalSeed := qMap '' Q'
  have hCoordCont : Continuous coord := continuous_const.add L.continuous
  have hCoordTarget : coord '' Q' ⊆ c.target := by
    intro z hz
    exact (hChart (Set.image_mono (hQ'W.trans Metric.ball_subset_closedBall) hz)).1
  have hPhysCompact : IsCompact physicalSeed := by
    change IsCompact (qMap '' Q')
    rw [hNestedImage]
    exact (hQ'Compact.image hCoordCont).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓡 4) anchor).mono hCoordTarget)
  have hPhysStrip : physicalSeed ⊆ {q : P | q ∈ region e ∧ readTime e q ∈ ATime} :=
    (Set.image_mono hQ'W).trans hChartStrip
  have hPhysRegion : physicalSeed ⊆ region e := fun _ hq => (hPhysStrip hq).1
  have hShiftedStrip : physicalSupport ⊆ {q : P | q ∈ tail ∧ readTime e q - a ∈ ATime} := by
    rintro q ⟨p, hp, rfl⟩
    refine ⟨hImageTail p (hPhysRegion hp), ?_⟩
    rw [(hWeightShift p (hPhysRegion hp)).1, add_sub_cancel_right]
    exact (hPhysStrip hp).2
  have hShiftedTail : physicalSupport ⊆ tail := fun _ hq => (hShiftedStrip hq).1
  obtain ⟨Y, XQ, _, hXQ, _, forward, _, _, hForward, _⟩ :=
    hForwardSupply k X hX physicalSeed hPhysCompact hPhysRegion
  let Order := Σ j : Fin (k + 1), Fin j.val → Fin 4
  let D := C ^ 2 * (Fintype.card Order : ℝ)
  have hCard : 0 < (Fintype.card Order : ℝ) := by
    have hOrder : Nonempty Order := ⟨⟨0, fun _ => 0⟩⟩
    exact_mod_cast (Fintype.card_pos_iff.mpr hOrder)
  refine ⟨D, mul_pos (pow_pos hC _) hCard, ?_⟩
  intro T x0 hTensorMem hInput jets hRead0 hWeak
  obtain ⟨seed, _, _, hSeedNorm, hSeedSupp, hSeedZero⟩ := hSeed T hTensorMem jets hRead0 hWeak
  have hSeedSupport (j : Fin (k + 1)) : ∀ᵐ q ∂μ, q ∉ physicalSeed → seed.val.ofLp j q = 0 := by
    change ∀ᵐ q ∂μ, q ∉ qMap '' Q' → seed.val.ofLp j q = 0
    rw [hNestedImage]
    exact hSeedSupp j
  have hSeedValue : (fun q : P => seed.val.ofLp 0 q) =ᵐ[μ] fun q => β q • Zero q T := by
    filter_upwards [hSeedZero] with q hq
    refine hq.trans ?_
    change (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad S.metricData.metric q b)
      ((β' q * S.weight q) • T q) = β q • Zero q T
    rw [hCancel, map_smul]
  have hSeedMem : seed ∈ XQ := by
    change seed ∈ (XQ : Set X)
    rw [hXQ]
    exact hSeedSupport 0
  let source : XQ := ⟨seed, hSeedMem⟩
  let moved : X := (forward source).val
  have hData := hForward source
  have hNorm : ‖moved‖ = ‖seed‖ := hData.1
  have hMovedSupport (j : Fin (k + 1)) :
      ∀ᵐ q ∂μ, q ∉ physicalSupport → moved.val.ofLp j q = 0 :=
    shifted_slot_support hRegionMeas hTailMeas hPush hPull hPushEq hRightInv hPhysRegion
      (seed.val.ofLp j) (moved.val.ofLp j) (hSeedSupport j) (hData.2.2 j).1 (hData.2.2 j).2.1
  have hMovedValue : (fun q : P => moved.val.ofLp 0 q) =ᵐ[μ] fun q => pulledCut q • x0 q :=
    shifted_zero_read hRegionMeas hTailMeas hPull hRightInv hImageRegion hLeftInv hImageTail
      hShiftedTail Read hReadInjective β (fun q => Zero q T) (fun q => x0 q)
      (fun q => seed.val.ofLp 0 q) (fun q => moved.val.ofLp 0 q) hInput hSeedValue hData.2.1
      (hMovedSupport 0)
  refine ⟨seed, moved, hSeedValue, hNorm, hMovedValue, hShiftedStrip, hSeedSupport, hMovedSupport, ?_, ?_⟩
  · exact fun j => (hData.2.2 j).2.2 ATime hATime
  · exact ordered_sum_square_bound k (fun _ i => ‖jets (List.ofFn i)‖) C ‖moved‖
      (norm_nonneg _) (hNorm.le.trans hSeedNorm)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularHighChartReturnsAllNativeSlotsToItsActualShiftedEnd
