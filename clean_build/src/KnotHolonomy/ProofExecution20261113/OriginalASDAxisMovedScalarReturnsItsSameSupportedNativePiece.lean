import KnotHolonomy.ProofExecution20261113.OriginalASDAxisHigherWindowMovesItsSameSupportedNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDAxisNativePatchKeepsTheSameLowReadAndAllItsOrderedSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAxisEndAnchorCarriesH2AndHigherNativeInputs
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAxisMovedScalarReturnsItsSameSupportedNativePiece

universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

open private exists_constant_val_model_vector read_apply_const_measurable_indicator from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart

open private l2_energy map_restrict_le_of_mapsTo from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsHigherForcingAndConnectionOnItsAxisCover

private theorem measurable_read_field {P Z H : Type*} [MeasurableSpace P]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace (Z →L[ℝ] H)] [BorelSpace (Z →L[ℝ] H)]
    [MeasurableSpace H] [BorelSpace H]
    (L : P → Z →L[ℝ] H) (hL : ∀ x, Measurable (fun q => L q x)) :
    Measurable L := by
  let e := stdOrthonormalBasis ℝ Z
  have hEq : L = fun q => ∑ i, InnerProductSpace.rankOne ℝ (L q (e i)) (e i) := by
    funext q
    apply ContinuousLinearMap.ext
    intro x
    simp only [sum_apply, InnerProductSpace.rankOne_apply]
    calc
      L q x = L q (∑ i, ⟪e i, x⟫_ℝ • e i) := congrArg (L q) (e.sum_repr' x).symm
      _ = _ := by simp only [map_sum, map_smul]
  rw [hEq]
  refine Finset.measurable_sum _ fun i _ => ?_
  let rank : H →L[ℝ] Z →L[ℝ] H := ContinuousLinearMap.smulRightL ℝ Z H (innerSL ℝ (e i))
  have hRank : Measurable (fun v : H => InnerProductSpace.rankOne ℝ v (e i)) :=
    rank.continuous.measurable
  exact hRank.comp (hL (e i))

private theorem same_read_scalar_pull {P Z H : Type*} [MeasurableSpace P]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]
    [MeasurableSpace (Z →L[ℝ] H)] [BorelSpace (Z →L[ℝ] H)]
    (μ : Measure P) {s t : Set P} (hs : MeasurableSet s)
    (push : P → P) (hPush : MeasurePreserving push (μ.restrict s) (μ.restrict t))
    (hInto : MapsTo push s s) (Read : P → Z →L[ℝ] H)
    (hIso : ∀ q ∈ s, Isometry (Read q))
    (hRange : ∀ q ∈ s, ∀ r ∈ s, Set.range (Read q) = Set.range (Read r))
    (hRead : Measurable (s.indicator Read)) :
    ∃ Pull : Lp Z 2 μ →L[ℝ] Lp Z 2 μ,
      (∀ b : Lp Z 2 μ, ∀ᵐ q ∂μ, q ∉ s → Pull b q = 0) ∧
      (∀ b : Lp Z 2 μ, (fun q => Read q (Pull b q)) =ᵐ[μ.restrict s]
        fun q => Read (push q) (b (push q))) ∧
      (∀ b : Lp Z 2 μ, ‖Pull b‖ ^ 2 = ∫ q in t, ‖b q‖ ^ 2 ∂μ) := by
  classical
  let L := s.indicator Read
  let A (q : P) : Z →L[ℝ] Z := (L q).adjoint.comp (L (push q))
  have hA : @Measurable P (Z →L[ℝ] Z) _ (borel _) A := by
    letI : MeasurableSpace (Z →L[ℝ] Z) := borel _
    letI : BorelSpace (Z →L[ℝ] Z) := ⟨rfl⟩
    letI : MeasurableSpace (H →L[ℝ] Z) := borel _
    letI : BorelSpace (H →L[ℝ] Z) := ⟨rfl⟩
    exact (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := Z) (F := H) (G := Z)).continuous.measurable.comp
      ((ContinuousLinearMap.adjoint.continuous.measurable.comp hRead).prodMk
        (hRead.comp hPush.measurable))
  have hApply (q : P) (hq : q ∈ s) (x : Z) :
      Read q (A q x) = Read (push q) x := by
    have hy : Read (push q) x ∈ Set.range (Read q) := by
      rw [hRange q hq (push q) (hInto hq)]
      exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hy
    have hLeft := (Read q).isometry_iff_adjoint_comp_self.mp (hIso q hq)
    change Read q (((L q).adjoint.comp (L (push q))) x) = _
    rw [ContinuousLinearMap.comp_apply, show L q = Read q from Set.indicator_of_mem hq _,
      show L (push q) = Read (push q) from Set.indicator_of_mem (hInto hq) _, ← hy]
    exact congrArg (Read q) (DFunLike.congr_fun hLeft y)
  have hNorm (q : P) (hq : q ∈ s) (x : Z) : ‖A q x‖ = ‖x‖ := by
    have hNormAt (p : P) (hp : p ∈ s) (v : Z) : ‖Read p v‖ = ‖v‖ := by
      simpa only [map_zero, dist_zero_right] using (hIso p hp).dist_eq v 0
    rw [← hNormAt q hq, hApply q hq, hNormAt (push q) (hInto hq)]
  let raw (b : Lp Z 2 μ) : P → Z := s.indicator (fun q => A q (b (push q)))
  have hRaw (b : Lp Z 2 μ) : MemLp (raw b) 2 μ := by
    apply (memLp_indicator_iff_restrict hs).2
    have hb := ((Lp.memLp b).mono_measure
      (Measure.restrict_le_self : μ.restrict t ≤ μ)).comp_measurePreserving hPush
    letI : MeasurableSpace (Z →L[ℝ] Z) := borel _
    letI : BorelSpace (Z →L[ℝ] Z) := ⟨rfl⟩
    have hm : AEStronglyMeasurable (fun q => A q (b (push q))) (μ.restrict s) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Z) (F := Z)).continuous.comp_aestronglyMeasurable₂
        hA.aestronglyMeasurable hb.aestronglyMeasurable
    refine hb.mono hm ?_
    filter_upwards [ae_restrict_mem hs] with q hq
    exact (hNorm q hq (b (push q))).le
  let v (b : Lp Z 2 μ) : Lp Z 2 μ := (hRaw b).toLp (raw b)
  have hv (b : Lp Z 2 μ) : (fun q => v b q) =ᵐ[μ] raw b := (hRaw b).coeFn_toLp
  have hSq (b : Lp Z 2 μ) : ‖v b‖ ^ 2 = ∫ q in t, ‖b q‖ ^ 2 ∂μ := by
    rw [l2_energy]
    calc
      (∫ q, ‖v b q‖ ^ 2 ∂μ) =
          ∫ q, s.indicator (fun r => ‖b (push r)‖ ^ 2) q ∂μ := by
        apply integral_congr_ae
        filter_upwards [hv b] with q hq
        by_cases hqs : q ∈ s
        · rw [hq, show raw b q = A q (b (push q)) from Set.indicator_of_mem hqs _,
            hNorm q hqs, Set.indicator_of_mem hqs]
        · simp [hq, raw, Set.indicator_of_notMem hqs]
      _ = ∫ q in t, ‖b q‖ ^ 2 ∂μ := by
        rw [integral_indicator hs, ← hPush.map_eq]
        symm
        exact integral_map hPush.measurable.aemeasurable (by
          rw [hPush.map_eq]
          exact (((Lp.memLp b).mono_measure
            (Measure.restrict_le_self : μ.restrict t ≤ μ)).integrable_norm_pow
              (by decide : (2 : ℕ) ≠ 0)).aestronglyMeasurable)
  have hTransport {u w : P → Z} (h : u =ᵐ[μ] w) :
      ∀ᵐ q ∂μ, q ∈ s → u (push q) = w (push q) :=
    (ae_restrict_iff' hs).1 (hPush.quasiMeasurePreserving.ae
      (ae_mono (Measure.restrict_le_self : μ.restrict t ≤ μ) h))
  let vLin : Lp Z 2 μ →ₗ[ℝ] Lp Z 2 μ :=
    { toFun := v
      map_add' := by
        intro b c
        apply Lp.ext
        filter_upwards [hv (b + c), hv b, hv c, Lp.coeFn_add (v b) (v c),
          hTransport (Lp.coeFn_add b c)] with q hbc hb hc hsum hAt
        by_cases hq : q ∈ s
        · simp only [hbc, hsum, Pi.add_apply, hb, hc, raw, Set.indicator_of_mem hq,
            show (b + c) (push q) = b (push q) + c (push q) from hAt hq, map_add]
        · simp only [hbc, hsum, Pi.add_apply, hb, hc, raw, Set.indicator_of_notMem hq, add_zero]
      map_smul' := by
        intro c b
        apply Lp.ext
        filter_upwards [hv (c • b), hv b, Lp.coeFn_smul c (v b),
          hTransport (Lp.coeFn_smul c b)] with q hcb hb hmul hAt
        by_cases hq : q ∈ s
        · simp only [RingHom.id_apply, hcb, hmul, Pi.smul_apply, hb, raw,
            Set.indicator_of_mem hq, show (c • b) (push q) = c • b (push q) from hAt hq,
            map_smul]
        · simp only [RingHom.id_apply, hcb, hmul, Pi.smul_apply, hb, raw, Set.indicator_of_notMem hq, smul_zero] }
  have hBound (b : Lp Z 2 μ) : ‖vLin b‖ ≤ 1 * ‖b‖ := by
    rw [one_mul]
    change ‖v b‖ ≤ ‖b‖
    have hb : Integrable (fun q => ‖b q‖ ^ (2 : ℕ)) μ :=
      (Lp.memLp b).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    have hle := integral_mono_measure (Measure.restrict_le_self : μ.restrict t ≤ μ)
      (Eventually.of_forall fun q => sq_nonneg ‖b q‖) hb
    rw [← hSq b, ← l2_energy b] at hle
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
  refine ⟨vLin.mkContinuous 1 hBound, ?_, ?_, hSq⟩
  · intro b
    filter_upwards [hv b] with q hq hs'
    exact hq.trans (Set.indicator_of_notMem hs' _)
  · intro b
    filter_upwards [ae_mono (Measure.restrict_le_self : μ.restrict s ≤ μ) (hv b),
      ae_restrict_mem hs] with q hq hqs
    change Read q (v b q) = _
    rw [hq, show raw b q = A q (b (push q)) from Set.indicator_of_mem hqs _, hApply q hqs]



theorem the_same_shifted_axis_scalar_and_ordered_jets_return_as_the_original_supported_native_piece :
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
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  0 < ν →
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let endMap := fun i : Bool => ASDGeometry.openEndMap (d := disk) i;
  let Z0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let WJ := fun (T : ASDAdjoint.CovariantTensor E 0) (j : ℕ) =>
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j;
  ∀ (reducible : Bool → Prop), S.EndWeightConditions reducible →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ i, IsOpen (region i)) →
    (∀ i q, q ∈ region i ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : endMap i z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G i z hz = q) →
    (∀ i z (hz : endMap i z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
      readTime i (ASDGeometry.endPoint G i z hz) = z.2.val) →
    ∀ (endSide : Bool) (A : Set ℝ), IsCompact A → A ⊆ Set.Ioi 1 →
      let src := {q : P | q ∈ region endSide ∧ readTime endSide q ∈ A};
      ∀ s : Completion.Surface disk,
        let C := S.atlas.charts s;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let phi := ASDGeometry.uniformizingMap G ν C.chart;
        let V := Model 4;
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
        let nF := Module.finrank ℝ ad;
        let F := EuclideanSpace ℝ (Fin nF);
        let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
        let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
        let δ := fun (i : Fin 4) (v : V → F) x => fderiv ℝ v x (dir i);
        let vol := (volume : Measure V);
        let box : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
        let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
        let Tensor := ASDAdjoint.CovariantTensor E 0;
        let native0 := fun (T : Tensor) (q : P) =>
          CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (T q);
        ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
          let act := fun (h : Gamma) (f : V → ad) (x : V) => h.val.2 (f (h.val.1.symm x));
          let isDeck := fun (h : Gamma) (j : ℤ) =>
            (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
            (∀ v : ad, h.val.2 v = C.isotropy j v);
          (∀ h : Gamma, ∃ j : ℤ, isDeck h j) → (∀ j : ℤ, ∃ h : Gamma, isDeck h j) →
          ∀ (q₀ : P) (k : ℕ) (x₀ : V) (R r : ℝ), 0 < r → r < R →
            (∀ h : Gamma, h.val.1 x₀ = x₀) →
            let ec := originalComplementAdaptedChart G C.chart q₀;
            Metric.closedBall x₀ R ⊆ U → Metric.closedBall (0 : V) R ⊆ box →
            (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ ec.target) →
            let W := Metric.ball x₀ R;
            let Q := Metric.closedBall x₀ r;
            let Phys := {q : P | q.val ∈ phi '' Q};
            Phys ⊆ ec.target → (∀ z : Off, pc z ∈ Phys ↔ z.val ∈ Q) →
            let flat := vol.restrict W;
            let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
            let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
              (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' W);
            let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
            let Jet := ASDDomains.JetSpace μ 0 k;
            let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
            let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k;
            ∀ (β : P → ℝ) (χ : V → ℝ),
              Measurable β → (∀ q, 0 ≤ β q ∧ β q ≤ 1) → (∀ q ∉ Phys, β q = 0) →
              ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
              (∀ h : Gamma, ∀ x : V, χ (h.val.1 x) = χ x) →
              (∀ z : Off, χ z.val = β (pc z)) →
              ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
                Phys ⊆ src →
                let Z := CovariantSobolev.JetValue (n := 4)
                  (r := ASDDomains.coefficientDimension) 0 0;
                (∀ z : Off, z.val ∈ W → pc z ∈ region endSide) →
                let H := SU2HilbertTrace.HilbertSU2;
                let I := AdjointModelIdentification.modelIdentification.val;
                let readCover := fun (z : Off) (v : ad) =>
                  I (originalActualAdjointEndCoefficient E endSide (pc z) ((C.fiberIsometry z).symm v));
                ∃ D > (0 : ℝ),
                  ∀ (a : ℝ) (ha : 0 ≤ a) (p₀ : UnitS3 × Completion.PositiveTime),
                    endMap endSide p₀ ∉ Set.range (Completion.surfaceMap disk) →
                    let tail := {q : P | q ∈ region endSide ∧ 1 + a < readTime endSide q};
                    let dst := {q : P | q ∈ tail ∧ readTime endSide q - a ∈ A};
                    ∀ (f : OpenPartialHomeomorph P P) (Read : P → Z →L[ℝ] H),
                      f.source = region endSide → f.target = tail →
                      (∀ q ∈ region endSide, readTime endSide (f q) = readTime endSide q + a) →
                      (∀ (z : UnitS3 × Completion.PositiveTime)
                        (hz : endMap endSide z ∉ Set.range (Completion.surfaceMap disk))
                        (ht : 1 < z.2.val),
                        f (ASDGeometry.endPoint G endSide z hz) =
                          ASDGeometry.endPoint G endSide (originalCylinderTimeShift a ha z)
                            (original_actual_end_time_shift_preserves_complement G endSide z hz a ha)) →
                      (∀ q ∈ region endSide, Isometry (Read q)) →
                      (∀ q ∈ region endSide, ∀ T : Tensor,
                        Read q (native0 T q) = I (originalActualAdjointEndCoefficient E endSide q (T q 0))) →
                      let push : P → P := by classical exact (region endSide).piecewise f id;
                      let pull : P → P := by classical exact tail.piecewise f.symm id;
                      MeasurePreserving push (μ.restrict (region endSide)) (μ.restrict tail) →
                      MeasurePreserving pull (μ.restrict tail) (μ.restrict (region endSide)) →
                      let α : P → ℝ := by classical exact tail.piecewise (β ∘ f.symm) 0;
                      ∀ (Gbase Gshift : Lp Z 2 μ →L[ℝ] Lp ad 2 phys),
                        (∀ b : Lp Z 2 μ, (fun z : Off => readCover z (Gbase b z.val)) =ᵐ[mZ]
                          fun z => Read (pc z) (b (pc z))) →
                        (∀ b : Lp Z 2 μ, (fun z : Off => readCover z (Gshift b z.val)) =ᵐ[mZ]
                          fun z => Read (f (pc z)) (b (f (pc z)))) →
                        ∃ Pull : Lp Z 2 μ →L[ℝ] Lp Z 2 μ,
                          (∀ (b : Lp Z 2 μ), ∀ᵐ q ∂μ, q ∉ region endSide → Pull b q = 0) ∧
                          (∀ b : Lp Z 2 μ,
                            (fun q : P => Read q (Pull b q)) =ᵐ[μ.restrict (region endSide)]
                              fun q => Read (f q) (b (f q))) ∧
                          (∀ b : Lp Z 2 μ, ‖Pull b‖ ^ 2 = ∫ q in tail, ‖b q‖ ^ 2 ∂μ) ∧
                          (∀ b : Lp Z 2 μ, Gbase (Pull b) = Gshift b) ∧
                          ∀ (b : Lp Z 2 μ) (jets : List (Fin 4) → Lp F 2 flat),
                            ((fun x : V => jets [] x) =ᵐ[flat] (fun x => e (Gshift b x))) →
                            (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                              ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                                (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
                                  -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂flat)) →
                            ∀ E₀ : ℝ, 0 ≤ E₀ → (∀ word, word.length ≤ k → ‖jets word‖ ^ 2 ≤ E₀) →
                              ∃ moved : X,
                                ((fun q : P => moved.val.ofLp 0 q) =ᵐ[μ] fun q => α q • b q) ∧
                                (∀ j : Fin (k+1), ∀ᵐ q ∂μ, q ∉ dst → moved.val.ofLp j q = 0) ∧
                                ‖moved‖ ^ 2 ≤ D * E₀
 := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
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
  intro E J g Aref Dref basis ad μ hν hGeom Adj Tan AdjMap TanMap hAdj hTan
    endMap Z0 WJ reducible hWeight region readTime hOpen hRegion hTime endSide A hA hApos src
    s C U phi V Off pc nF F e dir δ vol box ρ Tensor native0
    Gamma iGamma act isDeck hFromDeck hToDeck q₀ k x₀ R r hr hrR hFix
    ec hClosedU hClosedBox hEc W Q Phys hPhysEc hPhysOff flat phys mZ
    Core Jet Native coreJet β χ hβMeas hβ01 hβZero hχSmooth hχSupp hχDeck hχOff X hX
    hPhysSrc Z hWReg H I readCover
  letI : Fintype Gamma := iGamma
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : MeasurableSpace (Z →L[ℝ] H) := borel _
  letI : BorelSpace (Z →L[ℝ] H) := ⟨rfl⟩
  letI : MeasurableSpace AdjMap := borel AdjMap
  letI : BorelSpace AdjMap := ⟨rfl⟩
  let O := region endSide
  have hO : MeasurableSet O := (hOpen endSide).measurableSet
  obtain ⟨Dsum, Dslot, hDsum, hDslot, hBaseReturn⟩ :=
    OriginalASDAxisNativePatchKeepsTheSameLowReadAndAllItsOrderedSupport.the_actual_axis_read_returns_its_cutoff_native_window_and_all_slot_energy
      S hν hGeom hAdj hTan s Gamma hFromDeck hToDeck q₀ k x₀ R r hr hrR hFix
      hClosedU hClosedBox hEc hPhysEc hPhysOff β χ hβMeas hβ01 hβZero hχSmooth hχSupp
      hχDeck hχOff X hX O hO (hPhysSrc.trans (fun _ h => h.1))
  have hEndInv (q : P) (hq : q ∈ O) :
      (originalActualAdjointEndCoefficientLinear E endSide q).IsInvertible := by
    obtain ⟨w, hw, _, hqEnd⟩ := (hRegion endSide q).mp hq
    exact hqEnd ▸ original_actual_adjoint_end_coefficient_linear_isInvertible E endSide w hw
  have hCoverInj (z : Off) (hz : z.val ∈ W) : Function.Injective (readCover z) :=
    I.injective.comp ((hEndInv (pc z) (hWReg z hz)).injective.comp (C.fiberIsometry z).symm.injective)
  have hTensor (x : Z) (q : P) : ∃ T : Tensor, native0 T q = x := by
    obtain ⟨t, ht⟩ := exists_constant_val_model_vector E J g x
    let T : Tensor := fun p =>
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) p)
        ((trivializationAt ad Adj p).symmL ℝ p t)
    exact ⟨T, ht q⟩
  have hAdjBack (a : P) : Measurable (fun q : P =>
      ((trivializationAt ad Adj a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad Adj q).symmL ℝ q)) := by
    let L := fun q : P => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q)
    have hL : Measurable L := hAdj a
    convert ContinuousLinearMap.adjoint.continuous.measurable.comp hL using 1
    funext q
    let ea := trivializationAt ad Adj a
    let eq := trivializationAt ad Adj q
    by_cases hqa : q ∈ ea.baseSet
    · have hqq : q ∈ eq.baseSet := mem_baseSet_trivializationAt _ _ q
      let Ua := AdjointUnitaryFrame.frameIsometry E J a q hqa
      let Uq := AdjointUnitaryFrame.frameIsometry E J q q hqq
      have ha : (Ua : Adj q →L[ℝ] ad) = ea.continuousLinearMapAt ℝ q :=
        ea.coe_continuousLinearEquivAt_eq' hqa
      have hq : (Uq : Adj q →L[ℝ] ad) = eq.continuousLinearMapAt ℝ q :=
        eq.coe_continuousLinearEquivAt_eq' hqq
      have ha' : (Ua.symm : ad →L[ℝ] Adj q) = ea.symmL ℝ q :=
        ea.symm_continuousLinearEquivAt_eq' hqa
      have hq' : (Uq.symm : ad →L[ℝ] Adj q) = eq.symmL ℝ q :=
        eq.symm_continuousLinearEquivAt_eq' hqq
      change (ea.continuousLinearMapAt ℝ q).comp (eq.symmL ℝ q) =
        ((eq.continuousLinearMapAt ℝ q).comp (ea.symmL ℝ q)).adjoint
      rw [← ha, ← hq, ← ha', ← hq', ContinuousLinearMap.adjoint_comp,
        LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.adjoint_eq_symm]
      rfl
    · have ha : ea.continuousLinearMapAt ℝ q = 0 := by
        apply ContinuousLinearMap.ext
        intro y
        change ea.linearMapAt ℝ q y = 0
        rw [ea.coe_linearMapAt]
        exact ite_eq_right hqa
      have ha' : ea.symmL ℝ q = 0 := by
        apply ContinuousLinearMap.ext
        intro y
        exact ea.symmL_apply_of_notMem hqa y
      change (ea.continuousLinearMapAt ℝ q).comp (eq.symmL ℝ q) =
        ((eq.continuousLinearMapAt ℝ q).comp (ea.symmL ℝ q)).adjoint
      simp [ha, ha']
  have hWMeas : MeasurableSet W := Metric.isOpen_ball.measurableSet
  have hWU : W ⊆ U := Metric.ball_subset_closedBall.trans hClosedU
  have hOffOpen : IsOpen Off := original_off_axis_source_isOpen G ν C.chart
  let inc : Off → V := Subtype.val
  have hEmb : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOffOpen.measurableSet
  have hWz : ∀ᵐ z ∂mZ, z.val ∈ W := ae_restrict_mem (hWMeas.preimage hEmb.measurable)
  have hFlatOff : ∀ᵐ x ∂flat, x ∈ Off := by
    filter_upwards [ae_restrict_mem (μ := vol) hWMeas,
      ae_restrict_of_ae (μ := vol) (s := W) original_normal_axis_ae_nonzero] with x hx hnx
    rw [show (Off : Set V) = _ from original_off_axis_source_eq ν C.chart]
    exact ⟨hWU hx, hnx⟩
  have hFlatMP : MeasurePreserving inc (flat.comap inc) flat := by
    refine ⟨hEmb.measurable, ?_⟩
    rw [map_comap_subtype_coe hOffOpen.measurableSet, Measure.restrict_eq_self_of_ae_mem hFlatOff]
  have hρ : Continuous ρ :=
    (OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)).1.continuous
  have hPhysMP : MeasurePreserving inc mZ phys := by
    have hZeq : mZ = (flat.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val)) := by
      change ((vol.comap inc).withDensity _).restrict (inc ⁻¹' W) = _
      rw [restrict_withDensity (hWMeas.preimage hEmb.measurable), ← hEmb.comap_restrict]
    refine ⟨hEmb.measurable, ?_⟩
    ext t ht
    rw [hEmb.map_apply mZ t, hZeq, withDensity_apply _ (ht.preimage hEmb.measurable),
      show phys = flat.withDensity (fun x => ENNReal.ofReal (ρ x)) from rfl, withDensity_apply _ ht]
    exact hFlatMP.setLIntegral_comp_preimage ht hρ.measurable.ennreal_ofReal
  let cone (CC : ASDGeometry.AdaptedNormalChart G) : Prop :=
    let ZCC := ASDAdjoint.OffAxisSource (G := G) ν CC
    let ι : ZCC → V := Subtype.val
    MeasurePreserving (ASDAdjoint.coverPoint ν CC)
      ((vol.comap ι).withDensity (fun z => ENNReal.ofReal (ρ z.val)))
      (μ.restrict (originalComplementAdaptedChart G CC q₀).target)
  have hConeN : cone (S.metricData.normalCharts s) :=
    (OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values.actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2.{u,0}
      S hGeom s q₀).2.1
  have hCone : cone C.chart := (hGeom.atlasReduction.1 s).symm ▸ hConeN
  have hPcLe : Measure.map pc mZ ≤ μ.restrict O := by
    have h := map_restrict_le_of_mapsTo hCone hO (fun z hz => hWReg z hz)
    exact h.trans (Measure.restrict_mono_measure Measure.restrict_le_self O)
  have hPcReg : Measure.QuasiMeasurePreserving pc mZ (μ.restrict O) :=
    ⟨hCone.measurable, Measure.absolutelyContinuous_of_le hPcLe⟩
  have hPc : Measure.QuasiMeasurePreserving pc mZ μ :=
    hPcReg.mono_right (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  refine ⟨Dslot, hDslot, ?_⟩
  intro a ha p₀ hp₀ tail dst f Read hSource hTarget hTimeF hForward hIso hRead push pull hPush hPull
    α Gbase Gshift hCoverBase hCoverShift
  have hInto (q : P) (hq : q ∈ O) : f q ∈ tail :=
    hTarget ▸ f.map_source (hSource.symm ▸ hq)
  have hRf (q : P) (hq : q ∈ O) : push q = f q := Set.piecewise_eq_of_mem _ _ _ hq
  have hReadRange (q : P) (hq : q ∈ O) : Set.range (Read q) = Set.range I := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨T, hT⟩ := hTensor x q
      exact ⟨originalActualAdjointEndCoefficient E endSide q (T q 0), by
        rw [← hRead q hq T, hT]⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨v, hv⟩ := (hEndInv q hq).surjective x
      let T : Tensor := fun p =>
        ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) p)
          (if hp : p = q then hp.symm ▸ v else 0)
      have hT : T q 0 = v := by simp [T]
      exact ⟨native0 T q, by rw [hRead q hq T, hT]; exact congrArg I hv⟩
  have hReadMeas : Measurable (O.indicator Read) := by
    apply measurable_read_field
    intro x
    have h := read_apply_const_measurable_indicator E J hAdjBack g endSide O
      (hOpen endSide) (hRegion endSide) Read hRead x
    have hEq : (fun q : P => (O.indicator Read q) x) = O.indicator (fun q => Read q x) := by
      funext q
      by_cases hq : q ∈ O
      · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq]
      · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
        rfl
    rw [hEq]
    exact h
  obtain ⟨Pull, hPullSupp, hPullReadPush, hPullSq⟩ :=
    same_read_scalar_pull μ hO push hPush (fun q hq => (hRf q hq).symm ▸ (hInto q hq).1)
      Read hIso (fun q hq t ht => (hReadRange q hq).trans (hReadRange t ht).symm) hReadMeas
  have hPullRead (x : Lp Z 2 μ) :
      (fun q => Read q (Pull x q)) =ᵐ[μ.restrict O] fun q => Read (f q) (x (f q)) := by
    filter_upwards [hPullReadPush x, ae_restrict_mem hO] with q hq hqO
    exact hq.trans (by rw [hRf q hqO])
  have hBoth (x : Lp Z 2 μ) : Gbase (Pull x) = Gshift x := by
    let u : V → ad := fun y => Gbase (Pull x) y
    let v : V → ad := fun y => Gshift x y
    have h : u =ᵐ[Measure.map inc mZ] v := by
      apply hEmb.ae_map_iff.mpr
      filter_upwards [hCoverBase (Pull x), hCoverShift x, hPcReg.ae (hPullRead x), hWz]
        with z hb hs hp hz
      have hReadAt : Read (pc z) (Pull x (pc z)) = Read (f (pc z)) (x (f (pc z))) := hp
      exact hCoverInj z hz (hb.trans (hReadAt.trans hs.symm))
    exact Lp.ext ((congrArg (fun m : Measure V => u =ᵐ[m] v) hPhysMP.map_eq).mp h)
  refine ⟨Pull, hPullSupp, hPullRead, hPullSq, hBoth, ?_⟩

  intro scalar jets hJetsZero hJetsWeak E₀ hE₀ hJetsBound
  have hGRead (T : Tensor) (hT : native0 T =ᵐ[μ] fun q : P => Pull scalar q) :
      (fun z : Off => Gbase (Pull scalar) z.val) =ᵐ[mZ]
        fun z => C.fiberIsometry z (T (pc z) 0) := by
    filter_upwards [hCoverBase (Pull scalar), hPc.ae hT, hWz] with z hBase hValue hz
    apply hCoverInj z hz
    change readCover z (Gbase (Pull scalar) z.val) = _
    rw [hBase, ← (show native0 T (pc z) = Pull scalar (pc z) from hValue),
      hRead _ (hWReg z hz) T]
    change _ = I (originalActualAdjointEndCoefficient E endSide (pc z)
      ((C.fiberIsometry z).symm (C.fiberIsometry z (T (pc z) 0))))
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hJetsBase : (fun x : V => jets [] x) =ᵐ[flat] fun x => e (Gbase (Pull scalar) x) := by
    rw [hBoth scalar]
    exact hJetsZero
  obtain ⟨_, xBase, _, _, _, _, _, _, _, _, hBaseZero, _, hBaseSlot⟩ :=
    hBaseReturn (Pull scalar) Gbase hGRead jets hJetsBase hJetsWeak
  obtain ⟨shift, Read', hsSource, _, _, _, _, hsForward, _, hsRead, hReturn⟩ :=
    OriginalASDAxisHigherWindowMovesItsSameSupportedNativeReturn.the_same_original_axis_higher_window_moves_its_actual_all_order_supported_native_return
      S hν hGeom hAdj hTan reducible hWeight region readTime hOpen hRegion hTime
      endSide a ha p₀ hp₀
  have hShiftSame (q : P) (hq : q ∈ O) : shift q = f q := by
    obtain ⟨z, hz, ht, rfl⟩ := (hRegion endSide q).mp hq
    exact (hsForward z hz ht).trans (hForward z hz ht).symm
  have hReadSame (q : P) (hq : q ∈ O) : Read' q = Read q := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨T, hT⟩ := hTensor x q
    exact (congrArg (Read' q) hT).symm.trans
      ((hsRead q hq T).trans ((hRead q hq T).symm.trans (congrArg (Read q) hT)))
  obtain ⟨_, _, _, _, hMoveReturn⟩ :=
    hReturn A hA hApos s Gamma hFromDeck hToDeck q₀ k x₀ R r hr hrR hFix
      hClosedU hClosedBox hEc hPhysEc hPhysOff β χ hβMeas hβ01 hβZero hχSmooth hχSupp
      hχDeck hχOff X hX hPhysSrc
  obtain ⟨_, x, moved, _, _, _, _, _, _, _, _, _, hMoveSupp, hReadPair, hNormMove,
      hZero, _, _⟩ := hMoveReturn (Pull scalar) Gbase hGRead jets hJetsBase hJetsWeak
  have hSameX : x = xBase := by
    let toNative (y : X) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k :=
      ⟨y.val, (show (y.val : Jet) ∈ Native from hX ▸ y.property)⟩
    have hEq : ASDDomains.zeroJet E J S.atlas g μ Aref Dref 0 k (toNative x) =
        ASDDomains.zeroJet E J S.atlas g μ Aref Dref 0 k (toNative xBase) := by
      apply Lp.ext
      exact hZero.trans hBaseZero.symm
    have hFaithful :=
      AdjointZeroJetFaithfulness.zeroJet_injective E J S.atlas g μ Aref Dref 0 k hGeom.volume
    exact Subtype.ext (congrArg (fun y : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k => y.val) (hFaithful hEq))
  have hPair : (fun q : P => moved.val.ofLp 0 (f q)) =ᵐ[μ.restrict O]
      fun q => β q • scalar (f q) := by
    filter_upwards [hReadPair, hPullRead scalar, ae_restrict_mem hO] with q hp hr hq
    have hFq : f q ∈ O := (hInto q hq).1
    change Read' q (β q • Pull scalar q) =
      Read' (shift q) (moved.val.ofLp 0 (shift q)) at hp
    rw [hShiftSame q hq, hReadSame q hq, hReadSame (f q) hFq] at hp
    apply (hIso (f q) hFq).injective
    calc
      Read (f q) (moved.val.ofLp 0 (f q)) = Read q (β q • Pull scalar q) := hp.symm
      _ = Read (f q) (β q • scalar (f q)) := by rw [map_smul, map_smul, hr]
  have hTail : MeasurableSet tail := (hTarget ▸ f.open_target).measurableSet
  have hTailZero :
      (fun y : P => moved.val.ofLp 0 y) =ᵐ[μ.restrict tail] fun y => α y • scalar y := by
    filter_upwards [hPull.quasiMeasurePreserving.ae hPair, ae_restrict_mem hTail] with q hp hq
    have hPullEq : pull q = f.symm q := Set.piecewise_eq_of_mem _ _ _ hq
    have hBack : f (f.symm q) = q := f.right_inv (hTarget.symm ▸ hq)
    change moved.val.ofLp 0 (f (pull q)) = β (pull q) • scalar (f (pull q)) at hp
    rw [hPullEq, hBack] at hp
    have hα : α q = β (f.symm q) := Set.piecewise_eq_of_mem _ _ _ hq
    rwa [hα]
  refine ⟨moved, ?_, hMoveSupp, ?_⟩
  · filter_upwards [(ae_restrict_iff' hTail).mp hTailZero, hMoveSupp 0] with q ht hs
    by_cases hq : q ∈ tail
    · exact ht hq
    · have hqDst : q ∉ dst := fun h => hq h.1
      have hα : α q = 0 := Set.piecewise_eq_of_notMem _ _ _ hq
      rw [hα, zero_smul]
      exact hs hqDst
  · rw [hNormMove, hSameX]
    exact hBaseSlot E₀ hE₀ hJetsBound

end KnotHolonomy.ProofExecution20261113.OriginalASDAxisMovedScalarReturnsItsSameSupportedNativePiece
