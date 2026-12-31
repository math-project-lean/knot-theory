import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderWeakCoverReadIdentifiesItsExactPhysicalZeroSlot
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedInverseSuppliesItsFullAxisReferencePair
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsTheSameLowValueAndFirstJetOnTheAxisCover

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1506:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1d31a5a8e8bb_B1506_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric

private theorem map_restrict_le_of_mapsTo
    {A P : Type*} [MeasurableSpace A] [MeasurableSpace P]
    {m : Measure A} {μ : Measure P} {f : A → P}
    (hf : MeasurePreserving f m μ) {U : Set A} {V : Set P}
    (hV : MeasurableSet V) (hUV : MapsTo f U V) :
    Measure.map f (m.restrict U) ≤ μ.restrict V := by
  have h := hf.restrict_preimage hV
  rw [← h.map_eq]
  exact Measure.map_mono (Measure.restrict_mono_set _ hUV) hf.measurable

private theorem compact_density_comparison {W : Set (Model 4)} (hW : MeasurableSet W)
    (ρ : Model 4 → ℝ) (hm : Measurable ρ) (c : ℝ) (hc : 0 < c)
    (hLower : ∀ x ∈ W, c ≤ ρ x) :
    let μ := (volume : Measure (Model 4)).restrict W
    μ ≤ (ENNReal.ofReal c)⁻¹ • μ.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  intro μ
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hct : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : Measurable (fun x => ENNReal.ofReal (ρ x)) := hm.ennreal_ofReal
  rw [← MeasureTheory.withDensity_smul _ hmeas]
  convert MeasureTheory.withDensity_mono (μ := μ)
    (f := fun _ => (1 : ENNReal)) (g := fun x => (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (ρ x)) ?_ using 1
  · simp
  · filter_upwards [ae_restrict_mem hW] with x hx
    calc
      1 = (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c := (ENNReal.inv_mul_cancel hc0 hct).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hLower x hx)) bot_le

private theorem l2_energy {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ : Measure P} (f : Lp F 2 μ) :
    ‖f‖ ^ 2 = ∫ q : P, ‖f q‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq f,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem local_product_integrable {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {U : Set (Model 4)} (hU : IsOpen U) {f v : (Model 4) → F}
    (hf : ContinuousOn f U) (hv : Continuous v) (hK : HasCompactSupport v)
    (hs : tsupport v ⊆ U) :
    Integrable (fun x => inner ℝ (f x) (v x)) (volume : Measure (Model 4)) := by
  let b (x : (Model 4)) := inner ℝ (f x) (v x)
  have hb : ContinuousOn b U := hf.inner hv.continuousOn
  have hSupp : tsupport b ⊆ tsupport v := by
    apply closure_minimal _ (isClosed_tsupport v)
    intro x hx
    by_contra hn
    apply hx
    simp [b,image_eq_zero_of_notMem_tsupport hn]
  have hbC : Continuous b := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (hb x hx).continuousAt (hU.mem_nhds hx)
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds (fun h => hx (hs h))] with y hy
      simp [b,image_eq_zero_of_notMem_tsupport hy]
  exact hbC.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport b) hSupp)

private theorem local_weak {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {U W : Set (Model 4)} (hU : IsOpen U) {f v : (Model 4) → F}
    (hf : ContDiffOn ℝ ∞ f U) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ W) (hsU : tsupport v ⊆ U) (d : Model 4) :
    (∫ x in W, inner ℝ (fderiv ℝ f x d) (v x)) = -(∫ x in W, inner ℝ (f x) (fderiv ℝ v x d)) := by
  have hD : ContinuousOn (fun x => fderiv ℝ f x d) U := by
    have h := hf.continuousOn_fderivWithin hU.uniqueDiffOn (by simp)
    refine (h.clm_apply (continuousOn_const (c := d))).congr (fun q hq => ?_)
    exact DFunLike.congr_fun (fderivWithin_of_isOpen hU hq).symm d
  have hδ := tsupport_fderiv_apply_subset (f := v) ℝ d
  have hInt := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (Model 4))) (v := d) (B := innerSL ℝ)
    (local_product_integrable hU hD hv.continuous hc hsU)
    (local_product_integrable hU hf.continuousOn
      ((hv.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ d)
      (hδ.trans hsU))
    (local_product_integrable hU hf.continuousOn hv.continuous hc hsU)
    (fun x hx => (hf.contDiffAt (hU.mem_nhds (hsU hx))).differentiableAt (by simp))
    (fun x _ => hv.differentiable (by simp) x)
  have hL : (∫ x in W, inner ℝ (fderiv ℝ f x d) (v x)) = ∫ x, inner ℝ (fderiv ℝ f x d) (v x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),inner_zero_right]
  have hR : (∫ x in W, inner ℝ (f x) (fderiv ℝ v x d)) = ∫ x, inner ℝ (f x) (fderiv ℝ v x d) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    change inner ℝ (f x) (fderiv ℝ v x d) = 0
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs (hδ h))),inner_zero_right]
  rw [hL,hR, ← neg_neg (∫ x, inner ℝ (fderiv ℝ f x d) (v x))]
  exact congrArg Neg.neg hInt.symm

private theorem pair_continuous {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure (Model 4)} {v : (Model 4) → F} (hv : MemLp v 2 μ) :
    Continuous (fun a : Lp F 2 μ => ∫ x, inner ℝ (a x) (v x) ∂μ) := by
  have hE (a : Lp F 2 μ) : (∫ x, inner ℝ (a x) (v x) ∂μ) = inner ℝ a (hv.toLp v) := by
    rw [L2.inner_def]
    exact integral_congr_ae (hv.coeFn_toLp.symm.mono fun x hx => congrArg (fun p => inner ℝ (a x) p) hx)
  simpa only [hE,id_eq] using (continuous_id.inner continuous_const :
    Continuous (fun a : Lp F 2 μ => inner ℝ a (hv.toLp v)))

private theorem pair_continuous_of_measure_le_smul
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ ν : Measure (Model 4)} {c : ENNReal} (hc : c ≠ ⊤) (hμ : μ ≤ c • ν)
    {v : Model 4 → F} (hv : MemLp v 2 μ) :
    Continuous (fun a : Lp F 2 ν => ∫ x, inner ℝ (a x) (v x) ∂μ) := by
  let J : Lp F 2 ν →L[ℝ] Lp F 2 μ := Lp.LpToLpOfMeasureLeSMul hc hμ
  have heq (a : Lp F 2 ν) : (∫ x, inner ℝ (J a x) (v x) ∂μ) = ∫ x, inner ℝ (a x) (v x) ∂μ :=
    integral_congr_ae ((Lp.coeFn_LpToLpOfMeasureLeSMul hc hμ a).mono
      (fun x hx => congrArg (fun w : F => inner ℝ w (v x)) hx))
  have h := (pair_continuous hv).comp J.continuous
  exact h.congr heq

private theorem linear_l2_read_over_embedding {A V F X : Type*}
    [MeasurableSpace A] [MeasurableSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [AddCommGroup X] [Module ℝ X]
    {m : Measure A} {ν : Measure V} {ι : A → V}
    (hι : MeasurableEmbedding ι) (hMP : MeasurePreserving ι m ν)
    (f : X → A → F) (hm : ∀ x, MemLp (f x) 2 m)
    (hadd : ∀ x y, f (x+y) =ᵐ[m] fun z => f x z + f y z)
    (hsmul : ∀ (r : ℝ) x, f (r • x) =ᵐ[m] fun z => r • f x z) :
    ∃ L : X →ₗ[ℝ] Lp F 2 ν,
      (∀ x, (fun z => L x (ι z)) =ᵐ[m] f x) ∧
      (∀ x, ‖L x‖^2 = ∫ z, ‖f x z‖^2 ∂m) := by
  classical
  let ext (x : X) := Function.extend ι (f x) 0
  have heq (x : X) (z : A) : ext x (ι z) = f x z := hι.injective.extend_apply _ _ _
  have hmem (x : X) : MemLp (ext x) 2 ν := by
    rw [← hMP.map_eq]
    exact hι.memLp_map_measure_iff.mpr ((hm x).ae_eq (Eventually.of_forall (fun z => (heq x z).symm)))
  let ll (x : X) := (hmem x).toLp (ext x)
  have hll (x : X) : (fun z => ll x (ι z)) =ᵐ[m] f x :=
    (hMP.quasiMeasurePreserving.ae_eq_comp (hmem x).coeFn_toLp).trans (Eventually.of_forall (heq x))
  have hback {a b : Lp F 2 ν} (h : (fun z => a (ι z)) =ᵐ[m] fun z => b (ι z)) : a = b := by
    have hb {t : V → Prop} : (∀ᵐ v ∂ν, t v) ↔ ∀ᵐ z ∂m, t (ι z) := by
      rw [← hMP.map_eq,hι.ae_map_iff]
    exact Lp.ext (hb.mpr h)
  let L : X →ₗ[ℝ] Lp F 2 ν :=
    { toFun := ll
      map_add' := by
        intro x y
        apply hback
        exact ((hll (x+y)).trans (hadd x y)).trans
          (((hMP.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add (ll x) (ll y))).trans
            ((hll x).add (hll y))).symm)
      map_smul' := by
        intro r x
        apply hback
        exact ((hll (r • x)).trans (hsmul r x)).trans
          (((hMP.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul r (ll x))).trans
            ((hll x).const_smul r)).symm) }
  refine ⟨L,hll,?_⟩
  intro x
  rw [l2_energy, ← hMP.integral_comp hι (fun v => ‖L x v‖^2)]
  exact integral_congr_ae ((hll x).mono (fun z hz => congrArg (fun p : F => ‖p‖^2) hz))

private theorem source_energy_le {A B F : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup F] {m : Measure A} {μ : Measure B} {r : A → B}
    (hr : Measurable r) (h : Measure.map r m ≤ μ) (v : B → F) (hv : MemLp v 2 μ) :
    (∫ z, ‖v (r z)‖^2 ∂m) ≤ ∫ y, ‖v y‖^2 ∂μ := by
  have hs := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  rw [← integral_map hr.aemeasurable (hs.mono_measure h).aestronglyMeasurable]
  exact integral_mono_measure h (Eventually.of_forall (fun _ => sq_nonneg _)) hs


set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
theorem the_same_translated_original_low_scalar_and_its_first_jet_give_the_actual_punctured_cover_pair :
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
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let Z := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0;
      let H := SU2HilbertTrace.HilbertSU2;
      let I := AdjointModelIdentification.modelIdentification.val;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let val := fun (v : Tensor) (q : P) =>
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
          ad g q ASDDomains.coefficientBasis (v q) : Z);
      let V := Model 4;
      let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      let vol := (volume : Measure V);
      let Axis : Set V := {x | ASDGeometry.normalProjection x = 0};
      let Z₁ := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 1;
      let first := fun (v : Tensor) (q : P) =>
        (CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) v 1 q : Z₁);
      let Test := fun (U : Set V) (v : V → ad) =>
        ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U;
      ∀ e : Bool,
        ∀ (s : Completion.Surface disk) (q₀ : P),
          let C := S.atlas.charts s;
          let U := ASDGeometry.uniformizingSource G ν C.chart;
          let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
          let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
          let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
          let ec := originalComplementAdaptedChart G C.chart q₀;
          ∀ (O : Set P) (W : Set V),
            IsOpen O → O ⊆ region e ∩ ec.target →
            IsOpen W → IsCompact (closure W) → closure W ⊆ U →
            (∀ z : Off, z.val ∈ closure W → pc z ∈ O) →
            ∀ (B : V → V →L[ℝ] ad →L[ℝ] ad),
              ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val Dref B →
              ∃ Cbound > (0 : ℝ),
                ∀ (a : ℝ) (ha : 0 ≤ a)
                  (f : OpenPartialHomeomorph P P) (Read : P → Z →L[ℝ] H),
                  let tail := {q : P | q ∈ region e ∧ 1 + a < readTime e q};
                  f.source = region e → f.target = tail →
                  ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
                  ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
                  (∀ q ∈ region e, ∀ v w : TangentSpace (𝓡 4) q,
                    g.tensor q v w = g.tensor (f q)
                      (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
                  (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
                    (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
                    f (ASDGeometry.endPoint G e z hz) =
                      ASDGeometry.endPoint G e (originalCylinderTimeShift a ha z)
                        (original_actual_end_time_shift_preserves_complement G e z hz a ha)) →
                  (∀ q ∈ region e, Isometry (Read q)) →
                  (∀ q ∈ region e, ∀ v : Tensor,
                    Read q (val v q) = I (originalActualAdjointEndCoefficient E e q (v q 0))) →
                  let push : P → P := by classical exact (region e).piecewise f id;
                  MeasurePreserving push (μ.restrict (region e)) (μ.restrict tail) →
                  let target := {q : P | q ∈ tail ∧ f.symm q ∈ O};
                  let flat := vol.restrict W;
                  let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
                  let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
                    (fun z => ENNReal.ofReal (ρ z.val))).restrict (Subtype.val ⁻¹' W);
                  ∃ (R₀ : Off → Z →L[ℝ] ad) (R₁ : Off → Fin 4 → Z₁ →L[ℝ] ad)
                    (G₀ : Lp Z 2 μ →L[ℝ] Lp ad 2 phys),
                    IsOpen target ∧
                    MeasurePreserving push (μ.restrict O) (μ.restrict target) ∧
                    (∀ z : Off, z.val ∈ W → Isometry (R₀ z)) ∧
                    (∀ z : Off, z.val ∈ W → ∀ v : Z,
                      I (originalActualAdjointEndCoefficient E e (pc z)
                        ((C.fiberIsometry z).symm (R₀ z v))) = Read (f (pc z)) v) ∧
                    (∀ (v v₀ : Tensor), CovariantSobolev.SmoothTensor ad v →
                      CovariantSobolev.SmoothTensor ad v₀ →
                      ∀ z : Off, z.val ∈ W →
                        (∀ᶠ q in 𝓝 (pc z), v₀ q = originalActualAdjointTensorPullback E J e f v q) →
                        R₀ z (val v (f (pc z))) = C.fiberIsometry z (v₀ (pc z) 0) ∧
                        ∀ i : Fin 4,
                          R₁ z i (first v (f (pc z))) = C.fiberIsometry z
                            (CovariantSobolev.jetAt ad g Dref.val v₀ 1 (pc z)
                              (fun _ => ASDAdjoint.coverTangent ν C.chart z (d i)))) ∧
                    (∀ y : Lp Z 2 μ,
                      ((fun z : Off => G₀ y z.val) =ᵐ[mZ] fun z => R₀ z (y (f (pc z)))) ∧
                      MemLp (fun x : V => G₀ y x) 2 flat ∧
                      ‖G₀ y‖ ^ 2 ≤ Cbound * (∫ q in target, ‖y q‖ ^ 2 ∂μ)) ∧
                    let Jet := ASDDomains.JetSpace μ 0 2;
                    let Native := ASDDomains.SobolevJetSet E J S.atlas g μ S.reference.val.val Dref 0 2;
                    ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
                    ∀ x : X,
                      let uG := G₀ (x.val.ofLp 0);
                      ∃ du : Fin 4 → Lp ad 2 flat,
                        (∀ i : Fin 4, (fun z : Off => du i z.val) =ᵐ[mZ] fun z =>
                          R₁ z i (x.val.ofLp 1 (f (pc z))) - B z.val (d i) (uG z.val)) ∧
                        (∀ i : Fin 4, ∀ v : V → ad, Test (W \ Axis) v →
                          (∫ z : V, inner ℝ (du i z) (v z) ∂flat) =
                            -(∫ z : V, inner ℝ (uG z) (fderiv ℝ v z (d i)) ∂flat)) ∧
                        ‖uG‖ ^ 2 + (∑ i : Fin 4, ‖du i‖ ^ 2) ≤ Cbound *
                          ((∫ q in target, ‖x.val.ofLp 0 q‖ ^ 2 ∂μ) +
                            (∫ q in target, ‖x.val.ofLp 1 q‖ ^ 2 ∂μ)) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g Dref μ ad endMap hGeom reducible hRegAdj Adj AdjV Tan AdjMap TanMap
    preferredAdj fixedAdj preferredTan fixedTan hFrames region readTime hRegionOpen hRegion hTime
    Z H I Tensor val V d vol Axis Z₁ first Test e s q₀ C U Off pc ρ ec O W hO hOsub hW hCompact hClosure hCover B hB
  let A := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let inc : Off → V := Subtype.val
  let Q := closure W
  have hν : 0 < ν := C.positive_order
  have hWU : W ⊆ U := subset_closure.trans hClosure
  have hpc (z : Off) (hz : z.val ∈ W) : pc z ∈ O := hCover z (subset_closure hz)
  have hOreg : O ⊆ region e := hOsub.trans inter_subset_left
  have hρCont := original_cone_volume_density_continuous ν (S.metricData.surfaceMetrics s)
  obtain ⟨c,hc,hLower⟩ := original_cone_volume_density_compact_lower_bound
    hν (S.metricData.surfaceMetrics s) Q hCompact
  have hBCont : ContinuousOn B Q := hB.1.continuousOn.mono hClosure
  obtain ⟨K₁,hK₁⟩ := hCompact.bddAbove_image (show ContinuousOn (fun x : V => ‖B x‖) Q from hBCont.norm)
  let Kb := max K₁ 0 + 1
  have hKb : 0 < Kb := by dsimp [Kb]; linarith [le_max_right K₁ 0]
  have hBnorm (z : V) (hz : z ∈ W) : ‖B z‖ ≤ Kb :=
    (hK₁ ⟨z,subset_closure hz,rfl⟩).trans
      ((le_max_left K₁ 0).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨gc,hgc⟩ := same_original_raw_atlas_has_smooth_cover_metric S hGeom s
  let gram (i : Fin 4) (x : V) :=
    gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d i))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d i))
  have hGramC (i : Fin 4) : Continuous (gram i) := by
    exact (original_cover_metric_linear_smooth gc).continuous.clm_apply continuous_const |>.clm_apply continuous_const
  choose Kt hKt using fun i : Fin 4 => hCompact.bddAbove_image (hGramC i).continuousOn
  let Mₜ := (∑ i : Fin 4, max (Kt i) 0) + 1
  have hMₜ : 0 < Mₜ := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg (fun i _ => le_max_right _ _)) zero_lt_one
  let N := Real.sqrt Mₜ
  have hN : 0 < N := Real.sqrt_pos.2 hMₜ
  have hGramBound (i : Fin 4) (x : V) (hx : x ∈ W) : gram i x ≤ N^2 := by
    rw [Real.sq_sqrt hMₜ.le]
    have ht := hKt i ⟨x,subset_closure hx,rfl⟩
    exact ht.trans ((le_max_left _ _).trans ((Finset.single_le_sum
      (fun j _ => le_max_right (Kt j) 0) (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)))
  let bnorm := ∑ i : Fin 4, ‖d i‖
  let K0 := Kb * bnorm
  have hK0 : 0 ≤ K0 := mul_nonneg hKb.le (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hBi (z : V) (hz : z ∈ W) (i : Fin 4) (x : ad) : ‖B z (d i) x‖ ≤ K0 * ‖x‖ := by
    have hd : ‖d i‖ ≤ bnorm := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    calc
      ‖B z (d i) x‖ ≤ ‖B z (d i)‖ * ‖x‖ := (B z (d i)).le_opNorm x
      _ ≤ (‖B z‖ * ‖d i‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right ((B z).le_opNorm (d i)) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (hBnorm z hz) hd (norm_nonneg _) hKb.le) (norm_nonneg _)
  let K1 := 4 * N
  have hK1 : 0 ≤ K1 := by positivity
  let Cbound := 1 + (8 / c) * (K1^2 + K0^2)
  have hCbound : 0 < Cbound := by dsimp [Cbound]; positivity
  run_tac liftM (recordBoundary "ACTUAL_METRIC_DENSITY_AND_CONNECTION_BOUNDS_BEFORE_TRANSLATION")
  refine ⟨Cbound,hCbound,?_⟩
  intro a ha f Read tail hSource hTarget hf hfi hMetric hForward hReadIso hRead push hPush target flat phys mZ
  have hFSource {q : P} (hq : q ∈ O) : q ∈ f.source := hSource.symm ▸ hOreg hq
  have hTailReg : tail ⊆ region e := fun _ h => h.1
  have hFReg : MapsTo f (region e) (region e) :=
    fun q hq => hTailReg (hTarget ▸ f.map_source (hSource.symm ▸ hq))
  have hPushOn {q : P} (hq : q ∈ region e) : push q = f q := Set.piecewise_eq_of_mem _ _ _ hq
  have hTargetEq : target = f.target ∩ f.symm ⁻¹' O := by
    ext q
    simp only [target,hTarget,mem_inter_iff,mem_preimage,mem_ofPred_eq]
  have hTargetOpen : IsOpen target := hTargetEq ▸ f.isOpen_inter_preimage_symm hO
  have hTargetSub : target ⊆ tail := fun _ h => h.1
  have hOpre : O = push ⁻¹' target ∩ region e := by
    ext q
    constructor
    · intro hq
      have qr := hOreg hq
      refine ⟨?_,qr⟩
      change push q ∈ target
      rw [hPushOn qr]
      refine ⟨hTarget ▸ f.map_source (hFSource hq),?_⟩
      change f.symm (f q) ∈ O
      rwa [f.left_inv (hFSource hq)]
    · rintro ⟨hq,hqr⟩
      have hx := hq.2
      change f.symm (push q) ∈ O at hx
      rwa [hPushOn hqr,f.left_inv (hSource.symm ▸ hqr)] at hx
  have hPushO : MeasurePreserving push (μ.restrict O) (μ.restrict target) := by
    have hh := hPush.restrict_preimage hTargetOpen.measurableSet
    have hs : (μ.restrict (region e)).restrict (push ⁻¹' target) = μ.restrict O := by
      rw [Measure.restrict_restrict (hTargetOpen.measurableSet.preimage hPush.measurable),← hOpre]
    rw [hs,Measure.restrict_restrict_of_subset hTargetSub] at hh
    exact hh
  have hAeq : A = U \ Axis := by
    change ASDAdjoint.OffAxisSource ν C.chart = _
    exact original_off_axis_source_eq ν C.chart
  have hWoff : ∀ᵐ x ∂flat, x ∈ A := by
    filter_upwards [ae_restrict_mem hW.measurableSet,ae_restrict_of_ae
      (μ := vol) (s := W) original_normal_axis_ae_nonzero] with x hx η
    rw [hAeq]
    exact ⟨hWU hx,η⟩
  let flatOff := flat.comap inc
  have hEmb : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe C.offAxis_open.measurableSet
  have hFlatMP : MeasurePreserving inc flatOff flat := by
    refine ⟨hEmb.measurable,?_⟩
    change Measure.map (Subtype.val : A → V) (Measure.comap (Subtype.val : A → V) flat) = flat
    rw [map_comap_subtype_coe C.offAxis_open.measurableSet,Measure.restrict_eq_self_of_ae_mem hWoff]
  have hρMeas : Measurable (fun x : V => ENNReal.ofReal (ρ x)) := hρCont.measurable.ennreal_ofReal
  have hZeq : mZ = flatOff.withDensity (fun z => ENNReal.ofReal (ρ z.val)) := by
    change ((vol.comap inc).withDensity _).restrict (inc ⁻¹' W) = _
    rw [restrict_withDensity (hW.measurableSet.preimage hEmb.measurable),← hEmb.comap_restrict]
  have hPhysMP : MeasurePreserving inc mZ phys := by
    refine ⟨hEmb.measurable,?_⟩
    ext t ht
    rw [hEmb.map_apply mZ t, hZeq, withDensity_apply _ (ht.preimage hEmb.measurable),
      show phys = flat.withDensity (fun x => ENNReal.ofReal (ρ x)) from rfl, withDensity_apply _ ht]
    exact hFlatMP.setLIntegral_comp_preimage ht hρMeas
  have hFlatLe : flat ≤ (ENNReal.ofReal c)⁻¹ • phys :=
    compact_density_comparison hW.measurableSet ρ hρCont.measurable c hc
      (fun x hx => hLower x (subset_closure hx))
  have hFlatOffLe : flatOff ≤ (ENNReal.ofReal c)⁻¹ • mZ := by
    have hs : phys.comap inc = mZ := by rw [← hPhysMP.map_eq, hEmb.comap_map]
    rw [← hs, ← Measure.comap_smul]
    apply Measure.le_iff.mpr
    intro t ht
    rw [show flatOff = flat.comap inc from rfl, hEmb.comap_apply flat t, hEmb.comap_apply ((ENNReal.ofReal c)⁻¹ • phys) t]
    exact hFlatLe _
  let mRat : ENNReal := (ENNReal.ofReal c)⁻¹
  have hRat : mRat ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'
  have hRatReal : mRat.toReal = c⁻¹ := by simp [mRat, hc.le]
  have hWz : ∀ᵐ z ∂mZ, z.val ∈ W := ae_restrict_mem (hW.measurableSet.preimage hEmb.measurable)
  have hWzFlat : ∀ᵐ z ∂flatOff, z.val ∈ W :=
    hFlatMP.quasiMeasurePreserving.ae (ae_restrict_mem hW.measurableSet)
  let cone (CC : ASDGeometry.AdaptedNormalChart G) : Prop :=
    let O := ASDAdjoint.OffAxisSource (G := G) ν CC
    let ι : O → V := Subtype.val
    MeasurePreserving (ASDAdjoint.coverPoint ν CC)
      ((vol.comap ι).withDensity (fun z => ENNReal.ofReal (ρ z.val)))
      (μ.restrict (originalComplementAdaptedChart G CC q₀).target)
  have hConeN : cone (S.metricData.normalCharts s) :=
    (OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values.actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2.{u,0}
      S hGeom s q₀).2.1
  have hCone : cone C.chart := (hGeom.atlasReduction.1 s).symm ▸ hConeN
  have hPC : Measure.map pc mZ ≤ μ.restrict O := by
    have hh := map_restrict_le_of_mapsTo hCone hO.measurableSet (fun z hz => hpc z hz)
    refine hh.trans ?_
    rw [Measure.restrict_restrict_of_subset (hOsub.trans inter_subset_right)]
  let r : Off → P := push ∘ pc
  have hRmeas : Measurable r := hPushO.measurable.comp hCone.measurable
  have hDom : Measure.map r mZ ≤ μ.restrict target := by
    rw [← Measure.map_map hPushO.measurable hCone.measurable,← hPushO.map_eq]
    exact Measure.map_mono hPC hPushO.measurable
  have hQMP : Measure.QuasiMeasurePreserving r mZ μ :=
    ⟨hRmeas,(hDom.trans Measure.restrict_le_self).absolutelyContinuous⟩
  have hr (z : Off) (hz : z.val ∈ W) : r z = f (pc z) := hPushOn (hOreg (hpc z hz))
  run_tac liftM (recordBoundary "SAME_RESTRICTED_CONE_MEASURE_AND_TARGET_SHIFT")
  let rank := ASDDomains.coefficientDimension
  let color := ASDDomains.coefficientBasis
  let readFiber (q : P) := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q color
  have hFiberSurj (q : P) : Function.Surjective (readFiber q) := by
    intro y
    obtain ⟨t, ht⟩ := (originalModelCFCCoefficientEquiv rank color).surjective y
    obtain ⟨x, hx⟩ := (CovariantSobolev.fiberCoordinates ad (V := ASDAdjoint.Fiber E) q).surjective t
    refine ⟨x, ?_⟩
    dsimp [readFiber]
    rw [original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J rank color q x,hx,ht]
  let F (q : P) : ASDAdjoint.Fiber E q ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin rank) :=
    LinearIsometryEquiv.ofSurjective (readFiber q) (hFiberSurj q)
  let slot (l : Fin 4) : Z₁ →L[ℝ] EuclideanSpace ℝ (Fin rank) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => WithLp.toLp 2 (fun ci => x ((fun _ => l),ci))
        map_add' := by intro x y; ext ci; rfl
        map_smul' := by intro k x; ext ci; rfl }
  have hSlot (l : Fin 4) (x : Z₁) : ‖slot l x‖ ≤ ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
    exact Finset.single_le_sum
      (fun β _ => Finset.sum_nonneg (fun ci _ => sq_nonneg (x (β,ci))))
      (Finset.mem_univ (fun _ => l))
  let ξ (q : P) (w : TangentSpace (𝓡 4) q) := (PhysicalTangent.toNative g q).symm w
  let b (q : P) := CFCMetricReadout.originalMetricONB g q
  let coeff (q : P) (w : TangentSpace (𝓡 4) q) (l : Fin 4) := inner ℝ (b q l) (ξ q w)
  let E1 (q : P) (w : TangentSpace (𝓡 4) q) : Z₁ →L[ℝ] ASDAdjoint.Fiber E q :=
    ∑ l : Fin 4, coeff q w l • ((F q).symm.toLinearIsometry.toContinuousLinearMap.comp (slot l))
  have hBframe (q : P) (l : Fin 4) :
      PhysicalTangent.toNative g q (b q l) = CovariantSobolev.metricFrame g q l := by
    change PhysicalTangent.toNative g q (CFCMetricReadout.originalMetricONB g q l) = _
    rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) l]
    exact LinearEquiv.apply_symm_apply _ _
  have hE1norm (q : P) (w : TangentSpace (𝓡 4) q) (y : Z₁) :
      ‖E1 q w y‖ ≤ 4 * ‖ξ q w‖ * ‖y‖ := by
    change ‖(∑ l : Fin 4, coeff q w l • ((F q).symm.toLinearIsometry.toContinuousLinearMap.comp (slot l))) y‖ ≤ _
    rw [sum_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _l : Fin 4, ‖ξ q w‖ * ‖y‖ := by
        apply Finset.sum_le_sum
        intro l _
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, norm_smul, LinearIsometryEquiv.norm_map]
        refine mul_le_mul ?_ (hSlot l y) (norm_nonneg _) (norm_nonneg _)
        exact (norm_inner_le_norm _ _).trans_eq (by rw [(b q).norm_eq_one l,one_mul])
      _ = _ := by simp [mul_assoc]
  run_tac liftM (recordBoundary "RANK_ONE_CFC_EVALUATION_NORM")
  have hE1 (v : Tensor) (hv : CovariantSobolev.SmoothTensor ad v) (q : P)
      (w : TangentSpace (𝓡 4) q) :
      E1 q w (first v q) = CovariantSobolev.jetAt ad g Dref.val v 1 q (fun _ => w) := by
    let Jv := AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref v hv 1
    have hRead1 : first v q = CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ad g q color (Jv q) := by
      exact (congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet
        E J g S.reference.val.val Dref v hv 1) q).symm
    have hSlotMap (l : Fin 4) :
        (F q).symm (slot l (first v q)) =
          CovariantSobolev.jetAt ad g Dref.val v 1 q (fun _ => CovariantSobolev.metricFrame g q l) := by
      apply (F q).injective
      rw [LinearIsometryEquiv.apply_symm_apply,hRead1]
      apply PiLp.ext
      intro ci
      have hJ := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value
        E J g S.reference.val.val Dref v hv 1 q) (fun _ => CovariantSobolev.metricFrame g q l)
      change CovariantSobolev.metricFiberCoefficient ad color q
        (Jv q (fun _ => CovariantSobolev.metricFrame g q l)) ci =
          CovariantSobolev.metricFiberCoefficient ad color q _ ci
      rw [hJ]
    have hExpand : (∑ l : Fin 4, coeff q w l • CovariantSobolev.metricFrame g q l) = w := by
      have h := congrArg (PhysicalTangent.toNative g q) ((b q).sum_repr' (ξ q w))
      simpa only [map_sum,map_smul,hBframe,LinearEquiv.apply_symm_apply,b,ξ,coeff] using h
    change (∑ l : Fin 4, coeff q w l • ((F q).symm.toLinearIsometry.toContinuousLinearMap.comp (slot l))) (first v q) = _
    simp only [sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,hSlotMap]
    have hJread (a : TangentSpace (𝓡 4) q) :
        CovariantSobolev.jetAt ad g Dref.val v 1 q (fun _ => a) = Dref.val (fun p => v p 0) q a :=
      original_adjoint_scalar_first_native_jet_value E J g Dref.val v q a
    simp only [hJread]
    let d' := Dref.val (fun p => v p 0) q
    change (∑ l : Fin 4, coeff q w l • d' (CovariantSobolev.metricFrame g q l)) = d' w
    have hsum : d' (∑ l : Fin 4, coeff q w l • CovariantSobolev.metricFrame g q l) =
        ∑ l : Fin 4, coeff q w l • d' (CovariantSobolev.metricFrame g q l) := by
      rw [map_sum]
      simp only [map_smul]
    exact hsum.symm.trans (congrArg d' hExpand)
  run_tac liftM (recordBoundary "RANK_ONE_CFC_EVALUATION_VALUE")
  have hEndExists (q : region e) : ∃ L : ASDAdjoint.Fiber E q.val ≃ₗᵢ[ℝ] ad,
      ∀ x, originalActualAdjointEndCoefficient E e q.val x = L x := by
    obtain ⟨z,hz,_,hq⟩ := (hRegion e q.val).mp q.property
    obtain ⟨L,hL⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value E e z hz
    exact hq ▸ ⟨L,hL⟩
  let End (q : region e) := (hEndExists q).choose
  have hEnd (q : region e) (x : ASDAdjoint.Fiber E q.val) :
      originalActualAdjointEndCoefficient E e q.val x = End q x := (hEndExists q).choose_spec x
  let qIn (z : Off) (hz : z.val ∈ W) : region e := ⟨pc z,hOreg (hpc z hz)⟩
  let qOut (z : Off) (hz : z.val ∈ W) : region e := ⟨f (pc z),hFReg (qIn z hz).property⟩
  let τ (z : Off) (i : Fin 4) := ASDAdjoint.coverTangent ν C.chart z (d i)
  let ψ (z : Off) (i : Fin 4) := mfderiv (𝓡 4) (𝓡 4) f (pc z) (τ z i)
  let R₀ (z : Off) : Z →L[ℝ] ad :=
    if hz : z.val ∈ W then
      (C.fiberIsometry z).toLinearIsometry.toContinuousLinearMap.comp
        ((End (qIn z hz)).symm.toLinearIsometry.toContinuousLinearMap.comp
          (I.symm.toLinearIsometry.toContinuousLinearMap.comp (Read (f (pc z)))))
    else 0
  let R₁ (z : Off) (i : Fin 4) : Z₁ →L[ℝ] ad :=
    if hz : z.val ∈ W then
      (C.fiberIsometry z).toLinearIsometry.toContinuousLinearMap.comp
        ((End (qIn z hz)).symm.toLinearIsometry.toContinuousLinearMap.comp
          ((End (qOut z hz)).toLinearIsometry.toContinuousLinearMap.comp (E1 (f (pc z)) (ψ z i))))
    else 0
  have hR₀ (z : Off) (hz : z.val ∈ W) : Isometry (R₀ z) := by
    rw [show R₀ z = _ from dite_eq_left hz]
    exact (C.fiberIsometry z).isometry.comp ((End (qIn z hz)).symm.isometry.comp
      (I.symm.isometry.comp (hReadIso (f (pc z)) (qOut z hz).property)))
  have hR₀norm (z : Off) (hz : z.val ∈ W) (y : Z) : ‖R₀ z y‖ = ‖y‖ := by
    simpa only [dist_zero_right, map_zero] using (hR₀ z hz).dist_eq y 0
  have hR₀end (z : Off) (hz : z.val ∈ W) (y : Z) :
      I (originalActualAdjointEndCoefficient E e (pc z)
        ((C.fiberIsometry z).symm (R₀ z y))) = Read (f (pc z)) y := by
    let k := I.symm (Read (f (pc z)) y)
    let p := (End (qIn z hz)).symm k
    have hRead₀ : R₀ z y = C.fiberIsometry z p := by
      dsimp only [R₀]
      rw [dite_eq_left hz]
      rfl
    have hIn : (C.fiberIsometry z).symm (R₀ z y) = p :=
      (congrArg (C.fiberIsometry z).symm hRead₀).trans ((C.fiberIsometry z).symm_apply_apply p)
    have hEnd₀ : originalActualAdjointEndCoefficient E e (pc z) p = k :=
      (hEnd (qIn z hz) p).trans ((End (qIn z hz)).apply_symm_apply k)
    exact (congrArg (fun v => I (originalActualAdjointEndCoefficient E e (pc z) v)) hIn).trans
      ((congrArg I hEnd₀).trans (I.apply_symm_apply _))
  run_tac liftM (recordBoundary "EXACT_END_RANK_ZERO_LINEAR_READ")
  have hR₁norm (z : Off) (hz : z.val ∈ W) (i : Fin 4) (y : Z₁) : ‖R₁ z i y‖ ≤ K1 * ‖y‖ := by
    let k := E1 (f (pc z)) (ψ z i) y
    let l := End (qOut z hz) k
    let p := (End (qIn z hz)).symm l
    have hRead₁ : R₁ z i y = C.fiberIsometry z p := by
      dsimp only [R₁]
      rw [dite_eq_left hz]
      rfl
    have hNorm := (congrArg norm hRead₁).trans
      (((C.fiberIsometry z).norm_map p).trans
        (((End (qIn z hz)).symm.norm_map l).trans ((End (qOut z hz)).norm_map k)))
    rw [hNorm]
    have he : ‖ξ (f (pc z)) (ψ z i)‖ ^ 2 =
        g.tensor (f (pc z)) (ψ z i) (ψ z i) :=
      PhysicalTangent.norm_sq_eq_g g (f (pc z)) (ξ (f (pc z)) (ψ z i))
    have hfEq : g.tensor (pc z) (τ z i) (τ z i) =
        g.tensor (f (pc z)) (ψ z i) (ψ z i) :=
      hMetric (pc z) (qIn z hz).property (τ z i) (τ z i)
    have hs : ‖ξ (f (pc z)) (ψ z i)‖ ^ 2 ≤ N ^ 2 :=
      (he.trans (hfEq.symm.trans (hgc z (d i) (d i)))).trans_le (hGramBound i z.val hz)
    have hn := (sq_le_sq₀ (norm_nonneg _) hN.le).mp hs
    exact (hE1norm (f (pc z)) (ψ z i) y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) (norm_nonneg _))
  run_tac liftM (recordBoundary "EXACT_END_RANK_ONE_METRIC_BOUND")
  have hSmooth (v v₀ : Tensor) (hv : CovariantSobolev.SmoothTensor ad v)
      (hv₀ : CovariantSobolev.SmoothTensor ad v₀) (z : Off) (hz : z.val ∈ W)
      (hnear : ∀ᶠ q in 𝓝 (pc z), v₀ q = originalActualAdjointTensorPullback E J e f v q) :
      R₀ z (val v (f (pc z))) = C.fiberIsometry z (v₀ (pc z) 0) ∧
      ∀ i : Fin 4, R₁ z i (first v (f (pc z))) =
        C.fiberIsometry z (CovariantSobolev.jetAt ad g Dref.val v₀ 1 (pc z) (fun _ => τ z i)) := by
    have hp : pc z ∈ region e := (qIn z hz).property
    have hInvertible : (originalActualAdjointEndCoefficientLinear E e (pc z)).IsInvertible := by
      obtain ⟨w,hw,_,hq⟩ := (hRegion e (pc z)).mp hp
      exact hq ▸ original_actual_adjoint_end_coefficient_linear_isInvertible E e w hw
    have hEndInjective : Function.Injective (originalActualAdjointEndCoefficient E e (pc z)) := by
      intro x y h
      apply (End (qIn z hz)).injective
      exact (hEnd (qIn z hz) x).symm.trans (h.trans (hEnd (qIn z hz) y))
    constructor
    · apply (C.fiberIsometry z).symm.injective
      apply hEndInjective
      apply I.injective
      rw [hR₀end z hz,hRead _ (qOut z hz).property,LinearIsometryEquiv.symm_apply_apply]
      exact congrArg I (original_actual_tensor_pullback_coefficient_at_vectors E J e f
        v₀ v (pc z) hInvertible (Filter.Eventually.self_of_nhds (x := pc z) hnear) 0 0 (fun a : Fin 0 => Fin.elim0 a))
    · intro i
      have hMetric' : ∀ q ∈ f.source, ∀ v w : TangentSpace (𝓡 4) q, _ :=
        fun x hx v w => hMetric x (hSource ▸ hx) v w
      have hGerm := original_actual_end_time_map_preserves_all_native_tensor_jet_germs
        E J S.boundary S.reference hGeom.ends Dref g e (region e) (hRegionOpen e) (hRegion e)
        a ha f hSource hf hfi hMetric' hForward v₀ v hv₀ hv (pc z) hp hnear
      have h1 := original_actual_tensor_pullback_coefficient_at_vectors E J e f
        (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref v₀ hv₀ 1)
        (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref v hv 1)
        (pc z) hInvertible (Filter.Eventually.self_of_nhds (x := pc z) (hGerm 1))
        (fun _ => τ z i) (fun _ => ψ z i) (fun _ => rfl)
      have hl := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value
        E J g S.reference.val.val Dref v₀ hv₀ 1 (pc z)) (fun _ => τ z i)
      have hr := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value
        E J g S.reference.val.val Dref v hv 1 (f (pc z))) (fun _ => ψ z i)
      rw [hl,hr] at h1
      dsimp only [R₁]
      rw [dite_eq_left hz]
      change C.fiberIsometry z ((End (qIn z hz)).symm
        (End (qOut z hz) (E1 (f (pc z)) (ψ z i) (first v (f (pc z)))))) = _
      apply congrArg (C.fiberIsometry z)
      apply (End (qIn z hz)).injective
      rw [LinearIsometryEquiv.apply_symm_apply,hE1 v hv]
      exact (hEnd (qOut z hz) _).symm.trans (h1.trans (hEnd (qIn z hz) _))
  run_tac liftM (recordBoundary "SAME_END_AND_CFC_RANK_ZERO_AND_ONE_POINTWISE_MAPS")
  let Woff := W \ Axis
  have hOffO : IsOpen A := C.offAxis_open
  have hWoffEq : Woff = W ∩ A := by
    ext x
    change (x ∈ W ∧ x ∉ Axis) ↔ (x ∈ W ∧ x ∈ A)
    rw [hAeq]
    exact ⟨fun h => ⟨h.1,hWU h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have hWoffO : IsOpen Woff := hWoffEq ▸ hW.inter hOffO
  have hOffW (z : Off) (hz : z.val ∈ W) : z.val ∈ Woff :=
    hWoffEq.symm ▸ (show z.val ∈ W ∩ A from ⟨hz,z.property⟩)
  have hPcC : Continuous pc := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro z
    have hzA : z.val ∈ A := z.property
    rw [hAeq] at hzA
    have hn : ASDGeometry.normalProjection z.val ≠ 0 := hzA.2
    exact (ASDGeometry.uniformizingMap_contMDiffAt G ν C.chart z.property.1 hn).continuousAt.comp
      continuous_subtype_val.continuousAt
  let sectionRead (v : Tensor) : V → ad :=
    ASDAdjoint.localLift E C (fun q => originalActualAdjointTensorPullback E J e f v q 0)
  have hSectionRead (v : Tensor) (z : Off) :
      sectionRead v z.val =
        C.fiberIsometry z (originalActualAdjointTensorPullback E J e f v (pc z) 0) := by
    dsimp only [sectionRead,ASDAdjoint.localLift]
    rw [dite_eq_left z.property]
  have hSmoothZ (v : Tensor) (hv : CovariantSobolev.SmoothTensor ad v)
      (z : Off) (hz : z.val ∈ W) :
      ContDiffAt ℝ ∞ (sectionRead v) z.val ∧
        sectionRead v z.val = R₀ z (val v (f (pc z))) ∧
        ∀ i : Fin 4, fderiv ℝ (sectionRead v) z.val (d i) =
          R₁ z i (first v (f (pc z))) - B z.val (d i) (sectionRead v z.val) := by
    have hp := (qIn z hz).property
    letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
    obtain ⟨Q',hQ',hInt,hQ'sub⟩ := exists_compact_subset (hRegionOpen e) hp
    obtain ⟨χ,hOne,hχzero,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
      (I := 𝓡 4) (n := (⊤ : ℕ∞)) (isClosed_singleton (x := pc z))
      (singleton_subset_iff.mpr hInt)
    have hχsupp : tsupport (fun q => χ q) ⊆ region e := by
      apply (closure_minimal _ hQ'.isClosed).trans hQ'sub
      intro q hq
      by_contra hn
      exact hq (hχzero q hn)
    let v₀ : Tensor := fun q => χ q • originalActualAdjointTensorPullback E J e f v q
    have hv₀ : CovariantSobolev.SmoothTensor ad v₀ :=
      original_actual_cutoff_tensor_pullback_is_globally_smooth E J e (region e)
        (hRegionOpen e) (hRegion e) f hSource hFReg hf hfi χ χ.contMDiff hχsupp v hv
    have hG : ∀ᶠ q in 𝓝 (pc z), v₀ q = originalActualAdjointTensorPullback E J e f v q := by
      filter_upwards [hOne.filter_mono (nhds_le_nhdsSet (mem_singleton (pc z)))] with q hq
      simp [v₀,hq]
    let σ : ASDAdjoint.Section E := fun q => v₀ q 0
    have hσ : ASDAdjoint.SmoothSection E J σ := original_smooth_scalar_tensor_has_smooth_native_section E J v₀ hv₀
    let PL := ASDAdjoint.localLift E C σ
    have hComp : ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,ad) ∞
        (fun q : (⟨A,hOffO⟩ : TopologicalSpace.Opens V) => PL q.val) := by
      have h := original_actual_cover_adjoint_coefficient_of_smooth_native_section E J C σ hσ
      convert h using 1
      funext q
      change (if hq : q.val ∈ A then C.fiberIsometry ⟨q.val,hq⟩ (σ (pc ⟨q.val,hq⟩)) else 0) = _
      rw [dite_eq_left (show q.val ∈ A from q.property)]
      rfl
    have hPLC : ContDiffAt ℝ ∞ PL z.val :=
      contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp
        (hComp (⟨z.val,z.property⟩ : (⟨A,hOffO⟩ : TopologicalSpace.Opens V))))
    have hEqSub : ∀ᶠ q in 𝓝 z, PL q.val = sectionRead v q.val := by
      filter_upwards [hPcC.continuousAt.eventually hG] with q hq
      change (if hq : q.val ∈ A then C.fiberIsometry ⟨q.val,hq⟩ (σ (pc ⟨q.val,hq⟩)) else 0) = _
      rw [dite_eq_left q.property,hSectionRead v q]
      exact congrArg (fun k : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) (pc q))
        (ASDAdjoint.Fiber E (pc q)) => C.fiberIsometry q (k 0)) hq
    have hEq : PL =ᶠ[𝓝 z.val] sectionRead v := by
      have hq : Filter.map inc (𝓝 z) = 𝓝 z.val :=
        hOffO.isOpenEmbedding_subtypeVal.map_nhds_eq z
      rw [← hq]
      exact hEqSub
    have hCore := hSmooth v v₀ hv hv₀ z hz hG
    refine ⟨hPLC.congr_of_eventuallyEq hEq.symm, ?_,?_⟩
    · have hPL : PL z.val = C.fiberIsometry z (v₀ (pc z) 0) := by
        change (if hz : z.val ∈ A then C.fiberIsometry ⟨z.val,hz⟩ (σ (pc ⟨z.val,hz⟩)) else 0) = _
        rw [dite_eq_left z.property]
      exact hEq.self_of_nhds.symm.trans (hPL.trans hCore.1.symm)
    · intro i
      have h := hB.2.2 σ hσ z (d i)
      change fderivWithin ℝ PL A z.val (d i) + B z.val (d i) (PL z.val) = _ at h
      have hD : fderiv ℝ PL z.val (d i) = fderiv ℝ (sectionRead v) z.val (d i) :=
        DFunLike.congr_fun (hEq.fderiv_eq (𝕜 := ℝ)) _
      rw [fderivWithin_of_isOpen hOffO z.property,hD,hEq.self_of_nhds] at h
      change _ + _ = C.fiberIsometry z (Dref.val (fun q => v₀ q 0) (pc z) (τ z i)) at h
      rw [← original_adjoint_scalar_first_native_jet_value E J g Dref.val v₀ (pc z) (τ z i)] at h
      exact (eq_sub_iff_add_eq).mpr (h.trans (hCore.2 i).symm)
  have hLocal (v : Tensor) (hv : CovariantSobolev.SmoothTensor ad v) :
      ContDiffOn ℝ ∞ (sectionRead v) Woff := by
    intro z hz
    have h := hWoffEq ▸ hz
    exact (hSmoothZ v hv ⟨z,h.2⟩ h.1).1.contDiffWithinAt
  have hZero (v : Tensor) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val color (fun _ => 1) v 0 q = val v q := by
    apply WithLp.ofLp_injective 2
    funext i
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad color q
      (CovariantSobolev.jetAt ad g Dref.val v 0 q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2 =
      CovariantSobolev.metricFiberCoefficient ad color q (v q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2
    rw [one_mul]
    apply congrArg (fun x : ASDAdjoint.Fiber E q => CovariantSobolev.metricFiberCoefficient ad color q x i.2)
    change v q _ = v q _
    exact congrArg (v q) (Subsingleton.elim _ _)
  let aCore (k : ℕ) := ASDDomains.OrbifoldCore E J S.atlas g μ S.reference.val.val Dref 0 k
  let aJet (k : ℕ) := ASDDomains.JetSpace μ 0 k
  let aMap (k : ℕ) (v : aCore k) := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 0 k v
  let pslot (k : ℕ) (i : Fin (k+1)) := PiLp.proj (𝕜 := ℝ) 2
    (fun j : Fin (k+1) => Lp (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 0 j.val) 2 μ) i
  have hSlotCore (k : ℕ) (v : aCore k) (i : Fin (k+1)) :
      (fun q => pslot k i (aMap k v) q) =ᵐ[μ]
        CovariantSobolev.weightedJet ad g Dref.val color (fun _ => 1) v.val.val i.val :=
    (v.val.property.2 i).coeFn_toLp
  have hMappedZero (k : ℕ) (v : aCore k) :
      (fun z => R₀ z (pslot k 0 (aMap k v) (r z))) =ᵐ[mZ] (sectionRead v.val.val ∘ inc) := by
    filter_upwards [hWz, hQMP.ae_eq_comp (hSlotCore k v 0)] with z hz he
    change R₀ z (pslot k 0 (aMap k v) (r z)) = sectionRead v.val.val z.val
    simp only [Function.comp_apply] at he
    rw [he]
    change R₀ z (CovariantSobolev.weightedJet ad g Dref.val color (fun _ => 1)
      v.val.val 0 (r z)) = _
    rw [hZero,hr z hz]
    exact (hSmoothZ v.val.val v.val.property.1 z hz).2.1.symm
  have hMappedFirst (v : aCore 2) (i : Fin 4) :
      (fun z => R₁ z i (pslot 2 1 (aMap 2 v) (r z)) -
        B z.val (d i) (R₀ z (pslot 2 0 (aMap 2 v) (r z)))) =ᵐ[mZ]
        (fun z => fderiv ℝ (sectionRead v.val.val) z.val (d i)) := by
    filter_upwards [hWz,hMappedZero 2 v,hQMP.ae_eq_comp (hSlotCore 2 v 1)] with z hz h0 h1
    change R₁ z i (pslot 2 1 (aMap 2 v) (r z)) -
      B z.val (d i) (R₀ z (pslot 2 0 (aMap 2 v) (r z))) = _
    simp only [Function.comp_apply] at h0 h1
    rw [h0,h1]
    change R₁ z i (first v.val.val (r z)) - B z.val (d i) (sectionRead v.val.val z.val) = _
    rw [hr z hz]
    exact ((hSmoothZ v.val.val v.val.property.1 z hz).2.2 i).symm
  have hFzero (v : aCore 0) :
      AEStronglyMeasurable (fun z => R₀ z (pslot 0 0 (aMap 0 v) (r z))) mZ := by
    apply AEStronglyMeasurable.congr _ (hMappedZero 0 v).symm
    exact ((hLocal v.val.val v.val.property.1).continuousOn.comp
      continuous_subtype_val.continuousOn (fun z hz => hOffW z hz)).aestronglyMeasurable
        (hW.measurableSet.preimage hEmb.measurable)
  have hFfirst (v : aCore 2) (i : Fin 4) :
      AEStronglyMeasurable (fun z => R₁ z i (pslot 2 1 (aMap 2 v) (r z)) -
        B z.val (d i) (R₀ z (pslot 2 0 (aMap 2 v) (r z)))) mZ := by
    apply AEStronglyMeasurable.congr _ (hMappedFirst v i).symm
    have hC : ContinuousOn (fun x => fderiv ℝ (sectionRead v.val.val) x (d i)) Woff := by
      have h := (hLocal v.val.val v.val.property.1).continuousOn_fderivWithin
        (hWoffO.uniqueDiffOn) (by simp)
      refine (h.clm_apply (continuousOn_const (c := d i))).congr (fun q hq => ?_)
      exact DFunLike.congr_fun (fderivWithin_of_isOpen hWoffO hq).symm (d i)
    exact (hC.comp continuous_subtype_val.continuousOn (fun z hz => hOffW z hz)).aestronglyMeasurable
      (hW.measurableSet.preimage hEmb.measurable)
  run_tac liftM (recordBoundary "PUNCTURED_SMOOTH_CORE_JETS_AND_EXACT_NATIVE_CONNECTION_TERM")
  have hPullMem {Y : Type} [NormedAddCommGroup Y] (y : Lp Y 2 μ) :
      MemLp (fun z => y (r z)) 2 mZ :=
    ((Lp.memLp y).mono_measure (hDom.trans Measure.restrict_le_self)).comp_of_map hRmeas.aemeasurable
  let eng {Y : Type} [NormedAddCommGroup Y] (y : Lp Y 2 μ) := ∫ q in target, ‖y q‖^2 ∂μ
  have hPullEng {Y : Type} [NormedAddCommGroup Y] (y : Lp Y 2 μ) :
      (∫ z, ‖y (r z)‖^2 ∂mZ) ≤ eng y :=
    source_energy_le hRmeas hDom y ((Lp.memLp y).mono_measure Measure.restrict_le_self)
  have hEngBound {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (y : Lp Y 2 μ) :
      eng y ≤ ‖y‖^2 := by
    rw [l2_energy]
    exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall (fun _ => sq_nonneg _))
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable y)).mp (Lp.memLp y))
  have hEngNonneg {Y : Type} [NormedAddCommGroup Y] (y : Lp Y 2 μ) : 0 ≤ eng y :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hCoreSeq (k : ℕ) (x : aJet k) (hx : x ∈ closure (range (aMap k))) :
      ∃ v : ℕ → aCore k, Tendsto (fun n => aMap k (v n)) atTop (𝓝 x) := by
    obtain ⟨u,hu,htu⟩ := mem_closure_iff_seq_limit.mp hx
    choose v hv using hu
    exact ⟨v, by simpa only [hv] using htu⟩
  let zeroField (y : Lp Z 2 μ) (z : Off) := R₀ z (y (r z))
  have hBijection := (OriginalASDOrderZeroScalarCompletionReadsTheEntireActualCoefficientL2.the_actual_normalized_scalar_zero_jet_is_bijective_on_the_original_measured_target
      S hGeom (fun q => (hFrames q).1) (fun q => (hFrames q).2.2.2)).1
  have hZeroMeas (y : Lp Z 2 μ) : AEStronglyMeasurable (zeroField y) mZ := by
    obtain ⟨x,hx⟩ := hBijection.surjective y
    change pslot 0 0 x.val = y at hx
    have hx' : x.val ∈ closure (range (aMap 0)) := x.property
    obtain ⟨u,hu⟩ := hCoreSeq 0 x.val hx'
    have ht : Tendsto (fun n => pslot 0 0 (aMap 0 (u n))) atTop (𝓝 y) := by
      rw [← hx]
      exact ((pslot 0 0).continuous.tendsto _).comp hu
    obtain ⟨m,_,hm⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => hFzero (u (m n))) ?_
    filter_upwards [hQMP.ae hm] with z hz
    exact ((R₀ z).continuous.tendsto _).comp hz
  have hZeroMem (y : Lp Z 2 μ) : MemLp (zeroField y) 2 mZ := by
    refine (hPullMem y).mono (hZeroMeas y) ?_
    filter_upwards [hWz] with z hz
    exact (hR₀norm z hz (y (r z))).le
  have hZeroAdd (x y : Lp Z 2 μ) :
      zeroField (x+y) =ᵐ[mZ] fun z => zeroField x z + zeroField y z := by
    filter_upwards [hQMP.ae_eq_comp (Lp.coeFn_add x y)] with z hz
    change R₀ z ((x+y) (r z)) = R₀ z (x (r z)) + R₀ z (y (r z))
    simp only [Function.comp_apply] at hz
    rw [hz]
    exact map_add (R₀ z) (x (r z)) (y (r z))
  have hZeroSmul (c : ℝ) (x : Lp Z 2 μ) :
      zeroField (c • x) =ᵐ[mZ] fun z => c • zeroField x z := by
    filter_upwards [hQMP.ae_eq_comp (Lp.coeFn_smul c x)] with z hz
    change R₀ z ((c • x) (r z)) = c • R₀ z (x (r z))
    simp only [Function.comp_apply] at hz
    rw [hz]
    exact map_smul (R₀ z) c (x (r z))
  obtain ⟨Glin,hGlRead,hGlNorm⟩ :=
    linear_l2_read_over_embedding hEmb hPhysMP zeroField hZeroMem hZeroAdd hZeroSmul
  have hGeng (y : Lp Z 2 μ) : ‖Glin y‖^2 ≤ eng y := by
    rw [hGlNorm]
    exact (le_of_eq (integral_congr_ae (hWz.mono (fun z hz =>
      congrArg (fun t : ℝ => t^2) (hR₀norm z hz (y (r z))))))).trans (hPullEng y)
  let G₀ := Glin.mkContinuous 1 (fun y => by
    rw [one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hGeng y).trans (hEngBound y)))
  have hG₀Read (y : Lp Z 2 μ) :
      (fun z : Off => G₀ y z.val) =ᵐ[mZ] fun z => R₀ z (y (f (pc z))) := by
    refine (hGlRead y).trans ?_
    filter_upwards [hWz] with z hz
    exact congrArg (fun q => R₀ z (y q)) (hr z hz)
  have hAC : mZ ≪ flatOff := by
    rw [hZeq]
    exact withDensity_absolutelyContinuous _ _
  have hFlatAC : flatOff ≪ mZ :=
    hFlatOffLe.absolutelyContinuous.trans Measure.smul_absolutelyContinuous
  have hGflat (y : Lp Z 2 μ) : MemLp (fun x : V => G₀ y x) 2 flat :=
    (Lp.memLp (G₀ y)).of_measure_le_smul hRat hFlatLe
  have hOneLe : 1 ≤ Cbound := by
    exact le_add_of_nonneg_right (by positivity : 0 ≤ (8/c)*(K1^2 + K0^2))
  refine ⟨R₀,R₁,G₀,hTargetOpen,hPushO,hR₀,hR₀end,hSmooth,?_,?_⟩
  · intro y
    exact ⟨hG₀Read y,hGflat y, (hGeng y).trans (le_mul_of_one_le_left (hEngNonneg y) hOneLe)⟩
  run_tac liftM (recordBoundary "ACTUAL_RANK_ZERO_MAP_ON_ARBITRARY_COMPLETED_NATIVE_L2")
  intro Jet Native X hX
  let cIn (v : aCore 2) : X :=
    ⟨aMap 2 v, by
      change aMap 2 v ∈ (X : Set Jet)
      rw [hX]
      exact subset_closure (mem_range_self v)⟩
  let p0 : X →L[ℝ] Lp Z 2 μ := (pslot 2 0).comp X.subtypeL
  let p1 : X →L[ℝ] Lp Z₁ 2 μ := (pslot 2 1).comp X.subtypeL
  let Wfield (i : Fin 4) (x : X) (z : Off) :=
    R₁ z i (p1 x (r z)) - B z.val (d i) (R₀ z (p0 x (r z)))
  have hXSeq (x : X) : ∃ v : ℕ → aCore 2, Tendsto (fun n => cIn (v n)) atTop (𝓝 x) := by
    have hp : x.val ∈ Native := hX ▸ x.property
    obtain ⟨v,hv⟩ := hCoreSeq 2 x.val hp
    exact ⟨v, tendsto_subtype_rng.mpr hv⟩
  have hWMeas (i : Fin 4) (x : X) : AEStronglyMeasurable (Wfield i x) mZ := by
    obtain ⟨v,hv⟩ := hXSeq x
    have t0 := (p0.continuous.tendsto x).comp hv
    have t1 := (p1.continuous.tendsto x).comp hv
    obtain ⟨l,hl,ha0⟩ := (tendstoInMeasure_of_tendsto_Lp t0).exists_seq_tendsto_ae
    obtain ⟨m,hm,ha1⟩ := ((tendstoInMeasure_of_tendsto_Lp t1).comp hl.tendsto_atTop).exists_seq_tendsto_ae
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => hFfirst (v (l (m n))) i) ?_
    filter_upwards [hQMP.ae ha0,hQMP.ae ha1] with z hz0 hz1
    exact (((R₁ z i).continuous.tendsto _).comp hz1).sub
      (((B z.val (d i)).continuous.tendsto _).comp
        (((R₀ z).continuous.tendsto _).comp (hz0.comp hm.tendsto_atTop)))
  have hWBd (i : Fin 4) (x : X) (z : Off) (hz : z.val ∈ W) :
      ‖Wfield i x z‖ ≤ K1 * ‖p1 x (r z)‖ + K0 * ‖p0 x (r z)‖ := by
    refine (norm_sub_le _ _).trans (add_le_add (hR₁norm z hz i _) ?_)
    rw [← hR₀norm z hz (p0 x (r z))]
    exact hBi z.val hz i _
  have hWMem (i : Fin 4) (x : X) : MemLp (Wfield i x) 2 mZ := by
    have h := (((hPullMem (p1 x)).norm.const_mul K1).add ((hPullMem (p0 x)).norm.const_mul K0))
    exact h.mono' (hWMeas i x) (hWz.mono (fun z hz => hWBd i x z hz))
  have hWMemF (i : Fin 4) (x : X) : MemLp (Wfield i x) 2 flatOff :=
    (hWMem i x).of_measure_le_smul hRat hFlatOffLe
  have hWAdd (i : Fin 4) (x y : X) :
      Wfield i (x+y) =ᵐ[flatOff] fun z => Wfield i x z + Wfield i y z := by
    apply hFlatAC.ae_le
    filter_upwards [hQMP.ae_eq_comp (Lp.coeFn_add (p0 x) (p0 y)),
      hQMP.ae_eq_comp (Lp.coeFn_add (p1 x) (p1 y))] with z h0 h1
    have h0' : p0 (x+y) (r z) = p0 x (r z) + p0 y (r z) :=
      (congrArg (fun j : Lp Z 2 μ => j (r z)) (map_add p0 x y)).trans h0
    have h1' : p1 (x+y) (r z) = p1 x (r z) + p1 y (r z) :=
      (congrArg (fun j : Lp Z₁ 2 μ => j (r z)) (map_add p1 x y)).trans h1
    change R₁ z i (p1 (x+y) (r z)) - B z.val (d i) (R₀ z (p0 (x+y) (r z))) = _
    rw [h0',h1',map_add,map_add,map_add]
    dsimp only [Wfield]
    abel
  have hWSmul (i : Fin 4) (c : ℝ) (x : X) :
      Wfield i (c • x) =ᵐ[flatOff] fun z => c • Wfield i x z := by
    apply hFlatAC.ae_le
    filter_upwards [hQMP.ae_eq_comp (Lp.coeFn_smul c (p0 x)),
      hQMP.ae_eq_comp (Lp.coeFn_smul c (p1 x))] with z h0 h1
    have h0' : p0 (c • x) (r z) = c • p0 x (r z) :=
      (congrArg (fun j : Lp Z 2 μ => j (r z)) (map_smul p0 c x)).trans h0
    have h1' : p1 (c • x) (r z) = c • p1 x (r z) :=
      (congrArg (fun j : Lp Z₁ 2 μ => j (r z)) (map_smul p1 c x)).trans h1
    change R₁ z i (p1 (c • x) (r z)) - B z.val (d i) (R₀ z (p0 (c • x) (r z))) = _
    rw [h0',h1',map_smul,map_smul,map_smul,smul_sub]
  choose Ulin hULread hULenergy using fun i : Fin 4 =>
    linear_l2_read_over_embedding hEmb hFlatMP (Wfield i) (hWMemF i) (hWAdd i) (hWSmul i)
  let Cder := (2/c) * (K1^2 + K0^2)
  have hCder : 0 ≤ Cder := by positivity
  have hWenergy (i : Fin 4) (x : X) : ‖Ulin i x‖^2 ≤ Cder * (eng (p0 x) + eng (p1 x)) := by
    have h0 := (memLp_two_iff_integrable_sq_norm (hPullMem (p0 x)).aestronglyMeasurable).mp (hPullMem (p0 x))
    have h1 := (memLp_two_iff_integrable_sq_norm (hPullMem (p1 x)).aestronglyMeasurable).mp (hPullMem (p1 x))
    have hS := (memLp_two_iff_integrable_sq_norm (hWMem i x).aestronglyMeasurable).mp (hWMem i x)
    rw [hULenergy]
    calc
      _ ≤ ∫ z, ‖Wfield i x z‖^2 ∂(mRat • mZ) := integral_mono_measure hFlatOffLe
        (Eventually.of_forall (fun _ => sq_nonneg _)) (hS.smul_measure hRat)
      _ = c⁻¹ * (∫ z, ‖Wfield i x z‖^2 ∂mZ) := by rw [integral_smul_measure,hRatReal,smul_eq_mul]
      _ ≤ c⁻¹ * (∫ z, (2*K1^2)*‖p1 x (r z)‖^2 + (2*K0^2)*‖p0 x (r z)‖^2 ∂mZ) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
        refine integral_mono_ae hS ((h1.const_mul _).add (h0.const_mul _)) ?_
        filter_upwards [hWz] with z hz
        have hA := hWBd i x z hz
        have hB : 0 ≤ K1 * ‖p1 x (r z)‖ + K0 * ‖p0 x (r z)‖ := by positivity
        have hC := (sq_le_sq₀ (norm_nonneg _) hB).mpr hA
        nlinarith [sq_nonneg (K1 * ‖p1 x (r z)‖ - K0 * ‖p0 x (r z)‖)]
      _ ≤ c⁻¹ * ((2*K1^2)*(eng (p1 x)) + (2*K0^2)*(eng (p0 x))) := by
        rw [integral_add (h1.const_mul _) (h0.const_mul _),integral_const_mul,integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (hPullEng (p1 x)) (by positivity))
            (mul_le_mul_of_nonneg_left (hPullEng (p0 x)) (by positivity))) (inv_nonneg.mpr hc.le)
      _ ≤ Cder * (eng (p0 x) + eng (p1 x)) := by
        dsimp only [Cder]
        rw [div_eq_mul_inv]
        nlinarith [mul_nonneg (inv_nonneg.mpr hc.le)
          (add_nonneg (mul_nonneg (sq_nonneg K1) (hEngNonneg (p0 x)))
            (mul_nonneg (sq_nonneg K0) (hEngNonneg (p1 x))))]
  let DCLM (i : Fin 4) := (Ulin i).mkContinuous
    (Real.sqrt (Cder * (‖p0‖^2 + ‖p1‖^2))) (fun x => by
      have hN : 0 ≤ Cder * (‖p0‖^2 + ‖p1‖^2) := by positivity
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow,Real.sq_sqrt hN]
      have hN0 : eng (p0 x) ≤ ‖p0‖^2 * ‖x‖^2 := by
        refine (hEngBound (p0 x)).trans ?_
        rw [← mul_pow]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (p0.le_opNorm x)
      have hN1 : eng (p1 x) ≤ ‖p1‖^2 * ‖x‖^2 := by
        refine (hEngBound (p1 x)).trans ?_
        rw [← mul_pow]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (p1.le_opNorm x)
      calc
        _ ≤ Cder * (eng (p0 x) + eng (p1 x)) := hWenergy i x
        _ ≤ Cder * (‖p0‖^2 * ‖x‖^2 + ‖p1‖^2 * ‖x‖^2) :=
          mul_le_mul_of_nonneg_left (add_le_add hN0 hN1) hCder
        _ = _ := by ring)
  run_tac liftM (recordBoundary "SAME_FOUR_BOUNDED_MEASURED_DERIVATIVE_MAPS_WITH_TARGET_ENERGY")
  have hResult (i : Fin 4) (x : X) :
      (fun z : Off => DCLM i x z.val) =ᵐ[mZ] fun z =>
        R₁ z i (p1 x (f (pc z))) - B z.val (d i) (G₀ (p0 x) z.val) := by
    filter_upwards [hAC.ae_eq (hULread i x),hWz,hG₀Read (p0 x)] with z hD hz h0
    have h1 : R₁ z i (p1 x (r z)) = R₁ z i (p1 x (f (pc z))) :=
      congrArg (fun q => R₁ z i (p1 x q)) (hr z hz)
    have h0' : R₀ z (p0 x (r z)) = G₀ (p0 x) z.val :=
      (congrArg (fun q => R₀ z (p0 x q)) (hr z hz)).trans h0.symm
    exact hD.trans (congrArg₂ (fun a b : ad => a-b) h1 (congrArg (B z.val (d i)) h0'))
  run_tac liftM (recordBoundary "EXACT_AE_DERIVATIVE_VALUES_AND_CONNECTION_READ")
  have hBackFlat {t : V → Prop} : (∀ᵐ v ∂flat, t v) ↔ ∀ᵐ z ∂flatOff, t (inc z) := by
    rw [← hFlatMP.map_eq,hEmb.ae_map_iff]
  have hGcore (v : aCore 2) :
      (fun z => G₀ (p0 (cIn v)) z) =ᵐ[flat] sectionRead v.val.val := by
    apply hBackFlat.mpr
    exact hFlatAC.ae_eq ((hGlRead (p0 (cIn v))).trans (hMappedZero 2 v))
  have hDcore (i : Fin 4) (v : aCore 2) :
      (fun z => DCLM i (cIn v) z) =ᵐ[flat] fun z => fderiv ℝ (sectionRead v.val.val) z (d i) := by
    apply hBackFlat.mpr
    exact (hULread i (cIn v)).trans (hFlatAC.ae_eq (hMappedFirst v i))
  run_tac liftM (recordBoundary "ORIGINAL_CORE_AE_VALUE_AND_DERIVATIVE_ON_FLAT_COVER")
  have hWeak (i : Fin 4) (v : V → ad) (hv : Test Woff v) (x : X) :
      (∫ z : V, inner ℝ (DCLM i x z) (v z) ∂flat) =
        -(∫ z : V, inner ℝ (G₀ (p0 x) z) (fderiv ℝ v z (d i)) ∂flat) := by
    have hDiff := (hv.1.continuous_fderiv (by simp)).clm_apply (continuous_const : Continuous fun _ : V => d i)
    have hL := pair_continuous ((hv.1.continuous.memLp_of_hasCompactSupport hv.2.1).mono_measure
      (show flat ≤ vol from Measure.restrict_le_self) (p := 2))
    have hR := pair_continuous_of_measure_le_smul hRat hFlatLe ((hDiff.memLp_of_hasCompactSupport (hv.2.1.fderiv_apply ℝ (d i))).mono_measure
      (show flat ≤ vol from Measure.restrict_le_self) (p := 2))
    run_tac liftM (recordBoundary "NATIVE_PHYSICAL_TO_FLAT_TEST_PAIRINGS_CONTINUOUS")
    have hSet : IsClosed {x : X |
        (∫ z : V, inner ℝ (DCLM i x z) (v z) ∂flat) =
          -(∫ z : V, inner ℝ (G₀ (p0 x) z) (fderiv ℝ v z (d i)) ∂flat)} :=
      isClosed_eq (hL.comp (DCLM i).continuous) ((hR.comp (G₀.continuous.comp p0.continuous)).neg)
    obtain ⟨u,hu⟩ := hXSeq x
    apply hSet.mem_of_tendsto hu
    apply Eventually.of_forall
    intro k
    run_tac liftM (recordBoundary "ACTUAL_GRAPH_CORE_LIMIT_FOR_FIXED_TEST")
    have hS := local_weak (W := W) hWoffO
      (hLocal (u k).val.val (u k).val.property.1) hv.1 hv.2.1
      (fun q hq => (hv.2.2 hq).1) hv.2.2 (d i)
    have hL' : (∫ z : V, inner ℝ (DCLM i (cIn (u k)) z) (v z) ∂flat) =
        ∫ z : V, inner ℝ (fderiv ℝ (sectionRead (u k).val.val) z (d i)) (v z) ∂flat :=
      integral_congr_ae ((hDcore i (u k)).mono (fun z hz => congrArg (fun y => inner ℝ y (v z)) hz))
    have hR' : (∫ z : V, inner ℝ (G₀ (p0 (cIn (u k))) z) (fderiv ℝ v z (d i)) ∂flat) =
        ∫ z : V, inner ℝ (sectionRead (u k).val.val z) (fderiv ℝ v z (d i)) ∂flat :=
      integral_congr_ae ((hGcore (u k)).mono (fun z hz => congrArg (fun y => inner ℝ y (fderiv ℝ v z (d i))) hz))
    exact hL'.trans (hS.trans (congrArg Neg.neg hR'.symm))
  run_tac liftM (recordBoundary "WEAK_PAIRING_ON_ACTUAL_COMPACT_SMOOTH_TESTS")
  intro x uG
  refine ⟨fun i => DCLM i x, fun i => hResult i x, fun i v hv => hWeak i v hv x, ?_⟩
  change ‖G₀ (p0 x)‖^2 + (∑ i : Fin 4, ‖Ulin i x‖^2) ≤ Cbound * (eng (p0 x) + eng (p1 x))
  have hSum : (∑ i : Fin 4, ‖Ulin i x‖^2) ≤ 4 * (Cder * (eng (p0 x) + eng (p1 x))) := by
    apply (Finset.sum_le_sum fun i _ => hWenergy i x).trans_eq
    simp
  calc
    _ ≤ eng (p0 x) + 4 * (Cder * (eng (p0 x) + eng (p1 x))) := add_le_add (hGeng (p0 x)) hSum
    _ ≤ (eng (p0 x) + eng (p1 x)) + 4 * (Cder * (eng (p0 x) + eng (p1 x))) :=
      add_le_add (le_add_of_nonneg_right (hEngNonneg (p1 x))) le_rfl
    _ = _ := by dsimp only [Cbound,Cder]; ring
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsTheSameLowValueAndFirstJetOnTheAxisCover
