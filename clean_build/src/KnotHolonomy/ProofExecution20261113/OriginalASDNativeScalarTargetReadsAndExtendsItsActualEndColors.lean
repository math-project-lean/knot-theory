import KnotHolonomy.ProofExecution20261113.OriginalASDOrderZeroScalarCompletionReadsTheEntireActualCoefficientL2
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndReadsItsSameSpectralColorsAndPairings
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 24000000
open KnotHolonomy.ProofExecution20261113
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetReadsAndExtendsItsActualEndColors

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1323:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ed65bc1df1eb_B1323_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem measurable_of_open_patches
    {X D J : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace D]
    (f : X → D) (U : J → Set X) (ho : ∀ j, IsOpen (U j))
    (hc : (⋃ j, U j) = univ) (hm : ∀ j, Measurable (fun x : U j => f x.val)) :
    Measurable f := by
  obtain ⟨J₀, hJ₀, hsub⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  let : Countable J₀ := hJ₀.to_subtype
  intro s hs
  have hEq : f ⁻¹' s = ⋃ j : J₀, (U j.val ∩ f ⁻¹' s) := by
    ext x
    constructor
    · intro hx
      have hmem : x ∈ ⋃ j ∈ J₀, U j := by rw [hsub, hc]; trivial
      obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
      obtain ⟨hj₀, hj⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨⟨j, hj₀⟩, hj, hx⟩
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact hj.2
  rw [hEq]
  apply MeasurableSet.iUnion
  intro j
  let inc : U j.val → X := Subtype.val
  have h := (MeasurableEmbedding.subtype_coe (ho j.val).measurableSet).measurableSet_image.2
    ((hm j.val) hs)
  have hImage : inc '' ((fun x : U j.val => f x.val) ⁻¹' s) =
      U j.val ∩ f ⁻¹' s := by
    ext x
    exact ⟨fun ⟨y, hy, ey⟩ => ey ▸ ⟨y.property, hy⟩,
      fun ⟨hx, hfx⟩ => ⟨⟨x, hx⟩, hfx, rfl⟩⟩
  exact hImage ▸ h

private theorem realize_l2_linear
    {X Y V W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure X} {ν : Measure Y} (value : Lp V 2 μ → Y → W)
    (hm : ∀ f, MemLp (value f) 2 ν)
    (ha : ∀ f g, value (f + g) =ᵐ[ν] value f + value g)
    (hs : ∀ (r : ℝ) f, value (r • f) =ᵐ[ν] r • value f) :
    ∃ L : Lp V 2 μ →ₗ[ℝ] Lp W 2 ν, ∀ f, (fun y => L f y) =ᵐ[ν] value f := by
  let L : Lp V 2 μ →ₗ[ℝ] Lp W 2 ν :=
    { toFun := fun f => (hm f).toLp (value f)
      map_add' := fun f g => Lp.ext
        (((hm (f + g)).coeFn_toLp.trans (ha f g)).trans
        ((Lp.coeFn_add _ _).trans ((hm f).coeFn_toLp.add (hm g).coeFn_toLp)).symm)
      map_smul' := fun r f => Lp.ext
        (((hm (r • f)).coeFn_toLp.trans (hs r f)).trans
        ((Lp.coeFn_smul r _).trans ((hm f).coeFn_toLp.const_smul r)).symm) }
  exact ⟨L, fun f => (hm f).coeFn_toLp⟩

private theorem localized_unitary_l2
    {X V W : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [SecondCountableTopology W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (μ : Measure X) (s : Set X) (hs : MeasurableSet s) (F : s → V ≃ₗᵢ[ℝ] W)
    (hF : @Measurable s (V →L[ℝ] W) _ (borel _)
      (fun q => (F q : V →L[ℝ] W))) :
    let ν := μ.comap (Subtype.val : s → X)
    ∃ (R : Lp V 2 μ →L[ℝ] Lp W 2 ν) (E : Lp W 2 ν →ₗᵢ[ℝ] Lp V 2 μ),
      ‖R‖ ≤ 1 ∧
      (∀ f, (fun q : s => R f q) =ᵐ[ν] fun q => F q (f q.val)) ∧
      (∀ h, (fun x : X => E h x) =ᵐ[μ] fun x =>
        @dite V (x ∈ s) (Classical.propDecidable _) (fun hx => (F ⟨x,hx⟩).symm (h ⟨x,hx⟩))
          (fun _ => 0)) ∧
      (∀ h, R (E h) = h) ∧
      (∀ f, (fun x : X => E (R f) x) =ᵐ[μ] s.indicator (fun x => f x)) ∧
      ∀ f h, inner ℝ (R f) h = inner ℝ f (E h) := by
  classical
  let ν := μ.comap (Subtype.val : s → X)
  let inc : s → X := Subtype.val
  let emb : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hs
  have hmap : Measure.map inc ν = μ.restrict s := map_comap_subtype_coe hs μ
  let : MeasurableSpace (V →L[ℝ] W) := borel _
  let : BorelSpace (V →L[ℝ] W) := ⟨rfl⟩
  let : MeasurableSpace (W →L[ℝ] V) := borel _
  let : BorelSpace (W →L[ℝ] V) := ⟨rfl⟩
  have hG : Measurable (fun q : s => ((F q).symm : W →L[ℝ] V)) := by
    have h := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := W)).continuous.measurable.comp hF
    change Measurable (fun q : s => (F q : V →L[ℝ] W).adjoint) at h
    simpa only [LinearIsometryEquiv.adjoint_eq_symm] using h
  let r (f : Lp V 2 μ) (q : s) := F q (f q.val)
  let e (h : Lp W 2 ν) (x : X) : V :=
    if hx : x ∈ s then (F ⟨x,hx⟩).symm (h ⟨x,hx⟩) else 0
  have heIn (h : Lp W 2 ν) (q : s) : e h q.val = (F q).symm (h q) := by
    simp only [e, dite_eq_left q.property]
  have heOut (h : Lp W 2 ν) {x : X} (hx : x ∉ s) : e h x = 0 := dite_eq_right hx
  have hMemPull (f : Lp V 2 μ) : MemLp (fun q : s => f q.val) 2 ν := by
    apply emb.memLp_map_measure_iff.mp
    rw [hmap]
    exact (Lp.memLp f).restrict s
  have hrMeas (f : Lp V 2 μ) : AEStronglyMeasurable (r f) ν :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := W)).continuous.comp_aestronglyMeasurable
      (hF.aestronglyMeasurable.prodMk (hMemPull f).aestronglyMeasurable)
  have hrNorm (f : Lp V 2 μ) : eLpNorm (r f) 2 ν = eLpNorm (fun q : s => f q.val) 2 ν :=
    eLpNorm_congr_norm_ae (hrMeas f) (hMemPull f).aestronglyMeasurable
      (ae_of_all _ fun q => (F q).norm_map _)
  have hrMem (f : Lp V 2 μ) : MemLp (r f) 2 ν := by
    rw [memLp_iff, hrNorm]
    exact (hMemPull f).eLpNorm_lt_top
  have heMeasSub (h : Lp W 2 ν) : AEStronglyMeasurable (fun q : s => e h q.val) ν := by
    simp only [heIn]
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := W) (F := V)).continuous.comp_aestronglyMeasurable
      (hG.aestronglyMeasurable.prodMk (Lp.memLp h).aestronglyMeasurable)
  have heIndicator (h : Lp W 2 ν) : s.indicator (e h) = e h := by
    funext x
    by_cases hx : x ∈ s
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, heOut h hx]
  have heNorm (h : Lp W 2 ν) : eLpNorm (e h) 2 μ = eLpNorm (fun q : s => h q) 2 ν := by
    calc
      eLpNorm (e h) 2 μ = eLpNorm (e h) 2 (μ.restrict s) := by
        simpa only [heIndicator h] using eLpNorm_indicator_eq_eLpNorm_restrict (f := e h) hs
      _ = eLpNorm (fun q : s => e h q.val) 2 ν := by
        rw [← hmap]
        exact emb.eLpNorm_map_measure
      _ = _ := eLpNorm_congr_norm_ae
        (heMeasSub h)
        (Lp.memLp h).aestronglyMeasurable (ae_of_all _ fun q => by rw [heIn, LinearIsometryEquiv.norm_map])
  have heMem (h : Lp W 2 ν) : MemLp (e h) 2 μ := by
    rw [memLp_iff, heNorm]
    exact (Lp.memLp h).eLpNorm_lt_top
  have pull {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ q : s ∂ν, p q.val :=
    (ae_restrict_iff_subtype hs).mp (ae_mono Measure.restrict_le_self hp)
  have glue {p : X → Prop} (hp : ∀ᵐ q : s ∂ν, p q.val) (hz : ∀ x ∉ s, p x) :
      ∀ᵐ x ∂μ, p x := by
    apply (ae_restrict_iff' hs).mp ((ae_restrict_iff_subtype hs).mpr hp) |>.mono
    intro x hx
    by_cases h : x ∈ s
    · exact hx h
    · exact hz x h
  obtain ⟨Rl, hRl⟩ := realize_l2_linear r hrMem (fun f g => by
    filter_upwards [pull (Lp.coeFn_add f g)] with q hq
    change F q ((f + g) q.val) = F q (f q.val) + F q (g q.val)
    change (f + g) q.val = f q.val + g q.val at hq
    rw [hq, map_add]) (fun k f => by
    filter_upwards [pull (Lp.coeFn_smul k f)] with q hq
    change F q ((k • f) q.val) = k • F q (f q.val)
    change (k • f) q.val = k • f q.val at hq
    rw [hq, map_smul])
  obtain ⟨El, hEl⟩ := realize_l2_linear e heMem (fun f g => by
    apply glue
    · filter_upwards [Lp.coeFn_add f g] with q hq
      change e (f + g) q.val = e f q.val + e g q.val
      change (f + g) q = f q + g q at hq
      rw [heIn, heIn, heIn, hq, map_add]
    · intro x hx
      change e (f + g) x = e f x + e g x
      simp only [heOut _ hx, add_zero]) (fun k f => by
    apply glue
    · filter_upwards [Lp.coeFn_smul k f] with q hq
      change e (k • f) q.val = k • e f q.val
      change (k • f) q = k • f q at hq
      rw [heIn, heIn, hq, map_smul]
    · intro x hx
      change e (k • f) x = k • e f x
      simp only [heOut _ hx, smul_zero])
  have hRNorm (f : Lp V 2 μ) : ‖Rl f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul, Lp.norm_def, eLpNorm_congr_ae (hRl f), hrNorm, Lp.norm_def]
    have heq : eLpNorm (fun q : s => f q.val) 2 ν = eLpNorm f 2 (μ.restrict s) := by
      rw [← hmap]
      exact emb.eLpNorm_map_measure.symm
    rw [heq]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
      (eLpNorm_mono_measure f Measure.restrict_le_self)
  let R := Rl.mkContinuous 1 hRNorm
  let E : Lp W 2 ν →ₗᵢ[ℝ] Lp V 2 μ :=
    { toLinearMap := El
      norm_map' := fun h => by
        rw [Lp.norm_def, eLpNorm_congr_ae (hEl h), heNorm, Lp.norm_def] }
  have hR (f : Lp V 2 μ) : (fun q : s => R f q) =ᵐ[ν] r f := hRl f
  have hE (h : Lp W 2 ν) : (fun x : X => E h x) =ᵐ[μ] e h := hEl h
  refine ⟨R, E, LinearMap.mkContinuous_norm_le _ zero_le_one _, hR, hE, ?_, ?_, ?_⟩
  · intro h
    apply Lp.ext
    filter_upwards [hR (E h), pull (hE h)] with q hq hEq
    change R (E h) q = h q
    change R (E h) q = F q (E h q.val) at hq
    rw [hq, hEq, heIn, LinearIsometryEquiv.apply_symm_apply]
  · intro f
    refine (hE (R f)).trans (glue ?_ ?_)
    · filter_upwards [hR f] with q hq
      change R f q = F q (f q.val) at hq
      rw [heIn, hq, LinearIsometryEquiv.symm_apply_apply, Set.indicator_of_mem q.property]
    · intro x hx
      rw [heOut _ hx, Set.indicator_of_notMem hx]
  · intro f h
    simp only [MeasureTheory.L2.inner_def]
    calc
      (∫ q : s, inner ℝ (R f q) (h q) ∂ν) =
          ∫ q : s, inner ℝ (f q.val) (e h q.val) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hR f] with q hq
        rw [hq, heIn]
        simpa only [LinearIsometryEquiv.apply_symm_apply] using
          (F q).inner_map_map (f q.val) ((F q).symm (h q))
      _ = ∫ x, inner ℝ (f x) (e h x) ∂(μ.restrict s) := by
        rw [← hmap, emb.integral_map]
      _ = ∫ x, inner ℝ (f x) (e h x) ∂μ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [heOut h hx, inner_zero_right]
      _ = ∫ x, inner ℝ (f x) (E h x) ∂μ := integral_congr_ae (by
        filter_upwards [hE h] with x hx
        rw [hx])

run_cmd recordBoundary "MEASURED_RESTRICTION_EXTENSION_AND_PAIRING"


private def zeroIndex :
    Fin ASDDomains.coefficientDimension ≃
      CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 0 0 where
  toFun i := (Fin.elim0, i)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv := by
    rintro ⟨v, i⟩
    apply Prod.ext
    · funext j
      exact Fin.elim0 j
    · rfl

set_option backward.isDefEq.respectTransparency false in
theorem the_same_original_order_zero_target_has_exact_physical_end_color_restriction_and_return :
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
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let H := Lp Z 2 μ;
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let I := AdjointModelIdentification.modelIdentification.val;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 0;
  let JY := ASDDomains.JetSpace μ 0 0;
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let z0 := fun (p : P) (a : Tensor) =>
    CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p b (a p);
  ∀ (region : Bool → Set P),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    let physVol := fun e : Bool => Measure.comap (fun q : ↥(region e) => (q.val : P)) μ;
    let A := fun e : Bool => Lp Color 2 (physVol e);
    ∃ F : ∀ e (q : region e), Z ≃ₗᵢ[ℝ] Color,
      (∀ e (q : region e) (a : Tensor),
        F e q (z0 q.val a) = I (originalActualAdjointEndCoefficient E e q.val (a q.val 0))) ∧
      ∃ (Read : ∀ e, H →L[ℝ] A e) (Extend : ∀ e, A e →ₗᵢ[ℝ] H),
        (∀ e, ‖Read e‖ ≤ 1) ∧
        (∀ e (f : H),
          (fun q : region e => Read e f q) =ᵐ[physVol e]
            fun q => F e q (f q.val)) ∧
        (∀ e (h : A e),
          (fun p : P => Extend e h p) =ᵐ[μ]
            fun p => @dite Z (p ∈ region e) (Classical.propDecidable _)
              (fun hp => (F e ⟨p,hp⟩).symm (h ⟨p,hp⟩)) (fun _ => 0)) ∧
        (∀ e (h : A e), Read e (Extend e h) = h) ∧
        (∀ e (f : H), (fun p : P => Extend e (Read e f) p) =ᵐ[μ]
          (region e).indicator (fun p => f p)) ∧
        (∀ e (f : H) (h : A e), inner ℝ (Read e f) h = inner ℝ f (Extend e h)) ∧
        ∀ (Y : Submodule ℝ JY), (Y : Set JY) = native →
          ∃ E0 : Y ≃ₗᵢ[ℝ] H,
            (∀ y : Y, E0 y = y.val.ofLp 0) ∧
            ∀ (e : Bool) (h : A e) (f : H),
              Read e (E0 (E0.symm (Extend e h))) = h ∧
              (fun p : P => (E0.symm (Extend e (Read e f))).val.ofLp 0 p) =ᵐ[μ]
                (region e).indicator (fun p => f p) := by
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : MeasurableSpace P := borel P
  intro E J g Aref Dref b ad hGeom Adj Tan AdjMap TanMap hAdj hTan μ Z H Color I endMap
    native JY Tensor z0 region hOpen hRegion physVol A
  classical
  let : BorelSpace P := ⟨rfl⟩
  let r := ASDDomains.coefficientDimension
  let Q : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] Z :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ zeroIndex
  let modelRead := originalModelCFCCoefficientEquiv r b
  let readFiber (q : P) : Adj q →ₗᵢ[ℝ] Z :=
    Q.toLinearIsometry.comp (CFCMetricReadout.originalFiberIsometry ad q b)
  have hReadFiber (q : P) (x : Adj q) :
      readFiber q x = Q (modelRead (CovariantSobolev.fiberCoordinates ad q x)) := by
    change Q (CFCMetricReadout.originalFiberIsometry ad q b x) = _
    rw [original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J r b q x]
  have hSurj (q : P) : Function.Surjective (readFiber q) := by
    intro y
    obtain ⟨c, hc⟩ := Q.surjective y
    obtain ⟨v, hv⟩ := modelRead.surjective c
    obtain ⟨x, hx⟩ := (CovariantSobolev.fiberCoordinates ad (V := Adj) q).surjective v
    exact ⟨x, by rw [hReadFiber, hx, hv, hc]⟩
  let C (q : P) : Adj q ≃ₗᵢ[ℝ] Z := LinearIsometryEquiv.ofSurjective (readFiber q) (hSurj q)
  have hC (q : P) (a : Tensor) : C q (a q 0) = z0 q a := by
    apply PiLp.ext
    intro i
    change CovariantSobolev.metricFiberCoefficient ad b q (a q 0) i.2 =
      CovariantSobolev.metricFiberCoefficient ad b q (a q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2
    congr 2
    funext j
    exact Fin.elim0 j
  have hEnd (e : Bool) (q : region e) :
      ∃ V : Adj q.val ≃ₗᵢ[ℝ] ad,
        ∀ x, originalActualAdjointEndCoefficient E e q.val x = V x := by
    obtain ⟨z, hz, _, hq⟩ := (hRegion e q.val).mp q.property
    obtain ⟨V, hv⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value E e z hz
    exact hq ▸ ⟨V, hv⟩
  let V (e : Bool) (q : region e) : Adj q.val ≃ₗᵢ[ℝ] ad := (hEnd e q).choose
  have hV (e : Bool) (q : region e) (x : Adj q.val) :
      originalActualAdjointEndCoefficient E e q.val x = V e q x := (hEnd e q).choose_spec x
  let F (e : Bool) (q : region e) : Z ≃ₗᵢ[ℝ] Color :=
    ((C q.val).symm.trans (V e q)).trans I
  refine ⟨F, ?_, ?_⟩
  · intro e q a
    change I (V e q ((C q.val).symm (z0 q.val a))) = _
    rw [← hC, LinearIsometryEquiv.symm_apply_apply, hV]
  have hEndBase (e : Bool) (q : region e) :
      q.val.val ∈ (if e then E.outer else E.inner).baseSet := by
    obtain ⟨z, hz, _, hq⟩ := (hRegion e q.val).mp q.property
    rw [← hq]
    let ep : UnitS3 × Completion.EndTime := (z.1, Completion.positiveTimeToEndTime z.2)
    cases e
    · exact E.inner_end ⟨ep, rfl⟩
    · exact E.outer_end ⟨ep, rfl⟩
  let : MeasurableSpace AdjMap := borel _
  let : BorelSpace AdjMap := ⟨rfl⟩
  let : MeasurableSpace (ad →L[ℝ] Z) := borel _
  let : BorelSpace (ad →L[ℝ] Z) := ⟨rfl⟩
  let : MeasurableSpace (Z →L[ℝ] ad) := borel _
  let : BorelSpace (Z →L[ℝ] ad) := ⟨rfl⟩
  let : MeasurableSpace (Z →L[ℝ] Color) := borel _
  let : BorelSpace (Z →L[ℝ] Color) := ⟨rfl⟩
  let : MeasurableSpace (ad →L[ℝ] Color) := borel _
  let : BorelSpace (ad →L[ℝ] Color) := ⟨rfl⟩
  have hField (e : Bool) : Measurable (fun q : region e => (F e q : Z →L[ℝ] Color)) := by
    let U (a : P) : Set (region e) :=
      Subtype.val ⁻¹' (trivializationAt ad Adj a).baseSet
    have hU (a : P) : IsOpen (U a) :=
      (trivializationAt ad Adj a).open_baseSet.preimage continuous_subtype_val
    have hCover : (⋃ a, U a) = univ := by
      apply eq_univ_of_forall
      intro q
      exact mem_iUnion.mpr ⟨q.val, mem_baseSet_trivializationAt ad Adj q.val⟩
    apply measurable_of_open_patches _ U hU hCover
    intro a
    let ta := trivializationAt ad Adj a
    let inc : U a → P := fun q => q.val.val
    have hi : Measurable inc := measurable_subtype_coe.comp measurable_subtype_coe
    let fixedRead : ad →L[ℝ] Z := (Q : EuclideanSpace ℝ (Fin r) →L[ℝ] Z).comp
      modelRead.toContinuousLinearMap
    let L (q : P) : ad →L[ℝ] Z := fixedRead.comp
      (((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp (ta.symmL ℝ q))
    have hL : Measurable L :=
      (ContinuousLinearMap.compL ℝ ad ad Z fixedRead).continuous.measurable.comp (hAdj a)
    have hLA : Measurable (fun q : U a => (L (inc q)).adjoint) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := ad) (F := Z)).continuous.measurable.comp (hL.comp hi)
    let M := originalActualAdjointEndTransition E J e a
    have hMOn : ContinuousOn M
        (ta.baseSet ∩ {q : P | q.val ∈ (if e then E.outer else E.inner).baseSet}) := by
      intro q hq
      exact (original_actual_adjoint_end_transition_smooth E J e a q hq.1 hq.2).continuousAt.continuousWithinAt
    have hM : Measurable (fun q : U a => M (inc q)) :=
      (hMOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        (fun q => ⟨q.property, hEndBase e q.val⟩)).measurable
    let IC : ad →L[ℝ] Color := I
    have hComp : Measurable (fun q : U a => (IC.comp (M (inc q))).comp (L (inc q)).adjoint) :=
      (ContinuousLinearMap.compL ℝ Z ad Color).continuous₂.measurable.comp
        (((ContinuousLinearMap.compL ℝ ad ad Color IC).continuous.measurable.comp hM).prodMk hLA)
    convert hComp using 1
    funext x
    let q := inc x
    have hqa : q ∈ ta.baseSet := x.property
    let j := ta.continuousLinearEquivAt ℝ q hqa
    let B : ad ≃ₗᵢ[ℝ] Adj q :=
      { toLinearEquiv := j.symm.toLinearEquiv
        norm_map' := fun v => by
          have hh := original_actual_native_adjoint_trivialization_preserves_original_fiber_norm E J a q hqa (j.symm v)
          change ‖j (j.symm v)‖ = ‖j.symm v‖ at hh
          rw [j.apply_symm_apply] at hh
          exact hh.symm }
    have hB (v : ad) : B v = ta.symmL ℝ q v :=
      congrFun (ta.symm_continuousLinearEquivAt_eq (R := ℝ) hqa) v
    have hLeft : L q = (B.trans (C q) : ad →L[ℝ] Z) := by
      apply ContinuousLinearMap.ext
      intro v
      change Q (modelRead ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q (ta.symmL ℝ q v))) =
        readFiber q (B v)
      rw [hB, hReadFiber]
      have hx : (trivializationAt ad Adj q).continuousLinearMapAt ℝ q (ta.symmL ℝ q v) =
          CovariantSobolev.fiberCoordinates ad q (ta.symmL ℝ q v) :=
        (congrFun ((trivializationAt ad Adj q).coe_continuousLinearEquivAt_eq
          (R := ℝ) (mem_baseSet_trivializationAt ad Adj q)) (ta.symmL ℝ q v)).symm
      rw [hx]
    have hRight (v : ad) : M q v = V e x.val (B v) := by
      rw [hB, original_actual_adjoint_end_transition_full_value, hV]
    apply ContinuousLinearMap.ext
    intro v
    change I (V e x.val ((C q).symm v)) = I (M q ((L q).adjoint v))
    rw [hLeft, LinearIsometryEquiv.adjoint_eq_symm, hRight]
    congr 2
    change (C q).symm v = B (B.symm ((C q).symm v))
    exact (B.apply_symm_apply _).symm
  choose Read Extend hNorm hRead hExtend hRight hLeft hPair using
    fun e => localized_unitary_l2 μ (region e) (hOpen e).measurableSet (F e) (hField e)
  refine ⟨Read, Extend, hNorm, hRead, hExtend, hRight, hLeft, hPair, ?_⟩
  intro Y hY
  let W := ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 0
  let R₀ := ASDDomains.zeroJet E J S.atlas g μ Aref Dref 0 0
  obtain ⟨hBij, hn, _⟩ :=
    OriginalASDOrderZeroScalarCompletionReadsTheEntireActualCoefficientL2.the_actual_normalized_scalar_zero_jet_is_bijective_on_the_original_measured_target S hGeom hAdj hTan
  let ofY (y : Y) : W := ⟨y.val, by
    change y.val ∈ native
    rw [← hY]
    exact y.property⟩
  let cproj : JY →L[ℝ] H := PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin 1)
  let L : Y →ₗ[ℝ] H := cproj.toLinearMap.comp Y.subtype
  have hL (y : Y) : L y = R₀ (ofY y) := rfl
  have hIso (y : Y) : ‖L y‖ = ‖y‖ := by
    rw [hL]
    exact hn (ofY y)
  let iso : Y →ₗᵢ[ℝ] H := { toLinearMap := L, norm_map' := hIso }
  have hSurjIso : Function.Surjective iso := by
    intro f
    obtain ⟨y, hy⟩ := hBij.surjective f
    refine ⟨⟨y.val, ?_⟩, ?_⟩
    · change y.val ∈ (Y : Set JY)
      rw [hY]
      exact y.property
    · exact hy
  let E0 : Y ≃ₗᵢ[ℝ] H := LinearIsometryEquiv.ofSurjective iso hSurjIso
  have hE0 (y : Y) : E0 y = y.val.ofLp 0 := rfl
  refine ⟨E0, hE0, fun e h f => ⟨?_, ?_⟩⟩
  · rw [E0.apply_symm_apply, hRight]
  · simpa only [← hE0, E0.apply_symm_apply] using hLeft e f
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetReadsAndExtendsItsActualEndColors
