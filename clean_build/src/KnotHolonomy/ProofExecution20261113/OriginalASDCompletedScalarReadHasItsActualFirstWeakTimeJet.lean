import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedScalarTimeJetsAreTheirActualStrongCylinderLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeFubiniBindsTheActualWeakModeGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry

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

open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompletedScalarReadHasItsActualFirstWeakTimeJet

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1124:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c5c30b1488ae_B1124_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open scoped InnerProductSpace
open private part vectorOfPart part_coordinate part_ofReal_mul read_inner timeMoment timeMoment_integrable
  time_test_L2 fubini_ibp eq_of_parts time_sigmaFinite actual_cylinder_ae_slices profile from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeFubiniBindsTheActualWeakModeGraph

private abbrev tailSet : Set ℝ := Ioi 1
private abbrev TailTime := ↥tailSet
private abbrev tailTimeVol := (volume : Measure ℝ).comap (Subtype.val : TailTime → ℝ)
private abbrev tailVol := (volume : Measure ℝ).restrict tailSet

private abbrev modalIntegral {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (μ : Measure ℝ) (eb : HilbertBasis ℕ ℂ V) (j : ℕ) (g : Lp V 2 μ) (ψ : ℝ → ℝ) : ℂ :=
  ∫ t : ℝ, eb.repr (g t) j * (ψ t : ℂ) ∂μ

private theorem modal_test_is_L2_pairing {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (μ : Measure ℝ) (eb : HilbertBasis ℕ ℂ V) (j : ℕ) {ψ : ℝ → ℝ}
    (hψ : MemLp ψ 2 μ) :
    ∃ w : Lp V 2 μ, ∀ a : Lp V 2 μ,
      Integrable (fun t : ℝ => eb.repr (a t) j * (ψ t : ℂ)) μ ∧
        modalIntegral μ eb j a ψ = inner ℂ w a := by
  let scale := (ContinuousLinearMap.id ℂ ℂ).smulRight (eb j)
  have hMem : MemLp (fun t : ℝ => (ψ t : ℂ) • eb j) 2 μ :=
    scale.comp_memLp' (Complex.ofRealCLM.comp_memLp' hψ)
  let w := hMem.toLp (fun t : ℝ => (ψ t : ℂ) • eb j)
  refine ⟨w,?_⟩
  intro a
  have hAgree : (fun t : ℝ => inner ℂ (w t) (a t)) =ᵐ[μ]
      fun t => eb.repr (a t) j * (ψ t : ℂ) := by
    filter_upwards [hMem.coeFn_toLp] with t ht
    change w t = (ψ t : ℂ) • eb j at ht
    rw [ht,inner_smul_left,Complex.conj_ofReal,eb.repr_apply_apply,mul_comm]
  exact ⟨(L2.integrable_inner w a).congr hAgree, (integral_congr_ae hAgree).symm⟩

private theorem fixed_mode_first_ibp_on_tail {Y C V : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (m : Measure Y) [SFinite m] (read : V ≃ₗᵢ[ℝ] WithLp 2 (Lp C 2 m × Lp C 2 m))
    (hI : ∀ x, let xy := WithLp.ofLp (read x);
      read ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-xy.2,xy.1))
    (eb : HilbertBasis ℕ ℂ V) (j : ℕ) (g : Fin 3 → Lp V 2 tailVol)
    (F G : Y → ℝ → C) (hF : ∀ y t, t ∈ tailSet → ContDiffAt ℝ 2 (F y) t)
    (hG : ∀ y t, t ∈ tailSet → ContDiffAt ℝ 2 (G y) t)
    (hLpF : ∀ k : Fin 3, MemLp (profile F k) 2 (m.prod tailTimeVol))
    (hLpG : ∀ k : Fin 3, MemLp (profile G k) 2 (m.prod tailTimeVol))
    (hRead : ∀ k : Fin 3, ∀ᵐ t : TailTime ∂tailTimeVol, ∀ᵐ y : Y ∂m,
      let xy := WithLp.ofLp (read (g k t.val));
      xy.1 y = profile F k (y,t) ∧ xy.2 y = profile G k (y,t))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ tailSet)
    (hInt : ∀ (k : Fin 3) (φ : ℝ → ℝ), MemLp φ 2 (volume : Measure ℝ) →
      Integrable (fun t : ℝ => eb.repr (g k t) j * (φ t : ℂ)) tailVol) :
    modalIntegral tailVol eb j (g 1) ψ = -(modalIntegral tailVol eb j (g 0) (deriv ψ)) := by
  obtain ⟨hψ0,hψ1,_⟩ := time_test_L2 hψ
  apply eq_of_parts
  intro imag
  let angular := if imag then WithLp.toLp 2 (-(read (eb j)).snd,(read (eb j)).fst)
    else read (eb j)
  let ρ := WithLp.ofLp angular
  have hρ : read (vectorOfPart eb j imag) = angular := by
    cases imag
    · rfl
    · exact hI (eb j)
  have hPart (k : Fin 3) (φ : ℝ → ℝ) (hφ : MemLp φ 2 (volume : Measure ℝ)) :
      part imag (modalIntegral tailVol eb j (g k) φ) =
        timeMoment m ρ.1 (profile F k) φ + timeMoment m ρ.2 (profile G k) φ := by
    have ha : ∀ᵐ t : TailTime ∂tailTimeVol,
        part imag (eb.repr (g k t.val) j) =
          (∫ y, inner ℝ (ρ.1 y) (profile F k (y,t)) ∂m) +
          (∫ y, inner ℝ (ρ.2 y) (profile G k (y,t)) ∂m) := by
      filter_upwards [hRead k] with t ht
      rw [part_coordinate]
      have h := read_inner m read (vectorOfPart eb j imag) (g k t.val)
      rw [hρ] at h
      refine h.trans (congrArg₂ (· + ·) ?_ ?_)
      · apply integral_congr_ae
        exact ht.mono (fun y hy => congrArg (fun c => inner ℝ (ρ.1 y) c) hy.1)
      · apply integral_congr_ae
        exact ht.mono (fun y hy => congrArg (fun c => inner ℝ (ρ.2 y) c) hy.2)
    unfold modalIntegral
    rw [← (part imag).integral_comp_comm (hInt k φ hφ),
      ← integral_subtype_comap isOpen_Ioi.measurableSet]
    have h : (fun t : TailTime => part imag (eb.repr (g k t.val) j * (φ t.val : ℂ))) =ᵐ[tailTimeVol]
        (fun t : TailTime => (∫ y, inner ℝ (ρ.1 y) (profile F k (y,t)) ∂m) * φ t.val) +
        (fun t : TailTime => (∫ y, inner ℝ (ρ.2 y) (profile G k (y,t)) ∂m) * φ t.val) := by
      filter_upwards [ha] with t ht
      rw [part_ofReal_mul,
        ht,add_mul]
      rfl
    exact (integral_congr_ae h).trans
      (integral_add (timeMoment_integrable m ρ.1 (hLpF k) hφ)
        (timeMoment_integrable m ρ.2 (hLpG k) hφ))
  rw [map_neg,hPart 1 ψ hψ0,hPart 0 (deriv ψ) hψ1,
    (fubini_ibp m ρ.1 hF hLpF hψ).1,(fubini_ibp m ρ.2 hG hLpG hψ).1,neg_add]

run_cmd recordBoundary "ACTUAL_TEST_PAIRING_AND_FIXED_ANGULAR_FUBINI"

set_option linter.unusedTactic false in
theorem the_same_completed_physical_scalar_read_has_its_actual_first_weak_time_derivative :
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
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let EndR := fun e : Bool => Lp Color 2 (baseVol e);
  let dt := (volume : Measure ℝ);
  let dtTail := dt.restrict timeSet;
  S.GeometryConditions → S.EndWeightConditions (fun e : Bool => e = false) →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      (∀ e, Measurable (readTime e)) →
      let physVol := fun e : Bool => Measure.comap
        (fun q : ↥(region e) => (q.val : P)) (S.measure : Measure P);
      let Input := fun e : Bool => WithLp 2 (Lp Color 2 (physVol e) × Lp Color 2 (physVol e));
      ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
      ∀ (readScalar : ∀ e : Bool, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e)),
        (∀ e u, let xy := WithLp.ofLp (readScalar e u);
          readScalar e ((Complex.I : ℂ) • u) = WithLp.toLp 2 (-xy.2,xy.1)) →
      ∀ (eb : HilbertBasis ℕ ℂ V),
      ∀ (cyl : ∀ e, Cyl e ≃ₜ (region e : Set P)),
        (∀ e (p : Cyl e), (((cyl e p).val : P).val : Completion.Ambient disk) =
          endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) →
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) →
      ∀ (U : ∀ e, Input e ≃ₗᵢ[ℝ] Lp V 2 dtTail),
          (∀ e (a : Input e), ∀ᵐ (t : Time) ∂timeVol, ∀ᵐ (y : E e) ∂baseVol e,
             let xy := WithLp.ofLp (readScalar e ((U e a) t.val));
             xy.1 y = a.fst (cyl e (y,t)) ∧ xy.2 y = a.snd (cyl e (y,t))) →
      let Sob := ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 2;
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
      let Phys := fun (x : Sob) (T : Tensor) => ASDDomains.PhysicalRealization
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val
        S.nativeAdjoint 0 2 S.weight x T;
      let normalize := fun (T : Tensor) (p : P) => (S.weight p)⁻¹ • T p;
      let idColor := AdjointModelIdentification.modelIdentification.val;
      let read := fun (e : Bool) (T : Tensor) (p : P) =>
        (idColor (originalActualAdjointEndCoefficient S.bundle e p (normalize T p 0)) : Color);
      ∀ (x₁ x₂ : Sob) (T₁ T₂ : Tensor), Phys x₁ T₁ → Phys x₂ T₂ →
        ∀ (e : Bool) (a : Input e),
          (∀ᵐ p : (region e : Set P) ∂physVol e, a.fst p = read e T₁ p.val ∧ a.snd p = read e T₂ p.val) →
          ∃ D : Input e,
            ‖D.fst‖ ≤ ‖x₁.val (1 : Fin 3)‖ ∧ ‖D.snd‖ ≤ ‖x₂.val (1 : Fin 3)‖ ∧
            ∀ (j : ℕ) (ψ : ℝ → ℝ), ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ timeSet →
              (∫ t : ℝ, eb.repr ((U e D) t) j * (ψ t : ℂ) ∂dtTail) =
                -(∫ t : ℝ, eb.repr ((U e a) t) j * ((deriv ψ t : ℝ) : ℂ) ∂dtTail)

    := by
  classical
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
  let : BorelSpace P := ⟨rfl⟩
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap Color EndR dt dtTail
    hGeom hWeight region readTime hOpen hRegion hTime _hMeas physVol Input
    V vNorm vInner vComplete readScalar hI eb cyl hChart hMap U hSlice
    Sob Tensor Phys normalize idColor read x₁ x₂ T₁ T₂ hPhys₁ hPhys₂ e a ha
  let : SigmaFinite timeVol := time_sigmaFinite
  let : SigmaFinite (baseVol e) :=
    patchedConeMeasure_sigmaFinite (ASDGeometry.endKnot (K := K) e) (ν : ℝ)
  let g := S.metricData.metric
  let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g S.measure
    S.reference.val.val S.nativeAdjoint 0 2
  let ofCore : Core → Sob := ASDDomains.ofCore S.bundle S.adjoint S.atlas g S.measure
    S.reference.val.val S.nativeAdjoint 0 2
  have hDense : DenseRange ofCore :=
    original_core_dense_in_carrier S.bundle S.adjoint S.atlas g S.measure
      S.reference.val.val S.nativeAdjoint 0 2 Sob (Homeomorph.refl Sob)
  have hApprox (x : Sob) :
      ∃ f : ℕ → Core, Tendsto (fun n => ofCore (f n)) atTop (𝓝 x) := by
    obtain ⟨xs,hxs,hlim⟩ := mem_closure_iff_seq_limit.1 (hDense x)
    choose f hf using hxs
    exact ⟨f,hlim.congr fun n => (hf n).symm⟩
  obtain ⟨f,hf⟩ := hApprox x₁
  obtain ⟨b,hb⟩ := hApprox x₂
  let fallback : Completion.PositiveTime := ⟨1, by
    change (0 : ℝ) < 1
    exact zero_lt_one⟩
  obtain ⟨c,hc,_,_,hComplete⟩ :=
    OriginalASDCompletedScalarTimeJetsAreTheirActualStrongCylinderLimits.the_same_original_completed_scalar_jets_restrict_strongly_to_the_actual_cylinder
      S hGeom hWeight region readTime hOpen hRegion hTime
  obtain ⟨v₁,y₁,hv₁,_,hy₁,hr₁⟩ := hComplete e fallback f x₁ T₁ hf hPhys₁
  obtain ⟨v₂,y₂,hv₂,_,hy₂,hr₂⟩ := hComplete e fallback b x₂ T₂ hb hPhys₂
  have hSameCyl (z : Cyl e) : c e z = cyl e z := by
    apply Subtype.ext
    apply Subtype.ext
    exact (hc e z).trans (hChart e z).symm
  run_tac liftM (recordBoundary "EXACT_B1123_BOTH_CORE_LIMITS_AND_SAME_CYLINDER")

  have hPush : MeasurePreserving (cyl e) (cylVol e) (physVol e) := by
    refine ⟨(cyl e).continuous.measurable,
      (MeasurableEmbedding.subtype_coe (hOpen e).measurableSet).map_injective ?_⟩
    rw [Measure.map_map measurable_subtype_coe (cyl e).continuous.measurable,
      map_comap_subtype_coe (hOpen e).measurableSet]
    exact hMap e
  have hBack : MeasurePreserving (cyl e).symm (physVol e) (cylVol e) :=
    MeasurePreserving.symm (cyl e).toMeasurableEquiv hPush
  let transport : Lp Color 2 (cylVol e) →ₗᵢ[ℝ] Lp Color 2 (physVol e) :=
    Lp.compMeasurePreservingₗᵢ ℝ (cyl e).symm hBack
  have hTransport (w : Lp Color 2 (cylVol e)) :
      (fun p => transport w p) =ᵐ[physVol e] fun p => w ((cyl e).symm p) :=
    Lp.coeFn_compMeasurePreserving w hBack
  let aSeq (k : Fin 3) (n : ℕ) : Input e := WithLp.toLp 2 (transport (v₁ k n), transport (v₂ k n))
  let aLim (k : Fin 3) : Input e := WithLp.toLp 2 (transport (y₁ k), transport (y₂ k))
  have hConv (k : Fin 3) : Tendsto (aSeq k) atTop (𝓝 (aLim k)) := by
    have h₁ := (transport.continuous.tendsto (y₁ k)).comp (hy₁ k).1
    have h₂ := (transport.continuous.tendsto (y₂ k)).comp (hy₂ k).1
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (Lp Color 2 (physVol e))
      (Lp Color 2 (physVol e))).symm.continuous.tendsto _).comp (h₁.prodMk_nhds h₂)
  have hPhysicalOf (T : Tensor) (w : Lp Color 2 (cylVol e))
      (hw : (fun z => w z) =ᵐ[cylVol e] fun z => read e T (c e z).val) :
      (fun p => transport w p) =ᵐ[physVol e] fun p => read e T p.val := by
    filter_upwards [hTransport w,hBack.quasiMeasurePreserving.ae_eq_comp hw] with p h₁ h₂
    change transport w p = w ((cyl e).symm p) at h₁
    change w ((cyl e).symm p) = read e T (c e ((cyl e).symm p)).val at h₂
    rw [h₁,h₂,hSameCyl,Homeomorph.apply_symm_apply]
  have haLim : aLim 0 = a := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply Lp.ext
      filter_upwards [hPhysicalOf T₁ (y₁ 0) hr₁,ha] with p hp hpa
      exact hp.trans hpa.1.symm
    · apply Lp.ext
      filter_upwards [hPhysicalOf T₂ (y₂ 0) hr₂,ha] with p hp hpa
      exact hp.trans hpa.2.symm
  refine ⟨aLim 1,?_ ,?_ ,?_⟩
  · change ‖transport (y₁ 1)‖ ≤ _
    rw [transport.norm_map]
    exact (hy₁ 1).2
  · change ‖transport (y₂ 1)‖ ≤ _
    rw [transport.norm_map]
    exact (hy₂ 1).2
  run_tac liftM (recordBoundary "PHYSICAL_RANK_ZERO_IDENTIFIED_AND_RANK_ONE_IS_THE_SAME_STRONG_LIMIT")

  obtain ⟨_,_,_,_,hProfiles⟩ :=
    OriginalASDEndTimeJetsHaveActualProductL2Bounds.same_original_cfc_jets_control_the_literal_end_time_derivatives_in_L2
      S hGeom hWeight region readTime hOpen hRegion hTime
  let coeff (F : Tensor) (p : E e) (t : ℝ) := (idColor
    (originalModelAdjointCoefficientRetraction
      ((originalActualAdjointEndSection S.bundle e (fun q => F q 0)
        (p.val,if hs : 0 < t then (⟨t,hs⟩ : Completion.PositiveTime) else fallback)).restrictScalars ℝ)) : Color)
  have hSmoothProfile (d : Core) :
      (∀ (p : E e) (t : ℝ), 1 < t → ContDiffAt ℝ 2 (coeff d.val.val p) t) ∧
      ∀ k : Fin 3, MemLp (profile (coeff d.val.val) k) 2 (cylVol e) := by
    have h := hProfiles e d.val.val d.val.property.1 d.val.property.2 fallback
    exact ⟨fun p t ht => (h.1 (p,⟨t,ht⟩)).of_le (by simp),fun k => (h.2.2 k).1⟩
  have hPhysical (k : Fin 3) (n : ℕ) :
      ∀ᵐ p : region e ∂physVol e,
        (aSeq k n).fst p = profile (coeff (f n).val.val) k ((cyl e).symm p) ∧
        (aSeq k n).snd p = profile (coeff (b n).val.val) k ((cyl e).symm p) := by
    have h₁ := (hTransport (v₁ k n)).trans (hBack.quasiMeasurePreserving.ae_eq_comp (hv₁ k n))
    have h₂ := (hTransport (v₂ k n)).trans (hBack.quasiMeasurePreserving.ae_eq_comp (hv₂ k n))
    exact h₁.and h₂
  have hValue (k : Fin 3) (n : ℕ) :
      ∀ᵐ t : Time ∂timeVol, ∀ᵐ p : E e ∂baseVol e,
        let xy := WithLp.ofLp (readScalar e ((U e (aSeq k n)) t.val));
        xy.1 p = profile (coeff (f n).val.val) k (p,t) ∧
        xy.2 p = profile (coeff (b n).val.val) k (p,t) := by
    have hPhy := actual_cylinder_ae_slices S.measure (baseVol e) timeVol (hOpen e).measurableSet
      (cyl e) (cyl e).continuous.measurable (hMap e) (hPhysical k n)
    filter_upwards [hPhy,hSlice e (aSeq k n)] with t ht hr
    filter_upwards [ht,hr] with p hp hrp
    change (aSeq k n).fst (cyl e (p,t)) =
      profile (coeff (f n).val.val) k ((cyl e).symm (cyl e (p,t))) ∧
      (aSeq k n).snd (cyl e (p,t)) =
      profile (coeff (b n).val.val) k ((cyl e).symm (cyl e (p,t))) at hp
    rw [Homeomorph.symm_apply_apply] at hp
    exact ⟨hrp.1.trans hp.1,hrp.2.trans hp.2⟩
  intro j ψ hψ hSupp hTail
  have htst : ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ tailSet :=
    ⟨hψ,hSupp,hTail⟩
  obtain ⟨hψ0,hψ1,_⟩ := time_test_L2 htst
  obtain ⟨w₁,hw₁⟩ := modal_test_is_L2_pairing dtTail eb j (hψ0.restrict timeSet)
  obtain ⟨w₀,hw₀⟩ := modal_test_is_L2_pairing dtTail eb j (hψ1.restrict timeSet)
  have hTested (n : ℕ) :
      inner ℂ w₁ (U e (aSeq 1 n)) = -(inner ℂ w₀ (U e (aSeq 0 n))) := by
    rw [← (hw₁ _).2,← (hw₀ _).2]
    exact fixed_mode_first_ibp_on_tail (baseVol e) (readScalar e) (hI e) eb j
      (fun k => U e (aSeq k n)) (coeff (f n).val.val) (coeff (b n).val.val)
      (hSmoothProfile (f n)).1 (hSmoothProfile (b n)).1
      (hSmoothProfile (f n)).2 (hSmoothProfile (b n)).2 (fun k => hValue k n) htst
      (fun k φ hφ => by
        obtain ⟨w,hw⟩ := modal_test_is_L2_pairing dtTail eb j (hφ.restrict timeSet)
        exact (hw (U e (aSeq k n))).1)
  run_tac liftM (recordBoundary "ACTUAL_TESTED_FIRST_IBP_FOR_BOTH_SMOOTH_PHYSICAL_COLORS")
  have hUTendsto (k : Fin 3) :
      Tendsto (fun n => U e (aSeq k n)) atTop (𝓝 (U e (aLim k))) :=
    ((U e).continuous.tendsto (aLim k)).comp (hConv k)
  have hLeft : Tendsto (fun n => inner ℂ w₁ (U e (aSeq 1 n))) atTop
      (𝓝 (inner ℂ w₁ (U e (aLim 1)))) :=
    (tendsto_const_nhds (x := w₁)).inner (hUTendsto 1)
  have hRight : Tendsto (fun n => -(inner ℂ w₀ (U e (aSeq 0 n)))) atTop
      (𝓝 (-(inner ℂ w₀ (U e (aLim 0))))) :=
    ((tendsto_const_nhds (x := w₀)).inner (𝕜 := ℂ) (hUTendsto 0)).neg
  have hLim := tendsto_nhds_unique hLeft (hRight.congr (fun n => (hTested n).symm))
  rw [haLim] at hLim
  exact ((hw₁ _).2.trans (hLim.trans (congrArg Neg.neg (hw₀ _).2.symm)))

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompletedScalarReadHasItsActualFirstWeakTimeJet
