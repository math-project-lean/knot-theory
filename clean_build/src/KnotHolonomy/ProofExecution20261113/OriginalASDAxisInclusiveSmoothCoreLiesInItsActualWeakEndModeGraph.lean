import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeJetsHaveActualProductL2Bounds
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatBoundaryScalarSquareHasItsActualFullL2Graph
import KnotHolonomy.ProofExecution20261113.OriginalASDEndSpatialJetHasActualProductL2Bounds
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeFubiniBindsTheActualWeakModeGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryScalarSquareHasItsActualComplexModeValues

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAxisInclusiveSmoothCoreLiesInItsActualWeakEndModeGraph

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1109:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_263569471d2e_B1109_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open scoped InnerProductSpace

private theorem cylinder_preserving
    {P Y : Type*} [MeasurableSpace P] [MeasurableSpace Y] (μ : Measure P) (m : Measure Y)
    {s : Set P} (hs : MeasurableSet s) (c : Y ≃ᵐ s)
    (h : Measure.map (fun z => (c z).val) m = μ.restrict s) :
    MeasurePreserving c m (Measure.comap (Subtype.val : s → P) μ) := by
  refine ⟨c.measurable,?_⟩
  apply (MeasurableEmbedding.subtype_coe hs).map_injective
  rw [Measure.map_map measurable_subtype_coe c.measurable,map_comap_subtype_coe hs]
  exact h

private theorem ae_time_slices {P Y T : Type*} [MeasurableSpace P] [MeasurableSpace Y] [MeasurableSpace T]
    {μ : Measure P} {m : Measure Y} {τ : Measure T} [SFinite m] [SFinite τ]
    {s : Set P} {c : Y × T ≃ᵐ s}
    (h : MeasurePreserving c (m.prod τ) (Measure.comap (Subtype.val : s → P) μ))
    {q : s → Prop} (hq : ∀ᵐ p : s ∂Measure.comap (Subtype.val : s → P) μ, q p) :
    ∀ᵐ t ∂τ, ∀ᵐ y ∂m, q (c (y,t)) := by
  have hq' : ∀ᵐ z ∂m.prod τ, q (c z) := h.quasiMeasurePreserving.ae hq
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := τ) (ν := m)).quasiMeasurePreserving.ae hq')

private def pushLp {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup C]
    {m : Measure X} {n : Measure Y} (c : X ≃ᵐ Y) (h : MeasurePreserving c m n)
    {f : X → C} (hf : MemLp f 2 m) : Lp C 2 n :=
  (hf.comp_measurePreserving (h.symm c)).toLp (f ∘ c.symm)

private theorem pushLp_read {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup C]
    {m : Measure X} {n : Measure Y} (c : X ≃ᵐ Y) (h : MeasurePreserving c m n)
    {f : X → C} (hf : MemLp f 2 m) :
    (pushLp c h hf : Y → C) =ᵐ[n] f ∘ c.symm :=
  (hf.comp_measurePreserving (h.symm c)).coeFn_toLp

private theorem lp_drift_read {X C : Type*} [MeasurableSpace X] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {μ : Measure X} (f g h k : Lp C 2 μ) (d e : ℝ) :
    (fun x => (f + g + d • h + e • k) x) =ᵐ[μ]
      fun x => f x + g x + d • h x + e • k x :=
  (Lp.coeFn_add _ _).trans
    (((Lp.coeFn_add _ _).trans ((Lp.coeFn_add _ _).add (Lp.coeFn_smul _ _))).add (Lp.coeFn_smul _ _))

private theorem derivative_germs {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f g : ℝ → C} (h : EqOn f g (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    deriv f t = deriv g t ∧ deriv (deriv f) t = deriv (deriv g) t := by
  have hD : EqOn (deriv f) (deriv g) (Ioi 0) := fun s hs =>
    (h.eventuallyEq_of_mem (Ioi_mem_nhds (show 0 < s from hs))).deriv_eq
  exact ⟨hD ht,(hD.eventuallyEq_of_mem (Ioi_mem_nhds ht)).deriv_eq⟩

private theorem lp_from_actual_read {X C : Type*} [MeasurableSpace X] [NormedAddCommGroup C]
    {μ : Measure X} {v : Lp C 2 μ} {f : X → C} (hv : (v : X → C) =ᵐ[μ] f) :
    ∃ hf : MemLp f 2 μ, hf.toLp f = v := by
  let hf := (memLp_congr_ae hv).1 (Lp.memLp v)
  exact ⟨hf,Lp.ext (hf.coeFn_toLp.trans hv.symm)⟩

run_cmd recordBoundary "MEASURE_PRESERVING_SUBTYPE_CHART_AND_EXACT_AE_L2_PUSHFORWARD"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem same_actual_axis_inclusive_scalar_core_enters_the_original_closed_weak_end_graph :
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
  S.GeometryConditions → S.BoundaryIsFlat → S.EndWeightConditions (fun e : Bool => e = false) →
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
      ∀ (eb : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ),
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        ∃ (U : ∀ e, Input e ≃ₗᵢ[ℝ] Lp V 2 dtTail)
          (zeroExtend : Lp V 2 dtTail →ₗᵢ[ℂ] Lp V 2 dt),
          (∀ e (a : Input e),
            U e (WithLp.toLp 2 (-a.snd,a.fst)) = (Complex.I : ℂ) • U e a) ∧
          (∀ e (a : Input e), ∀ᵐ (t : Time) ∂timeVol, ∀ᵐ (y : E e) ∂baseVol e,
             let xy := WithLp.ofLp (readScalar e ((U e a) t.val));
             xy.1 y = a.fst (cyl e (y,t)) ∧ xy.2 y = a.snd (cyl e (y,t))) ∧
          (∀ (g : Lp V 2 dtTail), (fun t => zeroExtend g t) =ᵐ[dt]
            timeSet.indicator (fun t => g t)) ∧
          let mode := fun (e : Bool) (j : ℕ) (a : Input e) (t : ℝ) =>
            (eb.repr (zeroExtend (U e a) t)) j;
          ∃ pair : ∀ (e : Bool), ℕ → (ℝ → ℂ) → Input e →L[ℝ] ℂ,
            (∀ (e : Bool) (j : ℕ) (η : ℝ → ℂ), MemLp η 2 dt →
              ‖pair e j η‖ ≤ (eLpNorm η 2 dt).toReal ∧
              ∀ a : Input e, Integrable (fun t => mode e j a t * η t) dt ∧
                pair e j η a = ∫ t : ℝ, mode e j a t * η t ∂dt) ∧
            ∀ (e weighted : Bool),
              let κ : ℝ := if weighted && !e then -S.delta false else 0;
              let Test := fun ψ : ℝ → ℝ =>
                ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ timeSet;
              let asC := fun (ψ : ℝ → ℝ) (t : ℝ) => (ψ t : ℂ);
              let rhs := fun (j : ℕ) (ψ : ℝ → ℝ) (t : ℝ) =>
                ((freq e j : ℂ)^2 - (κ : ℂ)^2) * asC ψ t -
                  ((deriv (deriv ψ) t : ℝ) : ℂ) + (2 * (κ : ℂ)) * ((deriv ψ t : ℝ) : ℂ);
              ∃ W : Submodule ℝ (Input e × Input e),
                (W : Set (Input e × Input e)) =
                  {a | ∀ (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
                    (∫ t : ℝ, mode e j a.2 t * asC ψ t ∂dt) =
                      (∫ t : ℝ, mode e j a.1 t * rhs j ψ t ∂dt)} ∧
                IsClosed (W : Set (Input e × Input e)) ∧ CompleteSpace W ∧
                (∀ (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
                  MemLp (asC ψ) 2 dt ∧ MemLp (rhs j ψ) 2 dt ∧
                  ∀ a : Input e × Input e,
                    Integrable (fun t => mode e j a.2 t * asC ψ t) dt ∧
                    Integrable (fun t => mode e j a.1 t * rhs j ψ t) dt) ∧
                (∀ (aN : ℕ → Input e × Input e) (a : Input e × Input e),
                  Tendsto aN atTop (𝓝 a) → (∀ n, aN n ∈ W) → a ∈ W) ∧
                ∀ (hν : 0 < (ν : ℝ)) (z₀ : Circle) (fallback : Completion.PositiveTime), 1 < fallback.val →
                  let Kb := ASDGeometry.endKnot (K := K) e;
                  let A := (S.boundary e).val;
                  let hA := (S.boundary e).property.1;
                  let hreg := (S.boundary e).property.2;
                  let EndH := FixedCone.H Kb (ν : ℝ);
                  let H := FixedCone.minimalHessian Kb hν z₀ A hA hreg;
                  H.adjoint = H →
                  ∀ (ι : EndR e →ₗᵢ[ℝ] EndH),
                    (∀ (f : EndR e), (fun p => ι f p) =ᵐ[baseVol e]
                      fun p => FixedCone.zeroFormInclusion (f p)) →
                    let squared := fun (x y : EndR e) =>
                      ∃ h : EndH, (ι x,h) ∈ H.graph ∧ (h,ι y) ∈ H.graph;
                    ∀ (TB : V →ₗ.[ℂ] V),
                      (∀ x y : V, (x,y) ∈ TB.graph ↔
                        squared (WithLp.ofLp (readScalar e x)).1 (WithLp.ofLp (readScalar e y)).1 ∧
                        squared (WithLp.ofLp (readScalar e x)).2 (WithLp.ofLp (readScalar e y)).2) →
                      (∀ j, (eb j, ((freq e j : ℂ)^2) • eb j) ∈ TB.graph) →
                    let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
                    let idColor := AdjointModelIdentification.modelIdentification.val;
                    let χ := S.weight;
                    let Δ := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric
                      S.reference.val.val S.nativeAdjoint;
                    let out := fun (T : Tensor) (p : P) =>
                      if weighted then (χ p)⁻¹ • Δ (fun q : P => χ q • T q) p 0
                      else Δ T p 0;
                    let read := fun (p : P) (x : ASDAdjoint.Fiber S.bundle p) =>
                      (idColor (originalActualAdjointEndCoefficient S.bundle e p x) : Color);
                    ∀ (F G₀ : Tensor),
                      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel F →
                      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel G₀ →
                      (∀ (j : Fin 3) (T : Tensor), T ∈ ({F,G₀} : Set Tensor) →
                        MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
                          S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
                          (fun _ => 1) T j.val) 2 S.measure) →
                    ∀ a : Input e × Input e,
                      (∀ᵐ p : (region e : Set P) ∂physVol e,
                        a.1.fst p = read p.val (F p.val 0) ∧
                        a.1.snd p = read p.val (G₀ p.val 0) ∧
                        a.2.fst p = read p.val (out F p.val) ∧
                        a.2.snd p = read p.val (out G₀ p.val)) →
                      a ∈ W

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
    hGeom hFlat hWeight region readTime hOpen hRegion hTime _hMeasTime
    physVol Input V vNorm vInner vComplete readScalar hI eb freq
  obtain ⟨cyl,hCyl,hReadTime,hMeasure,U,zeroExtend,hComplex,hSlice,hZero,pair,hPair,hGraph⟩ :=
    OriginalASDEndTimeFubiniBindsTheActualWeakModeGraph.same_actual_mode_graph_accepts_the_profile_from_fubini_time_integration
      S hGeom region readTime hOpen hRegion hTime V readScalar hI eb freq
  refine ⟨cyl,hCyl,hReadTime,hMeasure,U,zeroExtend,hComplex,hSlice,hZero,pair,hPair,?_⟩
  intro e weighted κ Test asC rhs
  obtain ⟨W,hW,hClosed,hComplete,hTests,hLimit,hFubini⟩ := hGraph e weighted
  refine ⟨W,hW,hClosed,hComplete,hTests,hLimit,?_⟩
  intro hν z₀ fallback _hFallback Kb A hA hreg EndH H hSelf ι hι squared
    TB hReduce hBasis Tensor idColor χ Δ out read F G₀ hF hG hJets a hAread
  run_tac liftM (recordBoundary "SAME_B1108_ORIGINAL_W_AND_INPUT_EQUIVALENCE")
  let tm (t : Time) : Completion.PositiveTime := ⟨t.val, by
    change 0 < t.val
    exact lt_trans (by norm_num : (0 : ℝ) < 1) (show 1 < t.val from t.property)⟩
  let coord (y : E e) (t : Time) : UnitS3 × Completion.PositiveTime := (y.val,tm t)
  let pt (y : E e) (t : Time) : P := (cyl e (y,t)).val
  let μ := baseVol e
  let : IsFiniteMeasure μ := patchedConeMeasure_isFinite Kb hν
  let : SigmaFinite timeVol := SigmaFinite.of_map timeVol measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe isOpen_Ioi.measurableSet]
    infer_instance)
  let c : Cyl e ≃ᵐ (region e : Set P) := (cyl e).toMeasurableEquiv
  have hp : MeasurePreserving c (cylVol e) (physVol e) :=
    cylinder_preserving S.measure (cylVol e) (hOpen e).measurableSet c (hMeasure e)
  let g := S.metricData.metric
  let J (T : Tensor) (j : Fin 3) := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
    g S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T j.val
  have hFJet (j : Fin 3) : MemLp (J F j) 2 S.measure := hJets j F (by simp)
  have hGJet (j : Fin 3) : MemLp (J G₀ j) 2 S.measure := hJets j G₀ (by simp)
  let cfAt (T : Tensor) (y : E e) (t₀ : Completion.PositiveTime) (s : ℝ) : Color :=
    idColor (originalModelAdjointCoefficientRetraction
      ((originalActualAdjointEndSection S.bundle e (fun q => T q 0)
        (y.val,if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else t₀)).restrictScalars ℝ))
  let cf (T : Tensor) (y : E e) := cfAt T y fallback
  let profile (T : Tensor) (j : Fin 3) (z : Cyl e) :=
    if j.val = 0 then cf T z.1 z.2.val else if j.val = 1 then deriv (cf T z.1) z.2.val else
      deriv (deriv (cf T z.1)) z.2.val
  obtain ⟨cTime,hCylTime,_hReadTimeTime,hMeasureTime,hTimeJets⟩ :=
    OriginalASDEndTimeJetsHaveActualProductL2Bounds.same_original_cfc_jets_control_the_literal_end_time_derivatives_in_L2
      S hGeom hWeight region readTime hOpen hRegion hTime
  have hSameTime (z : Cyl e) : cTime e z = cyl e z :=
    Subtype.ext (Subtype.ext ((hCylTime e z).trans (hCyl e z).symm))
  have hTimeF := hTimeJets e F hF hFJet fallback
  have hTimeG := hTimeJets e G₀ hG hGJet fallback
  have hLpF (j : Fin 3) : MemLp (profile F j) 2 (cylVol e) := (hTimeF.2.2 j).1
  have hLpG (j : Fin 3) : MemLp (profile G₀ j) 2 (cylVol e) := (hTimeG.2.2 j).1
  have hSmoothTime (y : E e) (t : ℝ) (ht : t ∈ timeSet) :
      ContDiffAt ℝ 2 (cf F y) t ∧ ContDiffAt ℝ 2 (cf G₀ y) t :=
    ⟨(hTimeF.1 (y,⟨t,ht⟩)).of_le (by simp),(hTimeG.1 (y,⟨t,ht⟩)).of_le (by simp)⟩
  have hSameCf (T : Tensor) (y : E e) (t₀ : Completion.PositiveTime) :
      EqOn (cf T y) (cfAt T y t₀) (Ioi 0) := by
    intro s hs
    have h : 0 < s := hs
    simp only [cf,cfAt,dite_eq_left h]
  run_tac liftM (recordBoundary "EXACT_TIME_COEFFICIENTS_AND_ALL_THREE_L2_RANKS")


  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let d := nativeSmoothD0 cov hcov
  let div := coneSmoothCoordinateDivergence Kb hν.ne' z₀ cov hcov
  let spatial (f : ConeSmoothSection Kb Color) (y : E e) : Color := -(div (d f) y)
  let κ₀ : ℝ := if e then 0 else -S.delta false
  have hSplit (T : Tensor) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (t : Time) :
      ∃ sl : ConeSmoothSection Kb Color,
        (∀ y : E e, sl y = read (pt y t) (T (pt y t) 0)) ∧
        (∀ y : E e, sl y = cf T y t.val) ∧
        ∀ y : E e, spatial sl y =
          read (pt y t) (out T (pt y t)) + profile T 2 (y,t) +
            (2*κ) • profile T 1 (y,t) + κ^2 • profile T 0 (y,t) := by
    obtain ⟨hoff,sl,hData⟩ :=
      OriginalASDEndScalarLaplacianHasItsActualProductSplit.same_original_reference_scalar_laplacian_splits_on_its_literal_product_colors
        S hGeom hWeight e (region e) (hOpen e) (hRegion e) hν z₀ (tm t) t.property T hT
    let q (y : E e) := ASDGeometry.endPoint G e (coord y t) (hoff y)
    have hQ (y : E e) : q y = pt y t := Subtype.ext (hCyl e (y,t)).symm
    have hData0 (y : E e) : sl y = read (q y) (T (q y) 0) := hData.1 y
    have hCF (y : E e) : sl y = cf T y t.val := by
      have he : cfAt T y (tm t) t.val = sl y := (hData.2 y).2.1
      exact he.symm.trans ((hSameCf T y (tm t)) (lt_trans (by norm_num : (0 : ℝ) < 1) (show 1 < t.val from t.property))).symm
    refine ⟨sl,fun y => (hQ y) ▸ hData0 y,hCF,?_⟩
    intro y
    have hD := derivative_germs (hSameCf T y (tm t)) (lt_trans (by norm_num : (0 : ℝ) < 1) (show 1 < t.val from t.property))
    have hPlain : read (q y) (Δ T (q y) 0) =
        spatial sl y - deriv (deriv (cfAt T y (tm t))) t.val := (hData.2 y).2.2.1
    have hWtd : read (q y) ((χ (q y))⁻¹ • Δ (fun p : P => χ p • T p) (q y) 0) =
        spatial sl y - deriv (deriv (cfAt T y (tm t))) t.val -
          (2*κ₀) • deriv (cfAt T y (tm t)) t.val - κ₀^2 • sl y := (hData.2 y).2.2.2
    have h0 : profile T 0 (y,t) = cf T y t.val := rfl
    have h1 : profile T 1 (y,t) = deriv (cf T y) t.val := rfl
    have h2 : profile T 2 (y,t) = deriv (deriv (cf T y)) t.val := rfl
    rw [h0,h1,h2,hD.1,hD.2,← hCF y,← hQ y]
    by_cases hw : weighted = true
    · have hκ : κ = κ₀ := by
        change (if weighted && !e then -S.delta false else 0) = (if e then 0 else -S.delta false)
        simp only [hw,Bool.true_and]
        cases e <;> rfl
      rw [hκ]
      simp only [out,ite_eq_left hw,hWtd]
      abel
    · have hκ : κ = 0 := by
        change (if weighted && !e then -S.delta false else 0) = 0
        simp [hw]
      rw [hκ]
      simp only [out,ite_eq_right hw,hPlain,mul_zero,zero_smul,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
      abel
  have hCoeff (T : Tensor) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (z : Cyl e) :
      profile T 0 z = read (cyl e z).val (T (cyl e z).val 0) := by
    obtain ⟨sl,hValue,hCf,_⟩ := hSplit T hT z.2
    exact (hCf z.1).symm.trans (hValue z.1)
  run_tac liftM (recordBoundary "ACTUAL_B1041_POINTWISE_ANGULAR_SQUARE_AND_LITERAL_TIME_DRIFT")
  have hMapTime : Measure.map (fun z : Cyl e => (c z).val) (cylVol e) =
      S.measure.restrict (region e) := by
    have hEq : (fun z : Cyl e => (c z).val) = fun z : Cyl e => (cTime e z).val :=
      funext fun z => congrArg (fun p : region e => p.val) (hSameTime z).symm
    rw [hEq]
    exact hMeasureTime e
  have hPush : MeasurePreserving c (cylVol e) (physVol e) :=
    cylinder_preserving S.measure (cylVol e) (hOpen e).measurableSet c hMapTime
  let packed (j : Fin 3) : Input e := WithLp.toLp 2
    (pushLp c hPush (hLpF j),pushLp c hPush (hLpG j))
  let ranks : Fin 3 → Input e := Fin.cases a.1 (fun j => packed j.succ)
  have hR0 : ranks 0 = a.1 := rfl
  have hRanks (k : Fin 3) : ∀ᵐ p : (region e : Set P) ∂physVol e,
      (ranks k).fst p = profile F k ((cyl e).symm p) ∧
      (ranks k).snd p = profile G₀ k ((cyl e).symm p) := by
    refine Fin.cases ?_ (fun j => ?_) k
    · filter_upwards [hAread] with p hp
      have he := (cyl e).apply_symm_apply p
      refine ⟨hp.1.trans ?_,hp.2.1.trans ?_⟩
      · rw [hCoeff F hF,he]
      · rw [hCoeff G₀ hG,he]
    · have hF' := pushLp_read c hPush (hLpF j.succ)
      have hG' := pushLp_read c hPush (hLpG j.succ)
      filter_upwards [hF',hG'] with p hpF hpG
      exact ⟨hpF,hpG⟩
  let aS : Input e := a.2 + ranks 2 + (2*κ) • ranks 1 + κ^2 • ranks 0
  have hSum : ∀ᵐ p : (region e : Set P) ∂physVol e,
      aS.fst p = read p.val (out F p.val) + profile F 2 ((cyl e).symm p) +
        (2*κ) • profile F 1 ((cyl e).symm p) + κ^2 • profile F 0 ((cyl e).symm p) ∧
      aS.snd p = read p.val (out G₀ p.val) + profile G₀ 2 ((cyl e).symm p) +
        (2*κ) • profile G₀ 1 ((cyl e).symm p) + κ^2 • profile G₀ 0 ((cyl e).symm p) := by
    have hAE₁ := lp_drift_read a.2.fst (ranks 2).fst (ranks 1).fst (ranks 0).fst (2*κ) (κ^2)
    have hAE₂ := lp_drift_read a.2.snd (ranks 2).snd (ranks 1).snd (ranks 0).snd (2*κ) (κ^2)
    filter_upwards [hAE₁,hAE₂,hAread,hRanks 2,hRanks 1,hRanks 0] with p hpF hpG hReadP h2 h1 h0
    constructor
    · change (a.2.fst + (ranks 2).fst + (2*κ) • (ranks 1).fst + κ^2 • (ranks 0).fst) p = _
      rw [hpF,hReadP.2.2.1,h2.1,h1.1,h0.1]
    · change (a.2.snd + (ranks 2).snd + (2*κ) • (ranks 1).snd + κ^2 • (ranks 0).snd) p = _
      rw [hpG,hReadP.2.2.2,h2.2,h1.2,h0.2]
  run_tac liftM (recordBoundary "PUSHFORWARD_OF_RANKS_ONE_AND_TWO_AND_SAME_PHYSICAL_A0_AOUT")


  obtain ⟨cSpace,hCylSpace,_hReadTimeSpace,_hMeasureSpace,hSpatial⟩ :=
    OriginalASDEndSpatialJetHasActualProductL2Bounds.same_original_first_cfc_jet_controls_the_actual_angular_gradient_in_L2
      S hGeom region readTime hOpen hRegion hTime
  have hSameSpace (z : Cyl e) : cSpace e z = cyl e z :=
    Subtype.ext (Subtype.ext ((hCylSpace e z).trans (hCyl e z).symm))
  obtain ⟨slF,hSlF,hBlockF⟩ := hSpatial hν (fun _ => z₀) e F hF (hFJet 1)
  obtain ⟨slG,hSlG,hBlockG⟩ := hSpatial hν (fun _ => z₀) e G₀ hG (hGJet 1)
  have hSlFC (y : E e) (t : Time) : slF t y = read (pt y t) (F (pt y t) 0) := by
    have h := hSlF y t
    rw [hSameSpace (y,t)] at h
    exact h
  have hSlGC (y : E e) (t : Time) : slG t y = read (pt y t) (G₀ (pt y t) 0) := by
    have h := hSlG y t
    rw [hSameSpace (y,t)] at h
    exact h
  let middle (sl : ConeSmoothSection Kb Color) := FixedCone.smoothNativeField Kb (0,-d sl)
  have hMidF : ∀ᵐ t : Time ∂timeVol, FixedCone.NativeMemL2 Kb (ν : ℝ) z₀ (middle (slF t)) := hBlockF.2.2.2
  have hMidG : ∀ᵐ t : Time ∂timeVol, FixedCone.NativeMemL2 Kb (ν : ℝ) z₀ (middle (slG t)) := hBlockG.2.2.2
  have hSq (sl : ConeSmoothSection Kb Color) (x y : EndR e)
      (hx : (x : E e → Color) =ᵐ[μ] (fun p => sl p))
      (hy : (y : E e → Color) =ᵐ[μ] spatial sl)
      (hm : FixedCone.NativeMemL2 Kb (ν : ℝ) z₀ (middle sl)) : squared x y := by
    obtain ⟨hxLp,hxt⟩ := lp_from_actual_read hx
    obtain ⟨hyLp,hyt⟩ := lp_from_actual_read hy
    obtain ⟨h1,h2,_⟩ :=
      OriginalASDFlatBoundaryScalarSquareHasItsActualFullL2Graph.same_original_flat_scalar_with_actual_L2_jets_is_in_the_minimal_hessian_square
        S hFlat e hν z₀ hSelf ι hι sl hxLp hyLp hm
    refine ⟨FixedCone.toH Kb (ν : ℝ) z₀ (middle sl) hm,?_,?_⟩
    · rw [← hxt]
      exact h1
    · rw [← hyt]
      exact h2
  run_tac liftM (recordBoundary "ACTUAL_B1107_MIDDLE_L2_AND_B1106_GRAPH_ON_THE_GIVEN_H")
  have hPhysicalSlices : ∀ᵐ t : Time ∂timeVol, ∀ᵐ y : E e ∂baseVol e,
      a.1.fst (cyl e (y,t)) = slF t y ∧ a.1.snd (cyl e (y,t)) = slG t y :=
    (ae_time_slices hp hAread).mono fun t ht => ht.mono fun y hy =>
      ⟨hy.1.trans (hSlFC y t).symm,hy.2.1.trans (hSlGC y t).symm⟩
  have hSumSlices : ∀ᵐ t : Time ∂timeVol, ∀ᵐ y : E e ∂baseVol e,
      aS.fst (cyl e (y,t)) = spatial (slF t) y ∧ aS.snd (cyl e (y,t)) = spatial (slG t) y := by
    filter_upwards [ae_time_slices hp hSum] with t ht
    obtain ⟨sf,hSf,_hfCf,hSfOp⟩ := hSplit F hF t
    obtain ⟨sg,hSg,_hgCf,hSgOp⟩ := hSplit G₀ hG t
    have eF : sf = slF t := by
      ext y
      exact (hSf y).trans (hSlFC y t).symm
    have eG : sg = slG t := by
      ext y
      exact (hSg y).trans (hSlGC y t).symm
    filter_upwards [ht] with y hy
    have hc : c (y,t) = cyl e (y,t) := rfl
    rw [hc,(cyl e).symm_apply_apply] at hy
    constructor
    · rw [← eF]
      exact hy.1.trans (hSfOp y).symm
    · rw [← eG]
      exact hy.2.trans (hSgOp y).symm
  have hEndGraph : ∀ᵐ t : Time ∂timeVol, ((U e a.1) t.val,(U e aS) t.val) ∈ TB.graph := by
    filter_upwards [hMidF,hMidG,hPhysicalSlices,hSumSlices,hSlice e a.1,hSlice e aS] with t hmF hmG hIn hOut hReadIn hReadOut
    apply (hReduce ((U e a.1) t.val) ((U e aS) t.val)).2
    constructor
    · apply hSq (slF t) _ _ _ _ hmF
      · filter_upwards [hIn,hReadIn] with y hy hr
        exact hr.1.trans hy.1
      · filter_upwards [hOut,hReadOut] with y hy hr
        exact hr.1.trans hy.1
    · apply hSq (slG t) _ _ _ _ hmG
      · filter_upwards [hIn,hReadIn] with y hy hr
        exact hr.2.trans hy.2
      · filter_upwards [hOut,hReadOut] with y hy hr
        exact hr.2.trans hy.2
  run_tac liftM (recordBoundary "ACTUAL_ANGULAR_TO_LP_VALUES_GIVE_THE_IDENTICAL_TB_GRAPH_PAIR")
  have hModes :
      ∀ x y : V, (x,y) ∈ TB.graph → ∀ j : ℕ, (eb.repr y) j = (freq e j : ℂ)^2 * (eb.repr x) j :=
    (OriginalASDBoundaryScalarSquareHasItsActualComplexModeValues.same_original_minimal_hessian_square_has_exact_complex_eigenmode_readout
      S hFlat e hν z₀ ι hι V (readScalar e) TB eb (freq e) (hI e) hReduce hBasis).2.1
  have hEigen (j : ℕ) : ∀ᵐ t ∂dtTail,
      (eb.repr ((U e aS) t)) j = (freq e j : ℂ)^2 * (eb.repr ((U e (ranks 0)) t)) j := by
    rw [hR0]
    apply (ae_restrict_iff_subtype isOpen_Ioi.measurableSet).2
    exact hEndGraph.mono (fun t ht => hModes _ _ ht j)
  have hFub := hFubini ranks aS (cf F) (cf G₀) hSmoothTime
    (fun j => ⟨hLpF j,hLpG j⟩) hRanks hEigen
  have hOut : aS - ranks 2 - (2*κ) • ranks 1 - κ^2 • ranks 0 = a.2 := by
    dsimp only [aS]
    abel
  have hMem := hFub.1
  change (ranks 0,aS - ranks 2 - (2*κ) • ranks 1 - κ^2 • ranks 0) ∈ W at hMem
  rw [hOut,hR0] at hMem
  exact hMem

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDAxisInclusiveSmoothCoreLiesInItsActualWeakEndModeGraph
