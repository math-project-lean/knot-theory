import KnotHolonomy.ProofExecution20261113.OriginalASDAxisInclusiveSmoothCoreLiesInItsActualWeakEndModeGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedReferenceLaplacianHasItsActualStrongEndGraphLimits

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompletedReferenceDomainLiesInTheSameWeakEndGraph

universe u v w

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1112:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_217db3d476c3_B1112_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem paired_physical_convergence {E : Type*} [NormedAddCommGroup E]
    {f₁ h₁ f₂ h₂ : ℕ → E} {x₁ y₁ x₂ y₂ : E}
    (hOne : Tendsto (fun n => (f₁ n,h₁ n)) atTop (𝓝 (x₁,y₁)))
    (hTwo : Tendsto (fun n => (f₂ n,h₂ n)) atTop (𝓝 (x₂,y₂))) :
    Tendsto (fun n => (WithLp.toLp 2 (f₁ n,f₂ n),WithLp.toLp 2 (h₁ n,h₂ n)))
      atTop (𝓝 (WithLp.toLp 2 (x₁,x₂),WithLp.toLp 2 (y₁,y₂))) := by
  let pack (q : (E × E) × (E × E)) :=
    (WithLp.toLp 2 (q.1.1,q.2.1),WithLp.toLp 2 (q.1.2,q.2.2))
  have hp : Continuous pack :=
    ((WithLp.prod_continuous_toLp 2 E E).comp
      (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
    ((WithLp.prod_continuous_toLp 2 E E).comp
      (continuous_fst.snd.prodMk continuous_snd.snd))
  exact (hp.tendsto ((x₁,y₁),(x₂,y₂))).comp (hOne.prodMk_nhds hTwo)

run_cmd recordBoundary "PRODUCT_L2_NORM_CONVERGENCE_OF_THE_FOUR_ACTUAL_PHYSICAL_REPRESENTATIVES"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_completed_weighted_reference_laplacian_enters_the_actual_weak_end_graph :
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
  (∀ a : P,
    @Measurable P (Model 4 →L[ℝ] Model 4) (borel P) (borel _)
      (fun q => ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).symmL ℝ q))) →
  (∀ s : Completion.Surface disk, ∃ f : Model 4 → ℝ,
    ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart) ∧
    (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart,
      f z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
    (∀ (k : ℤ) (z : Model 4),
      z ∈ ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart →
      f (ASDAdjoint.deckCoordinates ν k z) = f z) ∧
    (∀ z ∈ ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart, 0 < f z)) →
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
      let g := S.metricData.metric;
      let μ := S.measure;
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
      let Sob := fun k : ℕ => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
        g μ S.reference.val.val S.nativeAdjoint 0 k;
      let Core := fun k : ℕ => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
        g μ S.reference.val.val S.nativeAdjoint 0 k;
      let ofCore := fun (k : ℕ) (a : Core k) => ASDDomains.ofCore S.bundle S.adjoint S.atlas
        g μ S.reference.val.val S.nativeAdjoint 0 k a;
      let Phys := fun (k : ℕ) (a : Sob k) (T : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas
          g μ S.reference.val.val S.nativeAdjoint 0 k S.weight a T;
      let normalize := fun (T : Tensor) (p : P) => (S.weight p)⁻¹ • T p;
      let delta := OriginalASDDataToCoulombQuotient.scalarNativeDeltaCore S.bundle S.adjoint
        g S.reference.val.val S.nativeAdjoint;
      let phiDelta := fun (T : Tensor) (p : P) =>
        (S.weight p)⁻¹ • delta (fun q => S.weight q • T q) p;
      ∀ (X Y : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y],
      ∀ (encX : X ≃ₜ Sob 2) (encY : Y ≃ₜ Sob 0)
        (readX : X → Tensor) (readY : Y → Tensor),
        (∀ x, Phys 2 (encX x) (readX x)) →
        (∀ y, Phys 0 (encY y) (readY y)) →
        (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
        (∀ x y (c : ℝ), readY (x+c•y) = readY x+c•readY y) →
      let represents := fun (N0 : X →L[ℝ] Y) (a : Core 2) (b : Core 0) =>
        b.val.val = phiDelta a.val.val ∧
        N0 (encX.symm (ofCore 2 a)) = encY.symm (ofCore 0 b);
      ∀ (V : Type w) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
      ∀ (readScalar : ∀ e : Bool, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e)),
        (∀ e u, let xy := WithLp.ofLp (readScalar e u);
          readScalar e ((Complex.I : ℂ) • u) = WithLp.toLp 2 (-xy.2,xy.1)) →
      ∀ (eb : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ),
      ∃ N0 : X →L[ℝ] Y,
        (∀ a : Core 2, ∃ b : Core 0, represents N0 a b) ∧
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
            ∀ e : Bool,
              let κ : ℝ := if !e then -S.delta false else 0;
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
                    let idColor := AdjointModelIdentification.modelIdentification.val;
                    let read := fun (p : P) (x : ASDAdjoint.Fiber S.bundle p) =>
                      (idColor (originalActualAdjointEndCoefficient S.bundle e p x) : Color);
                    ∀ x₁ x₂ : X, ∃ a : Input e × Input e,
                      (∀ᵐ p : (region e : Set P) ∂physVol e,
                        a.1.fst p = read p.val (normalize (readX x₁) p.val 0) ∧
                        a.1.snd p = read p.val (normalize (readX x₂) p.val 0) ∧
                        a.2.fst p = read p.val (normalize (readY (N0 x₁)) p.val 0) ∧
                        a.2.snd p = read p.val (normalize (readY (N0 x₂)) p.val 0)) ∧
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
    hGeom hFlat hWeight hFrame hLift region readTime hOpen hRegion hTime hMeasTime
    physVol Input g μ Tensor Sob Core ofCore Phys normalize delta phiDelta
    X Y xNorm xSpace yNorm yInner yComplete encX encY readX readY hPhysX hPhysY hLinearX hLinearY
    represents V vNorm vInner vComplete readScalar hI eb freq
  obtain ⟨N0,hCore,hApprox⟩ :=
    OriginalASDClosedReferenceLaplacianHasItsActualStrongEndGraphLimits.original_weighted_reference_delta_has_simultaneous_actual_end_graph_limits
      S hGeom hWeight hFrame hLift region readTime hOpen hRegion hTime
      X Y encX encY readX readY hPhysX hPhysY hLinearX hLinearY
  refine ⟨N0,hCore,?_⟩
  run_tac liftM (recordBoundary "SAME_B1110_ACTUAL_BOUNDED_OPERATOR_AND_LITERAL_CORE_ACTION")
  obtain ⟨cyl,hCyl,hReadTime,hMeasure,U,zeroExtend,hComplex,hSlice,hZero,pair,hPair,hGraph⟩ :=
    OriginalASDAxisInclusiveSmoothCoreLiesInItsActualWeakEndModeGraph.same_actual_axis_inclusive_scalar_core_enters_the_original_closed_weak_end_graph
      S hGeom hFlat hWeight region readTime hOpen hRegion hTime hMeasTime V readScalar hI eb freq
  refine ⟨cyl,hCyl,hReadTime,hMeasure,U,zeroExtend,hComplex,hSlice,hZero,pair,hPair,?_⟩
  intro e κ Test asC rhs
  obtain ⟨W,hW,hClosed,hComplete,hTests,hLimit,hCoreWeak⟩ := hGraph e true
  refine ⟨W,hW,hClosed,hComplete,hTests,hLimit,?_⟩
  intro hν z₀ fallback hFallback Kb A hA hreg EndH H hSelf ι hι squared TB hReduction hBasis
    idColor read x₁ x₂
  run_tac liftM (recordBoundary "SAME_B1109_WEIGHTED_GRAPH_AND_ANGULAR_SELF_ADJOINT_DATA")
  obtain ⟨a₁,b₁,hRep₁,_hX₁,_hY₁,hEnds₁⟩ := hApprox x₁
  obtain ⟨a₂,b₂,hRep₂,_hX₂,_hY₂,hEnds₂⟩ := hApprox x₂
  obtain ⟨u₁,v₁,p₁,q₁,hu₁,hv₁,hLim₁,hp₁,hq₁,_⟩ := hEnds₁ e
  obtain ⟨u₂,v₂,p₂,q₂,hu₂,hv₂,hLim₂,hp₂,hq₂,_⟩ := hEnds₂ e
  let hApproxPair (n : ℕ) : Input e × Input e :=
    (WithLp.toLp 2 (u₁ n,u₂ n),WithLp.toLp 2 (v₁ n,v₂ n))
  let limPair : Input e × Input e := (WithLp.toLp 2 (p₁,p₂),WithLp.toLp 2 (q₁,q₂))
  have hConv : Tendsto hApproxPair atTop (𝓝 limPair) :=
    paired_physical_convergence hLim₁ hLim₂
  refine ⟨limPair,?_,?_⟩
  · filter_upwards [hp₁,hp₂,hq₁,hq₂] with p h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  · apply hLimit hApproxPair limPair hConv
    intro n
    let F : Tensor := (a₁ n).val.val
    let G₀ : Tensor := (a₂ n).val.val
    have hF : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel F := (a₁ n).val.property.1
    have hG : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel G₀ := (a₂ n).val.property.1
    have hJets (j : Fin 3) (T : Tensor) (hT : T ∈ ({F,G₀} : Set Tensor)) :
        MemLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) T j.val) 2 μ := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hT
      rcases hT with he | he
      · rw [he]
        exact (a₁ n).val.property.2 j
      · rw [he]
        exact (a₂ n).val.property.2 j
    have hReadOut₁ : ∀ᵐ p : (region e : Set P) ∂physVol e,
        v₁ n p = read p.val (phiDelta F p.val 0) := by
      filter_upwards [hv₁ n] with p hp
      change v₁ n p = read p.val ((b₁ n).val.val p.val 0) at hp
      rw [(hRep₁ n).1] at hp
      exact hp
    have hReadOut₂ : ∀ᵐ p : (region e : Set P) ∂physVol e,
        v₂ n p = read p.val (phiDelta G₀ p.val 0) := by
      filter_upwards [hv₂ n] with p hp
      change v₂ n p = read p.val ((b₂ n).val.val p.val 0) at hp
      rw [(hRep₂ n).1] at hp
      exact hp
    apply hCoreWeak hν z₀ fallback hFallback hSelf ι hι TB hReduction hBasis F G₀
      hF hG hJets (hApproxPair n)
    filter_upwards [hu₁ n,hu₂ n,hReadOut₁,hReadOut₂] with p h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompletedReferenceDomainLiesInTheSameWeakEndGraph
