import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAndEndSlotsAssembleTheSameNativeParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndNormalInverseGivesTheTwoActualCompactSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReadLoadAndTimeJetFeedTheSameEndEntrance
import KnotHolonomy.ProofExecution20261113.OriginalASDRestoredNativeEndHasItsExactClosedScalarOutput
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetReadsAndExtendsItsActualEndColors
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquarePartitionActsOnTheSameNativeSobolevJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient Manifold Bundle KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix.Norms.Elementwise
namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAndNativeEndSlotsGlueTheirActualGlobalInverse

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1354:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_26a8279aa226_B1354_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem basis_graph_mem {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (b : HilbertBasis ℕ ℂ V) (d : ℕ → ℂ)
    (T : V →ₗ.[ℂ] V)
    (h : ∀ x y : V, (x,y) ∈ T.graph ↔ ∀ k, b.repr y k = d k * b.repr x k) :
    ∀ j, (b j, d j • b j) ∈ T.graph := by
  classical
  intro j
  apply (h _ _).mpr
  intro k
  rw [map_smul]
  change d j * b.repr (b j) k = d k * b.repr (b j) k
  by_cases hk : k = j
  · rw [hk]
  · have hz : b.repr (b j) k = 0 := by
      rw [b.repr_self]
      exact lp.single_apply_ne 2 j 1 hk
    simp only [hz,mul_zero]

private theorem equal_end_weights {A B : Type*} (em : Bool → B → A) (profile : B → ℝ)
    (f g : Bool → A → ℝ)
    (hf : ∀ e z, f e (em e z) = profile z ∧ f (!e) (em e z) = 0)
    (hg : ∀ e z, g e (em e z) = profile z ∧ g (!e) (em e z) = 0)
    (hf0 : ∀ x, x ∉ range (em false) ∪ range (em true) → ∀ e, f e x = 0)
    (hg0 : ∀ x, x ∉ range (em false) ∪ range (em true) → ∀ e, g e x = 0) :
    f = g := by
  funext e x
  by_cases hx : x ∈ range (em false) ∪ range (em true)
  · rcases hx with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · cases e
      · exact (hf false z).1.trans (hg false z).1.symm
      · exact (hf false z).2.trans (hg false z).2.symm
    · cases e
      · exact (hf true z).2.trans (hg true z).2.symm
      · exact (hf true z).1.trans (hg true z).1.symm
  · exact (hf0 x hx e).trans (hg0 x hx e).symm

run_cmd recordBoundary "MODAL_BASIS_AND_EXACT_PHYSICAL_WEIGHT_IDENTIFICATION"

set_option linter.style.haveILetI false in
theorem the_actual_native_end_strip_returns_and_same_body_give_both_global_compact_defects :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let ad := ASDAdjoint.AdjointModel;
  ∀ hGeom : S.GeometryConditions,
  let reducible := fun e : Bool => e = false;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
  S.BoundaryIsFlat →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 16 →
  ∀ W : P → Set M,
    (∀ p : P, IsOpen (W p) ∧ p.val ∈ W p) →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := V →L[ℝ] V;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt V Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt V Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  let μ := S.measure;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  let coreJet := fun k (s : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k s;
  ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
    (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
    ∀ (N0 : X →L[ℝ] Y),
      (∀ a : Core 2, ∃ b : Core 0,
        b.val.val = (fun p => (S.weight p)⁻¹ • scalarNativeDeltaCore E J g Aref Dref
          (fun q => S.weight q • a.val.val q) p) ∧
        ∀ x : X, x.val = coreJet 2 a → (N0 x).val = coreJet 0 b) →
  let Kb := fun e : Bool => ASDGeometry.endKnot (K := K) e;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let baseVol := fun e : Bool => patchedConeMeasure (Kb e) (ν : ℝ);
  let Color := SU2HilbertTrace.HilbertSU2;
  let EndR := fun e : Bool => Lp Color 2 (baseVol e);
  let EndH := fun e : Bool => FixedCone.H (Kb e) (ν : ℝ);
  let Modes := lp (fun _ : ℕ => ℂ) 2;
  let dt := (volume : Measure ℝ);
  let L := Lp (α := ℝ) Modes 2 dt;
  let δ := S.delta false;
  let χ := fun t : ℝ => Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2));
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) →
    (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : em e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e z (hz : em e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
      readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    (∀ e, Measurable (readTime e)) →
  ∀ (p₀ : Bool → UnitS3 × Completion.PositiveTime),
    (∀ e, em e (p₀ e) ∉ Set.range (Completion.surfaceMap disk) ∧ 1 < (p₀ e).2.val) →
  ∀ (hν : 0 < (ν : ℝ)) (z₀ : Bool → Circle),
    let H := fun e : Bool => FixedCone.minimalHessian (Kb e) hν (z₀ e) (S.boundary e).val
      (S.boundary e).property.1 (S.boundary e).property.2;
  ∀ (b : HilbertBasis ℕ ℂ Modes)
    (C : ∀ e, Modes ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e)) (freq : Bool → ℕ → ℝ)
    (ι : ∀ e, EndR e →ₗᵢ[ℝ] EndH e) (TB : Bool → Modes →ₗ.[ℂ] Modes),
    (∀ e x, C e ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-(C e x).snd,(C e x).fst)) →
    (∀ e, (H e).adjoint = H e) →
    (∀ e, IsClosed ((H e).graph : Set (EndH e × EndH e))) →
    (∀ e (x a y z : EndH e), (x,a) ∈ (H e).graph → (y,z) ∈ (H e).graph →
      inner ℝ a y = inner ℝ x z) →
    (∀ e (f : EndR e), (fun p => ι e f p) =ᵐ[baseVol e] fun p => FixedCone.zeroFormInclusion (f p)) →
    (∀ e j, 0 ≤ freq e j) →
    (∀ (e : Bool) (R : ℝ), Set.Finite {j : ℕ | freq e j ≤ R}) →
    let squared := fun (e : Bool) (x y : EndR e) =>
      ∃ h : EndH e, (ι e x,h) ∈ (H e).graph ∧ (h,ι e y) ∈ (H e).graph;
    (∀ e x y, (x,y) ∈ (TB e).graph ↔
      squared e (C e x).fst (C e y).fst ∧ squared e (C e x).snd (C e y).snd) →
    (∀ e x y, (x,y) ∈ (TB e).graph ↔
      ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
  ∀ γ : ℝ, 0 < δ → δ < γ →
    (∀ e j, γ ≤ freq e j ∨ e = false ∧ freq e j = 0) →
    let F := scalarFourierModes b;
    let τ := normalTimeFrequency;
  ∀ (T0 Tt Ttt Tww Bop : Bool → L →L[ℂ] L),
    (∀ e (f : L),
      let q := normalWeight freq e;
      let ang := fun a : ℝ × ℕ => freq e a.2;
      ((fun a => F (T0 e f) a) =ᵐ[ScalarModeMeasure] fun a => (q a : ℂ)⁻¹ * F f a) ∧
      ((fun a => F (Tt e f) a) =ᵐ[ScalarModeMeasure]
        fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) ∧
      ((fun a => F (Ttt e f) a) =ᵐ[ScalarModeMeasure] fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) ∧
      ((fun a => F (Tww e f) a) =ᵐ[ScalarModeMeasure] fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) ∧
      ((fun a => F (Bop e f) a) =ᵐ[ScalarModeMeasure]
        fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a)) →
    let Time := ↥(Set.Ioi (1 : ℝ));
    let Cyl := fun e => KnotHolonomy.Family.KnotComplement.Complement (Kb e) × Time;
    let timeVol := dt.comap (Subtype.val : Time → ℝ);
    let cylVol := fun e : Bool => (baseVol e).prod timeVol;
    let physVol := fun e : Bool => Measure.comap (fun q : ↥(region e) => (q.val : P)) (μ : Measure P);
    let A0 := fun e : Bool => Lp Color 2 (physVol e);
    let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
    let H0 := Lp Z 2 (μ : Measure P);
    let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
    let zeroRead := fun (v : Tensor) (q : P) =>
      CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
        ad g q ASDDomains.coefficientBasis (v q);
    let σ := fun t : ℝ => Real.smoothTransition (8 * (t - 11 / 8)) *
      Real.smoothTransition (8 * (25 / 8 - t));
    let Band := fun m : ℕ => Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m);
    let src := fun (e : Bool) (m : ℕ) => {q : P | q ∈ region e ∧ readTime e q ∈ Band m};
    (∀ (cyl : ∀ e, Cyl e ≃ₜ (region e : Set P)),
      (∀ e (p : Cyl e), (((cyl e p).val : P).val : Completion.Ambient disk) =
        em e (p.1.val, ⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) →
      (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) →
      (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
        μ.restrict (region e)) →
      ∀ (e : Bool) (Full : Fin 2 → L →L[ℝ] Lp Color 2 ((baseVol e).prod dt))
        (Local : Fin 2 → L →L[ℝ] A0 e),
        (∀ (j : Fin 2) (f : L), ‖Local j f‖ ≤ ‖Full j f‖ ∧ ‖Full j f‖ ≤ ‖f‖) →
        (∀ f : L, ∀ᵐ t : ℝ ∂dt,
          ((fun y => (C e (f t)).fst y) =ᵐ[baseVol e] fun y => Full 0 f (y,t)) ∧
          ((fun y => (C e (f t)).snd y) =ᵐ[baseVol e] fun y => Full 1 f (y,t))) →
        (∀ (j : Fin 2) (f : L), (fun z : Cyl e => Local j f (cyl e z)) =ᵐ[cylVol e]
          fun z => Full j f (z.1,z.2.val)) →
        ∀ (Frame : ∀ q : region e, Z ≃ₗᵢ[ℝ] Color) (Extend : A0 e →ₗᵢ[ℝ] H0),
          (∀ (q : region e) (v : Tensor), Frame q (zeroRead v q.val) =
            AdjointModelIdentification.modelIdentification.val
              (originalActualAdjointEndCoefficient S.bundle e q.val (v q.val 0))) →
          (∀ u : A0 e, (fun q : P => Extend u q) =ᵐ[μ]
            fun q => @dite Z (q ∈ region e) (Classical.propDecidable _)
              (fun hq => (Frame ⟨q,hq⟩).symm (u ⟨q,hq⟩)) (fun _ => 0)) →
          ∃ Rloc : ℕ → Fin 2 → L →L[ℝ] X,
            (∀ (m : ℕ) (j : Fin 2) (f : L),
              (fun q : P => (Rloc m j f).val.ofLp 0 q) =ᵐ[μ]
                fun q => (σ (readTime e q - m))^2 • Extend (Local j (T0 e f)) q) ∧
            (∀ (m : ℕ) (j : Fin 2) (f : L) (k : Fin 3),
              ∀ᵐ q : P ∂μ, q ∉ src e m → (Rloc m j f).val.ofLp k q = 0)) →
    ∃ (endWeight : Bool → M → ℝ) (bodyWeight : M → ℝ),
      (∀ e z, endWeight e (em e z) = χ z.2.val ∧ endWeight (!e) (em e z) = 0 ∧
        bodyWeight (em e z) = Real.cos ((Real.pi / 2) * Real.smoothTransition (z.2.val - 2))) ∧
      (∀ x : M, x ∉ Set.range (em false) ∪ Set.range (em true) →
        bodyWeight x = 1 ∧ ∀ e, endWeight e x = 0) ∧
      ∃ (n : ℕ) (bodyCut : Fin n → P → ℝ)
        (Bbody : Fin n → Y →L[ℝ] X) (Bend : Bool → Y →L[ℝ] X)
        (CutX EX : Fin n → X →L[ℝ] X) (CutY EY : Fin n → Y →L[ℝ] Y)
        (EndX DX : Bool → X →L[ℝ] X) (EndY DY : Bool → Y →L[ℝ] Y),
        (∀ p : P,
          (∑ i, (bodyCut i p)^2) + (endWeight false p.val)^2 + (endWeight true p.val)^2 = 1) ∧
        (∀ i, CutX i - (Bbody i).comp N0 = EX i ∧ CutY i - N0.comp (Bbody i) = EY i ∧
          IsCompactOperator (EX i) ∧ IsCompactOperator (EY i)) ∧
        (∀ e, EndX e - (Bend e).comp N0 = DX e ∧ EndY e - N0.comp (Bend e) = DY e ∧
          IsCompactOperator (DX e) ∧ IsCompactOperator (DY e)) ∧
        (∀ (e : Bool) (a : Core 2) (x : X), x.val = coreJet 2 a →
          ∃ v : Core 2, v.val.val = (fun p : P => (endWeight e p.val)^2 • a.val.val p) ∧
            (EndX e x).val = coreJet 2 v) ∧
        (∀ (e : Bool) (a : Core 0) (y : Y), y.val = coreJet 0 a →
          ∃ v : Core 0, v.val.val = (fun p : P => (endWeight e p.val)^2 • a.val.val p) ∧
            (EndY e y).val = coreJet 0 v) ∧
        let Q := (∑ i : Fin n, Bbody i) + Bend false + Bend true;
        let Qx := ContinuousLinearMap.id ℝ X - Q.comp N0;
        let Qy := ContinuousLinearMap.id ℝ Y - N0.comp Q;
        Qx = (∑ i : Fin n, EX i) + DX false + DX true ∧
        Qy = (∑ i : Fin n, EY i) + DY false + DY true ∧
        IsCompactOperator Qx ∧ IsCompactOperator Qy := by
  classical
  intro K disk ν omega S G P V M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g Aref Dref ad hGeom reducible hReg hFlat ε hε hεSmall W hW
    Adj Tan AdjMap TanMap adjPreferred tanFixed hAdj hTan μ Core Native Jet coreJet
    X Y hX hY N0 hN0 Kb em baseVol Color EndR EndH Modes dt L δ χ
    region readTime hOpen hRegion hTime hTimeMeas p₀ hp₀ hν z₀ H
    b C freq ι TB hI hSelf hClosed hSym hIota hFreq hFinite squared hPhysical hModal
    γ hδ hγ hGap F τ T0 Tt Ttt Tww Bop hSymbols
    Time Cyl timeVol cylVol physVol A0 Z H0 Tensor zeroRead σ Band src hStrip
  have hWeight := (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
    S hGeom reducible hReg).1
  have hBody :=
    OriginalASDPhysicalBodyAndEndSlotsAssembleTheSameNativeParametrix.the_same_actual_body_atlas_and_two_end_defects_supply_the_native_parametrix
      S hGeom reducible hReg ε hε hεSmall W hW hAdj hTan X Y hX hY N0 hN0
  obtain ⟨_Ureg,_hCells,_hEndCond,_hWeightSmooth,_hWeightPos,_lift,_hLift,hAngles⟩ := hBody
  obtain ⟨_hSin,_hCos,_hSinBounds,_hCosBounds,hLow,_hHigh,_hSinSupp,_hDerivSupp,_hDerivComp,
    endWeight,bodyWeight,hWeights⟩ := hAngles
  obtain ⟨_hEndSmooth,_hBodySmooth,_hBodyComp,_hEndBounds,_hBodyBounds,hEndValues,hOutside,
    _hWeightSquares,_hBodySupport,_hEndSupport,_hAxisJets,hFiniteAtlas⟩ := hWeights
  obtain ⟨n,_centers,_plates,bumps,_wides,_sites,_smallQs,_seeds,_hCover,_hAtoms,_hChiSmooth,_hChiSupport,
    hSquares,_hAllLifts,_hAxisCuts,hBodyMaps⟩ := hFiniteAtlas
  obtain ⟨Bbody,CutX,EX,CutY,EY,hBodyDef,_hCoreX,_hCoreY,hGlobal⟩ := hBodyMaps
  let bodyCut (i : Fin n) (p : P) : ℝ :=
    bodyWeight p.val * bumps i p.val / Real.sqrt (∑ j : Fin n, (bumps j p.val)^2)
  run_tac liftM (recordBoundary "SAME_FINITE_PHYSICAL_BODY_ATLAS_AND_ITS_COMPACT_SLOTS")
  obtain ⟨_hχSmooth,_hζSmooth,_hχRange,_hζRange,_hAGLow,_hAGHigh,_hχSupp,_hAGDeriv,_hAGComp,
    endAG,_bodyAG,_hAGEndSmooth,_hAGBodySmooth,_hAGBodyComp,_hAGEndBounds,_hAGBodyBounds,
    hAGValues,hAGOutside,_hAGSquares,_hAGBodySupp,_hAGEndSupp,hAction⟩ :=
    OriginalASDPhysicalEndSquarePartitionActsOnTheSameNativeSobolevJets.the_actual_end_and_body_square_cutoffs_preserve_all_three_native_sobolev_domains
      S hGeom hAdj hTan
  have hEndEq : endAG = endWeight :=
    equal_end_weights em (fun z : UnitS3 × Completion.PositiveTime => χ z.2.val) endAG endWeight
      (fun e z => ⟨(hAGValues e z).1,(hAGValues e z).2.1⟩)
      (fun e z => ⟨(hEndValues e z).1,(hEndValues e z).2.1⟩)
      (fun x hx => (hAGOutside x hx).2) (fun x hx => (hOutside x hx).2)
  obtain ⟨firstX,_bodyX,_CX,_hCX,_hEndBoundX,_hBodyBoundX,_hPartitionX,_hSquareBoundX,
    _hBodySquareBoundX,hCutCoreX⟩ := hAction (2 : Fin 3) X hX
  obtain ⟨firstY,_bodyY,_CY,_hCY,_hEndBoundY,_hBodyBoundY,_hPartitionY,_hSquareBoundY,
    _hBodySquareBoundY,hCutCoreY⟩ := hAction (0 : Fin 3) Y hY
  let EndX (e : Bool) := (firstX e).comp (firstX e)
  let EndY (e : Bool) := (firstY e).comp (firstY e)
  have hCutX (e : Bool) (a : Core 2) (x : X) (hx : x.val = coreJet 2 a) :
      ∃ v : Core 2, v.val.val = (fun p : P => (endWeight e p.val)^2 • a.val.val p) ∧
        (EndX e x).val = coreJet 2 v := by
    obtain ⟨_v₁,v,_hv₁,hv,_hj₁,hj,_hSupp,_hHigh⟩ := (hCutCoreX a x hx).1 e
    refine ⟨v,?_,hj⟩
    rw [hEndEq] at hv
    exact hv
  have hCutY (e : Bool) (a : Core 0) (y : Y) (hy : y.val = coreJet 0 a) :
      ∃ v : Core 0, v.val.val = (fun p : P => (endWeight e p.val)^2 • a.val.val p) ∧
        (EndY e y).val = coreJet 0 v := by
    obtain ⟨_v₁,v,_hv₁,hv,_hj₁,hj,_hSupp,_hHigh⟩ := (hCutCoreY a y hy).1 e
    refine ⟨v,?_,hj⟩
    rw [hEndEq] at hv
    exact hv
  have hEndIn (e : Bool) (p : P) (hp : p ∈ region e) : endWeight e p.val = χ (readTime e p) := by
    obtain ⟨z,hz,ht,rfl⟩ := (hRegion e p).mp hp
    rw [hTime e z hz ht]
    exact (hEndValues e z).1
  have hEndOut (e : Bool) (p : P) (hp : p ∉ region e) : endWeight e p.val = 0 := by
    by_cases he : p.val ∈ range (em e)
    · obtain ⟨z,hz⟩ := he
      have hOff : em e z ∉ range (Completion.surfaceMap disk) := by
        rw [hz]
        exact p.property
      have hsmall : z.2.val ≤ 1 := by
        apply le_of_not_gt
        intro ht
        exact hp ((hRegion e p).mpr ⟨z,hOff,ht,Subtype.ext hz⟩)
      rw [← hz]
      exact (hEndValues e z).1.trans (hLow z.2.val (hsmall.trans (by norm_num))).1
    · by_cases ho : p.val ∈ range (em (!e))
      · obtain ⟨z,hz⟩ := ho
        rw [← hz]
        have hOther := (hEndValues (!e) z).2.1
        simpa only [Bool.not_not] using hOther
      · apply (hOutside p.val ?_).2 e
        cases e
        · exact fun h => h.elim he ho
        · exact fun h => h.elim ho he
  run_tac liftM (recordBoundary "ACTUAL_ORDER_ZERO_AND_TWO_SQUARE_MAPS_SHARE_THE_SAME_END_WEIGHTS")
  let PairH (e : Bool) := WithLp 2 (EndH e × EndH e)
  let incl (e : Bool) (v : Modes) : PairH e :=
    WithLp.toLp 2 (ι e (C e v).fst,ι e (C e v).snd)
  let prGraph (e : Bool) (x y : PairH e) : Prop :=
    (x.fst,y.fst) ∈ (H e).graph ∧ (x.snd,y.snd) ∈ (H e).graph
  have hSteps (e : Bool) (j : ℕ) : ∃ h : PairH e,
      prGraph e (incl e (b j)) h ∧ prGraph e h (incl e (((freq e j : ℂ)^2) • b j)) := by
    have hj := basis_graph_mem b (fun l => (freq e l : ℂ)^2) (TB e) (hModal e) j
    obtain ⟨⟨a,ha,ha'⟩,⟨c,hc,hc'⟩⟩ := (hPhysical e _ _).mp hj
    exact ⟨WithLp.toLp 2 (a,c),⟨ha,hc⟩,⟨ha',hc'⟩⟩
  obtain ⟨cyl,hCyl,hClock,hVol,hSpectral⟩ :=
    OriginalASDRestoredNativeEndHasItsExactClosedScalarOutput.the_same_far_physical_native_return_has_the_literal_normal_graph_load
      S hAdj hTan hWeight hGeom hReg hFlat region readTime hOpen hRegion hTime
  obtain ⟨Frame,hFrame,_Read,Extend,_hNormRead,_hRead,hExtend,_hRoundTrip,_hIndicator,_hAdjoint,hZeroIso⟩ :=
    OriginalASDNativeScalarTargetReadsAndExtendsItsActualEndColors.the_same_original_order_zero_target_has_exact_physical_end_color_restriction_and_return
      S hGeom hAdj hTan region hOpen hRegion
  obtain ⟨E0,hE0,_hBoth⟩ := hZeroIso Y hY
  run_tac liftM (recordBoundary "SAME_NATIVE_CYLINDER_COLOR_FRAME_AND_ORDER_ZERO_ISOMETRY")
  have hOneEnd (e : Bool) : ∃ (Bend : Y →L[ℝ] X) (DX : X →L[ℝ] X) (DY : Y →L[ℝ] Y),
      @Sub.sub (X →L[ℝ] X) ContinuousLinearMap.sub (EndX e) (Bend.comp N0) = DX ∧
      @Sub.sub (Y →L[ℝ] Y) ContinuousLinearMap.sub (EndY e) (N0.comp Bend) = DY ∧
        IsCompactOperator DX ∧ IsCompactOperator DY := by
    have hT0 (f : L) := (hSymbols e f).1
    have hTt (f : L) := (hSymbols e f).2.1
    have hTtt (f : L) := (hSymbols e f).2.2.1
    have hTww (f : L) := (hSymbols e f).2.2.2.1
    have hBop (f : L) := (hSymbols e f).2.2.2.2
    obtain ⟨Full,Local,hNorm,hFull,hLocal,_hGreen⟩ :=
      hSpectral e hν (z₀ e) b freq (C e) (ι e) (hIota e) (hFreq e) (hI e)
        (hClosed e) (hSym e) (hSteps e) (TB e) (hModal e) (hFinite e)
        (T0 e) (Tt e) (Ttt e) (Tww e) (Bop e) hT0 hTt hTtt hTww hBop
    obtain ⟨Rloc,hRloc,hRlocSupp⟩ :=
      hStrip cyl hCyl hClock hVol e Full Local hNorm hFull hLocal
        (Frame e) (Extend e) (hFrame e) (hExtend e)
    run_tac liftM (recordBoundary "ACTUAL_STRIP_RETURNS_ON_THE_SAME_PHYSICAL_COLOR_READS")
    obtain ⟨_Ip,_TimeCut,_D1,_D2,_CutGraph,_Enter,_EntranceGraph,_R,
      _hIpL,_hIpR,_hCut,_hD1,_hD2,_hEnter,_hGraphX,_hGraphY,_hReadR,_hLoadR,
      _hCutT0,_hCutB,_hCT,_hC0,_hC20,Bend,DX,DY,_hBend,_hDX,_hDY,hDX,hDY,hCompX,hCompY⟩ :=
      OriginalASDNativeEndNormalInverseGivesTheTwoActualCompactSlots.the_same_native_scalar_end_has_its_actual_cut_parametrix_and_two_compact_defects
        S hAdj hTan hWeight hGeom hReg hFlat region readTime hOpen hRegion hTime hTimeMeas
        C hI cyl hCyl hClock hVol e hν (z₀ e) b freq (ι e) (hIota e) (hFreq e)
        (hSelf e) (hClosed e) (hSym e) (hSteps e) (TB e) (hPhysical e) (hModal e) (hFinite e)
        (T0 e) (Tt e) (Ttt e) (Tww e) (Bop e) hT0 hTt hTtt hTww hBop
        Full Local hNorm hFull hLocal (Frame e) (Extend e) (hFrame e) (hExtend e)
        X Y hX hY E0 hE0 N0 hN0 γ hδ hγ (hGap e) (p₀ e) (hp₀ e).1 (hp₀ e).2
        endWeight (hEndIn e) (hEndOut e) (EndX e) (EndY e) (hCutX e) (hCutY e)
        Rloc hRloc hRlocSupp
    exact ⟨Bend,DX,DY,hDX,hDY,hCompX,hCompY⟩
  choose Bend DX DY hEnds using hOneEnd
  run_tac liftM (recordBoundary "BOTH_ACTUAL_END_DEFECTS_ON_THE_SAME_ORIGINAL_NATIVE_OPERATOR")
  refine ⟨endWeight,bodyWeight,hEndValues,hOutside,n,bodyCut,Bbody,Bend,CutX,EX,CutY,EY,
    EndX,DX,EndY,DY,hSquares,hBodyDef,hEnds,hCutX,hCutY,?_⟩
  exact hGlobal Bend EndX DX EndY DY hEnds hCutX hCutY

run_cmd recordBoundary "SAME_PHYSICAL_BODY_AND_BOTH_ENDS_SUPPLY_THE_GLOBAL_COMPACT_DEFECTS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAndNativeEndSlotsGlueTheirActualGlobalInverse
