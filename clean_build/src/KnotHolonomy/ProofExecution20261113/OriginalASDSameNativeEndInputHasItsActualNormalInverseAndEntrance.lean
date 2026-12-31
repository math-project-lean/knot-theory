import KnotHolonomy.ProofExecution20261113.OriginalASDRestoredNativeEndHasItsExactClosedScalarOutput
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReadLoadAndTimeJetFeedTheSameEndEntrance
import KnotHolonomy.ProofExecution20261113.OriginalASDEndSpectralColorAndNativeEntranceAreTheSameRead
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndEntranceHasItsExactBufferedNormalGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetReadsAndExtendsItsActualEndColors
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDExactEndParametricesActOnTheirSameClosedTailGraph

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
namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeEndInputHasItsActualNormalInverseAndEntrance

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1347:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_64f5a3b42341_B1347_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private def zeroIndex :
    Fin ASDDomains.coefficientDimension ≃
      CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 0 0 where
  toFun i := (Fin.elim0, i)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv := by
    rintro ⟨v,i⟩
    apply Prod.ext
    · funext j
      exact Fin.elim0 j
    · rfl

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

run_cmd recordBoundary "ZERO_INDEX_AND_MODAL_BASIS_GRAPH_HELPERS"

set_option linter.style.haveILetI false in
theorem the_actual_native_end_inputs_supply_the_same_buffered_graph_with_the_weighted_inverse :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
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
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let Δ := scalarNativeDeltaCore S.bundle J g Aref Dref;
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore S.bundle J S.atlas g S.measure Aref Dref 0 2;
  let Adj := ASDAdjoint.Fiber S.bundle;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  S.EndWeightConditions (fun e : Bool => e = false) →
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) → S.BoundaryIsFlat →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let physVol := fun e : Bool => Measure.comap (fun q : ↥(region e) => (q.val : P)) (S.measure : Measure P);
      (∀ e, Measurable (readTime e)) →
      let V := lp (fun _ : ℕ => ℂ) 2;
      let EndRf := fun e : Bool => Lp Color 2 (baseVol e);
      ∀ (readScalar : ∀ e, V ≃ₗᵢ[ℝ] WithLp 2 (EndRf e × EndRf e)),
        (∀ e v, readScalar e ((Complex.I : ℂ) • v) =
          WithLp.toLp 2 (-(readScalar e v).snd,(readScalar e v).fst)) →
      ∀ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) →
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) →
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) →
        ∀ (e : Bool) (hν : 0 < (ν : ℝ)) (z₀ : Circle),
          let Kb := ASDGeometry.endKnot (K := K) e;
          let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
          let μ := patchedConeMeasure Kb (ν : ℝ);
          let EndR := Lp Color 2 μ;
          let EndH := FixedCone.H Kb (ν : ℝ);
          let A := (S.boundary e).val;
          let hA := (S.boundary e).property.1;
          let hreg := (S.boundary e).property.2;
          let T := FixedCone.minimalHessian Kb hν z₀ A hA hreg;
          let dt := (volume : Measure ℝ);
          let L := Lp V 2 dt;
          ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
            (ι : EndR →ₗᵢ[ℝ] EndH),
            let C := readScalar e;
            (∀ f : EndR, (fun y : B => ι f y) =ᵐ[μ] fun y => FixedCone.zeroFormInclusion (f y)) →
            (∀ j : ℕ, 0 ≤ freq e j) →
            T.adjoint = T →
            IsClosed (T.graph : Set (EndH × EndH)) →
            (∀ x a y z : EndH, (x,a) ∈ T.graph → (y,z) ∈ T.graph →
              inner ℝ a y = inner ℝ x z) →
            let W := WithLp 2 (EndH × EndH);
            let includePair : V → W := fun v => WithLp.toLp 2 (ι (C v).fst, ι (C v).snd);
            let pairGraph : W → W → Prop := fun x y =>
              (x.fst,y.fst) ∈ T.graph ∧ (x.snd,y.snd) ∈ T.graph;
            (∀ j : ℕ, ∃ h : W, pairGraph (includePair (b j)) h ∧
              pairGraph h (includePair (((freq e j : ℂ)^2) • b j))) →
            let squared := fun (x y : EndR) =>
              ∃ h : EndH, (ι x,h) ∈ T.graph ∧ (h,ι y) ∈ T.graph;
            ∀ (TB : V →ₗ.[ℂ] V),
              (∀ x y : V, (x,y) ∈ TB.graph ↔
                squared (C x).fst (C y).fst ∧ squared (C x).snd (C y).snd) →
              (∀ x y : V, (x,y) ∈ TB.graph ↔
                ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
              (∀ R : ℝ, Set.Finite {j : ℕ | freq e j ≤ R}) →
              let F := scalarFourierModes b;
              let q := normalWeight freq e;
              let τ := normalTimeFrequency;
              let ang := fun a : ℝ × ℕ => freq e a.2;
              let δ := S.delta false;
              ∀ (T0 Tt Ttt Tww Bop : L →L[ℂ] L),
                (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (q a : ℂ)⁻¹ * F f a) →
                (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) →
                (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) →
                (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
                  fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) →
                (∀ f : L, (fun a => F (Bop f) a) =ᵐ[ScalarModeMeasure]
                  fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
                ∀ (Full : Fin 2 → L →L[ℝ] Lp Color 2 (μ.prod dt))
                  (Local : Fin 2 → L →L[ℝ] Lp Color 2 (physVol e)),
                  (∀ (j : Fin 2) (f : L), ‖Local j f‖ ≤ ‖Full j f‖ ∧ ‖Full j f‖ ≤ ‖f‖) →
                  (∀ f : L, ∀ᵐ t : ℝ ∂dt,
                    ((fun y : B => (C (f t)).fst y) =ᵐ[μ] fun y => Full 0 f (y,t)) ∧
                    ((fun y : B => (C (f t)).snd y) =ᵐ[μ] fun y => Full 1 f (y,t))) →
                  (∀ (j : Fin 2) (f : L),
                    (fun z : Cyl e => Local j f (cyl e z)) =ᵐ[cylVol e]
                      fun z => Full j f (z.1,z.2.val)) →
                   let μp := S.measure;
                   let Cores := fun k => ASDDomains.OrbifoldCore S.bundle J S.atlas g μp Aref Dref 0 k;
                   let Native := fun k => ASDDomains.SobolevJetSet S.bundle J S.atlas g μp Aref Dref 0 k;
                   let Jet := fun k => ASDDomains.JetSpace μp 0 k;
                   let coreJet := fun k (v : Cores k) =>
                     ASDDomains.jetMap S.bundle J S.atlas g μp Aref Dref 0 k v;
                   let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
                   let Z := CovariantSobolev.JetValue (n := 4)
                     (r := ASDDomains.coefficientDimension) 0 0;
                   let zeroRead := fun (v : Tensor) (q : P) =>
                     CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0)
                       ad g q ASDDomains.coefficientBasis (v q);
                   let H0 := Lp Z 2 μp;
                   let A0 := Lp Color 2 (physVol e);
                   ∀ (ColorFrame : ∀ q : region e, Z ≃ₗᵢ[ℝ] Color) (Extend : A0 →ₗᵢ[ℝ] H0),
                     (∀ (q : region e) (v : Tensor),
                       ColorFrame q (zeroRead v q.val) =
                         idColor (originalActualAdjointEndCoefficient S.bundle e q.val (v q.val 0))) →
                     (∀ u : A0, (fun q : P => Extend u q) =ᵐ[μp]
                       fun q => @dite Z (q ∈ region e) (Classical.propDecidable _)
                         (fun hq => (ColorFrame ⟨q,hq⟩).symm (u ⟨q,hq⟩)) (fun _ => 0)) →
                   ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
                     (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
                   ∀ (E0 : Y ≃ₗᵢ[ℝ] H0), (∀ y : Y, E0 y = y.val.ofLp 0) →
                   ∀ (N0 : X →L[ℝ] Y),
                     (∀ v : Cores 2, ∃ z : Cores 0,
                        z.val.val = (fun p => (φ p)⁻¹ • Δ (fun q => φ q • v.val.val q) p) ∧
                        ∀ x : X, x.val = coreJet 2 v → (N0 x).val = coreJet 0 z) →
                   ∀ (γ : ℝ), 0 < δ → δ < γ →
                     (∀ j : ℕ, γ ≤ freq e j ∨ e = false ∧ freq e j = 0) →
                   ∀ (fallback : Completion.PositiveTime), 1 < fallback.val →
                   letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V;
                   let dtTail := dt.restrict timeSet;
                   let Tail := Lp V 2 dtTail;
                   let Pair := WithLp 2 (A0 × A0);
                   let χ := fun t : ℝ => Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2));
                   let cap := fun t : ℝ => Real.smoothTransition (2 * (t - 5 / 4));
                   let κ := normalShift δ e;
                   let Bo := Tww - Ttt + ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T0;
                   let Value := Extend.toContinuousLinearMap.comp (Local 0);
                   ∃ (ReadColor : H0 →L[ℝ] A0) (Into : Pair ≃ₗᵢ[ℝ] Tail)
                     (ZeroExt : Tail →ₗᵢ[ℂ] L) (Enter : H0 →L[ℝ] L),
                     (∀ h : H0, (fun q : region e => ReadColor h q) =ᵐ[physVol e]
                       fun q => ColorFrame q (h q.val)) ∧
                     (∀ a : Pair, ∀ᵐ (t : Time) ∂timeVol, ∀ᵐ (y : B) ∂baseVol e,
                       let xy := WithLp.ofLp (C ((Into a) t.val));
                       xy.1 y = a.fst (cyl e (y,t)) ∧ xy.2 y = a.snd (cyl e (y,t))) ∧
                     (∀ a : Tail, (fun t : ℝ => ZeroExt a t) =ᵐ[dt]
                       timeSet.indicator (fun t => a t)) ∧
                     (∀ h : H0, Enter h = ZeroExt (Into (WithLp.toLp 2 (ReadColor h,0)))) ∧
                     (∀ h : H0, (fun q : P => Value (Enter h) q) =ᵐ[μp]
                       (region e).indicator (fun q => h q)) ∧
                     ∃ (Ip Im TimeCut : L →L[ℂ] L) (EntranceGraph : X →L[ℝ] L)
                       (ReadTime : X →L[ℝ] Tail),
                       Ip.comp Bop = ContinuousLinearMap.id ℂ L ∧
                       Bop.comp Ip = ContinuousLinearMap.id ℂ L ∧
                       Im.comp Bo = ContinuousLinearMap.id ℂ L ∧
                       Bo.comp Im = ContinuousLinearMap.id ℂ L ∧ Ip.adjoint = Im ∧
                       (∀ f : L, (fun t : ℝ => TimeCut f t) =ᵐ[dt] fun t => (χ t : ℂ) • f t) ∧
                       (∀ f : L, (fun q : P => Value (TimeCut f) q) =ᵐ[μp]
                         fun q => χ (readTime e q) • Value f q) ∧
                       (∀ x : X, (fun t : ℝ => T0 (EntranceGraph x) t) =ᵐ[dt]
                         timeSet.indicator (fun t =>
                           (cap t : ℂ) • Into (WithLp.toLp 2 (ReadColor (x.val.ofLp 0),0)) t)) ∧
                       (∀ x : X, (fun t : ℝ => Bop (EntranceGraph x) t) =ᵐ[dt]
                         timeSet.indicator (fun t =>
                           (cap t : ℂ) • Into (WithLp.toLp 2 (ReadColor (E0 (N0 x)),0)) t -
                           (2 * deriv cap t : ℝ) • ReadTime x t -
                           (deriv (deriv cap) t + 2 * κ * deriv cap t : ℝ) •
                             Into (WithLp.toLp 2 (ReadColor (x.val.ofLp 0),0)) t)) ∧
                       (∀ x : X, TimeCut (T0 (EntranceGraph x)) = TimeCut (Enter (x.val.ofLp 0))) ∧
                       ∀ x : X, TimeCut (Bop (EntranceGraph x)) = TimeCut (Enter (E0 (N0 x))) := by
  classical
  intro K disk ν omega S G P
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
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap Color idColor J g Aref Dref Δ φ Core
    Adj ad Tan AdjMap TanMap hAdj hTan _hWeight hGeom hReg hFlat region readTime hOpen hRegion hTime
    physVol hTimeMeas V EndRf readScalar hI cyl hPoint hClock hVol
  intro e hν z₀ Kb B μ EndR EndH A hA hreg T dt L
  intro b freq ι C hι hFreq hSelf hClosed hSym W includePair pairGraph hModes
    squared TB hReduction hTB hFinite F q τ ang δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
  intro Full Local hNorm hFull hLocal μp Cores Native Jet coreJet Tensor Z zeroRead H0 A0
    ColorFrame Extend hFrame hExtend X Y hX hY E0 hE0 N0 hN0 γ hδ hγ hGap fallback hFallback
  letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  intro dtTail Tail Pair χ cap κ Bo Value
  let Sob (k : ℕ) := ASDDomains.Sobolev S.bundle J S.atlas g μp Aref Dref 0 k
  let ofCore (k : ℕ) (a : Cores k) : Sob k :=
    ASDDomains.ofCore S.bundle J S.atlas g μp Aref Dref 0 k a
  let encX : X ≃ₜ Sob 2 := Homeomorph.setCongr hX
  let encY : Y ≃ₜ Sob 0 := Homeomorph.setCongr hY
  have hEncX (x : X) : (encX x).val = x.val := rfl
  have hEncY (y : Y) : (encY y).val = y.val := rfl
  have hWeightLift := OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
    S hGeom (fun e => e = false) hReg
  have hLift (s : Completion.Surface disk) : ∃ f : Model 4 → ℝ,
      ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart,
        f z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      (∀ (k : ℤ) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart →
        f (ASDAdjoint.deckCoordinates ν k z) = f z) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart, 0 < f z) := by
    obtain ⟨f,hSmooth,hRead,hDeck,hPos,_⟩ := hWeightLift.2.2.2 s
    exact ⟨f,hSmooth,hRead,hDeck,hPos⟩
  have hNative := OriginalASDNativeReadLoadAndTimeJetFeedTheSameEndEntrance.the_same_completed_native_scalar_has_its_three_bounded_physical_end_reads
    S hGeom hFlat hWeightLift.1 hTan hLift region readTime hOpen hRegion hTime hTimeMeas
    hAdj X Y hX hY encX encY hEncX hEncY V readScalar hI b freq
  obtain ⟨Ng,_hNg,cylg,hPointg,_hClockg,_hVolg,Ug,ZeroExt,_hComplex,hSliceg,hZero,hUnique,
    Frameg,hFrameg,Readg,_hReadgBound,hReadg,hWeak⟩ := hNative
  have hNgEq : Ng = N0 := by
    symm
    apply hUnique N0
    intro a
    obtain ⟨v,hv,hGraph⟩ := hN0 a
    refine ⟨v,hv,?_⟩
    apply Subtype.ext
    exact hGraph (encX.symm (ofCore 2 a)) rfl
  let Into : Pair ≃ₗᵢ[ℝ] Tail := Ug e
  let ReadColor : H0 →L[ℝ] A0 := Readg e
  have hCylEq : cylg e = cyl e := by
    apply Homeomorph.ext
    intro p
    exact Subtype.ext (Subtype.ext ((hPointg e p).trans (hPoint e p).symm))
  have hInto (a : Pair) : ∀ᵐ (t : Time) ∂timeVol, ∀ᵐ (y : B) ∂baseVol e,
      let xy := WithLp.ofLp (C ((Into a) t.val));
      xy.1 y = a.fst (cyl e (y,t)) ∧ xy.2 y = a.snd (cyl e (y,t)) := by
    rw [← hCylEq]
    exact hSliceg e a
  run_tac liftM (recordBoundary "IDENTICAL_NATIVE_N0_AND_PHYSICAL_CYLINDER")
  let rank := ASDDomains.coefficientDimension
  let bCFC := ASDDomains.coefficientBasis
  let Q : EuclideanSpace ℝ (Fin rank) ≃ₗᵢ[ℝ] Z :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ zeroIndex
  let modelRead := originalModelCFCCoefficientEquiv rank bCFC
  let fiberRead (p : P) : Adj p →ₗᵢ[ℝ] Z :=
    Q.toLinearIsometry.comp (CFCMetricReadout.originalFiberIsometry ad p bCFC)
  have hFiberRead (p : P) (x : Adj p) :
      fiberRead p x = Q (modelRead (CovariantSobolev.fiberCoordinates ad p x)) := by
    change Q (CFCMetricReadout.originalFiberIsometry ad p bCFC x) = _
    rw [original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC S.bundle J rank bCFC p x]
  have hFiberSurj (p : P) : Function.Surjective (fiberRead p) := by
    intro z
    obtain ⟨c,hc⟩ := Q.surjective z
    obtain ⟨m,hm⟩ := modelRead.surjective c
    obtain ⟨x,hx⟩ := (CovariantSobolev.fiberCoordinates ad (V := Adj) p).surjective m
    exact ⟨x,by rw [hFiberRead,hx,hm,hc]⟩
  let fiberIso (p : P) : Adj p ≃ₗᵢ[ℝ] Z :=
    LinearIsometryEquiv.ofSurjective (fiberRead p) (hFiberSurj p)
  have hRankZero (p : P) (v : Tensor) : fiberIso p (v p 0) = zeroRead v p := by
    apply PiLp.ext
    intro i
    change CovariantSobolev.metricFiberCoefficient ad bCFC p (v p 0) i.2 =
      CovariantSobolev.metricFiberCoefficient ad bCFC p
        (v p (fun j => CovariantSobolev.metricFrame g p (i.1 j))) i.2
    congr 2
    funext j
    exact Fin.elim0 j
  have hReadSurj (p : P) : Function.Surjective (fun v : Tensor => zeroRead v p) := by
    intro z
    let v : Tensor := fun q => ContinuousMultilinearMap.constOfIsEmpty ℝ
      (fun _ : Fin 0 => Tan q) ((fiberIso q).symm z)
    refine ⟨v,?_⟩
    change zeroRead v p = z
    rw [← hRankZero p v]
    exact (fiberIso p).apply_symm_apply z
  have hFrameEq (p : region e) : Frameg e p = ColorFrame p := by
    apply LinearIsometryEquiv.ext
    intro z
    obtain ⟨v,rfl⟩ := hReadSurj p.val z
    exact (hFrameg e p v).trans (hFrame p v).symm
  have hRead (h : H0) : (fun p : region e => ReadColor h p) =ᵐ[physVol e]
      fun p => ColorFrame p (h p.val) :=
    (hReadg e h).trans (ae_of_all _ fun p => congrArg (fun f => f (h p.val)) (hFrameEq p))
  have hBasis : ∀ j, (b j, ((freq e j : ℂ)^2) • b j) ∈ TB.graph :=
    basis_graph_mem b (fun j => (freq e j : ℂ)^2) TB hTB
  obtain ⟨Read,ReadTime,Load,hReadX,hLoadX,_hTimeBound,hWeakTime,hWeakLoad⟩ :=
    hWeak e hν z₀ fallback hFallback hSelf ι hι TB hReduction hBasis
  have hReadSame (x : X) :
      Read x = Into (WithLp.toLp 2 (ReadColor (x.val.ofLp 0),0)) := hReadX x
  have hLoadSame (x : X) :
      Load x = Into (WithLp.toLp 2 (ReadColor (E0 (N0 x)),0)) := by
    rw [hE0,hLoadX,hNgEq]
  run_tac liftM (recordBoundary "SAME_RANK_ZERO_FRAME_ON_ALL_FIBERS_AND_NATIVE_WEAK_READS")
  let addZero : A0 →L[ℝ] Pair :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ A0 A0).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ A0).prod (0 : A0 →L[ℝ] A0))
  let Enter : H0 →L[ℝ] L := (ZeroExt.toContinuousLinearMap.restrictScalars ℝ).comp
    (Into.toLinearIsometry.toContinuousLinearMap.comp (addZero.comp ReadColor))
  have hEnter (h : H0) : Enter h = ZeroExt (Into (WithLp.toLp 2 (ReadColor h,0))) := rfl
  obtain ⟨_Restrict,_hRestrictNorm,_hRestrictRead,_hOnTail,_hLocalRead,hValue,hTimeValue⟩ :=
    OriginalASDEndSpectralColorAndNativeEntranceAreTheSameRead.the_same_end_entrance_colors_and_zero_extension_intertwine_actual_time_multiplication
      S hGeom hFlat hWeightLift.1 hTan hLift region readTime hOpen hRegion hTime hTimeMeas
      e (cyl e) (hPoint e) (hClock e) (hVol e) V C Into ZeroExt hInto hZero
      Full Local hFull hLocal ColorFrame ReadColor Extend hRead hExtend
  have hValueSame (h : H0) : (fun p : P => Value (Enter h) p) =ᵐ[μp]
      (region e).indicator (fun p => h p) := hValue h
  refine ⟨ReadColor,Into,ZeroExt,Enter,hRead,hInto,hZero,hEnter,hValueSame,?_⟩
  run_tac liftM (recordBoundary "SAME_NATIVE_ENTER_AND_PHYSICAL_VALUE")
  have hParametrix :=
    OriginalASDExactEndParametricesActOnTheirSameClosedTailGraph.the_same_two_ended_parametrices_have_both_defects_on_the_closed_tail_graph.{0, 0}
      V b freq e TB hTB hFreq hFinite δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop γ hδ hγ hGap
  obtain ⟨Cb,_hCb,hSymbol,Ip,Im,hIP,hPI,hIM,hMI,hAdjoint,
    _hIpBound,_hImBound,_hIpModes,_hImModes,_hRpModes,_hRmModes,_hRpAdj,_hRpBound,_hRmBound,
    _M,_hM,_hMCompact,_hSandwich,_hLimit,hTailOps⟩ := hParametrix
  obtain ⟨_readTail,TimeCut,_hReadTail,_hReadBack,_hReadTime,_hZeroTime,_hJNorm,_hReadNorm,
    _hCutAdj,_hCutNorm,hCut,_hRemaining⟩ := hTailOps ZeroExt hZero
  have hSymbolNZ (a : ℝ × ℕ) : normalSymbol δ freq e a ≠ 0 := by
    intro ha
    have hl := (hSymbol a).1
    change q a ≤ Cb * ‖normalSymbol δ freq e a‖ at hl
    rw [ha,norm_zero,mul_zero] at hl
    exact (not_le.mpr (normalWeight_pos freq e a)) hl
  run_tac liftM (recordBoundary "ACTUAL_TWO_SIDED_WEIGHTED_INVERSES_AND_SINE_CUT")
  obtain ⟨EntranceGraph,hTRead,hBRead,hTCut,hBCut⟩ :=
    OriginalASDNativeEndEntranceHasItsExactBufferedNormalGraph.the_same_end_input_and_output_enter_one_bounded_normal_graph_before_the_far_cutoff
      V b freq e TB hTB hFreq hFinite δ T0 Tt Ttt Tww Bop hT0 hTt hTtt hTww hBop
      ZeroExt hZero TimeCut Ip hCut hPI hSymbolNZ X Read ReadTime Load hWeakTime hWeakLoad
  refine ⟨Ip,Im,TimeCut,EntranceGraph,ReadTime,hIP,hPI,hIM,hMI,hAdjoint,hCut,?_,?_,?_,?_,?_⟩
  · intro f
    exact (hTimeValue χ TimeCut hCut).2.1 0 f
  · intro x
    rw [← hReadSame x]
    exact hTRead x
  · intro x
    rw [← hReadSame x,← hLoadSame x]
    exact hBRead x
  · intro x
    rw [hEnter,← hReadSame x]
    exact hTCut x
  · intro x
    rw [hEnter,← hLoadSame x]
    exact hBCut x

run_cmd recordBoundary "SAME_BUFFERED_GRAPH_AND_EXACT_NATIVE_LOAD_WITH_TWO_SIDED_INVERSE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeEndInputHasItsActualNormalInverseAndEntrance
