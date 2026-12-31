import KnotHolonomy.ProofExecution20261113.OriginalBothReducibleEndsHaveTheSameCompactScalarPerturbation
import KnotHolonomy.ProofExecution20261113.OriginalASDAxisSeedRestrictsWithTheSamePhysicalOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDActualArbitraryAxisCenterHasItsUniformHighWindow
import KnotHolonomy.ProofExecution20261113.OriginalASDActualShiftedAxisSeedsGiveItsUniformHighInputs
import KnotHolonomy.ProofExecution20261113.OriginalASDActualAxisProfilesSupplyTheFiniteNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeEndLowWeakPairHasTheCoverH2Start
import KnotHolonomy.ProofExecution20261113.OriginalASDAxisMovedScalarReturnsItsSameSupportedNativePiece
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped InnerProductSpace _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 560000
set_option maxHeartbeats 26000000

open KnotHolonomy.ProofExecution20261113
set_option backward.isDefEq.respectTransparency false

local instance (priority := high) lowAxisBorel115
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasItsActualLowAxisH2
universe u
open private original_zero_readout_surjective from KnotHolonomy.ProofExecution20261113.OriginalASDActualArbitraryAxisCenterHasItsUniformHighWindow
open private closed_radius_le slot_energy_mono pair_slot_bound from KnotHolonomy.ProofExecution20261113.OriginalASDActualShiftedAxisSeedsGiveItsUniformHighInputs
open private inversePreservesRestrictedMeasure compactTimeBandInsideLiteralStrip from KnotHolonomy.ProofExecution20261113.OriginalASDActualAxisProfilesSupplyTheFiniteNativeReturn
open private exists_compact_plateau_in_open smooth_scalar_smul_fun from KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart
open private jetAt_add from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

theorem the_same_low_reference_test_controls_the_actual_translated_axis_second_jet :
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
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  0 < ν →
  let reducible : Bool → Prop := fun _ => True;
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
      let V := Model 4;
      let M := Completion.Ambient disk;
      let k := 2;
      let Z := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0;
      let b := ASDDomains.coefficientBasis;
      let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
      let lith : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
      let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      let δ := fun (i : Fin 4) (v : V → F) x => fderiv ℝ v x (dir i);
      let vol := (volume : Measure V);
      let H := SU2HilbertTrace.HilbertSU2;
      let I := AdjointModelIdentification.modelIdentification.val;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let native0 := fun (T : Tensor) (q : P) =>
        CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g q b (T q);
      let Jet := ASDDomains.JetSpace μ 0;
      let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0;
      let Core2 := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
      let jet2 := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
      let Δref := scalarNativeDeltaCore E J g Aref Dref;
      let AdjTest := fun (v : Tensor) (q : P) => S.weight q • Δref (fun p => (S.weight p)⁻¹ • v p) q;
      let Test := fun (K : Set P) (v : Tensor) =>
        CovariantSobolev.SmoothTensor ad v ∧
        ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ K ∧ ∀ q : P, q ∉ Kc → v q = 0;
      let φ := S.weight;
  ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
    (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core2) (x : X), x.val = jet2 a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • native0 (Δ (fun p => φ p • a.val.val p)) q) →
  let JY : Y →L[ℝ] Lp Z 2 μ := originalJetComponent μ Y.subtypeL (0 : Fin 1);
  ∀ q₀ : P, ∃ Nref Kc : X →L[ℝ] Lp Z 2 μ, JY.comp L = Nref + Kc ∧ IsCompactOperator Kc ∧
    (∀ (a : Core2) (x : X), x.val = jet2 a → ∀ᵐ q : P ∂μ,
      Nref x q = (φ q)⁻¹ • native0 (Δref (fun p => φ p • a.val.val p)) q) ∧
          (∀ (K : Set P), IsOpen K → ∀ (v : Tensor), Test K v →
            ∀ (u : Core2) (x : X), x.val = jet2 u →
              (∫ q : P, inner ℝ (x.val.ofLp 0 q) (native0 (AdjTest v) q) ∂(μ.restrict K)) =
              ∫ q : P, inner ℝ (Nref x q) (native0 v q) ∂(μ.restrict K)) ∧
            let cyl := UnitS3 × Completion.PositiveTime;
            let em := endMap;
            let off := fun e (z : cyl) => em e z ∉ Set.range (Completion.surfaceMap disk);
            let r := readTime;
            let Am := fun e m => em e '' {z : cyl | z.2.val ∈ Icc ((3/2 : ℝ)+m) (3+m)};
            let strip := fun e m => {q : P | q ∈ region e ∧ r e q ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)};
            let small := fun e m => {q : P | q ∈ region e ∧ r e q ∈ Ioo ((23/16 : ℝ)+m) (49/16+m)};
            let tail := fun e m => {q : P | q ∈ region e ∧ 1+(m : ℝ) < r e q};
            let mode := fun m : ℕ => if m = 0 then (0 : Fin 3) else if m = 1 then 1 else 2;
            let Energy := fun (e : Bool) (m : ℕ) (x : X) =>
              (∫ q in strip e m, ‖x.val.ofLp 0 q‖^2 ∂μ) +
              (∫ q in strip e m, ‖Nref x q‖^2 ∂μ);
            let SmoothLift := fun (χ : M → ℝ) =>
              ∀ s : Completion.Surface disk,
                let C := S.atlas.charts s;
                let U := ASDGeometry.uniformizingSource S.completion ν C.chart;
                let Φ := ASDGeometry.uniformizingMap S.completion ν C.chart;
                ContDiffOn ℝ ∞ (χ ∘ Φ) U ∧
                  ∀ a : ℤ, Set.EqOn ((χ ∘ Φ) ∘ ASDAdjoint.deckCoordinates ν a) (χ ∘ Φ) U;
            let ShiftData := fun (f : Bool → ℕ → OpenPartialHomeomorph P P) =>
              ∀ e m, (f e m).source = region e ∧ (f e m).target = tail e m ∧
                ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m) (f e m).source ∧
                ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m).symm (f e m).target ∧
                (∀ q ∈ region e, r e (f e m q) = r e q + m) ∧
                (∀ q ∈ region e, ∀ v w : TangentSpace (𝓡 4) q,
                  g.tensor q v w = g.tensor (f e m q)
                    (mfderiv (𝓡 4) (𝓡 4) (f e m) q v) (mfderiv (𝓡 4) (𝓡 4) (f e m) q w)) ∧
                (∀ (z : cyl) (ht : 1 < z.2.val) (hz : off e z),
                  let hShift : 0 ≤ (m : ℝ) := Nat.cast_nonneg m;
                  f e m (ASDGeometry.endPoint S.completion e z hz) =
                    ASDGeometry.endPoint S.completion e (originalCylinderTimeShift (m : ℝ) hShift z)
                      (original_actual_end_time_shift_preserves_complement S.completion e z hz (m : ℝ) hShift)) ∧
                let push : P → P := by classical exact (region e).piecewise (f e m) id;
                MeasurePreserving push (μ.restrict (region e)) (μ.restrict (tail e m));
            ∀ Ω : Bool → Set M,
              (∀ e, IsOpen (Ω e)) →
              (∀ (e : Bool) (q : P), q.val ∈ Ω e → q ∈ region e ∧ r e q ∈ Ioo (23/16 : ℝ) (49/16)) →
              (∀ e, ∃ z : cyl, off e z) →
              ∃ rAxis : Bool → Completion.Surface disk → ℝ,
                (∀ e s, Completion.surfaceMap disk s ∈ Ω e → 0 < rAxis e s) ∧
          let AxisWindow := fun (e : Bool) (W : Set M) =>
            ∃ (s : Completion.Surface disk) (r : ℝ), Completion.surfaceMap disk s ∈ Ω e ∧
              0 < r ∧ r < rAxis e s ∧
              let C := S.atlas.charts s;
              let U := ASDGeometry.uniformizingSource G ν C.chart;
              let Φ := ASDGeometry.uniformizingMap G ν C.chart;
              let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
              let shell := Metric.closedBall x₀ r;
              let ball := Metric.ball x₀ r;
              x₀ ∈ U ∧ Φ x₀ = Completion.surfaceMap disk s ∧
              (∀ j : ℤ, ASDAdjoint.deckCoordinates ν j x₀ = x₀) ∧
              shell ⊆ U ∧ W = Φ '' ball ∧ IsCompact (Φ '' shell) ∧ Φ '' shell ⊆ Ω e ∧
              (∀ z ∈ U, Φ z ∈ Φ '' ball ↔ z ∈ ball) ∧
              (∀ z ∈ U, Φ z ∈ Φ '' shell ↔ z ∈ shell) ∧
              ∀ (f : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f ⊆ W →
                SmoothLift f →
                ∃ χ : V → ℝ,
                  ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ shell ∧
                  (∀ z ∈ U, χ z = f (Φ z)) ∧
                  (∀ z ∉ U, χ z = 0) ∧
                  (∀ (j : ℤ) (z : V), χ (ASDAdjoint.deckCoordinates ν j z) = χ z);
          let LocalReturn := fun (e : Bool) (W : Set M) =>
            ∀ β : Fin 3 → M → ℝ,
              (∀ j, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (β j) ∧ HasCompactSupport (β j) ∧
                tsupport (β j) ⊆ W ∧ tsupport (β j) ⊆ Am e 0 ∧ SmoothLift (β j) ∧
                (∀ q : M, 0 ≤ β j q ∧ β j q ≤ 1)) →
              ∃ D > (0 : ℝ),
                ∀ (f : Bool → ℕ → OpenPartialHomeomorph P P), ShiftData f →
                  ∀ m : ℕ,
                    let γ : P → ℝ := by classical exact (tail e m).piecewise (fun q => β (mode m) ((f e m).symm q).val) 0;
                    (∀ q ∈ region e, γ (f e m q) = β (mode m) q.val) ∧
                    ∀ (u : Core2) (x : X), x.val = jet2 u →
                      ∃ patch : X,
                        ((fun q : P => patch.val.ofLp 0 q) =ᵐ[μ] fun q => γ q • x.val.ofLp 0 q) ∧
                        (∀ (j : Fin (k+1)), ∀ᵐ q ∂μ,
                          q ∉ strip e m → patch.val.ofLp j q = 0) ∧
                        ‖patch‖^2 ≤ D * Energy e m x;
          ∀ e W, IsOpen W → closure W ⊆ Ω e → AxisWindow e W → LocalReturn e W
:= by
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
  intro E J g Aref Dref μ ad endMap hGeom hν reducible hRegular
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    region readTime hRegionOpen hRegion hTime V M k Z b F lith dir δ vol H I Tensor
    native0 Jet Native Core2 jet2 Δref AdjTest Test φ X Y hX hY zeroY β A DA aH hAW Δ L hL JY q₀
  have hAdj (a : P) := (hFrames a).1
  have hTan (a : P) := (hFrames a).2.2.2
  obtain ⟨Nref,Kc,hDecomp,hCompact,hReadR⟩ :=
    OriginalBothReducibleEndsHaveTheSameCompactScalarPerturbation.the_actual_two_reducible_end_operator_differs_compactly_from_the_same_reference
      S hGeom hTan hRegular X Y hX hY β DA aH hAW L hL
  have hW : S.EndWeightConditions reducible :=
    (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom reducible hRegular).1
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hφinv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (φ q)⁻¹) :=
    hφ.inv₀ fun q => (hW.1.2.1 q).1.ne'
  let jet := fun (V : Tensor) (k : ℕ) => CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) V k
  let zero := fun (V : Tensor) => jet V 0
  have hz (V : Tensor) (p : P) : zero V p = native0 V p := by
    change CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) V 0 p = _
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref V]
    apply PiLp.ext
    intro i
    exact one_mul _
  have hcmp (V U : Tensor) (p : P) : inner ℝ (native0 V p) (native0 U p) = inner ℝ (V p 0) (U p 0) := by
    rw [← hz V,← hz U]
    change inner ℝ (CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) V 0 p)
      (CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) U 0 p) = _
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref,
      original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref]
    exact scalarPhysicalCoefficient_inner (V := AdjV) (F := ad) g b V U p
  have hIter (A : Set P) (hA : IsClosed A) (V : ASDAdjoint.CovariantTensor E 0) (hV : ∀ q : P, q ∉ A → V q = 0) :
      ∀ k (W : Fin (CovariantSobolev.tensorRank 0 k) → CovariantSobolev.VectorField (n := 4) (M := P))
        (q : P), q ∉ A → CovariantSobolev.iteratedCovariantJet ad g Dref.val V k W q = 0 := by
    intro k
    induction k with
    | zero =>
      intro W q hq
      change V q (fun i => W i q) = 0
      rw [hV q hq]
      rfl
    | succ k ih =>
      intro W q hq
      let tail : Fin (CovariantSobolev.tensorRank 0 k) → CovariantSobolev.VectorField (n := 4) (M := P) :=
        fun i => W i.succ
      let head : CovariantSobolev.VectorField (n := 4) (M := P) :=
        W (0 : Fin (CovariantSobolev.tensorRank 0 k + 1))
      let F := CovariantSobolev.iteratedCovariantJet ad g Dref.val V k tail
      have hGerm : ∀ᶠ y in 𝓝 q, F y = 0 := by
        filter_upwards [hA.isOpen_compl.mem_nhds hq] with y hy
        exact ih tail y hy
      have h0 : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
          (fun y : P => (⟨y,0⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
        Bundle.mdifferentiableAt_zeroSection (IB := 𝓡 4) (F := ASDAdjoint.AdjointModel)
          ℝ (ASDAdjoint.Fiber E)
      have hF : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
          (fun y : P => (⟨y,F y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
        h0.congr_of_eventuallyEq (hGerm.mono fun y hy =>
          congrArg (fun a => (⟨y,a⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) hy)
      have hcov := Dref.val.isCovariantDerivativeOnUniv
      have hD : Dref.val F q = Dref.val 0 q :=
        hcov.congr_of_eventuallyEq hF h0 Filter.univ_mem hGerm
      have hD0 : Dref.val 0 q = 0 := hcov.zero (x := q)
      have hs : (∑ i : Fin (CovariantSobolev.tensorRank 0 k),
          CovariantSobolev.iteratedCovariantJet ad g Dref.val V k
            (Function.update tail i (CovariantSobolev.leviCivitaFormula g (tail i) head)) q) = 0 :=
        Finset.sum_eq_zero fun i _ => ih _ q hq
      change Dref.val F q (head q) -
        (∑ i : Fin (CovariantSobolev.tensorRank 0 k), CovariantSobolev.iteratedCovariantJet ad g Dref.val V k
          (Function.update tail i (CovariantSobolev.leviCivitaFormula g (tail i) head)) q) = 0
      rw [hD, hD0, hs]
      simp
  have hLocal (A : Set P) (hA : IsClosed A) (V : Tensor)
      (hV : ∀ q : P, q ∉ A → V q = 0) (q : P) (hq : q ∉ A) : Δref V q = 0 := by
    have hJet (v : Fin (CovariantSobolev.tensorRank 0 2) → TangentSpace (𝓡 4) q) :
        CovariantSobolev.jetAt ad g Dref.val V 2 q v = 0 :=
      hIter A hA V hV 2 (fun i => FiberBundle.extend (Model 4) (v i)) q hq
    have hTrace : scalarNativeDeltaCore E J g Aref Dref V q = 0 := by
      apply ContinuousMultilinearMap.ext
      intro v
      change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
        CovariantSobolev.jetAt ad g Dref.val V 2 q
          ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) = 0
      simp only [hJet, smul_zero, Finset.sum_const_zero, neg_zero]
    exact hTrace
  have hadd (F H : Tensor) (hF : CovariantSobolev.SmoothTensor ad F)
      (hH : CovariantSobolev.SmoothTensor ad H) (q : P) :
      Δref (F + H) q = Δref F q + Δref H q := by
    apply ContinuousMultilinearMap.ext
    intro a
    rw [show a = 0 from Subsingleton.elim _ _]
    let e := CovariantSobolev.tangentFrame (n := 4) q
    let D := (CovariantSobolev.metricGram g q)⁻¹
    change -(∑ i : Fin 4, ∑ k : Fin 4, D i k •
      CovariantSobolev.jetAt ad g Dref.val (F + H) 2 q ![e i,e k]) =
      -(∑ i : Fin 4, ∑ k : Fin 4, D i k •
        CovariantSobolev.jetAt ad g Dref.val F 2 q ![e i,e k]) +
      -(∑ i : Fin 4, ∑ k : Fin 4, D i k •
        CovariantSobolev.jetAt ad g Dref.val H 2 q ![e i,e k])
    rw [← neg_add]
    apply congrArg Neg.neg
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    exact (congrArg (fun v : AdjV q => D i k • v)
      (jetAt_add E J g Aref Dref F H hF hH 2 q ![e i,e k])).trans (smul_add _ _ _)
  have hGreen : ∀ (U : Set P), IsOpen U → ∀ (v : Tensor), Test U v →
      ∀ (a : Core2) (x : X), x.val = jet2 a →
      (∫ q : P, inner ℝ (x.val.ofLp 0 q) (native0 (AdjTest v) q) ∂(μ.restrict U)) =
        ∫ q : P, inner ℝ (Nref x q) (native0 v q) ∂(μ.restrict U) := by
    intro U hU v hv a x hx
    obtain ⟨hv,Q,hQ,hQU,hvQ⟩ := hv
    obtain ⟨N,χ,hN,_,_,hχ,hχN,hOne⟩ := exists_compact_plateau_in_open G Q U hQ hU hQU
    let T : Tensor := fun q => φ q • a.val.val q
    let T₀ : Tensor := fun q => χ q • T q
    let T₁ : Tensor := fun q => (1 - χ q) • T q
    let W : Tensor := fun q => (φ q)⁻¹ • v q
    have hT : CovariantSobolev.SmoothTensor ad T :=
      smooth_scalar_smul_fun E J φ hφ a.val.val a.val.property.1
    have hT₀ : CovariantSobolev.SmoothTensor ad T₀ :=
      smooth_scalar_smul_fun E J χ hχ T hT
    have hT₁ : CovariantSobolev.SmoothTensor ad T₁ :=
      smooth_scalar_smul_fun E J _ (contMDiff_const.sub hχ) T hT
    have hWS : CovariantSobolev.SmoothTensor ad W :=
      smooth_scalar_smul_fun E J _ hφinv v hv
    have hWS₀ (q : P) (hq : q ∉ Q) : W q = 0 := by
      change (φ q)⁻¹ • v q = 0
      rw [hvQ q hq]
      exact smul_zero (A := TangentSpace (𝓡 4) q [×0]→L[ℝ] ASDAdjoint.Fiber E q) (φ q)⁻¹
    have hcW : IsCompact (closure {q : P | W q 0 ≠ 0}) := by
      refine hQ.of_isClosed_subset isClosed_closure (closure_minimal ?_ hQ.isClosed)
      intro q hq
      by_contra hn
      apply hq
      rw [hWS₀ q hn]
      rfl
    have hcT : IsCompact (closure {q : P | T₀ q 0 ≠ 0}) := by
      refine hN.of_isClosed_subset isClosed_closure (closure_minimal ?_ hN.isClosed)
      intro q hq
      by_contra hn
      apply hq
      change χ q • T q 0 = 0
      rw [show χ q = 0 from image_eq_zero_of_notMem_tsupport (fun h => hn (hχN h)),zero_smul]

    have hD (q : P) (hq : q ∈ Q) : Δref T₀ q = Δref T q := by
      have hsum : T₀ + T₁ = T := by
        funext p
        apply ContinuousMultilinearMap.ext
        intro v
        change χ p • T p v + (1 - χ p) • T p v = T p v
        rw [← add_smul,show χ p + (1 - χ p) = 1 by ring,one_smul]
      obtain ⟨V,hV,hVo,hVq⟩ := mem_nhds_iff.mp (hOne q hq)
      have hZero : Δref T₁ q = 0 := by
        refine hLocal Vᶜ hVo.isClosed_compl T₁ ?_ q (notMem_compl_iff.mpr hVq)
        intro p hp
        apply ContinuousMultilinearMap.ext
        intro v
        change (1 - χ p) • T p v = 0
        rw [show χ p = 1 from hV (notMem_compl_iff.mp hp),sub_self,zero_smul]
      have hh := hadd T₀ T₁ hT₀ hT₁ q
      rw [hsum,hZero,add_zero] at hh
      exact hh.symm
    have hZ : (fun q : P => x.val.ofLp 0 q) =ᵐ[μ] native0 a.val.val := by
      rw [hx]
      filter_upwards [(show MemLp (zero a.val.val) 2 μ from a.val.property.2 0).coeFn_toLp]
        with q hq
      exact hq.trans (hz _ _)
    have hLeft := OriginalASDNativeScalarHasItsActualCompactGreenPairing.same_original_native_scalar_laplacian_and_gradient_have_their_compact_green_pairing
      S hGeom S.reference Dref W T₀ hWS hT₀ hcT
    have hRight := OriginalASDNativeScalarHasItsActualCompactGreenPairing.same_original_native_scalar_laplacian_and_gradient_have_their_compact_green_pairing
      S hGeom S.reference Dref T₀ W hT₀ hWS hcW
    rw [← integral_indicator hU.measurableSet, ← integral_indicator hU.measurableSet]
    refine Eq.trans ?_ (hLeft.2.2.trans (Eq.trans ?_ (hRight.2.2.symm.trans ?_)))
    · apply integral_congr_ae
      filter_upwards [hZ] with q hq
      by_cases hvq : q ∈ U
      · rw [indicator_of_mem hvq]
        change inner ℝ (x.val.ofLp 0 q) (native0 (AdjTest v) q) = inner ℝ (Δref W q 0) (T₀ q 0)
        rw [hq,hcmp,real_inner_comm]
        change inner ℝ ((φ q • Δref W q) 0) (a.val.val q 0) = _
        by_cases hqq : q ∈ Q
        · have ht : T₀ q = φ q • a.val.val q := by
            change χ q • T q = T q
            rw [(hOne q hqq).self_of_nhds,one_smul]
          rw [ht,ContinuousMultilinearMap.smul_apply,ContinuousMultilinearMap.smul_apply,
            real_inner_smul_left,real_inner_smul_right]
        · rw [hLocal Q hQ.isClosed W hWS₀ q hqq]
          change inner ℝ (φ q • (0 : AdjV q)) (a.val.val q 0) = inner ℝ (0 : AdjV q) (T₀ q 0)
          rw [smul_zero]
          exact (inner_zero_left _).trans (inner_zero_left _).symm
      · rw [indicator_of_notMem hvq]
        change (0 : ℝ) = inner ℝ (Δref W q 0) (T₀ q 0)
        rw [hLocal Q hQ.isClosed W hWS₀ q (fun h => hvq (hQU h))]
        exact (inner_zero_left _).symm
    · exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)
    · apply integral_congr_ae
      filter_upwards [hReadR a x hx] with q hq
      by_cases hvq : q ∈ U
      · rw [indicator_of_mem hvq]
        change inner ℝ (Δref T₀ q 0) (W q 0) = inner ℝ (Nref x q) (native0 v q)
        rw [hq,real_inner_smul_left,hcmp]
        change inner ℝ (Δref T₀ q 0) (((φ q)⁻¹ • v q) 0) =
          (φ q)⁻¹ * inner ℝ (Δref T q 0) (v q 0)
        rw [ContinuousMultilinearMap.smul_apply,real_inner_smul_right]
        by_cases hqq : q ∈ Q
        · rw [hD q hqq]
        · rw [hvQ q hqq]
          simp
      · rw [indicator_of_notMem hvq]
        change inner ℝ (Δref T₀ q 0) (W q 0) = 0
        rw [hWS₀ q (fun h => hvq (hQU h))]
        exact inner_zero_right _
  refine ⟨Nref,Kc,hDecomp,hCompact,hReadR,hGreen,?_⟩
  intro cyl em off r Am strip small tail mode Energy SmoothLift ShiftData Ω hΩ hBand hEndpoint
  let axisCert := fun (e : Bool) (s : Completion.Surface disk) (R : ℝ) =>
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
    let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
    let W := Metric.ball x₀ R;
    let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
    let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi};
    let ec := originalComplementAdaptedChart G C.chart q₀;
    let flat := vol.restrict W;
    let phys := flat.withDensity (fun z => ENNReal.ofReal (ρ z));
    let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
      (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' W);
    let readCover := fun (z : Off) (v : ad) =>
      I (originalActualAdjointEndCoefficient E e (pc z) ((C.fiberIsometry z).symm v));
    0 < R ∧ Metric.closedBall x₀ R ⊆ U ∧ Metric.closedBall (0 : V) R ⊆ box ∧
    (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ region e ∩ ec.target) ∧
    ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) (_ : Fintype Gamma),
      let IsActual := fun (u : Gamma) (a : ℤ) =>
        (∀ x : V, u.val.1 x = ASDAdjoint.deckCoordinates ν a x) ∧
        (∀ w : ad, u.val.2 w = C.isotropy a w);
      (∀ u : Gamma, ∃ a : ℤ, IsActual u a) ∧ (∀ a : ℤ, ∃ u : Gamma, IsActual u a) ∧
      (∀ u : Gamma, u.val.1 x₀ = x₀) ∧
      ∃ Cseed > (0 : ℝ),
        ∀ (f : Bool → ℕ → OpenPartialHomeomorph P P), ShiftData f → ∀ m : ℕ,
          ∃ (Read : P → Z →L[ℝ] H)
            (Gbase Gshift : Lp Z 2 μ →L[ℝ] Lp ad 2 phys),
            (∀ q ∈ region e, Isometry (Read q)) ∧
            (∀ q ∈ region e, ∀ T : Tensor,
              Read q (native0 T q) = I (originalActualAdjointEndCoefficient E e q (T q 0))) ∧
            (∀ v : Lp Z 2 μ, (fun z : Off => readCover z (Gbase v z.val)) =ᵐ[mZ]
              fun z => Read (pc z) (v (pc z))) ∧
            (∀ v : Lp Z 2 μ, (fun z : Off => readCover z (Gshift v z.val)) =ᵐ[mZ]
              fun z => Read (f e m (pc z)) (v (f e m (pc z)))) ∧
            ∀ (a : Core2) (x : X), x.val = jet2 a →
              ∃ jets : List (Fin 4) → Lp F 2 flat,
                ((fun z : V => jets [] z) =ᵐ[flat] fun z => lith (Gshift (x.val.ofLp 0) z)) ∧
                (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                  ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                    (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂flat) =
                    -(∫ z : V, inner ℝ (jets word z) (δ i v z) ∂flat)) ∧
                ∀ word, word.length ≤ k → ‖jets word‖^2 ≤ Cseed * Energy e m x
  have oneWindow (e : Bool) (s : Completion.Surface disk) (hs : Completion.surfaceMap disk s ∈ Ω e) :
      ∃ R : ℝ, axisCert e s R := by
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
    let inc : Off → V := Subtype.val
    let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z
    let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s)
    let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s)
    let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi}
    let ec := originalComplementAdaptedChart G C.chart q₀
    let O := ((Subtype.val : P → M) ⁻¹' Ω e) ∩ ec.target
    let axis : Set V := {z | ASDGeometry.normalProjection z = 0}
    let flat (W : Set V) := vol.restrict W
    let phys (W : Set V) := (flat W).withDensity (fun z => ENNReal.ofReal (ρ z))
    let mZ (W : Set V) := ((vol.comap inc).withDensity
      (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' W)
    obtain ⟨w, gcSeed, Bseed, hw, hwPos, hwRead, hwDeck, hBseed, hMetricSeed, hFields⟩ :=
      OriginalASDAxisSeedRestrictsWithTheSamePhysicalOperator.the_same_actual_axis_operator_and_seed_restrict_to_every_nested_physical_window
        S hν hGeom reducible hRegular s
    let gramSeed (x : V) : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      gcSeed.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j))
    let Γ (i j l : Fin 4) (x : V) := (originalCoverChristoffelLinear gcSeed x (dir i) (dir j)).ofLp l
    let Id := ContinuousLinearMap.id ℝ ad
    let Bφ (i : Fin 4) (x : V) := Bseed x (dir i) + ((w x)⁻¹ * fderiv ℝ w x (dir i)) • Id
    let ginv (x : V) := @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gramSeed x)
    let lower (l : Fin 4) (x : V) : ad →L[ℝ] ad :=
      -(∑ i : Fin 4, ∑ j : Fin 4, (ginv x i j) •
        (((if j = l then Bφ i x else 0) + (if i = l then Bφ j x else 0)) - Γ i j l x • Id))
    let zero (x : V) : ad →L[ℝ] ad :=
      -(∑ i : Fin 4, ∑ j : Fin 4, ginv x i j •
        (fderiv ℝ (Bφ j) x (dir i) + (Bφ i x).comp (Bφ j x) - ∑ l : Fin 4, Γ i j l x • Bφ l x))
    let Pcover (v : V → ad) (z : V) :=
      -(∑ i : Fin 4, ∑ j : Fin 4, ginv z i j • fderiv ℝ (fun x => fderiv ℝ v x (dir j)) z (dir i)) +
        (∑ i : Fin 4, lower i z (fderiv ℝ v z (dir i))) + zero z (v z)
    let physShift (W : Set V) := (flat W).withDensity (fun z => ENNReal.ofReal (ρ z * w z ^ 2))
    obtain ⟨hGramSeed, hPosSeed, hLower, hZero, hOperator, hx₀, _, _, Gamma, iGamma,
      hFromDeck, hToDeck, hDeck, hFree, _, hWindow⟩ := hFields
    letI : Fintype Gamma := iGamma
    obtain ⟨hO, hOsub, hOT, Rbig, hBig, hBigU, hBigBox, _, hNested⟩ :=
      hWindow e region r q₀ (Ω e) (hΩ e) hs (hBand e)
    let Wbig := Metric.ball x₀ Rbig
    have hWbig : IsOpen Wbig := Metric.isOpen_ball
    have hCompactBig : IsCompact (closure Wbig) :=
      (isCompact_closedBall x₀ Rbig).closure_of_subset Metric.ball_subset_closedBall
    have hClBig : closure Wbig ⊆ Metric.closedBall x₀ Rbig :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    obtain ⟨hPcBig, hMapBall, _⟩ := hNested Rbig Rbig Rbig hBig le_rfl le_rfl le_rfl
    have hwGamma (j : Gamma) (x : V) (hx : x ∈ U) : w (j.val.1 x) = w x := by
      obtain ⟨a, ha, _⟩ := hFromDeck j
      rw [ha x, hwDeck a x hx]
    have hGammaU (j : Gamma) : MapsTo (j.val.1 : V → V) U U := (hDeck j).2
    have hGammaBig (j : Gamma) : MapsTo (j.val.1 : V → V) Wbig Wbig := (hMapBall j).1
    have hClBigU : closure Wbig ⊆ U := hClBig.trans hBigU
    have lowAtS :=
      @OriginalASDSameNativeEndLowWeakPairHasTheCoverH2Start.the_actual_native_end_low_pair_has_its_same_measured_cover_h2_start
        K disk ν omega S hGeom reducible hRegular hFrames region r hRegionOpen hRegion hTime e s q₀
        Gamma iGamma hGammaU hFromDeck hToDeck hFree
    have lowAtCoeffs := lowAtS _ _ _ hGramSeed hPosSeed hLower hZero
    have lowAtOperator := lowAtCoeffs hOperator
    clear lowAtCoeffs
    clear lowAtS
    have lowAtWindow :=
      lowAtOperator O Wbig hO hOsub hWbig hCompactBig hClBigU hGammaBig hPcBig
    clear lowAtOperator
    have lowAt := lowAtWindow w hw hwPos hwRead hwGamma Bseed hBseed
    clear lowAtWindow
    obtain ⟨Dlow, Rlow, η, Dseed, hDlow, hRlow, hη, hηlt, hDseed, hClosedLow, hLow⟩ :=
      lowAt x₀ (Metric.mem_ball_self hBig)
    let Rseed := η * Rlow
    have hRseed : 0 < Rseed := mul_pos hη hRlow
    have hRlowBig : Rlow ≤ Rbig := closed_radius_le hRlow.le hClosedLow
    have hRseedBig : Rseed ≤ Rbig :=
      (mul_le_of_le_one_left hRlow.le hηlt.le).trans hRlowBig
    let Rfin := Rseed
    have hFin : 0 < Rfin := hRseed
    have hFinSeed : Rfin ≤ Rseed := le_rfl
    have hFinBig : Rfin < Rbig :=
      (mul_lt_of_lt_one_left hRlow hηlt).trans_le hRlowBig
    let Wfin := Metric.ball x₀ Rfin
    obtain ⟨_, _, hPhysFinAC, _, _, rpFin, _, _, _, hRPFin, _, _, hOffFin, _⟩ :=
      hNested Rbig Rseed Rfin hFin hFinSeed hRseedBig le_rfl
    let Cseed := 2 * Dseed ^ 2 * Dlow
    have hCseed : 0 < Cseed := mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hDseed)) hDlow
    refine ⟨Rfin, hFin, (Metric.closedBall_subset_closedBall hFinBig.le).trans hBigU,
      (Metric.closedBall_subset_closedBall hFinBig.le).trans hBigBox, ?_, Gamma, iGamma,
      hFromDeck, hToDeck, fun j => (hDeck j).1, Cseed, hCseed, ?_⟩
    · intro z hz
      exact hOsub (hPcBig z (subset_closure (Metric.closedBall_subset_ball hFinBig hz)))

    · intro f hF m
      obtain ⟨endpoint, hEndpointOff⟩ := hEndpoint e
      let fmAct := f e m
      have ha : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      obtain ⟨_, _, _, _, hActualTime, _, hActualForward, _⟩ := hF e m
      obtain ⟨fm, Read, R₀, R₁, Gbig, hFmSource, hFmTarget, hFmSmooth, hFmInv,
        hFmIso, hFmForward, hReadIso, hRead, hTargetOpen, hPush, hR₀, hR₀End, _, hGBig,
        hSeedAt⟩ :=
          hLow (m : ℝ) ha endpoint hEndpointOff
      obtain ⟨fbase, Read₀, R₀base, _, GbigBase, _, _, _, _, _, hBaseForward, _, hReadBase,
        _, _, _, hR₀BaseEnd, _, hGBigBase, _⟩ :=
          hLow 0 le_rfl endpoint hEndpointOff
      let target := {q : P | q ∈ tail e m ∧ fm.symm q ∈ O}
      let push : P → P := (region e).piecewise fm id
      have hSameShift (q : P) (hq : q ∈ region e) : fm q = fmAct q := by
        obtain ⟨z, hz, ht, rfl⟩ := (hRegion e q).mp hq
        exact (hFmForward z ht hz).trans (hActualForward z ht hz).symm
      have hBaseIdentity (q : P) (hq : q ∈ region e) : fbase q = q := by
        obtain ⟨z, hz, ht, rfl⟩ := (hRegion e q).mp hq
        have hZero : originalCylinderTimeShift (0 : ℝ) le_rfl z = z := by
          apply Prod.ext
          · rfl
          · change originalPositiveTimeShift 0 le_rfl z.2 = z.2
            apply Subtype.ext
            simp [originalPositiveTimeShift]
        let p₀ : {z : cyl // off e z} := ⟨z, hz⟩
        let p₁ : {z : cyl // off e z} :=
          ⟨originalCylinderTimeShift 0 le_rfl z,
            original_actual_end_time_shift_preserves_complement G e z hz 0 le_rfl⟩
        let point (t : {z : cyl // off e z}) := ASDGeometry.endPoint G e t.val t.property
        exact (hBaseForward z ht hz).trans
          (congrArg point (show p₁ = p₀ from Subtype.ext hZero))
      have hReadSame (q : P) (hq : q ∈ region e) : Read₀ q = Read q := by
        apply ContinuousLinearMap.ext
        intro y
        let witness (p : P) := original_zero_readout_surjective E J g p y
        let T : Tensor := fun p => (witness p).choose
        have hTy : native0 T q = y := (witness q).choose_spec
        rw [← hTy, hReadBase q hq T, hRead q hq T]
      have hPcReg (z : Off) (hz : z.val ∈ Wbig) : pc z ∈ region e :=
        (hOsub (hPcBig z (subset_closure hz))).1
      have hTargetSmall : target ⊆ small e m := by
        intro q hq
        let p := fm.symm q
        have hp : p ∈ O := hq.2
        have hpReg : p ∈ region e := (hOsub hp).1
        have hfm : fm p = q := fm.right_inv (hFmTarget.symm ▸ hq.1)
        have hTimeEq : r e q = r e p + m := by
          rw [← hfm, hSameShift p hpReg]
          exact hActualTime p hpReg
        have hpBand := hOT p hp
        refine ⟨hq.1.1, ?_⟩
        change (23/16 : ℝ) + m < r e q ∧ r e q < 49/16 + m
        rw [hTimeEq]
        exact ⟨by linarith only [hpBand.1], by linarith only [hpBand.2]⟩
      have hTargetStrip : target ⊆ strip e m := by
        intro q hq
        have hm := hTargetSmall hq
        exact ⟨hm.1, by
          change (5/4 : ℝ) + m < r e q ∧ r e q < 13/4 + m
          exact ⟨by linarith only [hm.2.1], by linarith only [hm.2.2]⟩⟩
      let Gbase : Lp Z 2 μ →L[ℝ] Lp ad 2 (phys Wfin) := rpFin.comp GbigBase
      let Gshift : Lp Z 2 μ →L[ℝ] Lp ad 2 (phys Wfin) := rpFin.comp Gbig
      let readCover (z : Off) (v : ad) :=
        I (originalActualAdjointEndCoefficient E e (pc z) ((C.fiberIsometry z).symm v))
      have hOffMeas : MeasurableSet Off := C.offAxis_open.measurableSet
      have hFinSubBig : Wfin ⊆ Wbig := Metric.ball_subset_ball hFinBig.le
      have hOffOn {W : Set V} (hW : IsOpen W) : ∀ᵐ z : Off ∂mZ W, z.val ∈ W :=
        ae_restrict_mem (hW.measurableSet.preimage (MeasurableEmbedding.subtype_coe hOffMeas).measurable)
      have hBaseRead (b₀ : Lp Z 2 μ) :
          (fun z : Off => readCover z (Gbase b₀ z.val)) =ᵐ[mZ Wfin] fun z => Read (pc z) (b₀ (pc z)) := by
        filter_upwards [hOffFin (GbigBase b₀) _ (hGBigBase b₀).1, hOffOn (W := Wfin) Metric.isOpen_ball]
          with z hz hIn
        have hInBig := hFinSubBig hIn
        have hReg := hPcReg z hInBig
        change readCover z (rpFin (GbigBase b₀) z.val) = _
        rw [hz, show readCover z (R₀base z (b₀ (fbase (pc z)))) = _ from hR₀BaseEnd z hInBig _,
          hBaseIdentity _ hReg, hReadSame _ hReg]
      have hShiftRead (b₀ : Lp Z 2 μ) :
          (fun z : Off => readCover z (Gshift b₀ z.val)) =ᵐ[mZ Wfin]
            fun z => Read (fmAct (pc z)) (b₀ (fmAct (pc z))) := by
        filter_upwards [hOffFin (Gbig b₀) _ (hGBig b₀).1, hOffOn (W := Wfin) Metric.isOpen_ball]
          with z hz hIn
        have hInBig := hFinSubBig hIn
        change readCover z (rpFin (Gbig b₀) z.val) = _
        rw [hz, show readCover z (R₀ z (b₀ (fm (pc z)))) = _ from hR₀End z hInBig _,
          hSameShift _ (hPcReg z hInBig)]
      refine ⟨Read, Gbase, Gshift, hReadIso, hRead, hBaseRead, hShiftRead, ?_⟩
      intro a x hx
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, jets, hWeak, hZ, _, hBound⟩ :=
        hSeedAt X hX x (Nref x) (fun v hv => hGreen target hTargetOpen v hv a x hx)
      let u := Gbig (x.val.ofLp 0)
      let bR := Gbig (Nref x)
      have hFinRep : (fun z : V => Gshift (x.val.ofLp 0) z) =ᵐ[flat Wfin] fun z => u z :=
        hPhysFinAC.ae_eq (hRPFin u).2
      refine ⟨jets, ?_, hWeak, ?_⟩
      · filter_upwards [hZ, hFinRep] with z hz hFin'
        exact hz.trans (congrArg lith hFin'.symm)
      · intro word hword
        have h0 : ‖u‖^2 ≤ Dlow * (∫ q in strip e m, ‖x.val.ofLp 0 q‖ ^ 2 ∂μ) :=
          (hGBig (x.val.ofLp 0)).2.2.trans
            (mul_le_mul_of_nonneg_left (slot_energy_mono hTargetStrip _) hDlow.le)
        have h1 : ‖bR‖^2 ≤ Dlow * (∫ q in strip e m, ‖Nref x q‖ ^ 2 ∂μ) :=
          (hGBig (Nref x)).2.2.trans
            (mul_le_mul_of_nonneg_left (slot_energy_mono hTargetStrip _) hDlow.le)
        have hs : ‖u‖^2 + ‖bR‖^2 ≤ Dlow * Energy e m x := by
          dsimp only [Energy]
          rw [mul_add]
          exact add_le_add h0 h1
        calc
          ‖jets word‖^2 ≤ (Dseed * (‖u‖ + ‖bR‖))^2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hBound word hword) 2
          _ ≤ (2 * Dseed^2) * (‖u‖^2 + ‖bR‖^2) := pair_slot_bound _ _ _
          _ ≤ (2 * Dseed^2) * (Dlow * Energy e m x) :=
            mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) (sq_nonneg _))
          _ = Cseed * Energy e m x := (mul_assoc _ _ _).symm
  let rAxis (e : Bool) (s : Completion.Surface disk) :=
    if hs : Completion.surfaceMap disk s ∈ Ω e then (oneWindow e s hs).choose else 0
  have closedAt (e : Bool) (s : Completion.Surface disk) (hs : Completion.surfaceMap disk s ∈ Ω e) :
      axisCert e s (rAxis e s) := by
    simpa only [rAxis, dite_eq_left hs] using (oneWindow e s hs).choose_spec
  refine ⟨rAxis, fun e s hs => (closedAt e s hs).1, ?_⟩
  intro AxisWindow LocalReturn e W _hOpenW _hClosureW hWindow β hβ
  obtain ⟨s, rSmall, hs, hr, hrR, hx₀, hΦ₀, hDeck₀, hShellU, hWValue, hCompact,
    hShellΩ, hPreBall, hPreShell, hLift⟩ := hWindow
  obtain ⟨hRPos, hClosedU, hBox, hCover, Gamma, iGamma, hFromDeck, hToDeck,
    hGammaFix, Cseed, hCseed, hHigh⟩ := closedAt e s hs
  letI : Fintype Gamma := iGamma
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let Φ := ASDGeometry.uniformizingMap G ν C.chart
  let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let pc (z : Off) := ASDAdjoint.coverPoint ν C.chart z
  let ec := originalComplementAdaptedChart G C.chart q₀
  let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s)
  let R := rAxis e s
  let Q := Metric.closedBall x₀ rSmall
  let B := Metric.ball x₀ rSmall
  let bigBall := Metric.ball x₀ R
  let Phys : Set P := {q | q.val ∈ Φ '' Q}
  let ATime := Icc (23/16 : ℝ) (49/16)
  have hATime : ATime ⊆ Ioi (1 : ℝ) := by
    intro t ht
    have hlo : (23/16 : ℝ) ≤ t := ht.1
    exact show (1 : ℝ) < t by linarith only [hlo]
  have hPhysEc : Phys ⊆ ec.target := by
    intro q hq
    obtain ⟨z, hz, hValue⟩ := hq
    have hOff : z ∈ Off := by
      refine ⟨hShellU hz, ?_⟩
      change Φ z ∉ range (Completion.surfaceMap disk)
      have hVal : Φ z = q.val := hValue
      rw [hVal]
      exact q.property
    let zo : Off := ⟨z, hOff⟩
    have hpq : pc zo = q := Subtype.ext hValue
    have hzBig : zo.val ∈ Metric.closedBall x₀ R :=
      Metric.closedBall_subset_closedBall hrR.le hz
    exact hpq ▸ (hCover zo hzBig).2
  have hPhysOff (z : Off) : pc z ∈ Phys ↔ z.val ∈ Q := by
    change Φ z.val ∈ Φ '' Q ↔ z.val ∈ Q
    exact hPreShell z.val z.property.1
  have hPhysSrc : Phys ⊆ {q : P | q ∈ region e ∧ readTime e q ∈ ATime} := by
    intro q hq
    obtain ⟨hReg, hLo, hHi⟩ := hBand e q (hShellΩ hq)
    exact ⟨hReg, hLo.le, hHi.le⟩
  have hEcBig (z : Off) (hz : z.val ∈ Metric.closedBall x₀ R) : pc z ∈ ec.target :=
    (hCover z hz).2
  have hBigRegion (z : Off) (hz : z.val ∈ bigBall) : pc z ∈ region e :=
    (hCover z (Metric.ball_subset_closedBall hz)).1
  let βP (j : Fin 3) (q : P) := β j q.val
  have hβMeas (j : Fin 3) : Measurable (βP j) := by
    have hContinuous : Continuous (βP j) :=
      (hβ j).1.continuous.comp (continuous_subtype_val : Continuous (Subtype.val : P → M))
    exact hContinuous.measurable
  have hβRange (j : Fin 3) (q : P) : 0 ≤ βP j q ∧ βP j q ≤ 1 :=
    (hβ j).2.2.2.2.2 q.val
  have hβZero (j : Fin 3) (q : P) (hq : q ∉ Phys) : βP j q = 0 := by
    change β j q.val = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    have hInW := (hβ j).2.2.1 hx
    have hInBall : q.val ∈ Φ '' B := hWValue ▸ hInW
    exact hq (Set.image_mono Metric.ball_subset_closedBall hInBall)
  have hLiftAt (j : Fin 3) :=
    hLift (β j) (hβ j).1 (hβ j).2.1 (hβ j).2.2.1 (hβ j).2.2.2.2.1
  choose χ hχDiff hχSupp hχU hχOutside hχDeck using hLiftAt
  have hχGamma (j : Fin 3) (u : Gamma) (z : V) : χ j (u.val.1 z) = χ j z := by
    obtain ⟨i, hValue, _⟩ := hFromDeck u
    calc
      χ j (u.val.1 z) = χ j (ASDAdjoint.deckCoordinates ν i z) := congrArg (χ j) (hValue z)
      _ = χ j z := hχDeck j i z
  have hχOff (j : Fin 3) (z : Off) : χ j z.val = βP j (pc z) :=
    hχU j z.val z.property.1
  have hProfileReturn (j : Fin 3) :=
    OriginalASDAxisMovedScalarReturnsItsSameSupportedNativePiece.the_same_shifted_axis_scalar_and_ordered_jets_return_as_the_original_supported_native_piece
      S hν hGeom hAdj hTan reducible hW region readTime hRegionOpen hRegion hTime
      e ATime isCompact_Icc hATime s Gamma hFromDeck hToDeck q₀ k x₀ R rSmall hr hrR hGammaFix
      hClosedU hBox hEcBig hPhysEc hPhysOff (βP j) (χ j)
      (hβMeas j) (hβRange j) (hβZero j) (hχDiff j) (hχSupp j) (hχGamma j) (hχOff j)
      X hX hPhysSrc hBigRegion
  choose Dprofile hDprofilePos hDprofile using hProfileReturn
  let Dall : ℝ := 1 + ∑ j : Fin 3, Dprofile j
  have hDallPos : 0 < Dall := by
    have hSum : 0 ≤ ∑ j : Fin 3, Dprofile j :=
      Finset.sum_nonneg fun j _ => (hDprofilePos j).le
    change 0 < 1 + ∑ j : Fin 3, Dprofile j
    linarith only [hSum]
  have hDle (j : Fin 3) : Dprofile j ≤ Dall :=
    (Finset.single_le_sum (fun i _ => (hDprofilePos i).le) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨Cseed * Dall, mul_pos hCseed hDallPos, ?_⟩
  intro f hf m γ
  obtain ⟨p₀, hp₀⟩ := hEndpoint e
  obtain ⟨hSource, hTarget, hForward, hInverse, hTimeShift, hMetric, hShift, hPush⟩ :=
    hf e m
  have hPullClassical := inversePreservesRestrictedMeasure μ (f e m) hSource hTarget hPush
  have hPull (decideTail : DecidablePred (· ∈ tail e m)) :
      MeasurePreserving (@Set.piecewise P (fun _ => P) (tail e m) (f e m).symm id decideTail)
        (μ.restrict (tail e m)) (μ.restrict (region e)) := by
    have hd : decideTail = (fun q => Classical.propDecidable (q ∈ tail e m)) :=
      Subsingleton.elim _ _
    rw [hd]
    exact hPullClassical
  refine ⟨?_,?_⟩
  · intro q hq
    have hq' : q ∈ (f e m).source := hSource.symm ▸ hq
    have ht : f e m q ∈ tail e m := hTarget ▸ (f e m).map_source hq'
    change (tail e m).piecewise (fun q => β (mode m) ((f e m).symm q).val) 0 (f e m q) = _
    simp only [Set.piecewise,if_pos ht,(f e m).left_inv hq']
  intro a x hx
  obtain ⟨Read, Gbase, Gshift, hReadIso, hReadValue, hReadBase, hReadShift, hJets⟩ :=
    hHigh f hf m
  obtain ⟨jets, hJetsZero, hJetsWeak, hJetsBound⟩ := hJets a x hx
  have hEnergy : 0 ≤ Energy e m x := by
    dsimp only [Energy]
    exact add_nonneg (integral_nonneg fun q => sq_nonneg _) (integral_nonneg fun q => sq_nonneg _)
  have hE₀ : 0 ≤ Cseed * Energy e m x := mul_nonneg hCseed.le hEnergy
  obtain ⟨Pull, hPullSupp, hPullRead, hPullNorm, hPullMatch, hReturn⟩ :=
    hDprofile (mode m) (m : ℝ) (Nat.cast_nonneg m) p₀ hp₀ (f e m) Read
      hSource hTarget hTimeShift (fun z hz ht => hShift z ht hz) hReadIso hReadValue
      hPush (hPull _) Gbase Gshift hReadBase hReadShift
  obtain ⟨patch, hPatch, hSlots, hBound⟩ :=
    hReturn (x.val.ofLp 0) jets hJetsZero hJetsWeak (Cseed * Energy e m x) hE₀ hJetsBound
  have hDst : {q : P | q ∈ tail e m ∧ readTime e q - (m : ℝ) ∈ ATime} ⊆ strip e m :=
    compactTimeBandInsideLiteralStrip (region e) (readTime e) m
  refine ⟨patch, ?_, ?_, ?_⟩
  · exact hPatch
  · intro j
    filter_upwards [hSlots j] with q hq hqOutside
    exact hq (fun h => hqOutside (hDst h))
  · change ‖patch‖ ^ 2 ≤ (Cseed * Dall) * Energy e m x
    calc
      ‖patch‖ ^ 2 ≤ Dprofile (mode m) * (Cseed * Energy e m x) := hBound
      _ = (Cseed * Dprofile (mode m)) * Energy e m x := by
        rw [← mul_assoc, mul_comm (Dprofile (mode m)) Cseed]
      _ ≤ (Cseed * Dall) * Energy e m x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hDle (mode m)) hCseed.le) hEnergy

end KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasItsActualLowAxisH2

end

attribute [local instance high] lowAxisBorel115
