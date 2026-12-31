import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryProfilesGiveTheSameHighNativeEndReturn

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 9000000

set_option linter.unusedVariables false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualOrdinaryEndProfilesSupplyItsMixedCoverReturn
universe u

private def expectedType : Prop :=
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
    S.EndWeightConditions reducible →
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
      let dref := scalarNativeDeltaCore E J g S.reference.val.val Dref;
      let T := fun (v : Tensor) (q : P) =>
        S.weight q • dref (fun p => (S.weight p)⁻¹ • v p) q;
      let Test := fun (U : Set P) (v : Tensor) =>
        CovariantSobolev.SmoothTensor ad v ∧
        ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ U ∧ ∀ q : P, q ∉ Kc → v q = 0;

      let V := Model 4;
      let M := Completion.Ambient disk;
      let s := S.order;
      let k := s+1;
      let h := s-1;
      let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
      let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ S.reference.val.val Dref p k;
      let C2 := ASDDomains.OrbifoldCore E J S.atlas g μ S.reference.val.val Dref 0 2;
      let C0 := ASDDomains.OrbifoldCore E J S.atlas g μ S.reference.val.val Dref 0 0;
      let jet2 := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 0 2;
      let jet0 := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 0 0;
      4 ≤ s →
      ∀ (XA : Submodule ℝ (Jet 1 s)), (XA : Set (Jet 1 s)) = Native 1 s →
      ∀ (A : ASDAdjoint.CovariantTensor E 1) (aH : XA)
        (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E S.reference.val.val A)),
        CovariantSobolev.SmoothTensor ad A →
        (∀ᵐ q ∂μ, CFCMetricReadout.originalTensorReadout
            (V := AdjV) (p := 1) ad g q ASDDomains.coefficientBasis (A q) = S.weight q • aH.val.ofLp 0 q) →
      ∀ (X : (j : ℕ) → Submodule ℝ (Jet 0 j)),
        (∀ j, (X j : Set (Jet 0 j)) = Native 0 j) →
        ∀ (L₀ Nref : X 2 →L[ℝ] X 0),
          (∀ (u : C2) (x : X 2), x.val = jet2 u →
            let U := fun q => S.weight q • u.val.val q;
            ∃ v : C0, v.val.val = (fun q => (S.weight q)⁻¹ • dref U q) ∧
              (Nref x).val = jet0 v) →
          (∀ (u : C2) (x : X 2), x.val = jet2 u →
            let U := fun q => S.weight q • u.val.val q;
            let actual := scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E S.reference.val.val A) DA U;
            (fun q => ((L₀-Nref) x).val.ofLp 0 q) =ᵐ[μ]
              val (fun q => (S.weight q)⁻¹ • (actual q - dref U q))) →
          ∀ (gR : ℝ →L[ℝ] X 0) (Rlow : WithLp 2 (X 2 × ℝ) ≃L[ℝ] X 0),
            (∀ d : WithLp 2 (X 2 × ℝ),
              Rlow d = L₀ (WithLp.ofLp d).1 + gR (WithLp.ofLp d).2) →
            (∀ (U : Set P), IsOpen U → ∀ (v : Tensor), Test U v →
              ∀ x : X 2,
                (∫ q : P, inner ℝ (x.val.ofLp 0 q) (val (T v) q) ∂(μ.restrict U)) =
                  ∫ q : P, inner ℝ ((Nref x).val.ofLp 0 q) (val v q) ∂(μ.restrict U)) →
            let cyl := UnitS3 × Completion.PositiveTime;
            let off := fun e (z : cyl) => endMap e z ∉ Set.range (Completion.surfaceMap disk);
            let em := endMap;
            let r := readTime;
            let Am := fun e m => em e '' {z : cyl | z.2.val ∈ Icc ((3/2 : ℝ)+m) (3+m)};
            let strip := fun e m => {q : P | q ∈ region e ∧ readTime e q ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)};
            let small := fun e m => {q : P | q ∈ region e ∧ readTime e q ∈ Ioo ((23/16 : ℝ)+m) (49/16+m)};
            let tail := fun e m => {q : P | q ∈ region e ∧ 1+(m : ℝ) < readTime e q};
            let mode := fun m : ℕ => if m = 0 then (0 : Fin 3) else if m = 1 then 1 else 2;
            let SmoothLift := fun (χ : M → ℝ) =>
              ∀ s : Completion.Surface disk,
                let C := S.atlas.charts s;
                let U := ASDGeometry.uniformizingSource G ν C.chart;
                let Φ := ASDGeometry.uniformizingMap G ν C.chart;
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
                  f e m (ASDGeometry.endPoint G e z hz) =
                    ASDGeometry.endPoint G e (originalCylinderTimeShift (m : ℝ) hShift z)
                      (original_actual_end_time_shift_preserves_complement G e z hz (m : ℝ) hShift)) ∧
                let push : P → P := by classical exact (region e).piecewise (f e m) id;
                MeasurePreserving push (μ.restrict (region e)) (μ.restrict (tail e m));
            ∀ Ω : Bool → Set M,
              (∀ e, IsOpen (Ω e)) →
              (∀ e, Continuous (readTime e) ∧
                ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ (readTime e) ((Subtype.val : P → M) ⁻¹' Ω e)) →
              (∀ e q, q.val ∈ Ω e → q ∈ region e ∧ readTime e q ∈ Ioo (23/16 : ℝ) (49/16)) →
              ∃ (L : Bool → P → V ≃L[ℝ] V) (rOrd : Bool → P → ℝ),
                (∀ e a, a.val ∈ Ω e → 0 < rOrd e a) ∧
                  let RegularWindow := fun (e : Bool) (W : Set M) =>
                    ∃ (a : P) (r : ℝ), a.val ∈ Ω e ∧ 0 < r ∧ r < rOrd e a ∧
                      let c := extChartAt (𝓡 4) a;
                      let coord := fun z : V => c a + L e a z;
                      let qMap := fun z : V => c.symm (coord z);
                      let shell := Metric.closedBall (0 : V) r;
                      let ball := Metric.ball (0 : V) r;
                      shell ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a ∧
                      W = (Subtype.val : P → M) '' (qMap '' ball) ∧
                      IsCompact ((Subtype.val : P → M) '' (qMap '' shell)) ∧
                      (Subtype.val : P → M) '' (qMap '' shell) ⊆ Ω e ∧
                      ∀ (f : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f ⊆ W →
                        let β := fun q : P => f q.val;
                        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ qMap '' ball;
                  let LocalReturn := fun (e : Bool) (W : Set M) =>
                    ∀ β : Fin 3 → M → ℝ,
                      (∀ j, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (β j) ∧ HasCompactSupport (β j) ∧
                        tsupport (β j) ⊆ W ∧ tsupport (β j) ⊆ Am e 0 ∧ SmoothLift (β j) ∧
                        (∀ q : M, 0 ≤ β j q ∧ β j q ≤ 1)) →
                      ∃ D > (0 : ℝ),
                        ∀ (f : Bool → ℕ → OpenPartialHomeomorph P P), ShiftData f →
                          ∀ (m : ℕ) (γ : P → ℝ),
                            ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ γ → tsupport γ ⊆ strip e m →
                            (∀ q ∈ region e, γ (f e m q) = β (mode m) q.val) →
                            ∀ (x : X 2) (yCorrected : X h), (L₀ x).val.ofLp 0 = yCorrected.val.ofLp 0 →
                              ∃ patch : X k,
                                ((fun q : P => patch.val.ofLp 0 q) =ᵐ[μ] fun q => γ q • x.val.ofLp 0 q) ∧
                                (∀ (j : Fin (k+1)), ∀ᵐ q ∂μ,
                                  q ∉ strip e m → patch.val.ofLp j q = 0) ∧
                                ‖patch‖^2 ≤ D *
                                  ((∑ j : Fin 3, ∫ q in strip e m, ‖x.val.ofLp j q‖^2 ∂μ) +
                                   (∑ j : Fin (h+1), ∫ q in small e m, ‖yCorrected.val.ofLp j q‖^2 ∂μ));
                  ∀ e W, IsOpen W → closure W ⊆ Ω e → RegularWindow e W → LocalReturn e W


private theorem sameLowReferenceResidual
    {B C : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L₀ Nref : B →L[ℝ] C) (gR : ℝ →L[ℝ] C) (Rlow : WithLp 2 (B × ℝ) ≃L[ℝ] C)
    (hBlock : ∀ d : WithLp 2 (B × ℝ),
      Rlow d = L₀ (WithLp.ofLp d).1 + gR (WithLp.ofLp d).2) (y : C) :
    let d := WithLp.ofLp (Rlow.symm y);
    y - gR d.2 - (L₀ - Nref) d.1 = Nref d.1 := by
  intro d
  have hExact : y = L₀ d.1 + gR d.2 :=
    (Rlow.apply_symm_apply y).symm.trans (hBlock (Rlow.symm y))
  rw [_root_.sub_apply, hExact, add_sub_cancel_right, sub_sub_cancel]

private theorem supportedInSmallerChartBall
    {V P : Type*} [PseudoMetricSpace V] [TopologicalSpace P]
    (qMap : V → P) (b : P → ℝ) {x : V} {r R : ℝ}
    (hr : r < R) (hSupp : tsupport b ⊆ qMap '' Metric.ball x r) :
    tsupport b ⊆ qMap '' Metric.ball x R :=
  hSupp.trans (Set.image_mono (Metric.ball_subset_ball hr.le))

theorem the_same_original_ordinary_cover_frames_and_profiles_return_their_higher_native_pieces :
    expectedType := by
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
  intro E J g Dref μ ad endMap hGeom reducible hRegular hWeights
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    region readTime hOpenRegion hRegion hTime Z H I Tensor val dref T Test
    V M s k h Jet Native C2 C0 jet2 jet0 hs XA hXA A aH DA hASmooth hARead
    X hX L₀ Nref hNativeRef hNativeDiff gR Rlow hBlock hGreen
    cyl off em r Am strip small tail mode SmoothLift ShiftData
    Ω hΩOpen hΩTime hΩInside
  have hCorrected (U : Set P) (hU : IsOpen U) (v : Tensor) (hv : Test U v) (y : X 0) :
      let d := WithLp.ofLp (Rlow.symm y);
      (∫ q : P, inner ℝ (d.1.val.ofLp 0 q) (val (T v) q) ∂(μ.restrict U)) =
        ∫ q : P, inner ℝ ((y - gR d.2 - (L₀ - Nref) d.1).val.ofLp 0 q)
          (val v q) ∂(μ.restrict U) := by
    intro d
    have hEq : y - gR d.2 - (L₀ - Nref) d.1 = Nref d.1 :=
      sameLowReferenceResidual L₀ Nref gR Rlow hBlock y
    rw [hEq]
    exact hGreen U hU v hv d.1

  let Uend (e : Bool) := (Subtype.val : P → M) ⁻¹' Ω e
  let Anchor (e : Bool) := {a : P // a.val ∈ Ω e}
  have hUOpen (e : Bool) : IsOpen (Uend e) := (hΩOpen e).preimage continuous_subtype_val
  have hURegion (e : Bool) : Uend e ⊆ region e := fun q hq => (hΩInside e q hq).1
  have hUTime (e : Bool) (q : P) (hq : q ∈ Uend e) :
      readTime e q ∈ Ioo (23/16 : ℝ) (49/16) := (hΩInside e q hq).2
  have hAnalytic (e : Bool) (a : Anchor e) :=
    OriginalASDOrdinaryProfilesGiveTheSameHighNativeEndReturn.the_actual_ordinary_base_profiles_return_the_same_higher_native_scalar_on_each_strip
      S hGeom reducible hRegular hWeights hFrames region readTime hOpenRegion hRegion hTime
      e a.val (Uend e) (hUOpen e) a.property (hURegion e) (hUTime e)
      (hΩTime e).1 (hΩTime e).2
      hs XA hXA A aH DA hASmooth hARead X hX L₀ Nref hNativeRef hNativeDiff
      gR Rlow hBlock hCorrected
  choose Llocal Rlocal UhatLocal rLocal hWindowLocal using hAnalytic
  let L (e : Bool) (a : P) : V ≃L[ℝ] V :=
    if ha : a.val ∈ Ω e then Llocal e ⟨a, ha⟩ else ContinuousLinearEquiv.refl ℝ V
  let rOrd (e : Bool) (a : P) : ℝ :=
    if ha : a.val ∈ Ω e then rLocal e ⟨a, ha⟩ else 1
  have hL (e : Bool) (a : P) (ha : a.val ∈ Ω e) : L e a = Llocal e ⟨a, ha⟩ := by
    simp [L, ha]
  have hR (e : Bool) (a : P) (ha : a.val ∈ Ω e) : rOrd e a = rLocal e ⟨a, ha⟩ := by
    simp [rOrd, ha]
  have hRadius (e : Bool) (a : P) (ha : a.val ∈ Ω e) : 0 < rOrd e a := by
    rw [hR e a ha]
    exact (hWindowLocal e ⟨a, ha⟩).2.2.2.2.2.1
  refine ⟨L, rOrd, hRadius, ?_⟩
  intro RegularWindow LocalReturn e W _hWOpen _hWClosure hW β hβ
  obtain ⟨a, rSmall, ha, _hrSmall, hSmallLt, _hShell, _hWValue, _hCompact, _hShellΩ, hPull⟩ :=
    hW
  let anchor : Anchor e := ⟨a, ha⟩
  obtain ⟨_, _, _, _, _, _, _, hReturn⟩ := hWindowLocal e anchor
  have hEqL : L e a = Llocal e anchor := hL e a ha
  have hLt : rSmall < rLocal e anchor := (hR e a ha) ▸ hSmallLt
  let c := extChartAt (𝓡 4) a
  let qMap (z : V) : P := c.symm (c a + Llocal e anchor z)
  let βP (j : Fin 3) (q : P) : ℝ := β j q.val
  have hProfiles (j : Fin 3) :
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (βP j) ∧ HasCompactSupport (βP j) ∧
        tsupport (βP j) ⊆ qMap '' Metric.ball (0 : V) (rLocal e anchor) := by
    have hj := hβ j
    obtain ⟨hSmooth, hCompact, hSmallSupport⟩ := hPull (β j) hj.1 hj.2.1 hj.2.2.1
    have hSupport : tsupport (βP j) ⊆ qMap '' Metric.ball (0 : V) rSmall := by
      change tsupport (βP j) ⊆
        (fun z : V => c.symm (c a + L e a z)) '' Metric.ball (0 : V) rSmall at hSmallSupport
      rw [hEqL] at hSmallSupport
      exact hSmallSupport
    exact ⟨hSmooth, hCompact, supportedInSmallerChartBall qMap (βP j) hLt hSupport⟩
  obtain ⟨D, hD, hAllShifts⟩ := hReturn βP hProfiles
  refine ⟨D, hD, ?_⟩
  intro f hf m γ hγ hγStrip hγMoved x yCorrected hEq
  obtain ⟨hfSource, hfTarget, _, _, _, _, hfCylinder, _⟩ := hf e m
  exact hAllShifts m (f e m) hfSource hfTarget hfCylinder γ hγ hγStrip hγMoved x yCorrected hEq

end KnotHolonomy.ProofExecution20261113.OriginalASDActualOrdinaryEndProfilesSupplyItsMixedCoverReturn
