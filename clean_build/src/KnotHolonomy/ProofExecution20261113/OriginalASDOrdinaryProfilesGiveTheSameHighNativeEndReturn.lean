import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryEndReturnsTheSameHighScalarOnItsActualWindow
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndWindowsUseOnlyThreeBaseCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedInverseHasTheReferenceWeakEquationWithItsExactConnectionForcing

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryProfilesGiveTheSameHighNativeEndReturn

universe u

private theorem smooth_coordinate_extension
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P]
    (a : P) (L : Model 4 ≃L[ℝ] Model 4) (ball : Set (Model 4))
    (hBall : IsOpen ball) (β : P → ℝ) (hβ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β)
    (hCompact : HasCompactSupport β) :
    let c := extChartAt (𝓡 4) a;
    let coord := fun z : Model 4 => c a + L z;
    let qMap := fun z : Model 4 => c.symm (coord z);
    (∀ z ∈ ball, coord z ∈ c.target) →
    tsupport β ⊆ qMap '' ball →
    ∃ (Q : Set (Model 4)) (χ : Model 4 → ℝ),
      IsCompact Q ∧ Q ⊆ ball ∧ (∀ q ∉ qMap '' Q, β q = 0) ∧
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Q ∧ (∀ z ∈ ball, χ z = β (qMap z)) := by
  classical
  intro c coord qMap hTarget hSupp
  let readCoord := fun q : P => L.symm (c q - c a)
  let Q := readCoord '' tsupport β
  have hReadCoord (z : Model 4) (hz : z ∈ ball) : readCoord (qMap z) = z := by
    change L.symm (c (c.symm (coord z)) - c a) = z
    rw [c.right_inv (hTarget z hz)]
    change L.symm (c a + L z - c a) = z
    rw [add_sub_cancel_left, L.symm_apply_apply]
  have hSuppSource : tsupport β ⊆ c.source := by
    intro q hq
    obtain ⟨z, hz, rfl⟩ := hSupp hq
    exact c.map_target (hTarget z hz)
  have hCoordContinuous : ContinuousOn readCoord (tsupport β) :=
    L.symm.continuous.continuousOn.comp
      (((continuousOn_extChartAt (I := 𝓡 4) a).mono hSuppSource).sub continuousOn_const)
      (fun _ _ => Set.mem_univ _)
  have hQ : IsCompact Q := hCompact.image_of_continuousOn hCoordContinuous
  have hQBall : Q ⊆ ball := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hSupp hq
    rwa [hReadCoord z hz]
  have hSuppImage : tsupport β ⊆ qMap '' Q := by
    intro q hq
    obtain ⟨z, hz, rfl⟩ := hSupp hq
    refine ⟨z, ?_, rfl⟩
    exact ⟨qMap z, hq, hReadCoord z hz⟩
  have hβZero (q : P) (hq : q ∉ qMap '' Q) : β q = 0 := by
    by_contra hqβ
    exact hq (hSuppImage (subset_closure (show q ∈ Function.support β from hqβ)))
  have hCoordSmooth : ContDiff ℝ ∞ coord :=
    contDiff_const.add L.toContinuousLinearMap.contDiff
  have hQMapSmooth : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ qMap ball :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) a).comp
      hCoordSmooth.contMDiff.contMDiffOn hTarget
  have hβOn : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ β (Set.univ : Set P) := hβ.contMDiffOn
  have hPullSmooth : ContDiffOn ℝ ∞ (β ∘ qMap) ball :=
    (hβOn.comp hQMapSmooth (fun _ _ => Set.mem_univ _)).contDiffOn
  let χ := ball.piecewise (β ∘ qMap) 0
  have hχOn (z : Model 4) (hz : z ∈ ball) : χ z = β (qMap z) :=
    Set.piecewise_eq_of_mem _ _ _ hz
  have hχZero (z : Model 4) (hz : z ∉ Q) : χ z = 0 := by
    by_cases hzb : z ∈ ball
    · rw [hχOn z hzb]
      by_contra hNonzero
      exact hz ⟨qMap z, subset_closure (show qMap z ∈ Function.support β from hNonzero),
        hReadCoord z hzb⟩
    · exact Set.piecewise_eq_of_notMem _ _ _ hzb
  have hχSupp : tsupport χ ⊆ Q := by
    refine closure_minimal ?_ hQ.isClosed
    intro z hz
    by_contra hOutside
    exact hz (hχZero z hOutside)
  have hχSmooth : ContDiff ℝ ∞ χ := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ Q
    · have hNear : ∀ᶠ w in 𝓝 z, w ∈ ball := hBall.mem_nhds (hQBall hz)
      exact (hPullSmooth.contDiffAt hNear).congr_of_eventuallyEq
        (hNear.mono fun w hw => hχOn w hw)
    · have hNear : ∀ᶠ w in 𝓝 z, w ∉ Q := hQ.isClosed.isOpen_compl.mem_nhds hz
      exact (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
        (hNear.mono fun w hw => hχZero w hw)
  exact ⟨Q, χ, hQ, hQBall, hβZero, hχSmooth, hχSupp, hχOn⟩

private theorem shifted_inverse_agrees
    {P : Type*} [TopologicalSpace P] {f g : OpenPartialHomeomorph P P}
    (hSource : f.source = g.source) (hForward : EqOn f g f.source) :
    EqOn f.symm g.symm f.target := by
  intro p hp
  have hx := f.map_target hp
  have hgx : f.symm p ∈ g.source := hSource ▸ hx
  have hEq : g (f.symm p) = p := (hForward hx).symm.trans (f.right_inv hp)
  calc
    f.symm p = g.symm (g (f.symm p)) := (g.left_inv hgx).symm
    _ = g.symm p := congrArg (fun q => g.symm q) hEq

private theorem shifted_window_congr {P : Type*} {f g : P → P} {tail : Set P}
    (hInv : EqOn f g tail) (W : Set P) :
    {q : P | q ∈ tail ∧ f q ∈ W} = {q : P | q ∈ tail ∧ g q ∈ W} := by
  ext q
  change (q ∈ tail ∧ f q ∈ W) ↔ (q ∈ tail ∧ g q ∈ W)
  by_cases hq : q ∈ tail
  · simp [hq, hInv hq]
  · simp [hq]

private theorem shifted_cutoff_congr {P : Type*} {f g : P → P} (tail : Set P)
    [DecidablePred (· ∈ tail)] (hInv : EqOn f g tail) (β : P → ℝ) :
    tail.piecewise (β ∘ f) 0 = tail.piecewise (β ∘ g) 0 := by
  funext q
  by_cases hq : q ∈ tail
  · simp only [Set.piecewise_eq_of_mem _ _ _ hq, Function.comp_apply, hInv hq]
  · simp only [Set.piecewise_eq_of_notMem _ _ _ hq]

set_option linter.unusedVariables false in
private theorem the_original_smooth_base_cutoff_returns_the_same_high_scalar_under_the_canonical_end_shift :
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
      ∀ (e : Bool) (a : P) (Uend : Set P), IsOpen Uend → a ∈ Uend → Uend ⊆ region e →
          ∀ (ATime : Set ℝ), MeasurableSet ATime →
          (∀ q ∈ Uend, readTime e q ∈ ATime) →
          ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (readTime e) Uend →
          let V := Model 4;
          let c := extChartAt (𝓡 4) a;
          let U := AdjointTensorChartReadout.chartDomain E J a;
          let W0 := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0);
          let box := {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
            let s := S.order;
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
                ∃ (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] ad) (Uhat : Set V) (radius : ℝ),
                  let coord := fun z : V => c a + L z;
                  let qMap := fun z : V => c.symm (coord z);
                  let Ω := c.source ∩ c ⁻¹' (coord '' Uhat);
                  IsOpen Uhat ∧ (0 : V) ∈ Uhat ∧ closure Uhat ⊆ coord ⁻¹' U ∩ box ∧
                  IsOpen Ω ∧ Ω ⊆ Uend ∧
                  0 < radius ∧ Metric.closedBall (0 : V) radius ⊆ Uhat ∧
                  let ball := Metric.ball (0 : V) radius;
                  ∀ (β : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β →
                    HasCompactSupport β → tsupport β ⊆ qMap '' ball →
                    ∃ D : ℝ, 0 < D ∧
                      ∀ (shift : ℝ) (hShift : 0 ≤ shift),
                        let tail := {q : P | q ∈ region e ∧ 1 + shift < readTime e q};
                        ∀ f : OpenPartialHomeomorph P P,
                          f.source = region e → f.target = tail →
                          (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
                            (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
                            f (ASDGeometry.endPoint G e z hz) =
                              ASDGeometry.endPoint G e (originalCylinderTimeShift shift hShift z)
                                (original_actual_end_time_shift_preserves_complement G e z hz shift hShift)) →
                          let target := {q : P | q ∈ tail ∧ f.symm q ∈ Ω};
                          let targetWhole := {q : P | q ∈ tail ∧ f.symm q ∈ Uend};
                          let strip := {q : P | q ∈ tail ∧ readTime e q - shift ∈ ATime};
                          let α : P → ℝ := by classical exact tail.piecewise (β ∘ f.symm) 0;
                          target ⊆ strip ∧ IsOpen targetWhole ∧
                          ∀ (x : X 2) (y : X (s - 1)), (L₀ x).val.ofLp 0 = y.val.ofLp 0 →
                            (∀ v : Tensor, Test targetWhole v →
                              (∫ q : P, inner ℝ (x.val.ofLp 0 q) (val (T v) q) ∂(μ.restrict targetWhole)) =
                                ∫ q : P, inner ℝ ((Nref x).val.ofLp 0 q) (val v q) ∂(μ.restrict targetWhole)) →
                            ∃ moved : X (s + 1),
                              (fun q : P => moved.val.ofLp 0 q) =ᵐ[μ]
                                (fun q => α q • x.val.ofLp 0 q) ∧
                              (∀ j : Fin (s + 1 + 1), ∀ᵐ q ∂μ,
                                q ∉ strip → moved.val.ofLp j q = 0) ∧
                              ‖moved‖ ^ 2 ≤ D *
                                ((∑ i : Fin 3, ∫ q in strip, ‖x.val.ofLp i q‖ ^ 2 ∂μ) +
                                  (∑ i : Fin (s - 1 + 1), ∫ q in strip, ‖y.val.ofLp i q‖ ^ 2 ∂μ)) := by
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
    region readTime hOpenReg hRegion hTime Z H I Tensor val dref T Test
    e a Uend hUendOpen haUend hUendSub ATime hATime hUTime hTimeSmooth
    V c U W0 box s Jet Native C2 C0 jet2 jet0 hs XA hXA A aH DA hASmooth hARead
    X hX L₀ Nref hNativeRef hNativeDiff
  obtain ⟨L, R, Uhat, radius, hUhat, hCenter, hInside, hΩOpen, hΩUend, hRadius,
    hClosedUhat, hCutoff⟩ :=
    OriginalASDOrdinaryEndReturnsTheSameHighScalarOnItsActualWindow.the_same_original_scalar_returns_with_all_high_jets_on_a_shifted_regular_window
      S hGeom reducible hRegular hWeights hFrames region readTime hOpenReg hRegion hTime
      e a Uend hUendOpen haUend hUendSub ATime hATime hUTime hTimeSmooth
      hs XA hXA A aH DA hASmooth hARead X hX L₀ Nref hNativeRef hNativeDiff
  refine ⟨L, R, Uhat, radius, hUhat, hCenter, hInside, hΩOpen, hΩUend, hRadius,
    hClosedUhat, ?_⟩
  intro ball β hβ hCompact hSupp
  have hBallUhat : ball ⊆ Uhat := Metric.ball_subset_closedBall.trans hClosedUhat
  have hTargetChart (z : Model 4) (hz : z ∈ ball) :
      extChartAt (𝓡 4) a a + L z ∈ (extChartAt (𝓡 4) a).target :=
    (hInside (subset_closure (hBallUhat hz))).1.1
  obtain ⟨Q, χ, hQ, hQBall, hβZero, hχ, hχSupp, hχOn⟩ :=
    smooth_coordinate_extension a L ball Metric.isOpen_ball β hβ hCompact hTargetChart hSupp
  obtain ⟨D, hD, hShifted⟩ :=
    hCutoff Q hQ hQBall β χ hβ.continuous.measurable hβZero hχ hχSupp hχOn
  refine ⟨D, hD, ?_⟩
  intro shift hShift tail f hfSource _hfTarget hfFormula target targetWhole strip α
  obtain ⟨fParent, hParentSource, hParentTarget, hParentFormula, hParent⟩ := hShifted shift hShift
  have hForward : EqOn fParent f fParent.source := by
    intro q hq
    obtain ⟨z, hz, ht, rfl⟩ := (hRegion e q).mp (hParentSource ▸ hq)
    exact (hParentFormula z ht hz).trans (hfFormula z ht hz).symm
  have hInv : EqOn fParent.symm f.symm tail := by
    intro q hq
    have hParentTail : fParent.target = tail := hParentTarget
    exact shifted_inverse_agrees (hParentSource.trans hfSource.symm) hForward
      (hParentTail.symm ▸ hq)
  have hTargetEq : {q : P | q ∈ tail ∧ fParent.symm q ∈
      (c.source ∩ c ⁻¹' ((fun z : V => c a + L z) '' Uhat))} = target :=
    shifted_window_congr hInv _
  have hWholeEq : {q : P | q ∈ tail ∧ fParent.symm q ∈ Uend} = targetWhole :=
    shifted_window_congr hInv Uend
  have hCutoffEq : tail.piecewise (β ∘ fParent.symm) 0 = α :=
    shifted_cutoff_congr tail hInv β
  rw [hTargetEq, hWholeEq, hCutoffEq] at hParent
  exact hParent

private theorem shifted_small_strip_eq {P : Type*} (region : Set P) (time : P → ℝ)
    (shift : ℝ) :
    {q : P | q ∈ {p : P | p ∈ region ∧ 1 + shift < time p} ∧
      time q - shift ∈ Ioo (23/16 : ℝ) (49/16)} =
    {q : P | q ∈ region ∧ time q ∈ Ioo ((23/16 : ℝ) + shift) (49/16 + shift)} := by
  ext q
  change ((q ∈ region ∧ 1 + shift < time q) ∧
    (23/16 : ℝ) < time q - shift ∧ time q - shift < 49/16) ↔
    q ∈ region ∧ (23/16 : ℝ) + shift < time q ∧ time q < 49/16 + shift
  constructor
  · rintro ⟨⟨hq, _⟩, hlo, hhi⟩
    exact ⟨hq, by linarith only [hlo], by linarith only [hhi]⟩
  · rintro ⟨hq, hlo, hhi⟩
    exact ⟨⟨hq, by linarith only [hlo]⟩, by linarith only [hlo], by linarith only [hhi]⟩

private theorem shifted_profile_eq {P : Type*} [TopologicalSpace P]
    (f : OpenPartialHomeomorph P P) (tail big : Set P)
    [DecidablePred (· ∈ tail)] (hTarget : f.target = tail)
    (hBigTail : big ⊆ tail) (β γ : P → ℝ) (hγ : tsupport γ ⊆ big)
    (hMove : ∀ q ∈ f.source, γ (f q) = β q) :
    tail.piecewise (β ∘ f.symm) 0 = γ := by
  classical
  funext q
  by_cases hq : q ∈ tail
  · have hqt : q ∈ f.target := hTarget.symm ▸ hq
    have hMoveBack := hMove (f.symm q) (f.map_target hqt)
    rw [f.right_inv hqt] at hMoveBack
    simpa only [Set.piecewise_eq_of_mem _ _ _ hq, Function.comp_apply] using hMoveBack.symm
  · rw [Set.piecewise_eq_of_notMem _ _ _ hq]
    symm
    by_contra hNonzero
    exact hq (hBigTail (hγ (subset_closure (show q ∈ Function.support γ from hNonzero))))

private theorem restrict_native_slot_energy_mono {P F : Type*}
    [MeasurableSpace P] [NormedAddCommGroup F] {μ : Measure P} {small big : Set P}
    (hSub : small ⊆ big) (v : Lp F 2 μ) :
    (∫ q in small, ‖v q‖ ^ 2 ∂μ) ≤ ∫ q in big, ‖v q‖ ^ 2 ∂μ := by
  have hv : Integrable (fun q => ‖v q‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  exact integral_mono_measure (Measure.restrict_mono hSub le_rfl)
    (Eventually.of_forall (fun _ => sq_nonneg _)) (hv.mono_measure Measure.restrict_le_self)

set_option linter.unusedVariables false in
theorem the_actual_ordinary_base_profiles_return_the_same_higher_native_scalar_on_each_strip :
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
      ∀ (e : Bool) (a : P) (Uend : Set P), IsOpen Uend → a ∈ Uend → Uend ⊆ region e →
          (∀ q ∈ Uend, readTime e q ∈ Ioo (23/16 : ℝ) (49/16)) →
          Continuous (readTime e) →
          ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (readTime e) Uend →
          let V := Model 4;
          let c := extChartAt (𝓡 4) a;
          let U := AdjointTensorChartReadout.chartDomain E J a;
          let W0 := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0);
          let box := {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
            let s := S.order;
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
                    ∀ y : X 0,
                      let d := WithLp.ofLp (Rlow.symm y);
                      (∫ q : P, inner ℝ (d.1.val.ofLp 0 q) (val (T v) q) ∂(μ.restrict U)) =
                        ∫ q : P, inner ℝ ((y - gR d.2 - (L₀ - Nref) d.1).val.ofLp 0 q)
                          (val v q) ∂(μ.restrict U)) →
                ∃ (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] ad) (Uhat : Set V) (radius : ℝ),
                  let coord := fun z : V => c a + L z;
                  let qMap := fun z : V => c.symm (coord z);
                  let Ω := c.source ∩ c ⁻¹' (coord '' Uhat);
                  IsOpen Uhat ∧ (0 : V) ∈ Uhat ∧ closure Uhat ⊆ coord ⁻¹' U ∩ box ∧
                  IsOpen Ω ∧ Ω ⊆ Uend ∧
                  0 < radius ∧ Metric.closedBall (0 : V) radius ⊆ Uhat ∧
                  let ball := Metric.ball (0 : V) radius;
                  ∀ (β : Fin 3 → P → ℝ),
                    (∀ j, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (β j) ∧ HasCompactSupport (β j) ∧
                      tsupport (β j) ⊆ qMap '' ball) →
                    ∃ D > (0 : ℝ),
                      ∀ (m : ℕ),
                        let mode := if m = 0 then (0 : Fin 3) else if m = 1 then 1 else 2;
                        let big := {q : P | q ∈ region e ∧ readTime e q ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)};
                        let small := {q : P | q ∈ region e ∧ readTime e q ∈ Ioo ((23/16 : ℝ)+m) (49/16+m)};
                        let tail := {q : P | q ∈ region e ∧ 1+(m : ℝ) < readTime e q};
                        ∀ (f : OpenPartialHomeomorph P P), f.source = region e → f.target = tail →
                          (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
                            (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
                            let hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m;
                            f (ASDGeometry.endPoint G e z hz) =
                              ASDGeometry.endPoint G e (originalCylinderTimeShift (m : ℝ) hm z)
                                (original_actual_end_time_shift_preserves_complement G e z hz (m : ℝ) hm)) →
                          ∀ (γ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ γ → tsupport γ ⊆ big →
                            (∀ q ∈ region e, γ (f q) = β mode q) →
                            ∀ (x : X 2) (y : X (s-1)), (L₀ x).val.ofLp 0 = y.val.ofLp 0 →
                              ∃ moved : X (s+1),
                                ((fun q : P => moved.val.ofLp 0 q) =ᵐ[μ] fun q => γ q • x.val.ofLp 0 q) ∧
                                (∀ j : Fin (s+1+1), ∀ᵐ q ∂μ, q ∉ big → moved.val.ofLp j q = 0) ∧
                                ‖moved‖^2 ≤ D *
                                  ((∑ j : Fin 3, ∫ q in big, ‖x.val.ofLp j q‖^2 ∂μ) +
                                    (∑ j : Fin (s-1+1), ∫ q in small, ‖y.val.ofLp j q‖^2 ∂μ)) := by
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
    region readTime hOpenReg hRegion hTime Z H I Tensor val dref T Test
    e a Uend hUendOpen haUend hUendSub hUTime _hTimeContinuous hTimeSmooth
    V c U W0 box s Jet Native C2 C0 jet2 jet0 hs XA hXA A aH DA hASmooth hARead
    X hX L₀ Nref hNativeRef hNativeDiff gR Rlow hBlock hGreen
  have hRefWeak (W : Set P) (hW : IsOpen W) (v : Tensor) (hv : Test W v) (x : X 2) :
      (∫ q : P, inner ℝ (x.val.ofLp 0 q) (val (T v) q) ∂(μ.restrict W)) =
        ∫ q : P, inner ℝ ((Nref x).val.ofLp 0 q) (val v q) ∂(μ.restrict W) := by
    let d : WithLp 2 (X 2 × ℝ) := WithLp.toLp 2 (x, (0 : ℝ))
    have hAt := hGreen W hW v hv (Rlow d)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hAt
    have hCancel : Rlow d - gR (WithLp.ofLp d).2 - (L₀ - Nref) (WithLp.ofLp d).1 =
        Nref x := by
      rw [hBlock]
      change L₀ x + gR 0 - gR 0 - (L₀ - Nref) x = Nref x
      rw [map_zero, add_zero, sub_zero, _root_.sub_apply]
      exact sub_sub_cancel (L₀ x) (Nref x)
    rw [hCancel] at hAt
    exact hAt
  let ATime := Ioo (23/16 : ℝ) (49/16)
  have hATime : MeasurableSet ATime := measurableSet_Ioo
  obtain ⟨L, R, Uhat, radius, hUhat, hCenter, hInside, hΩOpen, hΩUend, hRadius,
    hClosedUhat, hCutoff⟩ :=
    the_original_smooth_base_cutoff_returns_the_same_high_scalar_under_the_canonical_end_shift
      S hGeom reducible hRegular hWeights hFrames region readTime hOpenReg hRegion hTime
      e a Uend hUendOpen haUend hUendSub ATime hATime hUTime hTimeSmooth
      hs XA hXA A aH DA hASmooth hARead X hX L₀ Nref hNativeRef hNativeDiff
  refine ⟨L, R, Uhat, radius, hUhat, hCenter, hInside, hΩOpen, hΩUend, hRadius,
    hClosedUhat, ?_⟩
  intro ball β hβ
  have hProfileBound (j : Fin 3) :=
    hCutoff (β j) (hβ j).1 (hβ j).2.1 (hβ j).2.2
  choose Dprofile hDprofilePos hDprofile using hProfileBound
  let D := ∑ j : Fin 3, Dprofile j
  have hDle (j : Fin 3) : Dprofile j ≤ D :=
    Finset.single_le_sum (fun i _ => (hDprofilePos i).le) (Finset.mem_univ j)
  refine ⟨D, (hDprofilePos 0).trans_le (hDle 0), ?_⟩
  intro m mode big small tail f hfSource hfTarget hfFormula
    γ _hγSmooth hγSupport hMove x y hEq
  have hSmallBig : small ⊆ big := by
    rintro q ⟨hq, hlo, hhi⟩
    exact ⟨hq, by linarith only [hlo], by linarith only [hhi]⟩
  have hBigTail : big ⊆ tail := by
    rintro q ⟨hq, hlo, _⟩
    exact ⟨hq, by linarith only [hlo]⟩
  obtain ⟨_, hWholeOpen, hReturn⟩ :=
    hDprofile mode (m : ℝ) (Nat.cast_nonneg m) f hfSource hfTarget hfFormula
  obtain ⟨moved, hRead, hSlots, hBound⟩ :=
    hReturn x y hEq (fun v hv => hRefWeak _ hWholeOpen v hv x)
  have hAlphaEq (decideTail : DecidablePred (· ∈ tail)) :
      @Set.piecewise P (fun _ => ℝ) tail (β mode ∘ f.symm) 0 decideTail = γ :=
    @shifted_profile_eq P _ f tail big decideTail hfTarget hBigTail (β mode) γ hγSupport
      (fun q hq => hMove q (hfSource ▸ hq))
  have hStripEq :
      {q : P | q ∈ {p : P | p ∈ region e ∧ 1 + (m : ℝ) < readTime e p} ∧
        readTime e q - (m : ℝ) ∈ ATime} = small :=
    shifted_small_strip_eq (region e) (readTime e) (m : ℝ)
  rw [hAlphaEq] at hRead
  rw [hStripEq] at hSlots hBound
  have hSupport (j : Fin (s + 1 + 1)) :
      ∀ᵐ q ∂μ, q ∉ big → moved.val.ofLp j q = 0 := by
    filter_upwards [hSlots j] with q hq
    exact fun hOutside => hq (fun hIn => hOutside (hSmallBig hIn))
  let xSmall := ∑ j : Fin 3, ∫ q in small, ‖x.val.ofLp j q‖ ^ 2 ∂μ
  let xBig := ∑ j : Fin 3, ∫ q in big, ‖x.val.ofLp j q‖ ^ 2 ∂μ
  let ySmall := ∑ j : Fin (s - 1 + 1), ∫ q in small, ‖y.val.ofLp j q‖ ^ 2 ∂μ
  have hLowEnergy : xSmall ≤ xBig := by
    apply Finset.sum_le_sum
    intro j _
    exact restrict_native_slot_energy_mono hSmallBig (x.val.ofLp j)
  have hXNonneg : 0 ≤ xBig :=
    Finset.sum_nonneg (fun j _ => integral_nonneg (fun q => sq_nonneg ‖x.val.ofLp j q‖))
  have hYNonneg : 0 ≤ ySmall :=
    Finset.sum_nonneg (fun j _ => integral_nonneg (fun q => sq_nonneg ‖y.val.ofLp j q‖))
  refine ⟨moved, hRead, hSupport, ?_⟩
  calc
    ‖moved‖ ^ 2 ≤ Dprofile mode * (xSmall + ySmall) := hBound
    _ ≤ Dprofile mode * (xBig + ySmall) :=
      mul_le_mul_of_nonneg_left (add_le_add hLowEnergy le_rfl) (hDprofilePos mode).le
    _ ≤ D * (xBig + ySmall) :=
      mul_le_mul_of_nonneg_right (hDle mode) (add_nonneg hXNonneg hYNonneg)

end KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryProfilesGiveTheSameHighNativeEndReturn
