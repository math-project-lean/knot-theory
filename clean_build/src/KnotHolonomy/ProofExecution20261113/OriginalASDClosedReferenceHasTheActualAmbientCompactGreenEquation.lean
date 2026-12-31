import KnotHolonomy.ProofExecution20261113.OriginalASDOneNativeReferenceOperatorHasTheActualGlobalParametrix
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedInverseHasTheReferenceWeakEquationWithItsExactConnectionForcing
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceScalarWeightHasItsActualReciprocalGreenAdjoint
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDClosedReferenceHasTheActualAmbientCompactGreenEquation

universe u


open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"AGY55:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
private theorem native_scalar_delta_agrees_on_smooth_tensor_germs
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (T T' : ASDAdjoint.CovariantTensor E 0)
      (_ : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (_ : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T')
      (q : ASDGeometry.Complement G),
      (∀ᶠ p in 𝓝 q, T p = T' p) → scalarNativeDeltaCore E J g A D T q 0 = scalarNativeDeltaCore E J g A D T' q 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D T T' hT hT' q hGerm
  let P := ASDGeometry.Complement G
  let F := ASDAdjoint.AdjointModel
  let vfields := CovariantSobolev.VectorField (n := 4) (M := P)
  let σ : ASDAdjoint.Section E := fun p => T p 0
  let τ : ASDAdjoint.Section E := fun p => T' p 0
  have hσ : ASDAdjoint.SmoothSection E J σ := original_smooth_scalar_tensor_has_smooth_native_section E J T hT
  have hτ : ASDAdjoint.SmoothSection E J τ := original_smooth_scalar_tensor_has_smooth_native_section E J T' hT'
  have hFirstGerm : ∀ᶠ p in 𝓝 q, D.val σ p = D.val τ p :=
    hGerm.eventually_nhds.mono fun p hp =>
      D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((hσ p).mdifferentiableAt (by simp)) ((hτ p).mdifferentiableAt (by simp))
        univ_mem (hp.mono fun x hx => DFunLike.congr_fun hx 0)
  have hσAt (w : ASDAdjoint.Section E) (hw : ASDAdjoint.SmoothSection E J w) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] F)) ∞
        (fun p => (⟨p,D.val w p⟩ : TotalSpace (Model 4 →L[ℝ] F)
          (fun p : P => TangentSpace (𝓡 4) p →L[ℝ] ASDAdjoint.Fiber E p))) := by
    apply contMDiffOn_univ.mp
    exact D.property.1.contMDiff.contMDiff (σ := w) (by simpa using hw.contMDiffOn)
  have hFirst (R : ASDAdjoint.CovariantTensor E 0) (Z : Fin 1 → vfields) :
      CovariantSobolev.iteratedCovariantJet F g D.val R 1 Z =
        fun p => D.val (fun x => R x 0) p (Z 0 p) := by
    funext p
    simp [CovariantSobolev.iteratedCovariantJet, CovariantSobolev.covariantStep, CovariantSobolev.tensorRank]
    apply congrArg (fun s : ASDAdjoint.Section E => D.val s p (Z 0 p))
    funext x
    exact congrArg (R x) (Subsingleton.elim _ _)
  have hSecond (v : Fin 2 → TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt F g D.val T 2 q v = CovariantSobolev.jetAt F g D.val T' 2 q v := by
    let X : Fin 2 → vfields := fun i => FiberBundle.extend (Model 4) (v i)
    let Y : vfields := X 1
    have hY : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) P)) q :=
      FiberBundle.contMDiffAt_extend (𝓡 4) (Model 4) (v 1)
    have hFirstEvalGerm : ∀ᶠ p in 𝓝 q, D.val σ p (Y p) = D.val τ p (Y p) :=
      hFirstGerm.mono fun p hp => DFunLike.congr_fun hp (Y p)
    have hSecondValue :
        D.val (fun p => D.val σ p (Y p)) q = D.val (fun p => D.val τ p (Y p)) q :=
      D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (((hσAt σ hσ q).clm_bundle_apply hY).mdifferentiableAt (by simp))
        (((hσAt τ hτ q).clm_bundle_apply hY).mdifferentiableAt (by simp))
        univ_mem hFirstEvalGerm
    change CovariantSobolev.covariantStep F g D.val 1
      (CovariantSobolev.iteratedCovariantJet F g D.val T 1) X q =
        CovariantSobolev.covariantStep F g D.val 1
          (CovariantSobolev.iteratedCovariantJet F g D.val T' 1) X q
    simp only [CovariantSobolev.covariantStep, hFirst]
    apply congrArg₂ (· - ·)
    · exact DFunLike.congr_fun hSecondValue (X 0 q)
    · apply Finset.sum_congr rfl
      intro i _
      exact DFunLike.congr_fun hFirstGerm.self_of_nhds _
  change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
    CovariantSobolev.jetAt F g D.val T 2 q
      ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) =
    -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
    CovariantSobolev.jetAt F g D.val T' 2 q
      ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j])
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg ((CovariantSobolev.metricGram g q)⁻¹ i j • ·) (hSecond _)

private theorem integral_inner_toLp
    {P Z : Type*} [MeasurableSpace P]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {μ : Measure P} (a : Lp Z 2 μ) {v : P → Z} (hv : MemLp v 2 μ) :
    inner ℝ a (hv.toLp v) = ∫ p, inner ℝ (a p) (v p) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with p hp
  rw [hp]

private theorem dense_closure_inclusion {A H : Type*} [TopologicalSpace H] (core : A → H) :
    DenseRange (fun a => (⟨core a, subset_closure (mem_range_self a)⟩ : ↥(closure (range core)))) := by
  change DenseRange (Set.inclusion (subset_closure (s := Set.range core)) ∘ Set.rangeFactorization core)
  exact ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
    rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem the_same_closed_native_reference_satisfies_green_for_every_ambient_compact_core_test :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → S.BoundaryIsFlat →
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
      (fun e : Bool => e = false) →
    let P := ASDGeometry.Complement S.completion;
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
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
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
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
    let W := fun (degree k : ℕ) => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k;
    let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor S.bundle k;
    let Phys := fun (k j : ℕ) (φ : P → ℝ) (x : W k j) (c : Tensor k) =>
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint k j φ x c;
    let g := S.metricData.metric;
    let μ := S.measure;
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    let φ := S.weight;
    let Core2 := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2;
    let Jet0 := ASDDomains.JetSpace μ 0 0;
    let Native0 := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ Aref Dref 0 0;
    let Δref := scalarNativeDeltaCore S.bundle S.adjoint g Aref Dref;
    let co := fun (T : Tensor 0) (p : P) =>
      CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
        Adj g p ASDDomains.coefficientBasis (T p);
    let adjTest := fun (v : Tensor 0) (p : P) =>
      φ p • Δref (fun q => (φ q)⁻¹ • v q) p;
    ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      (Y : Submodule ℝ Jet0), (Y : Set Jet0) = Native0 →
    ∀ (encX : X ≃ₜ W 0 2) (encY : Y ≃ₜ W 0 0) (readY : Y → Tensor 0),
      (∀ y, (encY y).val = y.val) → (∀ y, Phys 0 0 φ (encY y) (readY y)) →
    let liftCore := fun (b : Core2) =>
      encX.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2 b);
    ∀ Nref : X →L[ℝ] Y,
      (∀ b : Core2, ∀ᵐ p ∂μ,
        readY (Nref (liftCore b)) p 0 = Δref (fun q => φ q • b.val.val q) p 0) →
    ∀ (a : Core2) (Kc : Set (Completion.Ambient disk)),
      IsCompact Kc → (∀ q : P, q.val ∉ Kc → a.val.val q = 0) →
      let ξ : Tensor 0 := fun p : P => (φ p)^2 • a.val.val p;
      MemLp (co ξ) 2 μ ∧ MemLp (co (adjTest ξ)) 2 μ ∧
      ∀ x : X,
        (∫ p : P, inner ℝ ((encX x).val.ofLp 0 p) (co (adjTest ξ) p) ∂μ) =
          ∫ p : P, inner ℝ ((Nref x).val.ofLp 0 p) (co ξ p) ∂μ := by
  classical
  intro K disk ν omega S hGeom _hFlat hRegular P
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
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
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI := S.completion.ambientT2
  letI := S.completion.ambientSecondCountable
  letI : BorelSpace P := ⟨rfl⟩
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    W Tensor Phys g μ Aref Dref φ Core2 Jet0 Native0 Δref co adjTest
    X _ _ _ Y _hY encX encY readY hEncY hPhysY liftCore Nref hNref a Kc hKc haZero ξ
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
  let Jt (T : Tensor 0) (k : ℕ) :=
    CovariantSobolev.weightedJet Adj g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T k
  obtain ⟨_, hWeightSmooth, hPositive, hWeightLift⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hRegular
  have hΦ (p : P) : φ p ≠ 0 := (hPositive p).1.ne'
  have hΦMeas : Measurable φ := hWeightSmooth.continuous.measurable
  have hcoScale (w : P → ℝ) (b : Tensor 0) (p : P) :
      co (fun q => w q • b q) p = w p • co b p :=
    (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
      Adj g p ASDDomains.coefficientBasis).map_smul (w p) (b p)
  have hcoZero (b : Tensor 0) : Jt b 0 = co b := by
    funext p
    have hJ : CovariantSobolev.jetAt Adj g Dref.val b 0 p = fun x => b p x := by
      funext x
      simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
        FiberBundle.extend_apply_self]
    change Jt b 0 p = co b p
    rw [show Jt b 0 p = _ from
      LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout Adj g Dref.val
        ASDDomains.coefficientBasis (fun _ => 1) b 0 p (b p) hJ]
    exact one_smul ℝ _
  have hScale (f : P → Z) (hf : MemLp f 2 μ) : MemLp (fun p => φ p • f p) 2 μ := by
    apply hf.of_le (hΦMeas.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    exact ae_of_all μ fun p => by
      change ‖φ p • f p‖ ≤ ‖f p‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hPositive p).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hPositive p).2
  have hScaleCo (b : Tensor 0) (hb : MemLp (co b) 2 μ) :
      MemLp (co (fun q => φ q • b q)) 2 μ :=
    MemLp.ae_eq (ae_of_all μ fun p => (hcoScale φ b p).symm) (hScale _ hb)
  have hCoreZero (b : Core2) : MemLp (co b.val.val) 2 μ := by
    have hb : MemLp (Jt b.val.val 0) 2 μ := b.val.property.2 (0 : Fin 3)
    rwa [hcoZero] at hb
  have hReadExact (y : Y) :
      co (readY y) =ᵐ[μ] fun p => φ p • y.val.ofLp 0 p := by
    have h := hPhysY y
    change (fun p : P => CovariantWeakSobolev.weightedTensor Adj g ASDDomains.coefficientBasis
        (fun _ => 1) (readY y) p) =ᵐ[μ] (fun p => φ p • (encY y).val.ofLp 0 p) at h
    rw [hEncY y] at h
    simpa only [co, CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul] using h
  let φb (b : Tensor 0) : Tensor 0 := fun q => φ q • b q
  have hNormCore (b : Core2) :
      (fun p : P => (Nref (liftCore b)).val.ofLp 0 p) =ᵐ[μ]
        fun p => (φ p)⁻¹ • co (Δref (φb b.val.val)) p := by
    filter_upwards [hReadExact (Nref (liftCore b)), hNref b] with p hp h
    have hTensor : readY (Nref (liftCore b)) p = Δref (φb b.val.val) p := by
      apply ContinuousMultilinearMap.ext
      intro z
      have hz : z = 0 := Subsingleton.elim _ _
      rw [hz]
      exact h
    change (Nref (liftCore b)).val.ofLp 0 p =
      (φ p)⁻¹ • co (Δref (φb b.val.val)) p
    change co (readY (Nref (liftCore b))) p = φ p • (Nref (liftCore b)).val.ofLp 0 p at hp
    change _ = (φ p)⁻¹ • (CFCMetricReadout.originalTensorReadout
      (V := AdjV) (p := 0) Adj g p ASDDomains.coefficientBasis) (Δref (φb b.val.val) p)
    rw [← hTensor]
    change _ = (φ p)⁻¹ • co (readY (Nref (liftCore b))) p
    rw [hp, smul_smul, inv_mul_cancel₀ (hΦ p), one_smul]
  have hDeltaMem (b : Core2) : MemLp (co (Δref (φb b.val.val))) 2 μ := by
    refine MemLp.ae_eq ?_ (hScale _ (Lp.memLp ((Nref (liftCore b)).val.ofLp 0)))
    filter_upwards [hNormCore b] with p hp
    change φ p • (Nref (liftCore b)).val.ofLp 0 p = co (Δref (φb b.val.val)) p
    rw [hp, smul_smul, mul_inv_cancel₀ (hΦ p), one_smul]
  have hReciprocal : (fun q => (φ q)⁻¹ • ξ q) = φb a.val.val := by
    funext q
    change (φ q)⁻¹ • ((φ q) ^ 2 • a.val.val q) = φ q • a.val.val q
    rw [smul_smul, pow_two, ← mul_assoc, inv_mul_cancel₀ (hΦ q), one_mul]
  have hξMem : MemLp (co ξ) 2 μ := by
    simpa only [ξ, φb, pow_two, mul_smul] using hScaleCo (φb a.val.val) (hScaleCo a.val.val (hCoreZero a))
  have hAdjMem : MemLp (co (adjTest ξ)) 2 μ := by
    change MemLp (co (fun p => φ p • Δref (fun q => (φ q)⁻¹ • ξ q) p)) 2 μ
    rw [hReciprocal]
    exact hScaleCo _ (hDeltaMem a)
  refine ⟨hξMem, hAdjMem, ?_⟩
  run_tac liftM (recordBoundary "TEST_AND_ADJOINT_GLOBAL_L2")
  let H := OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk
  have hH : Continuous H :=
    OriginalASDLinearizationToNativeFredholm.actualCompletedHeight_continuous disk
  obtain ⟨region, readTime, _anchor, _hregionEq, hdisj, hopen, hregion, _htimeEq,
      _htimeMeas, htime, _⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure
      S hGeom
  obtain ⟨Λ, _hAnchor, hΛ, hcutoffs⟩ :=
    OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest.the_same_original_moving_two_end_cutoff_has_compact_full_cover_green_data
      S (fun p => (hFrames p).2.2.2) hGeom region readTime hopen hdisj hregion htime
  dsimp only at hcutoffs
  obtain ⟨_, _, _, _, hχData, _⟩ := hcutoffs
  obtain ⟨upper, hUpper⟩ := hKc.bddAbove_image hH.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt upper
  let threshold : ℝ := 3 + (n : ℝ)
  have hθ : 1 < threshold := by
    dsimp [threshold]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let χA : Completion.Ambient disk → ℝ := fun y => 1 - Λ false threshold y - Λ true threshold y
  let χ : P → ℝ := fun p => χA p.val
  obtain ⟨hχSmoothA, hχCompact, hχLifts, _, _⟩ := hχData n
  have hχSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ :=
    hχSmoothA.comp (contMDiff_subtype_val (I := 𝓡 4) (U := S.completion.complementOpen))
  have hχOn (x : Completion.Ambient disk) (hx : H x < threshold) : χA x = 1 := by
    have hzero (e : Bool) : Λ e threshold x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      obtain ⟨z, hz, hxz⟩ := (hΛ e threshold hθ).2.2 hmem
      have hzH : H (ASDGeometry.openEndMap (d := disk) e z) = z.2.val :=
        OriginalASDLinearizationToNativeFredholm.actualCompletedHeight_openEnd disk e z
      change ASDGeometry.openEndMap (d := disk) e z = x at hxz
      rw [hxz] at hzH
      exact (not_le_of_gt hx) (hz.trans_eq hzH.symm)
    simp only [χA, hzero, sub_zero]
  have hχNear (p : P) (hp : p.val ∈ Kc) : χ =ᶠ[𝓝 p] (fun _ => 1) := by
    have hpH : H p.val ≤ upper := hUpper (mem_image_of_mem H hp)
    have hpθ : H p.val < threshold := by dsimp [threshold]; linarith
    have hopen : IsOpen {q : P | H q.val < threshold} :=
      isOpen_lt (hH.comp continuous_subtype_val) continuous_const
    filter_upwards [hopen.mem_nhds hpθ] with q hq
    exact hχOn q.val hq
  let ScalarLift (w : P → ℝ) : Prop :=
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource S.completion ν C.chart
      ∃ f : Model 4 → ℝ, ContDiffOn ℝ ∞ f U ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
          f z.val = w (ASDAdjoint.coverPoint ν C.chart z)) ∧
        ∀ j : ℤ, ∀ z ∈ U, f (ASDAdjoint.deckCoordinates ν j z) = f z
  have hφLift : ScalarLift φ := by
    intro s C U
    obtain ⟨w, hw, hRead, hDeck, _, _, _⟩ := hWeightLift s
    exact ⟨w, hw, hRead, hDeck⟩
  have hχLift : ScalarLift χ := by
    intro s C U
    let F := ASDGeometry.uniformizingMap S.completion ν C.chart
    obtain ⟨hl, hd⟩ := hχLifts s
    exact ⟨χA ∘ F, hl, fun _ => rfl, fun j _ hz => hd j hz⟩
  have hsmul (w : P → ℝ) (T : Tensor 0) (hw : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ w)
      (hwL : ScalarLift w) (hT : CovariantSobolev.SmoothTensor Adj T)
      (hTL : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 T) :
      CovariantSobolev.SmoothTensor Adj (fun p => w p • T p) ∧
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 (fun p => w p • T p) := by
    constructor
    · exact original_smooth_scalar_mul_tensor S.bundle S.adjoint w hw 0 T hT
    · intro s
      let C := S.atlas.charts s
      obtain ⟨η, hη, hηRead, hηDeck⟩ := hTL s
      obtain ⟨f, hf, hfRead, hfDeck⟩ := hwL s
      refine ⟨fun x => f x • η x, hf.smul hη, ?_, ?_⟩
      · intro z y
        let q := ASDAdjoint.coverPoint ν C.chart z
        change f z.val • η z.val y = C.fiberIsometry z
          (w q • T q (fun i => ASDAdjoint.coverTangent ν C.chart z (y i)))
        rw [map_smul, hηRead z y, hfRead z]
      · intro j z hz y
        change f (ASDAdjoint.deckCoordinates ν j z) •
          η (ASDAdjoint.deckCoordinates ν j z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (y i)) =
          C.isotropy j (f z • η z y)
        rw [map_smul, hfDeck j z hz, hηDeck j z hz y]
  have hmakeCore :=
    OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
      S hGeom (fun p => (hFrames p).1) (fun p => (hFrames p).2.2.2)
  have hφCore (b : Core2) (C : Set (Completion.Ambient disk)) (hC : IsCompact C)
      (hb : ∀ p : P, p.val ∉ C → b.val.val p = 0) :
      ∃ c : Core2, c.val.val = φb b.val.val := by
    obtain ⟨hs, ho⟩ := hsmul φ b.val.val hWeightSmooth hφLift b.val.property.1 b.property
    refine hmakeCore (φb b.val.val) C hC ?_ hs ho
    intro p hp
    change φ p • b.val.val p = 0
    rw [hb p hp, smul_zero]
  have hχCore (b : Core2) :
      ∃ c : Core2, c.val.val = fun p => χ p • b.val.val p := by
    obtain ⟨hs, ho⟩ := hsmul χ b.val.val hχSmooth hχLift b.val.property.1 b.property
    refine hmakeCore (fun p => χ p • b.val.val p) (tsupport χA) hχCompact ?_ hs ho
    intro p hp
    have hz : χ p = 0 := image_eq_zero_of_notMem_tsupport (f := χA) hp
    rw [hz, zero_smul]
  run_tac liftM (recordBoundary "AMBIENT_COMPACT_CUTOFF_AND_ORBIFOLD_CORE")
  let Core1 := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 1
  let lower (b : Core2) : Core1 :=
    ⟨⟨b.val.val, b.val.property.1,
        fun i => b.val.property.2 (Fin.castLE (by decide : 2 ≤ 3) i)⟩, b.property⟩
  let grad (b : Tensor 0) (p : P) :=
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension (Jt b 1 p)
  have hgrad (b : Core2) : MemLp (grad b.val.val) 2 μ := by
    let I := originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
    have hb : MemLp (Jt b.val.val 1) 2 μ := b.val.property.2 (1 : Fin 3)
    apply hb.of_le (I.continuous.comp_aestronglyMeasurable hb.aestronglyMeasurable)
    exact ae_of_all μ fun p => (I.norm_map (Jt b.val.val 1 p)).le
  have hcompact (T : Tensor 0) (C : Set (Completion.Ambient disk)) (hC : IsCompact C)
      (hT : ∀ p : P, p.val ∉ C → T p = 0) :
      IsCompact (closure ((Subtype.val : P → Completion.Ambient disk) '' {p : P | T p 0 ≠ 0})) := by
    apply hC.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hC.isClosed
    rintro _ ⟨p, hp, rfl⟩
    by_contra h
    exact hp (by rw [hT p h]; rfl)
  obtain ⟨ap, hap⟩ := hφCore a Kc hKc haZero
  have hapZero (p : P) (hp : p.val ∉ Kc) : ap.val.val p = 0 := by
    rw [hap]
    change φ p • a.val.val p = 0
    rw [haZero p hp, smul_zero]
  have hξzero (p : P) (hp : p.val ∉ Kc) : ξ p = 0 := by
    change (φ p)^2 • a.val.val p = 0
    rw [haZero p hp, smul_zero]
  have hΔzero (p : P) : Δref (0 : Tensor 0) p 0 = 0 := by
    change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g p)⁻¹ i j •
      CovariantSobolev.jetAt Adj g Dref.val (0 : Tensor 0) 2 p
        ![CovariantSobolev.tangentFrame p i, CovariantSobolev.tangentFrame p j]) = 0
    simp only [CovariantSobolev.jetAt_zero, smul_zero, Finset.sum_const_zero, neg_zero]
  have hΔaZero (p : P) (hp : p.val ∉ Kc) : Δref (φb a.val.val) p 0 = 0 := by
    have hClosed : IsClosed ((Subtype.val : P → Completion.Ambient disk) ⁻¹' Kc) :=
      hKc.isClosed.preimage continuous_subtype_val
    have hGerm : ∀ᶠ q in 𝓝 p, ap.val.val q = (0 : Tensor 0) q := by
      filter_upwards [hClosed.isOpen_compl.eventually_mem hp] with q hq
      exact hapZero q hq
    rw [← hap]
    exact (native_scalar_delta_agrees_on_smooth_tensor_germs S.bundle S.adjoint g Aref Dref
      ap.val.val 0 ap.val.property.1 (CovariantSobolev.SmoothTensor_zero Adj 0) p hGerm).trans
      (hΔzero p)
  have hValInner (T U : Tensor 0) (p : P) :
      inner ℝ (co T p) (co U p) = inner ℝ (T p 0) (U p 0) := by
    let I := CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj p ASDDomains.coefficientBasis
    calc
      _ = inner ℝ (I (T p 0)) (I (U p 0)) := by
        rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_unique]
        apply Finset.sum_congr rfl
        intro i _
        apply congrArg₂ (inner ℝ)
        all_goals
          change CovariantSobolev.metricFiberCoefficient Adj (V := AdjV)
              ASDDomains.coefficientBasis p (_ : AdjV p) i =
            CovariantSobolev.metricFiberCoefficient Adj (V := AdjV)
              ASDDomains.coefficientBasis p (_ : AdjV p) i
          apply congrArg (fun v : AdjV p => CovariantSobolev.metricFiberCoefficient Adj
            ASDDomains.coefficientBasis p v i)
          apply congrArg
          exact Subsingleton.elim _ _
      _ = _ := I.inner_map_map _ _
  let ofCore := ASDDomains.ofCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2
  let zeroX (x : X) : Lp Z 2 μ := (encX x).val.ofLp 0
  let zeroY (y : Y) : Lp Z 2 μ := y.val.ofLp 0
  have hReadCore (b : Core2) :
      (fun p : P => zeroX (liftCore b) p) =ᵐ[μ] co b.val.val := by
    change (fun p : P => ((encX (encX.symm (ofCore b))).val.ofLp 0) p) =ᵐ[μ] _
    rw [encX.apply_symm_apply]
    exact (b.val.property.2 (0 : Fin 3)).coeFn_toLp.trans
      (ae_of_all μ (congrFun (hcoZero b.val.val)))
  have hCoreGreen (b : Core2) :
      (∫ p : P, inner ℝ (zeroX (liftCore b) p) (co (adjTest ξ) p) ∂μ) =
        ∫ p : P, inner ℝ (zeroY (Nref (liftCore b)) p) (co ξ p) ∂μ := by
    obtain ⟨bc, hbc⟩ := hχCore b
    have hbcZero (p : P) (hp : p.val ∉ tsupport χA) : bc.val.val p = 0 := by
      rw [hbc]
      change χ p • b.val.val p = 0
      rw [show χ p = 0 from image_eq_zero_of_notMem_tsupport (f := χA) hp, zero_smul]
    obtain ⟨bp, hbp⟩ := hφCore bc (tsupport χA) hχCompact hbcZero
    have hbpZero (p : P) (hp : p.val ∉ tsupport χA) : bp.val.val p = 0 := by
      rw [hbp]
      change φ p • bc.val.val p = 0
      rw [hbcZero p hp, smul_zero]
    have hCutNear (p : P) (hp : p.val ∈ Kc) : ∀ᶠ q in 𝓝 p, bc.val.val q = b.val.val q := by
      filter_upwards [hχNear p hp] with q hq
      change χ q = 1 at hq
      rw [hbc]
      change χ q • b.val.val q = b.val.val q
      rw [hq, one_smul]
    have hΔeq (p : P) (hp : p.val ∈ Kc) :
        Δref (φb bc.val.val) p 0 = Δref (φb b.val.val) p 0 := by
      apply native_scalar_delta_agrees_on_smooth_tensor_germs S.bundle S.adjoint g Aref Dref
        (φb bc.val.val) (φb b.val.val)
        (hbp ▸ bp.val.property.1)
        (original_smooth_scalar_mul_tensor S.bundle S.adjoint φ hWeightSmooth 0 b.val.val b.val.property.1)
        p
      filter_upwards [hCutNear p hp] with q hq
      exact congrArg (fun v => φ q • v) hq
    have hΔbp : MemLp (Jt (Δref bp.val.val) 0) 2 μ := by
      rw [hbp, hcoZero]
      exact hDeltaMem bc
    have hΔap : MemLp (Jt (Δref ap.val.val) 0) 2 μ := by
      rw [hap, hcoZero]
      exact hDeltaMem a
    have hGreen := OriginalASDReferenceScalarWeightHasItsActualReciprocalGreenAdjoint.the_actual_weighted_reference_operator_and_reciprocal_weight_have_their_same_volume_green_identity
      S (fun p => (hFrames p).2.2.2) hGeom bc.val.val ξ (lower bp) (lower ap)
        hbp (hap.trans hReciprocal.symm)
        (hcompact bp.val.val (tsupport χA) hχCompact hbpZero)
        (hcompact ap.val.val Kc hKc hapZero)
        (hΔbp.mono_measure Measure.restrict_le_self)
        ((hgrad bp).mono_measure Measure.restrict_le_self)
        (hΔap.mono_measure Measure.restrict_le_self)
        ((hgrad ap).mono_measure Measure.restrict_le_self)
    have hPair :
        (∫ p : P, inner ℝ ((φ p)⁻¹ • Δref (φb bc.val.val) p 0) (ξ p 0) ∂μ) =
          ∫ p : P, inner ℝ (bc.val.val p 0) (φ p • Δref (φb a.val.val) p 0) ∂μ := by
      have h := hGreen.2.2
      change (∫ p : P, inner ℝ ((φ p)⁻¹ • Δref (φb bc.val.val) p 0) (ξ p 0) ∂μ) =
        ∫ p : P, inner ℝ (bc.val.val p 0)
          (φ p • Δref (fun q => (φ q)⁻¹ • ξ q) p 0) ∂μ at h
      rwa [hReciprocal] at h
    calc
      _ = ∫ p : P, inner ℝ (co b.val.val p) (co (adjTest ξ) p) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hReadCore b] with p hp
        exact congrArg (fun z : Z => inner ℝ z (co (adjTest ξ) p)) hp
      _ = ∫ p : P, inner ℝ (b.val.val p 0) (φ p • Δref (φb a.val.val) p 0) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ fun p => by
          dsimp only
          rw [hValInner]
          change inner ℝ (b.val.val p 0) (φ p • Δref (fun q => (φ q)⁻¹ • ξ q) p 0) = _
          rw [hReciprocal]
      _ = ∫ p : P, inner ℝ (bc.val.val p 0) (φ p • Δref (φb a.val.val) p 0) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ fun p => by
          dsimp only
          by_cases hp : p.val ∈ Kc
          · rw [(hCutNear p hp).self_of_nhds]
          · rw [hΔaZero p hp, smul_zero, inner_zero_right, inner_zero_right]
      _ = ∫ p : P, inner ℝ ((φ p)⁻¹ • Δref (φb bc.val.val) p 0) (ξ p 0) ∂μ := hPair.symm
      _ = ∫ p : P, inner ℝ ((φ p)⁻¹ • Δref (φb b.val.val) p 0) (ξ p 0) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ fun p => by
          dsimp only
          by_cases hp : p.val ∈ Kc
          · rw [hΔeq p hp]
          · rw [hξzero p hp]
            simp
      _ = ∫ p : P, inner ℝ ((φ p)⁻¹ • co (Δref (φb b.val.val)) p) (co ξ p) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ fun p => by
          dsimp only
          rw [real_inner_smul_left, real_inner_smul_left, hValInner]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hNormCore b] with p hp
        exact (congrArg (fun z : Z => inner ℝ z (co ξ p)) hp).symm
  run_tac liftM (recordBoundary "GREEN_ON_ACTUAL_SMOOTH_CORE")
  have hcX : Continuous zeroX :=
    (PiLp.continuous_apply 2 _ (0 : Fin 3)).comp (continuous_subtype_val.comp encX.continuous)
  have hcY : Continuous zeroY :=
    (PiLp.continuous_apply 2 _ (0 : Fin 1)).comp continuous_subtype_val
  have hDenseSob : DenseRange ofCore :=
    dense_closure_inclusion (ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ Aref Dref 0 2)
  have hDenseX : DenseRange liftCore :=
    encX.symm.surjective.denseRange.comp hDenseSob encX.symm.continuous
  intro x
  change (∫ p : P, inner ℝ (zeroX x p) (co (adjTest ξ) p) ∂μ) =
    ∫ p : P, inner ℝ (zeroY (Nref x) p) (co ξ p) ∂μ
  rw [← integral_inner_toLp _ hAdjMem, ← integral_inner_toLp _ hξMem]
  refine hDenseX.induction_on (p := fun y =>
    inner ℝ (zeroX y) (hAdjMem.toLp _) =
      inner ℝ (zeroY (Nref y)) (hξMem.toLp _)) x ?_ ?_
  · exact isClosed_eq (hcX.inner continuous_const)
      ((hcY.comp Nref.continuous).inner continuous_const)
  · intro b
    rw [integral_inner_toLp _ hAdjMem, integral_inner_toLp _ hξMem]
    exact hCoreGreen b

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDClosedReferenceHasTheActualAmbientCompactGreenEquation
