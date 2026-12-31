import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceInhomogeneousWeakEquationEntersEveryActualFullAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedInverseSuppliesItsFullAxisReferencePair
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 26000000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTransportedLocalGreenPairingGivesItsPuncturedConeEquation

universe u

open _root_.Topology OriginalASDLinearizationToNativeFredholm
open scoped InnerProductSpace
open private action average action_smooth support_weight_subset supported_smooth_weight
  continuous_of_open_support operator_scaled_sum inner_integrable_from_two_l2
  integral_deck_average packZero pack_smooth pack_support from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceInhomogeneousWeakEquationEntersEveryActualFullAxisCover

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1507:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_692dd5af47e4_B1507_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem restricted_pairing_transport
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (ι : Z → X) (p : Z → Y) (μ : Measure X) (ν : Measure Y) (baseMeasure : Measure Z)
    (A B : Set Z) (hB : MeasurableSet B)
    (hAB : A ⊆ B) (hι : MeasurableEmbedding ι)
    (hιMeasure : MeasurePreserving ι (baseMeasure.restrict A) μ)
    (hpMeasure : MeasurePreserving p (baseMeasure.restrict B) ν)
    (f : X → ℝ) (g : Y → ℝ)
    (hg : AEStronglyMeasurable g ν)
    (hPair : (f ∘ ι) =ᵐ[baseMeasure.restrict A] g ∘ p)
    (hZero : ∀ z ∈ B, z ∉ A → g (p z) = 0) :
    (∫ x, f x ∂μ) = ∫ y, g y ∂ν := by
  have hNested := Measure.restrict_restrict_of_subset (μ := baseMeasure) hAB
  have hOff : ∀ᵐ z ∂(baseMeasure.restrict B), z ∉ A → g (p z) = 0 :=
    (ae_restrict_mem hB).mono hZero
  calc
    _ = ∫ z, f (ι z) ∂(baseMeasure.restrict A) := (hιMeasure.integral_comp hι f).symm
    _ = ∫ z, g (p z) ∂(baseMeasure.restrict A) := integral_congr_ae hPair
    _ = ∫ z, g (p z) ∂(baseMeasure.restrict B) := by
      rw [← hNested]
      exact setIntegral_eq_integral_of_ae_compl_eq_zero hOff
    _ = _ := by
      rw [← hpMeasure.map_eq]
      exact (integral_map hpMeasure.measurable.aemeasurable (hpMeasure.map_eq.symm ▸ hg)).symm

run_cmd recordBoundary "RESTRICTED_REAL_PAIRING_TRANSPORT_KERNEL_READY"

set_option linter.style.haveILetI false in
private theorem delta_core_preserves_local_support :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  ∀ (A : Set P), IsClosed A →
    ∀ (V : ASDAdjoint.CovariantTensor E 0), (∀ y : P, y ∉ A → V y = 0) →
      ∀ q : P, q ∉ A → scalarNativeDeltaCore E J g Aref Dref V q = 0 := by
  classical
  intro K disk ν omega S G P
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
  intro E J g Aref Dref A hA
  let ad := ASDAdjoint.AdjointModel
  have hIter (V : ASDAdjoint.CovariantTensor E 0) (hV : ∀ q : P, q ∉ A → V q = 0) :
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
  intro V hV q hq
  have hJet (v : Fin (CovariantSobolev.tensorRank 0 2) → TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt ad g Dref.val V 2 q v = 0 :=
    hIter V hV 2 (fun i => FiberBundle.extend (Model 4) (v i)) q hq
  have hTrace : scalarNativeDeltaCore E J g Aref Dref V q = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
      CovariantSobolev.jetAt ad g Dref.val V 2 q
        ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) = 0
    simp only [hJet, smul_zero, Finset.sum_const_zero, neg_zero]
  exact hTrace

run_cmd recordBoundary "ACTUAL_NATIVE_SCALAR_DELTA_PRESERVES_CLOSED_PHYSICAL_SUPPORT"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_transported_local_green_pair_gives_the_punctured_reference_equation_on_the_original_cover :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface disk),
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
  let ad0 := ASDAdjoint.AdjointModel;
  let Adj := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad0 →L[ℝ] ad0;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad0 Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad0 Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
  let C := S.atlas.charts s;
  let U := ASDGeometry.uniformizingSource G ν C.chart;
  let V := Model 4;
  let ad := ASDAdjoint.AdjointModel;
  let Mat := Matrix (Fin 4) (Fin 4) ℝ;
  let End := ad →L[ℝ] ad;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
  let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z;
  let Nnative := fun (T : ASDAdjoint.CovariantTensor S.bundle 0) (p : P) =>
    ((S.weight p)⁻¹) • scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint (fun q => S.weight q • T q) p 0;
  ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
    (∀ h : Gamma, MapsTo (h.val.1 : V → V) U U) →
    let IsActual := fun (h : Gamma) (j : ℤ) =>
      (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
      (∀ a : ad, h.val.2 a = C.isotropy j a);
    (∀ h : Gamma, ∃ j : ℤ, IsActual h j) → (∀ j : ℤ, ∃ h : Gamma, IsActual h j) →
    (∀ (z : Z) (h : Gamma), h.val.1 z.val = z.val → h = 1) →
    ∀ (gram : V → Mat) (lower : Fin 4 → V → End) (zero : V → End),
      ContDiffOn ℝ ∞ gram U → (∀ x ∈ U, Matrix.PosDef (gram x)) →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      let Pcover := fun (theta : V → ad) (x : V) =>
        -(∑ i : Fin 4, ∑ j : Fin 4,
          ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
            fderiv ℝ (fun y => fderiv ℝ theta y (d j)) x (d i)) +
        (∑ i : Fin 4, lower i x (fderiv ℝ theta x (d i))) + zero x (theta x);
      (∀ (T : ASDAdjoint.CovariantTensor S.bundle 0) (theta : V → ad),
        CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ theta U →
        (∀ z : Z, theta z.val = C.fiberIsometry z (T (pc z) 0)) →
        ∀ z : Z, Pcover theta z.val = C.fiberIsometry z (Nnative T (pc z))) →
      let E := S.bundle;
      let J := S.adjoint;
      let g := S.metricData.metric;
      let Dref := S.nativeAdjoint;
      let μ := S.measure;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let Jet₀ := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0;
      let H := SU2HilbertTrace.HilbertSU2;
      let I := AdjointModelIdentification.modelIdentification.val;
      let val := fun (v : Tensor) (q : P) =>
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
          ad g q ASDDomains.coefficientBasis (v q) : Jet₀);
      let Δref := scalarNativeDeltaCore E J g S.reference.val.val Dref;
      let adjTest := fun (v : Tensor) (q : P) =>
        S.weight q • Δref (fun r => (S.weight r)⁻¹ • v r) q;
      let NativeTest := fun (O : Set P) (v : Tensor) =>
        CovariantSobolev.SmoothTensor ad v ∧
        ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ O ∧ ∀ q : P, q ∉ Kc → v q = 0;
      let AX : Set V := {x | ASDGeometry.normalProjection x = 0};
      ∀ (e : Bool) (q₀ : P),
        let ec := originalComplementAdaptedChart G C.chart q₀;
        ∀ (O : Set P) (W : Set V),
          IsOpen O → O ⊆ ec.target →
          (∀ q ∈ O, ∃ (z : UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
          IsOpen W → IsCompact (closure W) → closure W ⊆ U →
          (∀ h : Gamma, MapsTo (h.val.1 : V → V) W W) →
          (∀ z : Z, z.val ∈ closure W → pc z ∈ O) →
          ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
            (∀ z : Z, w z.val = S.weight (pc z)) →
            (∀ (h : Gamma) x, x ∈ U → w (h.val.1 x) = w x) →
          let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
          let flat := (volume : Measure V).restrict W;
          let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
          let mZ := (((volume : Measure V).comap (Subtype.val : Z → V)).withDensity
            (fun z => ENNReal.ofReal (ρ z.val))).restrict (Subtype.val ⁻¹' W);
          let Qstar := fun (v : V → ad) (x : V) =>
            (w x)^2 • Pcover (fun y => ((w y)⁻¹)^2 • v y) x;
          ∀ (Read : P → Jet₀ →L[ℝ] H),
            (∀ q ∈ O, ∀ v : Tensor,
              Read q (val v q) = I (originalActualAdjointEndCoefficient E e q (v q 0))) →
          ∀ (uH fH : Lp H 2 (μ.restrict O)) (uG fG : Lp ad 2 phys),
            ((fun z : Z => I (originalActualAdjointEndCoefficient E e (pc z)
              ((C.fiberIsometry z).symm (uG z.val)))) =ᵐ[mZ] fun z => uH (pc z)) →
            ((fun z : Z => I (originalActualAdjointEndCoefficient E e (pc z)
              ((C.fiberIsometry z).symm (fG z.val)))) =ᵐ[mZ] fun z => fH (pc z)) →
            (∀ v : Tensor, NativeTest O v →
              (∫ q : P, inner ℝ (uH q) (Read q (val (adjTest v) q)) ∂(μ.restrict O)) =
                ∫ q : P, inner ℝ (fH q) (Read q (val v q)) ∂(μ.restrict O)) →
            ∀ v : V → ad, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W \ AX →
              Integrable (fun x : V => inner ℝ (uG x) (Qstar v x)) phys ∧
              Integrable (fun x : V => inner ℝ (fG x) (v x)) phys ∧
              (∫ x : V, inner ℝ (uG x) (Qstar v x) ∂phys) =
                ∫ x : V, inner ℝ (fG x) (v x) ∂phys := by
  classical
  intro K disk ν omega S hGeom s G P
  -- Install the original bundle and measurable-space instances before opening the chart contract.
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
  intro ad0 Adj Tan AdjMap TanMap hAdj hTan hφ hφPos C U V ad Mat End dir Z pc Nnative
    Gamma iGamma hGammaU IsActual hFromDeck hToDeck hFree gram lower zero hGram hGramPos
    hLower hZero Pcover hOperator
  letI : Fintype Gamma := iGamma
  have hPrimal :=
    (OriginalASDReferenceInhomogeneousWeakEquationEntersEveryActualFullAxisCover.the_two_native_values_satisfy_the_same_inhomogeneous_reference_weak_equation_on_the_full_axis
      S hGeom s hAdj hTan hφ hφPos Gamma hGammaU hFromDeck hToDeck hFree
      gram lower zero hGram hGramPos hLower hZero hOperator).1
  intro E J g Dref μ Tensor Jet₀ H I val Δref adjTest NativeTest AX
    e q₀ ec O W hO hOtarget hEnd hW hWcompact hWU hMaps hTarget
    w hw hwPos hwRead hwDeck rho flat phys mZ Qstar Read hRead uH fH uG fG hReadU hReadF hGreen
  let φ := S.weight
  let act (h : Gamma) (ξ : V → ad) (x : V) := h.val.2 (ξ (h.val.1.symm x))
  let Q : Set V := closure W
  let inc : Z → V := Subtype.val
  let density : V → ℝ≥0∞ := fun x => ENNReal.ofReal (rho x)
  let fullZ : Measure Z := ((volume : Measure V).comap inc).withDensity (density ∘ inc)
  have hWsub : W ⊆ U := subset_closure.trans hWU
  have hOffOpen : IsOpen Z := original_off_axis_source_isOpen G ν C.chart
  have hIncEmbed : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOffOpen.measurableSet
  obtain ⟨_,_,_,hDensity⟩ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hGeom.metric.1 (S.metricData.surfaceMetrics s)
  obtain ⟨_,_,hDeckPres,⟨_,hi,_,_,hHiTop,_,hUpperD⟩,hIncl⟩ :=
    hDensity Gamma (fun h => by obtain ⟨k,hk,_⟩ := hFromDeck h; exact ⟨k,hk⟩)
      W hW hWcompact hMaps
  have hWOff : W \ AX ⊆ Z := by
    intro x hx
    exact (Set.ext_iff.mp (original_off_axis_source_eq ν C.chart) x).mpr
      ⟨hWsub hx.1,hx.2⟩
  have hIncMP : MeasurePreserving inc mZ phys := hIncl Z hOffOpen.measurableSet hWOff
  have hPhysAC : phys ≪ flat := withDensity_absolutelyContinuous _ _
  let HasPush (B : ASDGeometry.AdaptedNormalChart G) : Prop :=
    let ZB := ASDAdjoint.OffAxisSource (G := G) ν B
    let incl : ZB → V := Subtype.val
    MeasurePreserving (ASDAdjoint.coverPoint ν B)
      (((volume : Measure V).comap incl).withDensity (density ∘ incl))
      (μ.restrict (originalComplementAdaptedChart G B q₀).target)
  have hC : C.chart = S.metricData.normalCharts s := hGeom.atlasReduction.1 s
  have hOld : HasPush (S.metricData.normalCharts s) :=
    (OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values.actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2.{u,0}
      S hGeom s q₀).2.1
  have hFull : HasPush C.chart := hC.symm ▸ hOld
  have hPhi : MeasurePreserving pc fullZ (μ.restrict ec.target) := hFull
  have hPcO : MeasurePreserving pc (fullZ.restrict (pc ⁻¹' O)) (μ.restrict O) := by
    have h := hPhi.restrict_preimage hO.measurableSet
    rw [Measure.restrict_restrict hO.measurableSet, inter_eq_left.mpr hOtarget] at h
    exact h
  have hMW : MeasurableSet (inc ⁻¹' W) := hIncEmbed.measurable hW.measurableSet
  have hAEMW : ∀ᵐ z ∂mZ, z ∈ inc ⁻¹' W := ae_restrict_mem hMW
  have hAEO : ∀ᵐ z ∂mZ, pc z ∈ O :=
    hAEMW.mono (fun z hz => hTarget z (subset_closure hz))
  let ReadFiber (q : P) : Adj q →L[ℝ] H :=
    I.toContinuousLinearEquiv.toContinuousLinearMap.comp (originalActualAdjointEndCoefficientLinear E e q)
  have hReadFiber (q : P) (a : Adj q) :
      ReadFiber q a = I (originalActualAdjointEndCoefficient E e q a) :=
    congrArg I (original_actual_adjoint_end_coefficient_linear_full_value E e q a)
  have hNorm (q : P) (hq : q ∈ O) (a : Adj q) : ‖ReadFiber q a‖ = ‖a‖ := by
    obtain ⟨z,hz,_,hzq⟩ := hEnd q hq
    subst q
    rw [hReadFiber,I.norm_map]
    exact original_actual_adjoint_end_coefficient_norm E e z hz a
  let readIso (q : P) (hq : q ∈ O) : Adj q →ₗᵢ[ℝ] H :=
    ⟨(ReadFiber q).toLinearMap,hNorm q hq⟩
  have hBase (q : P) (hq : q ∈ O) :
      q.val ∈ (if e then E.outer else E.inner).baseSet := by
    obtain ⟨z,hz,_,hzq⟩ := hEnd q hq
    rw [← hzq]
    let ep : UnitS3 × Completion.EndTime := (z.1, Completion.positiveTimeToEndTime z.2)
    cases e
    · exact E.inner_end ⟨ep,rfl⟩
    · exact E.outer_end ⟨ep,rfl⟩
  have hMeasRead (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) :
      AEStronglyMeasurable (fun q : P => Read q (val T q)) (μ.restrict O) := by
    have hSec := original_smooth_scalar_tensor_section E J T hT
    have hCont : ContinuousOn (fun q : P => ReadFiber q (T q 0)) O := by
      intro q hq
      rw [show (fun r : P => ReadFiber r (T r 0)) =
          fun r => I (originalActualAdjointEndCoefficient E e r (T r 0)) from
        funext (fun r => hReadFiber r (T r 0))]
      have hc := original_actual_local_smooth_adjoint_end_coefficient E J e
        (fun r => T r 0) q (hBase q hq) (hSec q)
      exact (I.continuous.continuousAt.comp hc.continuousAt).continuousWithinAt
    apply (hCont.aestronglyMeasurable hO.measurableSet).congr
    exact (ae_restrict_mem hO.measurableSet).mono (fun q hq => (hReadFiber q _).trans (hRead q hq T).symm)
  run_tac liftM (recordBoundary "EXACT_RESTRICTED_NATIVE_HAAR_PUSH_AND_END_ISOMETRY")
  let k (h : Gamma) : ℤ := Classical.choose (hFromDeck h)
  have hk (h : Gamma) := Classical.choose_spec (hFromDeck h)
  let deckZ (h : Gamma) (z : Z) : Z :=
    ⟨ASDAdjoint.deckCoordinates ν (k h) z.val,C.deck_source (k h) z.val z.property.1,
      by rw [C.deck_base (k h) z.val z.property.1]; exact z.property.2⟩
  have hDZ (h : Gamma) (z : Z) : inc (deckZ h z) = h.val.1 (inc z) := ((hk h).1 _).symm
  have hDBase (h : Gamma) (z : Z) : pc (deckZ h z) = pc z :=
    Subtype.ext (C.deck_base (k h) z.val z.property.1)
  have hDMeas (h : Gamma) : Measurable (deckZ h) := by
    apply hIncEmbed.measurable_comp_iff.mp
    change Measurable (fun z : Z => inc (deckZ h z))
    simp_rw [hDZ]
    exact h.val.1.continuous.measurable.comp hIncEmbed.measurable
  have hDMP (h : Gamma) : MeasurePreserving (deckZ h) mZ mZ := by
    refine ⟨hDMeas h,hIncEmbed.map_injective ?_⟩
    rw [Measure.map_map hIncEmbed.measurable (hDMeas h), hIncMP.map_eq]
    change Measure.map (fun z : Z => inc (deckZ h z)) mZ = phys
    simp_rw [hDZ]
    change Measure.map ((h.val.1 : V → V) ∘ inc) mZ = phys
    rw [← Measure.map_map h.val.1.continuous.measurable hIncEmbed.measurable,hIncMP.map_eq]
    exact (hDeckPres h).2.2.map_eq
  have hDeckRead (h : Gamma) (z : Z) (a : ad) :
      ReadFiber (pc (deckZ h z)) ((C.fiberIsometry (deckZ h z)).symm (h.val.2 a)) =
        ReadFiber (pc z) ((C.fiberIsometry z).symm a) := by
    have hFib := C.deck_fibers (k h) z (deckZ h z) rfl (hDBase h z) ((C.fiberIsometry z).symm a)
    rw [LinearIsometryEquiv.apply_symm_apply,← (hk h).2 a] at hFib
    have hInv := (C.fiberIsometry (deckZ h z)).injective
      ((C.fiberIsometry (deckZ h z)).apply_symm_apply (h.val.2 a) |>.trans hFib.symm)
    rw [hInv]
    have hTransport (q r : P) (he : q = r) (v : Adj r) :
        ReadFiber q (he.symm ▸ v) = ReadFiber r v := by
      cases he
      rfl
    exact hTransport _ _ (hDBase h z) _
  have hInvariant (rG : Lp ad 2 phys) (rH : Lp H 2 (μ.restrict O))
      (hr : (fun z : Z => I (originalActualAdjointEndCoefficient E e (pc z)
        ((C.fiberIsometry z).symm (rG z.val)))) =ᵐ[mZ] fun z => rH (pc z)) (h : Gamma) :
      act h (fun x : V => rG x) =ᵐ[phys] (fun x : V => rG x) := by
    let b := h⁻¹
    let pred (x : V) : Prop := act h (fun y : V => rG y) x = rG x
    change ∀ᵐ x ∂phys, pred x
    rw [← hIncMP.map_eq]
    apply hIncEmbed.ae_map_iff.mpr
    have hrb := (hDMP b).quasiMeasurePreserving.ae hr
    filter_upwards [hr,hrb,hAEO] with z hz hzb hzO
    change I (originalActualAdjointEndCoefficient E e (pc (deckZ b z))
      ((C.fiberIsometry (deckZ b z)).symm (rG (inc (deckZ b z))))) =
        rH (pc (deckZ b z)) at hzb
    rw [← hReadFiber, hDZ] at hzb
    have he : ReadFiber (pc (deckZ b z)) ((C.fiberIsometry (deckZ b z)).symm (rG (b.val.1 (inc z)))) =
        ReadFiber (pc (deckZ b z)) ((C.fiberIsometry (deckZ b z)).symm (b.val.2 (rG (inc z)))) := by
      calc
        _ = rH (pc (deckZ b z)) := hzb
        _ = rH (pc z) := congrArg (fun q : P => rH q) (hDBase b z)
        _ = ReadFiber (pc z) ((C.fiberIsometry z).symm (rG (inc z))) :=
          hz.symm.trans (hReadFiber _ _).symm
        _ = _ := (hDeckRead b z _).symm
    have hbO : pc (deckZ b z) ∈ O := (hDBase b z).symm ▸ hzO
    have he' := (C.fiberIsometry (deckZ b z)).symm.injective ((readIso _ hbO).injective he)
    change h.val.2 (rG (h.val.1.symm (inc z))) = rG (inc z)
    change rG (h.val.1.symm (inc z)) = h.val.2.symm (rG (inc z)) at he'
    rw [he',h.val.2.apply_symm_apply]
  have hVinv := hInvariant uG uH hReadU
  have hFinv := hInvariant fG fH hReadF
  run_tac liftM (recordBoundary "SAME_MEASURED_COLOR_VALUES_ARE_DECK_EQUIVARIANT")
  have hSymPres (h : Gamma) : MeasurePreserving (h.val.1.symm : V → V) phys phys := by
    simpa only [Subgroup.coe_inv,Prod.fst_inv,LinearIsometryEquiv.inv_def] using
      (hDeckPres h⁻¹).2.2
  have hAEW : ∀ᵐ x ∂phys, x ∈ W :=
    hPhysAC.ae_le (ae_restrict_mem hW.measurableSet (μ := (volume : Measure V)))
  have hFlatFin : flat univ < ⊤ := by
    change ((volume : Measure V).restrict W) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hWcompact.measure_lt_top
  have hPhysFin : phys univ < ⊤ := (hUpperD univ).trans_lt (by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top hHiTop.lt_top hFlatFin)
  letI : IsFiniteMeasure phys := ⟨hPhysFin⟩
  intro ξ hξsmooth hξcompact hξoff
  have hξ := And.intro hξsmooth (And.intro hξcompact (hξoff.trans sdiff_subset))
  let ξavg : V → ad := average Gamma ξ
  have hAct (h : Gamma) : ContDiff ℝ ∞ (act h ξ) := action_smooth h hξ.1
  have hAvg : ContDiff ℝ ∞ ξavg := (ContDiff.sum (fun h _ => hAct h)).const_smul _
  let OrbitSupp : Set V := ⋃ h : Gamma, (h.val.1 : V → V) '' tsupport ξ
  have hOrbitCompact : IsCompact OrbitSupp :=
    isCompact_iUnion (fun h => hξ.2.1.image h.val.1.continuous)
  have hAvgOrbit : tsupport ξavg ⊆ OrbitSupp := by
    apply closure_minimal _ hOrbitCompact.isClosed
    intro x hx
    by_contra hn
    apply hx
    change (Fintype.card Gamma : ℝ)⁻¹ • (∑ h : Gamma, act h ξ x) = 0
    have hSum : (∑ h : Gamma, act h ξ x) = 0 := by
      apply Finset.sum_eq_zero
      intro h _
      have ht : h.val.1.symm x ∉ tsupport ξ := fun htx =>
        hn (mem_iUnion.mpr ⟨h,h.val.1.symm x,htx,h.val.1.apply_symm_apply x⟩)
      change h.val.2 (ξ (h.val.1.symm x)) = 0
      rw [image_eq_zero_of_notMem_tsupport ht,map_zero]
    rw [hSum,smul_zero]
  have hAvgCompact : IsCompact (tsupport ξavg) :=
    hOrbitCompact.of_isClosed_subset (isClosed_tsupport ξavg) hAvgOrbit
  have hAvgOff : tsupport ξavg ⊆ W \ AX := by
    intro x hx
    obtain ⟨h,z,hz,rfl⟩ := mem_iUnion.mp (hAvgOrbit hx)
    have hzZ := hWOff (hξoff hz)
    have hn := ((Set.ext_iff.mp (original_off_axis_source_eq ν C.chart) _).mp
      (deckZ h ⟨z,hzZ⟩).property).2
    change ASDGeometry.normalProjection (inc (deckZ h ⟨z,hzZ⟩)) ≠ 0 at hn
    rw [hDZ] at hn
    exact ⟨hMaps h (hξoff hz).1,hn⟩
  have hAvgW : tsupport ξavg ⊆ W := hAvgOff.trans sdiff_subset
  have hAvgDeck (h : Gamma) (x : V) : ξavg (h.val.1 x) = h.val.2 (ξavg x) := by
    have he (y : V) : h.val.2 (∑ k : Gamma, act k ξ (h.val.1.symm y)) =
        ∑ k : Gamma, act k ξ y := by
      rw [map_sum]
      apply Fintype.sum_equiv (Equiv.mulLeft h)
      intro k
      rfl
    have hx := he (h.val.1 x)
    rw [h.val.1.symm_apply_apply] at hx
    change (Fintype.card Gamma : ℝ)⁻¹ • (∑ k : Gamma, act k ξ (h.val.1 x)) =
      h.val.2 ((Fintype.card Gamma : ℝ)⁻¹ • (∑ k : Gamma, act k ξ x))
    rw [map_smul,hx]
  let recip (v : V → ad) : V → ad := fun x => ((w x)⁻¹)^2 • v x
  have hU : IsOpen U := C.uniformizing_open
  have hRecCoef : ContDiffOn ℝ ∞ (fun x => ((w x)⁻¹)^2) U :=
    (hw.inv (fun x hx => (hwPos x hx).ne')).pow 2
  have hRecSmooth : ContDiff ℝ ∞ (recip ξ) :=
    supported_smooth_weight hU hRecCoef hξ.1 (hξ.2.2.trans hWsub)
  have hRecAvgSmooth : ContDiff ℝ ∞ (recip ξavg) :=
    supported_smooth_weight hU hRecCoef hAvg (hAvgW.trans hWsub)
  have hRecAvgSupp : tsupport (recip ξavg) ⊆ tsupport ξavg := support_weight_subset _ _
  have hRecAvgDeck (h : Gamma) (x : V) :
      recip ξavg (h.val.1 x) = h.val.2 (recip ξavg x) := by
    change ((w (h.val.1 x))⁻¹)^2 • ξavg (h.val.1 x) =
      h.val.2 (((w x)⁻¹)^2 • ξavg x)
    by_cases hx : x ∈ U
    · have he := congrArg₂ (fun (a : ℝ) (q : ad) => (a⁻¹)^2 • q)
        (hwDeck h x hx) (hAvgDeck h x)
      exact he.trans (map_smul h.val.2 (((w x)⁻¹)^2) (ξavg x)).symm
    · have h0 : ξavg x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hx' => hx (hWsub (hAvgW hx')))
      have h1 : ξavg (h.val.1 x) = 0 :=
        (hAvgDeck h x).trans ((congrArg h.val.2 h0).trans (map_zero _))
      simp only [h0,h1,smul_zero,map_zero]
  have hPackSupport : tsupport (packZero (recip ξavg)) ⊆ tsupport ξavg :=
    (pack_support _).trans hRecAvgSupp
  have hPackComp : HasCompactSupport (packZero (recip ξavg)) :=
    hAvgCompact.of_isClosed_subset (isClosed_tsupport _) hPackSupport
  have hPackW : tsupport (packZero (recip ξavg)) ⊆ W := hPackSupport.trans hAvgW
  have hPackDeck (k : ℤ) (x : V) (v : Fin 0 → V) :
      packZero (recip ξavg) (ASDAdjoint.deckCoordinates ν k x)
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) x (v i)) =
        C.isotropy k (packZero (recip ξavg) x v) := by
    obtain ⟨h,hx,hv⟩ := hToDeck k
    change recip ξavg (ASDAdjoint.deckCoordinates ν k x) = C.isotropy k (recip ξavg x)
    rw [← hx x,hRecAvgDeck h x,hv]
  let aa : Tensor := actualOriginalCoverTensorDescend S hGeom s 0 (packZero (recip ξavg))
  obtain ⟨_,hNativeS,hAASmooth,_,hTheta⟩ :=
    OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas.the_same_full_axis_equivariant_scalar_cutoff_descends_and_is_smooth_in_the_actual_atlas
      S hGeom s (packZero (recip ξavg)) (pack_smooth hRecAvgSmooth) hPackComp
      (hPackW.trans hWsub) hPackDeck
  let F := ASDGeometry.uniformizingMap G ν C.chart
  let Kc := F '' tsupport ξavg
  let PhysSupp : Set P := Subtype.val ⁻¹' Kc
  have hFC : ContinuousOn F U :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hx => hx)
  have hKc : IsCompact Kc := hAvgCompact.image_of_continuousOn (hFC.mono (hAvgW.trans hWsub))
  have hKcRange : Kc ⊆ range (Subtype.val : P → _) := by
    rintro _ ⟨x,hx,rfl⟩
    let z : Z := ⟨x,hWOff (hAvgOff hx)⟩
    exact ⟨pc z,rfl⟩
  have hPhysComp : IsCompact PhysSupp :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hKc hKcRange
  have hPhysO : PhysSupp ⊆ O := by
    intro q hq
    obtain ⟨x,hx,hEq⟩ := hq
    have hxZ : x ∈ Z := ⟨hWsub (hAvgW hx),fun hBad => q.property (hEq ▸ hBad)⟩
    let z : Z := ⟨x,hxZ⟩
    have hz : pc z = q := Subtype.ext hEq
    rw [← hz]
    exact hTarget z (subset_closure (hAvgW hx))
  have hAAS (q : P) (hq : q ∉ PhysSupp) : aa q = 0 := by
    exact hNativeS q (fun h => hq (Set.image_mono hPackSupport h))
  have hAARead (z : Z) : recip ξavg z.val = C.fiberIsometry z (aa (pc z) 0) := by
    have h := hTheta z (0 : Fin 0 → V)
    change C.fiberIsometry z
      (actualOriginalCoverTensorDescend S hGeom s 0 (packZero (recip ξavg)) (pc z)
        (fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart z ((0 : Fin 0 → V) i))) =
        recip ξavg z.val at h
    have he : (fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart z ((0 : Fin 0 → V) i)) =
        (0 : Fin 0 → TangentSpace (𝓡 4) (pc z)) := Subsingleton.elim _ _
    rw [he] at h
    exact h.symm
  run_tac liftM (recordBoundary "SAME_RECIPROCAL_AVERAGE_DESCENDS_TO_COMPACT_NATIVE_TEST")
  let nativeXi : Tensor := fun p => (φ p)^2 • aa p
  have hTestScale (p : P) : (φ p)⁻¹ • nativeXi p = φ p • aa p := by
    dsimp only [nativeXi]
    rw [smul_smul,pow_two,← mul_assoc,inv_mul_cancel₀ (hφPos p).ne',one_mul]
  have hAdjScale (p : P) : adjTest nativeXi p 0 = (φ p)^2 • Nnative aa p := by
    change φ p • Δref (fun q => (φ q)⁻¹ • nativeXi q) p 0 = _
    rw [funext hTestScale]
    change φ p • Δref (fun q => φ q • aa q) p 0 =
      (φ p)^2 • ((φ p)⁻¹ • Δref (fun q => φ q • aa q) p 0)
    rw [smul_smul,pow_two,mul_assoc,mul_inv_cancel₀ (hφPos p).ne',mul_one]
  have hNativeTestRead (z : Z) : ξavg z.val = C.fiberIsometry z (nativeXi (pc z) 0) := by
    change ξavg z.val = C.fiberIsometry z
      ((φ (pc z))^2 • aa (pc z) 0)
    rw [map_smul, ← hAARead z]
    change ξavg z.val = (φ (pc z))^2 • (((w z.val)⁻¹)^2 • ξavg z.val)
    rw [hwRead z,smul_smul,← mul_pow,mul_inv_cancel₀ (hφPos (pc z)).ne',one_pow,one_smul]
  have hNativeAdjRead (z : Z) : Qstar ξavg z.val = C.fiberIsometry z (adjTest nativeXi (pc z) 0) := by
    rw [hAdjScale,map_smul,← hOperator aa (recip ξavg) hAASmooth
      hRecAvgSmooth.contDiffOn hAARead z]
    change (w z.val)^2 • Pcover (recip ξavg) z.val =
      (φ (pc z))^2 • Pcover (recip ξavg) z.val
    rw [hwRead z]
  run_tac liftM (recordBoundary "EXACT_WEIGHTED_NATIVE_GREEN_TEST_READS")
  have hNativeSmooth : CovariantSobolev.SmoothTensor ad nativeXi :=
    original_smooth_scalar_mul_tensor E J (fun q => (φ q)^2) (hφ.pow 2) 0 _ hAASmooth
  run_tac liftM (recordBoundary "NATIVE_COMPACT_TEST_IS_SMOOTH")
  have hNativeAdjSmooth : CovariantSobolev.SmoothTensor ad (adjTest nativeXi) := by
    have hwProd := original_smooth_scalar_mul_tensor E J φ hφ 0 _ hAASmooth
    have hΔ := original_scalar_native_delta_core_smooth E J g S.reference.val.val Dref
      (fun q => φ q • aa q) hwProd
    change CovariantSobolev.SmoothTensor ad (fun q => φ q • Δref (fun r => (φ r)⁻¹ • nativeXi r) q)
    rw [funext hTestScale]
    exact original_smooth_scalar_mul_tensor E J φ hφ 0 _ hΔ
  run_tac liftM (recordBoundary "NATIVE_ADJOINT_TEST_IS_SMOOTH")
  have hTest : NativeTest O nativeXi := by
    refine ⟨hNativeSmooth,PhysSupp,hPhysComp,hPhysO,?_⟩
    intro p hp
    change (φ p)^2 • aa p = 0
    rw [hAAS p hp]
    exact smul_zero (A := TangentSpace (𝓡 4) p [×0]→L[ℝ] ASDAdjoint.Fiber E p) ((φ p)^2)
  have hAdjNativeTest : NativeTest O (adjTest nativeXi) := by
    refine ⟨hNativeAdjSmooth,PhysSupp,hPhysComp,hPhysO,?_⟩
    intro p hp
    have hRecTestZero (r : P) (hr : r ∉ PhysSupp) : (φ r)⁻¹ • nativeXi r = 0 := by
      rw [hTestScale,hAAS r hr]
      exact smul_zero (A := TangentSpace (𝓡 4) r [×0]→L[ℝ] ASDAdjoint.Fiber E r) (φ r)
    have hΔzero : Δref (fun r => (φ r)⁻¹ • nativeXi r) p = 0 :=
      delta_core_preserves_local_support S PhysSupp hPhysComp.isClosed _ hRecTestZero p hp
    change φ p • Δref (fun r => (φ r)⁻¹ • nativeXi r) p = 0
    rw [hΔzero]
    exact smul_zero (A := TangentSpace (𝓡 4) p [×0]→L[ℝ] ASDAdjoint.Fiber E p) (φ p)
  have hAvgAdjSupp : tsupport (Qstar ξavg) ⊆ tsupport ξavg :=
    (support_weight_subset (fun x => (w x)^2) (Pcover (recip ξavg))).trans
      ((hPrimal (recip ξavg) hRecAvgSmooth).2.1.trans hRecAvgSupp)
  run_tac liftM (recordBoundary "NATIVE_TEST_AND_ADJOINT_HAVE_THE_EXACT_COVER_READS")
  have hTransfer (rG : Lp ad 2 phys) (rH : Lp H 2 (μ.restrict O)) (T : Tensor) (θ : V → ad)
      (hReadR : (fun z : Z => I (originalActualAdjointEndCoefficient E e (pc z)
        ((C.fiberIsometry z).symm (rG z.val)))) =ᵐ[mZ] fun z => rH (pc z))
      (hReadT : ∀ z : Z, θ z.val = C.fiberIsometry z (T (pc z) 0))
      (hTW : tsupport θ ⊆ W) (hT : NativeTest O T) :
      (∫ x : V, inner ℝ (rG x) (θ x) ∂phys) =
        ∫ p : P, inner ℝ (rH p) (Read p (val T p)) ∂(μ.restrict O) := by
    let ip (p : P) : ℝ := inner ℝ (rH p) (Read p (val T p))
    let ig (x : V) : ℝ := inner ℝ (rG x) (θ x)
    have hOffZero (z : Z) (hz : z ∉ inc ⁻¹' W) (hzO : pc z ∈ O) : ip (pc z) = 0 := by
      have hθ0 : θ z.val = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hTW h))
      have hT0 : T (pc z) 0 = 0 :=
        (C.fiberIsometry z).injective ((hReadT z).symm.trans (hθ0.trans (map_zero _).symm))
      change inner ℝ (rH (pc z)) (Read (pc z) (val T (pc z))) = 0
      rw [hRead (pc z) hzO T, ← hReadFiber,hT0,map_zero,inner_zero_right]
    have hLiftPair : (fun z : Z => ig (inc z)) =ᵐ[mZ] ip ∘ pc := by
      filter_upwards [hReadR,hAEO] with z hz hzO
      change inner ℝ (rG z.val) (θ z.val) = inner ℝ (rH (pc z)) (Read (pc z) (val T (pc z)))
      rw [hRead (pc z) hzO T, ← hz, ← hReadFiber, ← hReadFiber, hReadT z]
      change inner ℝ (rG z.val) (C.fiberIsometry z (T (pc z) 0)) =
        inner ℝ (readIso (pc z) hzO ((C.fiberIsometry z).symm (rG z.val)))
          (readIso (pc z) hzO (T (pc z) 0))
      rw [(readIso (pc z) hzO).inner_map_map]
      calc
        _ = inner ℝ (C.fiberIsometry z ((C.fiberIsometry z).symm (rG z.val)))
            (C.fiberIsometry z (T (pc z) 0)) := by rw [LinearIsometryEquiv.apply_symm_apply]
        _ = _ := (C.fiberIsometry z).inner_map_map _ _
    have hInt : AEStronglyMeasurable ip (μ.restrict O) :=
      (Lp.aestronglyMeasurable rH).inner (hMeasRead T hT.1)
    exact restricted_pairing_transport inc pc phys (μ.restrict O) fullZ
      (inc ⁻¹' W) (pc ⁻¹' O) (hPhi.measurable hO.measurableSet)
      (fun z hz => hTarget z (subset_closure hz)) hIncEmbed hIncMP hPcO
      ig ip hInt hLiftPair (fun z hz hzw => hOffZero z hzw hz)
  have hAvgEq : (∫ x : V, inner ℝ (uG x) (Qstar ξavg x) ∂phys) =
      ∫ x : V, inner ℝ (fG x) (ξavg x) ∂phys := by
    rw [hTransfer uG uH (adjTest nativeXi) (Qstar ξavg) hReadU hNativeAdjRead
        (hAvgAdjSupp.trans hAvgW) hAdjNativeTest,
      hTransfer fG fH nativeXi ξavg hReadF hNativeTestRead hAvgW hTest]
    exact hGreen nativeXi hTest
  run_tac liftM (recordBoundary "SAME_NATIVE_GREEN_TRANSFERS_BOTH_ORIGINAL_COLOR_PAIRINGS")
  have hWeightInv (h : Gamma) (x : V) (hx : x ∈ U) : w (h.val.1.symm x) = w x := by
    simpa only [Subgroup.coe_inv,Prod.fst_inv,LinearIsometryEquiv.inv_def] using hwDeck h⁻¹ x hx
  have hRecDeck (h : Gamma) : recip (act h ξ) = action h (recip ξ) := by
    funext x
    change ((w x)⁻¹)^2 • h.val.2 (ξ (h.val.1.symm x)) =
      h.val.2 (((w (h.val.1.symm x))⁻¹)^2 • ξ (h.val.1.symm x))
    rw [map_smul]
    by_cases hx : x ∈ U
    · rw [hWeightInv h x hx]
    · have hInvOut : h.val.1.symm x ∉ U := by
        intro hIn
        apply hx
        simpa only [LinearIsometryEquiv.apply_symm_apply] using hGammaU h hIn
      have hZeroAt : ξ (h.val.1.symm x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hIn => hInvOut (hWsub (hξ.2.2 hIn)))
      rw [hZeroAt,map_zero,smul_zero,smul_zero]
  have hQprops := hPrimal (recip ξ) hRecSmooth
  have hQcont : ContinuousOn (Qstar ξ) W :=
    ((hw.continuousOn.pow 2).smul hQprops.1.continuousOn).mono hWsub
  have hQsupp : tsupport (Qstar ξ) ⊆ tsupport ξ :=
    (support_weight_subset (fun x => (w x)^2) (Pcover (recip ξ))).trans
      (hQprops.2.1.trans (support_weight_subset (fun x => ((w x)⁻¹)^2) ξ))
  have hQdeck (h : Gamma) (x : V) (hx : x ∈ U) :
      Qstar (act h ξ) x = action h (Qstar ξ) x := by
    have hPoint := hQprops.2.2 h x hx
    change Pcover (action h (recip ξ)) x = h.val.2 (Pcover (recip ξ) (h.val.1.symm x)) at hPoint
    change (w x)^2 • Pcover (recip (act h ξ)) x =
      h.val.2 ((w (h.val.1.symm x))^2 • Pcover (recip ξ) (h.val.1.symm x))
    rw [hRecDeck h,hPoint,map_smul,hWeightInv h x hx]
  let c := (Fintype.card Gamma : ℝ)⁻¹
  have hRecAvg : recip ξavg = fun x => c • ∑ h : Gamma, recip (act h ξ) x := by
    funext x
    change ((w x)⁻¹)^2 • (c • ∑ h : Gamma, act h ξ x) =
      c • ∑ h : Gamma, ((w x)⁻¹)^2 • act h ξ x
    rw [smul_comm, Finset.smul_sum]
  have hAvgQ (x : V) (hx : x ∈ W) : Qstar ξavg x = average Gamma (Qstar ξ) x := by
    have hLinear :
        Pcover (recip ξavg) x = c • ∑ h : Gamma, Pcover (recip (act h ξ)) x := by
      rw [hRecAvg]
      exact operator_scaled_sum gram lower zero (fun h : Gamma => recip (act h ξ))
        (fun h => (hRecDeck h).symm ▸ action_smooth h hRecSmooth) c x
    calc
      Qstar ξavg x = (w x)^2 • (c • ∑ h : Gamma, Pcover (recip (act h ξ)) x) :=
        congrArg (fun a : ad => (w x)^2 • a) hLinear
      _ = c • ∑ h : Gamma, Qstar (act h ξ) x := by rw [smul_comm, Finset.smul_sum]
      _ = average Gamma (Qstar ξ) x :=
        congrArg (fun a : ad => c • a)
          (Finset.sum_congr rfl (fun h _ => hQdeck h x (hWsub hx)))
  have hQcompact : HasCompactSupport (Qstar ξ) :=
    hξ.2.1.of_isClosed_subset (isClosed_tsupport (Qstar ξ)) hQsupp
  have hQglobal : Continuous (Qstar ξ) := continuous_of_open_support hW hQcont (hQsupp.trans hξ.2.2)
  have hQlp : MemLp (Qstar ξ) 2 phys := hQglobal.memLp_of_hasCompactSupport hQcompact
  have hξlp : MemLp ξ 2 phys := hξ.1.continuous.memLp_of_hasCompactSupport hξ.2.1
  refine ⟨inner_integrable_from_two_l2 phys (Lp.memLp uG) hQlp,
    inner_integrable_from_two_l2 phys (Lp.memLp fG) hξlp,?_⟩
  calc
    _ = ∫ x : V, inner ℝ (uG x) (average Gamma (Qstar ξ) x) ∂phys :=
      (integral_deck_average phys hSymPres uG (Qstar ξ) (Lp.memLp _) hQlp hVinv).symm
    _ = ∫ x : V, inner ℝ (uG x) (Qstar ξavg x) ∂phys :=
      integral_congr_ae (hAEW.mono fun x hx => congrArg (inner ℝ (uG x)) (hAvgQ x hx).symm)
    _ = ∫ x : V, inner ℝ (fG x) (ξavg x) ∂phys := hAvgEq
    _ = _ := integral_deck_average phys hSymPres fG ξ (Lp.memLp _) hξlp hFinv

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDTransportedLocalGreenPairingGivesItsPuncturedConeEquation
