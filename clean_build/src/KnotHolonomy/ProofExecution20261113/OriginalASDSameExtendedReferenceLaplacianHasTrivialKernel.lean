import KnotHolonomy.ProofExecution20261113.OriginalASDSameCartanExtensionPreservesTheReferenceScalarIndex
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceExtendedScalarGraphHasItsActualCovariantGradient
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceExtendedDomainHasItsActualWeightedEnergyPairingRead
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothExtendedScalarHasItsActualGlobalGreenEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceExtendedWeakGradientHasTrivialKernel
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDActualScalarCokernelHasItsReciprocalWeightAndCartanPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameExtendedReferenceLaplacianHasTrivialKernel

universe u v


set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1374:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9ccb809361dd_B1374_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions → S.BoundaryIsFlat →
  S.EndWeightConditions (fun e : Bool => e = false) →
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
    (∀ s : Completion.Surface disk, ∃ f : Model 4 → ℝ,
      ContDiffOn ℝ ∞ f
        (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        f z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      (∀ (k : ℤ) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        f (ASDAdjoint.deckCoordinates ν k z) = f z) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < f z))
    →
  let W := fun (degree k : ℕ) => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k;
  let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor S.bundle k;
  let Phys := fun (k j : ℕ) (φ : P → ℝ) (x : W k j) (c : Tensor k) =>
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint k j φ x c;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e (z : cyl) => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∀ (A : S.Solution) (aRef : Tensor 1) (aH : W 1 S.order),
      Phys 1 (S.order-1) (fun _ => 1) A.val aRef →
      Phys 1 S.order S.weight aH aRef →
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    let Ac := ASDAdjoint.addToConnection S.bundle Aref aRef;
    ∀ (Aactual : ASDConfiguration.SmoothSU2Connection S.bundle), Aactual.val.val = Ac →
    ∀ (DA : ASDAdjoint.NativeAdjointConnection S.bundle S.adjoint Ac) (model : ASDAdjoint.ModelIdentification),
    ∀ (X Y : Type v)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (encX : X ≃ₜ W 0 2) (encY : Y ≃ₜ W 0 0)
      (readX : X → Tensor 0) (readY : Y → Tensor 0),
      (∀ x, Phys 0 2 S.weight (encX x) (readX x)) →
      (∀ y, Phys 0 0 S.weight (encY y) (readY y)) →
      (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
      (∀ x y (c : ℝ), readY (x+c•y) = readY x+c•readY y) →
      let Δref := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Aref Dref;
      let ΔA := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Ac DA;
      let Core2 := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 2;
      let liftCore := fun (a : Core2) =>
        encX.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 2 a);
      let physicalCore := fun (a : Core2) (p : P) => S.weight p • a.val.val p;
      (∀ a : Core2, readX (liftCore a) = physicalCore a ∧
        CovariantSobolev.SmoothTensor ad (physicalCore a)) →
      ∀ (Nref : X →L[ℝ] Y) (Qref : Y →L[ℝ] X),
        (∀ a : Core2, ∀ᵐ p ∂S.measure,
          readY (Nref (liftCore a)) p 0 = Δref (physicalCore a) p 0) →
        IsCompactOperator (ContinuousLinearMap.id ℝ X - Qref.comp Nref : X →L[ℝ] X) →
        IsCompactOperator (ContinuousLinearMap.id ℝ Y - Nref.comp Qref : Y →L[ℝ] Y) →
      ∀ (ζ : ASDAdjoint.CovariantTensor S.bundle 0),
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
          (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) (region false) →
        (∀ q ∈ region false, ∀ i : Fin 4,
          CovariantSobolev.jetAt ad g S.nativeAdjoint.val ζ 1 q
            ![CovariantSobolev.tangentFrame q i] = 0) →
        (∀ q ∈ region false, ‖ζ q 0‖ = 1) →
      let μ := S.measure;
      let b := ASDDomains.coefficientBasis;
      let D := WithLp 2 (X × ℝ);
      ∃ (χR : P → ℝ),
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χR ∧ tsupport χR ⊆ region false ∧
        (∀ p, 0 ≤ χR p ∧ χR p ≤ 1) ∧
        (∀ p, p ∉ region false → χR p = 0) ∧
        (∀ p ∈ region false, 3 ≤ r false p → χR p = 1) ∧
        (∀ (z : cyl) (hz : off false z), 1 < z.2.val →
          χR (ASDGeometry.endPoint S.completion false z hz) = Real.smoothTransition (z.2.val-2)) ∧
        let cR : Tensor 0 := fun p => χR p • ζ p;
        let readD : D → Tensor 0 := fun x => readX (WithLp.ofLp x).1 + (WithLp.ofLp x).2 • cR;
        ∃ (L₀ Lref Pert : X →L[ℝ] Y) (gR : ℝ →L[ℝ] Y) (L : D →L[ℝ] Y),
          CovariantSobolev.SmoothTensor Adj cR ∧
          MemLp (CovariantWeakSobolev.weightedTensor Adj g b (fun q => (S.weight q)⁻¹) (ΔA cR)) 2 μ ∧
          L₀ = Lref + Pert ∧
          (∀ x, CovariantSobolev.SmoothTensor Adj (readX x) →
            ∀ᵐ q ∂μ, readY (Lref x) q 0 = Δref (readX x) q 0 ∧
              readY (Pert x) q 0 = ΔA (readX x) q 0 - Δref (readX x) q 0 ∧
              readY (L₀ x) q 0 = ΔA (readX x) q 0) ∧
          (∀ x : D, L x = L₀ (WithLp.ofLp x).1 + gR (WithLp.ofLp x).2) ∧
          (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gR c) q 0 = ΔA (c • cR) q 0) ∧
          (∀ x : D, CovariantSobolev.SmoothTensor Adj (readD x) →
            ∀ᵐ q ∂μ, readY (L x) q 0 = ΔA (readD x) q 0) ∧
          let Kpert := L₀ - Nref;
          let Qx := ContinuousLinearMap.id ℝ X - Qref.comp Nref;
          let Qy := ContinuousLinearMap.id ℝ Y - Nref.comp Qref;
          let split := WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ;
          let PX := (ContinuousLinearMap.fst ℝ X ℝ).comp split.toContinuousLinearMap;
          let PC := (ContinuousLinearMap.snd ℝ X ℝ).comp split.toContinuousLinearMap;
          let IX := split.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ X ℝ);
          let IC := split.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ X ℝ);
          let Qext := IX.comp Qref;
          L₀ = Nref + Kpert ∧ IsCompactOperator Kpert ∧
          ContinuousLinearMap.id ℝ X - Qref.comp L₀ = Qx - Qref.comp Kpert ∧
          ContinuousLinearMap.id ℝ Y - L₀.comp Qref = Qy - Kpert.comp Qref ∧
          ContinuousLinearMap.id ℝ D - Qext.comp L =
            IX.comp ((Qx - Qref.comp Kpert).comp PX) + (IC - Qext.comp gR).comp PC ∧
          ContinuousLinearMap.id ℝ Y - L.comp Qext = Qy - Kpert.comp Qref ∧
          IsCompactOperator (ContinuousLinearMap.id ℝ D - Qext.comp L : D →L[ℝ] D) ∧
          IsCompactOperator (ContinuousLinearMap.id ℝ Y - L.comp Qext : Y →L[ℝ] Y) ∧
          L₀.IsFredholm ∧ L.IsFredholm ∧
          ∃ (gRef : ℝ →L[ℝ] Y) (LrefExt : D →L[ℝ] Y),
            (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gRef c) q 0 = Δref (c • cR) q 0) ∧
            (∀ q ∉ region false, Δref cR q 0 = 0) ∧
            (∀ (z : cyl) (hz : off false z), 1 < z.2.val →
              let q := ASDGeometry.endPoint S.completion false z hz;
              Δref cR q 0 = (-deriv (deriv Real.smoothTransition) (z.2.val - 2)) • ζ q 0) ∧
            (∀ x : D, LrefExt x = Nref (WithLp.ofLp x).1 + gRef (WithLp.ofLp x).2) ∧
            L - LrefExt = Kpert.comp PX + (gR - gRef).comp PC ∧
            IsCompactOperator (L - LrefExt : D →L[ℝ] Y) ∧
            (∀ s : ℝ, (LrefExt + s • (L - LrefExt)).IsFredholm) ∧
            LrefExt.IsFredholm ∧ L.index = LrefExt.index ∧
            let F := CovariantSobolev.JetValue (n := 4)
              (r := ASDDomains.coefficientDimension) 0 0;
            let Mid := Lp (EuclideanSpace ℝ (Fin (4 * ASDDomains.coefficientDimension))) 2 μ;
            let cv := fun (T : Tensor 0) => CovariantWeakSobolev.weightedTensor Adj g b (fun _ => 1) T;
            let grad := fun (T : Tensor 0) (q : P) =>
              KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalScalarGradientCoefficientIsometry
                ASDDomains.coefficientDimension
                (CovariantSobolev.weightedJet Adj g Dref.val b (fun _ => 1) T (1 : ℕ) q);
            let EY := fun y : Y =>
              ASDDomains.zeroJet S.bundle S.adjoint S.atlas g μ Aref Dref 0 0 (encY y);
            ∃ (dRefExt : D →L[ℝ] Mid) (Z : D →L[ℝ] Lp F 2 μ),
              (∀ (t : Core2) (c : ℝ),
                (fun q : P => dRefExt (WithLp.toLp 2 (liftCore t,c)) q) =ᵐ[μ]
                  grad (physicalCore t + c • cR)) ∧
              (∀ x : D, (fun q : P => Z x q) =ᵐ[μ]
                (fun q => S.weight q • cv (readD x) q)) ∧
              (∀ x : D, inner ℝ (EY (LrefExt x)) (Z x) = ‖dRefExt x‖ ^ 2) ∧
              Function.Injective LrefExt


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

set_option linter.style.haveILetI false in
private theorem smooth_scalar_tensor_add_sub
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (T U : ASDAdjoint.CovariantTensor E 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T + U) ∧
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T - U) := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro T U hT hU
  refine ⟨?_,?_⟩
  · intro q idx
    refine ((hT q idx).add (hU q idx)).congr ?_
    intro z hz
    let p := (extChartAt (𝓡 4) q).symm z
    let args := fun j : Fin 0 => chartFrame q z (idx j)
    let e := (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).continuousLinearEquivAt ℝ p hz.2
    exact map_add e (T p args) (U p args)
  · intro q idx
    refine ((hT q idx).sub (hU q idx)).congr ?_
    intro z hz
    let p := (extChartAt (𝓡 4) q).symm z
    let args := fun j : Fin 0 => chartFrame q z (idx j)
    let e := (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).continuousLinearEquivAt ℝ p hz.2
    exact map_sub e (T p args) (U p args)

set_option linter.style.haveILetI false in
private theorem native_delta_add_smul_at
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (T U : ASDAdjoint.CovariantTensor E 0) (a : ℝ),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
      ∀ q : ASDGeometry.Complement G,
      scalarNativeDeltaCore E J g A D (T + a • U) q 0 =
        scalarNativeDeltaCore E J g A D T q 0 + a • scalarNativeDeltaCore E J g A D U q 0 := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro g A D T U a hT hU q
  have hU' : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (a • U) :=
    original_smooth_scalar_mul_tensor E J (fun _ => a) contMDiff_const 0 U hU
  have hM := (smooth_scalar_tensor_add_sub E J T (a • U) hT hU').1
  have hApply (σ τ : ASDAdjoint.Section E) (hσ : ASDAdjoint.SmoothSection E J σ)
      (hτ : ASDAdjoint.SmoothSection E J τ) (p : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) p) :
      D.val (σ + a • τ) p v = D.val σ p v + a • D.val τ p v := by
    have hc : ASDAdjoint.SmoothSection E J (a • τ) :=
      (contMDiff_const : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun _ : ASDGeometry.Complement G => a)).smul_section hτ
    have hAdd := D.val.isCovariantDerivativeOnUniv.add (x := p)
      ((hσ p).mdifferentiableAt (by simp)) ((hc p).mdifferentiableAt (by simp))
    have hSmul := D.val.isCovariantDerivativeOnUniv.smul_const a
      ((hτ p).mdifferentiableAt (by simp))
    rw [hSmul] at hAdd
    exact DFunLike.congr_fun hAdd v
  have hJet (v w : TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val (T + a • U) 2 q ![v,w] =
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 2 q ![v,w] +
          a • CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val U 2 q ![v,w] := by
    obtain ⟨X,hX,hXq⟩ := original_global_smooth_vector_field_with_value q v
    obtain ⟨Y,hY,hYq⟩ := original_global_smooth_vector_field_with_value q w
    rw [← hXq, ← hYq,
      original_adjoint_scalar_second_jet_native_value E J g A D _ hM X Y hX hY,
      original_adjoint_scalar_second_jet_native_value E J g A D T hT X Y hX hY,
      original_adjoint_scalar_second_jet_native_value E J g A D U hU X Y hX hY]
    let σ : ASDAdjoint.Section E := fun p => T p 0
    let τ : ASDAdjoint.Section E := fun p => U p 0
    let σY : ASDAdjoint.Section E := fun p => D.val σ p (Y p)
    let τY : ASDAdjoint.Section E := fun p => D.val τ p (Y p)
    have hσ := original_smooth_scalar_tensor_has_smooth_native_section E J T hT
    have hτ := original_smooth_scalar_tensor_has_smooth_native_section E J U hU
    have hσY := original_native_scalar_covariant_directional_section_smooth E J g A D T hT Y hY
    have hτY := original_native_scalar_covariant_directional_section_smooth E J g A D U hU Y hY
    have hDir : (fun p => D.val (σ + a • τ) p (Y p)) = σY + a • τY := by
      funext p
      exact hApply σ τ hσ hτ p (Y p)
    let vLC := CovariantSobolev.leviCivitaFormula g Y X q
    change D.val (fun p => D.val (σ + a • τ) p (Y p)) q (X q) - D.val (σ + a • τ) q vLC =
      (D.val σY q (X q) - D.val σ q vLC) + a • (D.val τY q (X q) - D.val τ q vLC)
    rw [hDir, hApply σY τY hσY hτY q (X q), hApply σ τ hσ hτ q vLC, smul_sub]
    abel
  have hTrace (V : ASDAdjoint.CovariantTensor E 0) (hV : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel V) :
      scalarNativeDeltaCore E J g A D V q 0 =
        -(∑ i : Fin 4, CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val V 2 q
          ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q i]) := by
    change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val V 2 q
        ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) = _
    exact congrArg Neg.neg (original_scalar_second_jet_trace E J g A D V hV q).symm
  rw [hTrace _ hM, hTrace _ hT, hTrace _ hU]
  simp_rw [hJet]
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, neg_add, smul_neg]

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
private theorem reference_delta_const_smul
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (T : ASDAdjoint.CovariantTensor E 0) (a : ℝ),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ q : ASDGeometry.Complement G,
      scalarNativeDeltaCore E J g A D (a • T) q 0 =
        a • scalarNativeDeltaCore E J g A D T q 0 := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro g A D T a hT q
  have hScaled : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (a • T) :=
    original_smooth_scalar_mul_tensor E J (fun _ => a) contMDiff_const 0 T hT
  have hApply (τ : ASDAdjoint.Section E) (hτ : ASDAdjoint.SmoothSection E J τ)
      (p : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) p) :
      D.val (a • τ) p v = a • D.val τ p v :=
    DFunLike.congr_fun (D.val.isCovariantDerivativeOnUniv.smul_const a
      ((hτ p).mdifferentiableAt (by simp))) v
  have hJet (v w : TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val (a • T) 2 q ![v,w] =
        a • CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 2 q ![v,w] := by
    obtain ⟨X,hX,hXq⟩ := original_global_smooth_vector_field_with_value q v
    obtain ⟨Y,hY,hYq⟩ := original_global_smooth_vector_field_with_value q w
    rw [← hXq,← hYq,
      original_adjoint_scalar_second_jet_native_value E J g A D _ hScaled X Y hX hY,
      original_adjoint_scalar_second_jet_native_value E J g A D T hT X Y hX hY]
    let τ : ASDAdjoint.Section E := fun p => T p 0
    let τY : ASDAdjoint.Section E := fun p => D.val τ p (Y p)
    have hτ := original_smooth_scalar_tensor_has_smooth_native_section E J T hT
    have hτY := original_native_scalar_covariant_directional_section_smooth E J g A D T hT Y hY
    have hDir : (fun p => D.val (a • τ) p (Y p)) = a • τY := by
      funext p
      exact hApply τ hτ p (Y p)
    let vLC := CovariantSobolev.leviCivitaFormula g Y X q
    change D.val (fun p => D.val (a • τ) p (Y p)) q (X q) - D.val (a • τ) q vLC =
      a • (D.val τY q (X q) - D.val τ q vLC)
    rw [hDir,hApply τY hτY q (X q),hApply τ hτ q vLC,smul_sub]
  have hTrace (U : ASDAdjoint.CovariantTensor E 0) (hU : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U) :
      scalarNativeDeltaCore E J g A D U q 0 =
        -(∑ i : Fin 4, CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val U 2 q
          ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q i]) := by
    change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val U 2 q
        ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) = _
    exact congrArg Neg.neg (original_scalar_second_jet_trace E J g A D U hU q).symm
  rw [hTrace _ hScaled,hTrace _ hT]
  simp_rw [hJet]
  rw [← Finset.smul_sum,smul_neg]


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_original_extended_reference_laplacian_obeys_global_energy_and_is_injective : literalOriginalJudgment.{u,v} := by
  classical
  intro K disk ν omega S hGeom hFlat hWeight P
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
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames hLift
  intro W Tensor Phys cyl off g ad region r hOpen hDisjoint hRegion hTime
  intro A aRef aH hAReal hAWeighted Aref Dref Ac Aactual hAc DA model
  intro X Y _ _ _ _ _ _ encX encY readX readY hPhysX hPhysY hLinearX hLinearY
  intro Δref ΔA Core2 liftCore physicalCore hCore Nref Qref hNref hQx hQy ζ hζ hPar hUnit μ b D
  obtain ⟨χR,hχR,hχSupp,hχBound,hχOff,hχPlateau,hχTime,hExt⟩ :=
    OriginalASDSameCartanExtensionPreservesTheReferenceScalarIndex.the_actual_and_reference_scalar_laplacians_with_the_same_cartan_extension_have_equal_index
      S hGeom hFlat hWeight hFrames hLift region r hOpen hDisjoint hRegion hTime
      A aRef aH hAReal hAWeighted Aactual hAc DA model
      X Y encX encY readX readY hPhysX hPhysY hLinearX hLinearY hCore
      Nref Qref hNref hQx hQy ζ hζ hPar hUnit
  refine ⟨χR,hχR,hχSupp,hχBound,hχOff,hχPlateau,hχTime,?_⟩
  intro cR readD
  obtain ⟨L₀,Lref,Pert,gR,L,hcR,hLap,hDecomp,hReadOp,hL,hgR,hReadD,hDefects⟩ := hExt
  refine ⟨L₀,Lref,Pert,gR,L,hcR,hLap,hDecomp,hReadOp,hL,hgR,hReadD,?_⟩
  intro Kpert Qx Qy split PX PC IX IC Qext
  obtain ⟨hPertEq,hPertCmp,hDX,hDY,hDL,hDLY,hCmpX,hCmpY,hFredBase,hFredExt,hRef⟩ := hDefects
  refine ⟨hPertEq,hPertCmp,hDX,hDY,hDL,hDLY,hCmpX,hCmpY,hFredBase,hFredExt,?_⟩
  obtain ⟨gRef,LrefExt,hColumn,hRefOutside,hRefTrace,hRefExt,hDiff,hCompact,hPath,hReference,hIndex⟩ := hRef
  refine ⟨gRef,LrefExt,hColumn,hRefOutside,hRefTrace,hRefExt,hDiff,hCompact,hPath,hReference,hIndex,?_⟩
  intro F Mid cv grad EY
  run_tac liftM (recordBoundary "RETAINED_SAME_B1361_REFERENCE_COLUMN_AND_EXTENDED_OPERATOR")

  let E := S.bundle
  let J := S.adjoint
  let φ := S.weight
  letI := S.completion.ambientT2
  letI := S.completion.ambientSecondCountable
  letI : BorelSpace P := ⟨rfl⟩
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hWeight.1.1
  have hφPos (q : P) : 0 < φ q := (hWeight.1.2.1 q).1
  have hφLe (q : P) : φ q ≤ 1 := (hWeight.1.2.1 q).2

  obtain ⟨_,_,hCartanGrad,_,dX,dR,dRefExt,_,hGradCore,hGradCartan,hDCore⟩ :=
    OriginalASDReferenceExtendedScalarGraphHasItsActualCovariantGradient.the_same_reference_extended_scalar_graph_supplies_its_native_covariant_gradient
      S hGeom hFlat hWeight hFrames hLift region r hOpen hDisjoint hRegion hTime
      X encX readX hPhysX hLinearX ζ hζ hPar hUnit χR hχOff hχTime
  obtain ⟨hCartanNorm,hCartanInf,_,RX,Z,hRX,hZ⟩ :=
    OriginalASDReferenceExtendedDomainHasItsActualWeightedEnergyPairingRead.the_same_reference_domain_has_its_physical_and_energy_weighted_zeroth_reads
      S hGeom hFlat hWeight hFrames hLift region r hOpen hDisjoint hRegion hTime
      X encX readX hPhysX hLinearX ζ hζ hPar hUnit χR hχOff hχTime
  run_tac liftM (recordBoundary "SAME_COMPLETED_REFERENCE_GRADIENT_AND_WEIGHTED_ZERO_READ")

  obtain ⟨chart,_,hChartTime,_,_,_⟩ :=
    OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct.same_physical_end_measure_is_the_actual_boundary_cone_times_Lebesgue
      S hGeom region r hOpen hRegion hTime
  let time (e : Bool) : P → ℝ :=
    Function.extend (Subtype.val : region e → P) (fun q => r e q.val) (fun _ => 0)
  have hTimeEq (e : Bool) (q : P) (hq : q ∈ region e) : time e q = r e q :=
    Subtype.val_injective.extend_apply (fun q : region e => r e q.val) (fun _ => 0) ⟨q,hq⟩
  have hTimeRead (e : Bool) (z : cyl) (hz : off e z) (ht : 1 < z.2.val) :
      time e (ASDGeometry.endPoint S.completion e z hz) = z.2.val :=
    (hTimeEq e _ ((hRegion e _).mpr ⟨z,hz,ht,rfl⟩)).trans (hTime e z hz ht)
  have hTimeM (e : Bool) : Measurable (time e) := by
    have he : (fun q : region e => r e q.val) = fun q => ((chart e).symm q).2.val := by
      funext q
      have hr := hChartTime e ((chart e).symm q)
      rwa [(chart e).apply_symm_apply] at hr
    have hCont : Continuous (fun q : region e => r e q.val) := by
      rw [he]
      exact continuous_subtype_val.comp (continuous_snd.comp (chart e).symm.continuous)
    exact (MeasurableEmbedding.subtype_coe (hOpen e).measurableSet).measurable_extend
      hCont.measurable measurable_const
  have hStep : (fun q : P => if q ∈ region false then Real.smoothTransition (time false q - 2) else 0) = χR := by
    funext q
    by_cases hq : q ∈ region false
    · obtain ⟨z,hz,ht,rfl⟩ := (hRegion false q).mp hq
      simp only [hq,ite_true,hTimeRead false z hz ht,hχTime z hz ht]
    · simp only [hq,ite_false,hχOff q hq]
  have hStepApply (q : P) :
      (if q ∈ region false then Real.smoothTransition (time false q - 2) else 0) = χR q :=
    congrFun hStep q
  have hGradInjective :=
    OriginalASDReferenceExtendedWeakGradientHasTrivialKernel.the_same_original_reference_extended_covariant_gradient_is_injective
      S hGeom hFlat hWeight hFrames hLift region time hOpen hDisjoint hRegion hTimeRead hTimeM
      X encX readX hPhysX hLinearX ζ hζ hPar hUnit χR hχOff hχTime hcR dRefExt hDCore
  run_tac liftM (recordBoundary "SAME_END_TIME_HAS_ITS_BOREL_EXTENSION_AND_GRADIENT_INJECTIVITY")
  let zero (T : Tensor 0) : P → F :=
    CovariantSobolev.weightedJet Adj g Dref.val b (fun _ => 1) T 0
  have hZero (T : Tensor 0) : zero T = cv T :=
    original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref T
  have hCv (T : Tensor 0) (q : P) :
      cv T q = CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) Adj g q b (T q) := by
    change CovariantWeakSobolev.weightedTensor Adj g b (fun _ => 1) T q = _
    simp only [CovariantWeakSobolev.weightedTensor,CFCMetricReadout.originalTensorReadout_full_value,one_mul]
    rfl
  have hCvOfEq (T V : Tensor 0) (q : P) (he : T q 0 = V q 0) : cv T q = cv V q := by
    have ht : T q = V q := by
      apply ContinuousMultilinearMap.ext
      intro a
      exact (congrArg (T q) (Subsingleton.elim a 0)).trans
        (he.trans (congrArg (V q) (Subsingleton.elim 0 a)))
    rw [hCv,hCv,ht]
  have hCvNorm (T : Tensor 0) (q : P) : ‖cv T q‖ = ‖T q 0‖ := by
    rw [hCv]
    exact original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm E J g q (T q)
  have hEY (y : Y) : cv (readY y) =ᵐ[μ] fun q => φ q • EY y q := hPhysY y
  have hReadAdd (y z : Y) : readY (y+z) = readY y + readY z := by
    simpa only [one_smul] using hLinearY y z 1
  have hReadZero : readY (0 : Y) = 0 := by
    have hz := hReadAdd (0 : Y) 0
    rw [zero_add] at hz
    exact add_right_cancel (hz.symm.trans (zero_add _).symm)
  have hEYZero : EY 0 = 0 := by
    apply Lp.ext
    filter_upwards [hEY (0 : Y), Lp.coeFn_zero (E := F) (p := 2) (μ := μ)] with q hq hzero
    have hv : cv (readY 0) q = 0 := by rw [hReadZero,hCv,Pi.zero_apply,map_zero]
    rw [hv] at hq
    exact ((smul_eq_zero.mp hq.symm).resolve_left (hφPos q).ne').trans hzero.symm
  have hEYCont : Continuous EY := by
    change Continuous (fun y : Y => (encY y).val (0 : Fin 1))
    exact (PiLp.continuous_apply (p := 2) (β := fun i : Fin 1 =>
      Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 i.val) 2 μ)
      (0 : Fin 1)).comp (continuous_subtype_val.comp encY.continuous)
  have hWeightL2 (y : Lp F 2 μ) : MemLp (fun q : P => φ q • y q) 2 μ := by
    have hm := hφ.continuous.measurable.aestronglyMeasurable.smul (Lp.aestronglyMeasurable y)
    apply (Lp.memLp y).of_le hm
    exact Eventually.of_forall fun q => by
      change ‖φ q • y q‖ ≤ ‖y q‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hφPos q)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφLe q)
  have hOrb (t : Core2) : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (physicalCore t) := by
    intro s
    obtain ⟨w,hw,hwRead,hwDeck,_⟩ := hLift s
    obtain ⟨v,hv,hvRead,hvDeck⟩ := t.property s
    refine ⟨fun q => w q • v q,hw.smul hv,?_,?_⟩
    · intro z args
      change w z.val • v z.val args = (S.atlas.charts s).fiberIsometry z
        (φ (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) •
          t.val.val (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
            (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (args i)))
      rw [hwRead z,hvRead z args,map_smul]
    · intro k q hq args
      change w (ASDAdjoint.deckCoordinates ν k q) •
        v (ASDAdjoint.deckCoordinates ν k q) (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) q (args i)) =
          (S.atlas.charts s).isotropy k (w q • v q args)
      rw [hwDeck k q hq,hvDeck k q hq args,map_smul]
  run_tac liftM (recordBoundary "EXACT_NATIVE_ZERO_PAIRING_AND_FULL_AXIS_CORE_LIFT")

  let pairCore (t : Core2) (c : ℝ) : D := WithLp.toLp 2 (liftCore t,c)
  have hCoreEnergy (t : Core2) (c : ℝ) :
      inner ℝ (EY (LrefExt (pairCore t c))) (Z (pairCore t c)) = ‖dRefExt (pairCore t c)‖ ^ 2 := by
    let V := physicalCore t
    let T := V + c • cR
    let x := pairCore t c
    let y := LrefExt x
    have hV := (hCore t).2
    have hT : CovariantSobolev.SmoothTensor Adj T :=
      (smooth_scalar_tensor_add_sub E J V (c • cR) hV
        (original_smooth_scalar_mul_tensor E J (fun _ => c) contMDiff_const 0 cR hcR)).1
    have hReadDCore : readD x = T := by
      change readX (liftCore t) + c • cR = physicalCore t + c • cR
      rw [(hCore t).1]
    have hZeval : (fun q : P => Z x q) =ᵐ[μ] fun q => φ q • cv T q := by
      have h : (fun q : P => Z x q) =ᵐ[μ] fun q => φ q • cv (readD x) q := hZ x
      rwa [hReadDCore] at h
    have hy : y = Nref (liftCore t) + gRef c := hRefExt x
    have hLRead : ∀ᵐ q ∂μ, readY y q 0 = Δref T q 0 := by
      filter_upwards [hNref t,hColumn c] with q hq hg
      rw [hy,hReadAdd]
      change readY (Nref (liftCore t)) q 0 + readY (gRef c) q 0 = Δref T q 0
      rw [hq,hg]
      have he := native_delta_add_smul_at E J g Aref Dref V cR c hV hcR q
      have hS : Δref (c • cR) q 0 = c • Δref cR q 0 :=
        reference_delta_const_smul E J g Aref Dref cR c hcR q
      exact (congrArg (Δref V q 0 + ·) hS).trans he.symm
    have hΔRead : cv (Δref T) =ᵐ[μ] fun q => φ q • EY y q := by
      filter_upwards [hLRead,hEY y] with q hLq hq
      exact (hCvOfEq _ _ q hLq.symm).trans hq
    have hΔL2 : MemLp (zero (Δref T)) 2 μ := by
      rw [hZero]
      exact (memLp_congr_ae hΔRead).mpr (hWeightL2 (EY y))
    have hPair : (fun q : P => inner ℝ (zero (Δref T) q) (zero T q)) =ᵐ[μ]
        fun q => inner ℝ (EY y q) (Z x q) := by
      filter_upwards [hΔRead,hZeval] with q hq hz
      rw [hZero,hZero,hq,hz,real_inner_smul_left,real_inner_smul_right]
    have hPairInt : Integrable (fun q : P => inner ℝ (zero (Δref T) q) (zero T q)) μ :=
      (L2.integrable_inner (𝕜 := ℝ) (EY y) (Z x)).congr hPair.symm
    have hV0 : MemLp (zero V) 2 μ := by
      rw [hZero]
      change MemLp (cv (physicalCore t)) 2 μ
      rw [← (hCore t).1]
      exact (memLp_congr_ae (hRX (liftCore t))).mp (Lp.memLp _)
    have hV1 : MemLp (grad V) 2 μ :=
      (memLp_congr_ae (hGradCore t)).mp (Lp.memLp (dX (liftCore t)))
    have hC0 : MemLp (zero cR) ∞ μ := by rw [hZero]; exact hCartanInf
    have hC1 : MemLp (grad cR) 2 μ := by
      have h : (fun q : P => dR 1 q) =ᵐ[μ] grad cR := by
        simpa only [one_smul] using hGradCartan 1
      exact (memLp_congr_ae h).mp (Lp.memLp (dR 1))
    have hDRead : (fun q : P => dRefExt x q) =ᵐ[μ] grad T := hDCore t c
    have hT1 : MemLp (grad T) 2 μ := (memLp_congr_ae hDRead).mp (Lp.memLp (dRefExt x))
    have hNormZeta (q : P) (hq : q ∈ region false) : ‖zero ζ q‖ ≤ 1 := by
      rw [hZero,hCvNorm,hUnit q hq] <;> exact le_rfl
    have hGreen :=
      OriginalASDSmoothExtendedScalarHasItsActualGlobalGreenEnergy.the_same_smooth_extended_scalar_obeys_the_global_native_green_energy
        S (fun a => (hFrames a).2.2.2) hGeom S.reference Dref
        region time hOpen hDisjoint hRegion hTimeRead hTimeM V ζ c
    dsimp only at hGreen
    simp only [hStepApply] at hGreen
    have hPhysEnergy : (∫ q : P, inner ℝ (zero (Δref T) q) (zero T q) ∂μ) =
        ∫ q : P, ‖grad T q‖ ^ 2 ∂μ :=
      (hGreen hV (hOrb t) hcR hT hNormZeta hCartanNorm hV0 hV1 hC0 hC1 hT1 hΔL2 hPairInt).2.2
    calc
      _ = ∫ q : P, inner ℝ (EY y q) (Z x q) ∂μ := L2.inner_def _ _
      _ = _ := (integral_congr_ae hPair).symm
      _ = _ := hPhysEnergy
      _ = ∫ q : P, inner ℝ (dRefExt x q) (dRefExt x q) ∂μ :=
        integral_congr_ae (hDRead.mono fun q hq =>
          (congrArg (fun z => ‖z‖ ^ 2) hq.symm).trans (real_inner_self_eq_norm_sq _).symm)
      _ = _ := (L2.inner_def (dRefExt x) (dRefExt x)).symm.trans (real_inner_self_eq_norm_sq _)
  run_tac liftM (recordBoundary "NATIVE_GREEN_ENERGY_ON_THE_SAME_DENSE_CORE_PRODUCT")
  have hLiftDense : DenseRange liftCore :=
    original_core_dense_in_carrier E J S.atlas g μ Aref Dref 0 2 X encX
  let project := Prod.map liftCore (id : ℝ → ℝ)
  have hProdDense : DenseRange project := hLiftDense.prodMap Function.surjective_id.denseRange
  let equiv := WithLp.homeomorphProd 2 X ℝ
  have hDense : DenseRange (equiv.symm ∘ project) :=
    equiv.symm.surjective.denseRange.comp hProdDense equiv.symm.continuous
  have hEnergy : ∀ x : D, inner ℝ (EY (LrefExt x)) (Z x) = ‖dRefExt x‖ ^ 2 := by
    have he := hDense.equalizer
      ((hEYCont.comp LrefExt.continuous).inner Z.continuous)
      (dRefExt.continuous.norm.pow 2)
      (funext fun tc => hCoreEnergy tc.1 tc.2)
    exact congrFun he
  refine ⟨dRefExt,Z,hDCore,hZ,hEnergy,?_⟩
  have hKer (x : D) (hx : LrefExt x = 0) : x = 0 := by
    have hz : ‖dRefExt x‖ ^ 2 = 0 := by
      simpa only [hx,hEYZero,inner_zero_left] using (hEnergy x).symm
    apply hGradInjective
    rw [map_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  intro x y hxy
  apply sub_eq_zero.mp
  apply hKer
  rw [map_sub,hxy,sub_self]


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_original_extended_reference_laplacian_obeys_global_energy_and_is_injective

end KnotHolonomy.ProofExecution20261113.OriginalASDSameExtendedReferenceLaplacianHasTrivialKernel
