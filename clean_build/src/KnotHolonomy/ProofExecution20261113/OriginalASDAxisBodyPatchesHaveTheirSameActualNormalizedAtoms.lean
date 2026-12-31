import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarChartsGiveActualNestedBodySupports
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisBodyBumpDescendsContinuouslyOnTheAmbient
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalBodyPlateausGiveTheActualFiniteNativeSquarePartition

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAxisBodyPatchesHaveTheirSameActualNormalizedAtoms

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
open KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
open KnotHolonomy.ProofExecution20261113.OriginalASDScalarChartsGiveActualNestedBodySupports
open KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisBodyBumpDescendsContinuouslyOnTheAmbient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1218:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4dcb5cb53206_B1218_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def normalizedAtomOutcome
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk)
    (gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (lower : Fin 4 → Model 4 → ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (zero : Model 4 → ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) : Prop :=
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let C := S.atlas.charts s;
  let U := ASDGeometry.uniformizingSource G ν C.chart;
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let ad := ASDAdjoint.AdjointModel;
  let EndA := ad →L[ℝ] ad;
  let V := Model 4;
  let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
  let F := ASDGeometry.uniformizingMap G ν C.chart;
  let Mat := Matrix (Fin 4) (Fin 4) ℝ;
  let mi := fun (Gm : Mat) => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv Gm;
  let mOne : Mat := fun i j => if i = j then 1 else 0;
  let bin := fun (Gm : Mat) (u v : V) =>
    ∑ i : Fin 4, ∑ j : Fin 4, u.ofLp i * Gm i j * v.ofLp j;
  let op := fun (A : V → Mat) (b : Fin 4 → V → EndA) (c : V → EndA)
      (f : V → ad) (x : V) =>
    -(∑ i : Fin 4, ∑ j : Fin 4, mi (A x) i j • fderiv ℝ (fun z => fderiv ℝ f z (dir j)) x (dir i)) +
      (∑ i : Fin 4, b i x (fderiv ℝ f x (dir i))) + c x (f x);
  x₀ ∈ U ∧ ASDGeometry.normalProjection x₀ = 0 ∧ F x₀ = Completion.surfaceMap disk s ∧
  ∀ ε : ℝ, 0 < ε → ε < 1 / 16 →
    ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) (_ : Fintype Gamma),
      let same := fun (h : Gamma) (j : ℤ) =>
        (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
        (∀ v : ad, h.val.2 v = C.isotropy j v);
      (∀ h : Gamma, ∃ j : ℤ, same h j) ∧ (∀ j : ℤ, ∃ h : Gamma, same h j) ∧
      (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (h : Gamma),
        h.val.1 z.val = z.val → h = 1) ∧
      ∃ L : V ≃L[ℝ] V,
        let coord := fun x : V => x₀ + L x;
        let back := fun x : V => L.symm (x - x₀);
        let Uhat := coord ⁻¹' U;
        let Ghat := fun x => (fun i j => bin (gram (coord x)) (L (dir i)) (L (dir j)) : Mat);
        let bhat := fun i x => ∑ j : Fin 4, (L.symm (dir j)).ofLp i • lower j (coord x);
        let chat := zero ∘ coord;
        let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
        let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi};
        IsOpen Uhat ∧ 0 ∈ Uhat ∧ Ghat 0 = mOne ∧
        ContDiffOn ℝ ∞ Ghat Uhat ∧ (∀ x ∈ Uhat, Matrix.PosDef (Ghat x)) ∧
        (∀ i, ContDiffOn ℝ ∞ (bhat i) Uhat) ∧ ContDiffOn ℝ ∞ chat Uhat ∧
        0 < jac ∧ Measure.map coord (volume : Measure V) = ENNReal.ofReal jac⁻¹ • volume ∧
        (∀ f : V → ad, ContDiff ℝ ∞ f → ∀ x ∈ Uhat,
          op Ghat bhat chat (f ∘ coord) x = op gram lower zero f (coord x)) ∧
        ∃ Vsmall : Set V, IsOpen Vsmall ∧ 0 ∈ Vsmall ∧ IsCompact (closure Vsmall) ∧
          closure Vsmall ⊆ Uhat ∩ box ∧
          (∀ i j z, z ∈ Vsmall → |mOne i j - mi (Ghat z) i j| ≤ ε) ∧
          ∃ r R : ℝ, 0 < r ∧ r < R ∧
            let Q := Metric.closedBall x₀ R;
            let μQ := (volume : Measure V).restrict Q;
            IsCompact Q ∧ Q ⊆ U ∧ back '' Q ⊆ Vsmall ∧
            (∀ h : Gamma, MapsTo (h.val.1 : V → V) Q Q ∧
              MeasurePreserving (h.val.1.symm : V → V) μQ μQ) ∧
            ∃ (χ η : V → ℝ) (Φ : M → ℝ),
              let Aχ := F '' tsupport χ;
              let plate := F '' (U ∩ interior {z : V | χ z = 1});
              ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η ∧
              (∀ z : V, χ z ∈ Icc (0 : ℝ) 1 ∧ η z ∈ Icc (0 : ℝ) 1) ∧
              (∀ z ∈ Metric.ball x₀ r, χ z = 1) ∧
              tsupport χ ⊆ interior {z : V | η z = 1} ∧
              tsupport η ⊆ interior Q ∧ tsupport χ ⊆ interior Q ∧
              (∀ (k : ℤ) (z : V), χ (ASDAdjoint.deckCoordinates ν k z) = χ z ∧
                η (ASDAdjoint.deckCoordinates ν k z) = η z) ∧
              IsCompact Aχ ∧ IsOpen plate ∧ Completion.surfaceMap disk s ∈ plate ∧
              Continuous Φ ∧ (∀ p : M, 0 ≤ Φ p) ∧ tsupport Φ ⊆ Aχ ∧
              ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => Φ p.val) ∧
              (∀ p ∈ plate, Φ p = 1) ∧ (∀ z ∈ U, Φ (F z) = (χ z)^2) ∧
              ∀ t : Completion.Surface disk,
                let Ct := S.atlas.charts t;
                let Ut := ASDGeometry.uniformizingSource G ν Ct.chart;
                let Ft := ASDGeometry.uniformizingMap G ν Ct.chart;
                let f := Φ ∘ Ft;
                ContDiffOn ℝ ∞ f Ut ∧
                ∀ k : ℤ, Set.EqOn (f ∘ ASDAdjoint.deckCoordinates ν k) f Ut

run_cmd recordBoundary "NAMED_EXACT_NORMALIZED_OUTCOME"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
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
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  (∀ t : Completion.Surface disk,
    let Ct := S.atlas.charts t;
    let Ut := ASDGeometry.uniformizingSource G ν Ct.chart;
    ∃ w : Model 4 → ℝ, ContDiffOn ℝ ∞ w Ut ∧ (∀ x ∈ Ut, 0 < w x) ∧
      ∀ z : ASDAdjoint.OffAxisSource (G := G) ν Ct.chart,
        w z.val = S.weight (ASDAdjoint.coverPoint ν Ct.chart z)) →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let pc := fun z : ASDAdjoint.OffAxisSource (G := G) ν C.chart =>
      ASDAdjoint.coverPoint ν C.chart z;
    let EndA := ad →L[ℝ] ad;
    ∃ w : Model 4 → ℝ, ContDiffOn ℝ ∞ w U ∧ (∀ x ∈ U, 0 < w x) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, w z.val = S.weight (pc z)) ∧
    ∃ (gc : SmoothMetric (n := 4) (Model 4))
        (B : Model 4 → Model 4 →L[ℝ] ad →L[ℝ] ad),
      ASDAdjoint.CoverConnectionCondition E C J Aref Dref B ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ u v : Model 4,
        gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
        g.tensor (pc z) (ASDAdjoint.coverTangent ν C.chart z u)
          (ASDAdjoint.coverTangent ν C.chart z v)) ∧
      let gram := fun x : Model 4 => (fun i j : Fin 4 =>
        gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j)) : Matrix (Fin 4) (Fin 4) ℝ);
      let Γ := fun (i j k : Fin 4) (x : Model 4) =>
        (originalCoverChristoffelLinear gc x (dir i) (dir j)).ofLp k;
      let I := ContinuousLinearMap.id ℝ ad;
      let Bφ := fun (i : Fin 4) (x : Model 4) =>
        B x (dir i) + ((w x)⁻¹ * fderiv ℝ w x (dir i)) • I;
      let lower := fun (k : Fin 4) (x : Model 4) =>
        (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
          (((if j = k then Bφ i x else 0) + (if i = k then Bφ j x else 0)) - (Γ i j k x) • I) : EndA);
      let zero := fun x : Model 4 =>
        (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
          (fderiv ℝ (Bφ j) x (dir i) + (Bφ i x).comp (Bφ j x) -
            ∑ k : Fin 4, (Γ i j k x) • Bφ k x) : EndA);
      ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U,Matrix.PosDef (gram x)) ∧
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
      (∀ (T : ASDAdjoint.CovariantTensor E 0) (θ : Model 4 → ad),
        CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ θ U →
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          θ z.val = C.fiberIsometry z (T (pc z) 0)) →
        ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          C.fiberIsometry z (((S.weight (pc z))⁻¹) •
              scalarNativeDeltaCore E J g Aref Dref (fun p => S.weight p • T p) (pc z) 0) =
            -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram z.val)) i j) •
                fderiv ℝ (fun x => fderiv ℝ θ x (dir j)) z.val (dir i)) +
            (∑ i : Fin 4, lower i z.val (fderiv ℝ θ z.val (dir i))) + zero z.val (θ z.val)) ∧
      normalizedAtomOutcome S s gram lower zero

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
private theorem normalizedAtomTail :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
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
  S.GeometryConditions →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let pc := fun z : ASDAdjoint.OffAxisSource (G := G) ν C.chart =>
      ASDAdjoint.coverPoint ν C.chart z;
    let EndA := ad →L[ℝ] ad;
    ∀ (gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
      (lower : Fin 4 → Model 4 → EndA) (zero : Model 4 → EndA),
      ContDiffOn ℝ ∞ gram U → (∀ x ∈ U, Matrix.PosDef (gram x)) →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      let V := Model 4;
      let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
      let F := ASDGeometry.uniformizingMap G ν C.chart;
      let Mat := Matrix (Fin 4) (Fin 4) ℝ;
      let mi := fun (Gm : Mat) => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv Gm;
      let mOne : Mat := fun i j => if i = j then 1 else 0;
      let bin := fun (Gm : Mat) (u v : V) =>
        ∑ i : Fin 4, ∑ j : Fin 4, u.ofLp i * Gm i j * v.ofLp j;
      let op := fun (A : V → Mat) (b : Fin 4 → V → EndA) (c : V → EndA)
          (f : V → ad) (x : V) =>
        -(∑ i : Fin 4, ∑ j : Fin 4, mi (A x) i j • fderiv ℝ (fun z => fderiv ℝ f z (dir j)) x (dir i)) +
          (∑ i : Fin 4, b i x (fderiv ℝ f x (dir i))) + c x (f x);
      x₀ ∈ U ∧ ASDGeometry.normalProjection x₀ = 0 ∧ F x₀ = Completion.surfaceMap disk s ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 / 16 →
        ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) (_ : Fintype Gamma),
          let same := fun (h : Gamma) (j : ℤ) =>
            (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
            (∀ v : ad, h.val.2 v = C.isotropy j v);
          (∀ h : Gamma, ∃ j : ℤ, same h j) ∧ (∀ j : ℤ, ∃ h : Gamma, same h j) ∧
          (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (h : Gamma),
            h.val.1 z.val = z.val → h = 1) ∧
          ∃ L : V ≃L[ℝ] V,
            let coord := fun x : V => x₀ + L x;
            let back := fun x : V => L.symm (x - x₀);
            let Uhat := coord ⁻¹' U;
            let Ghat := fun x => (fun i j => bin (gram (coord x)) (L (dir i)) (L (dir j)) : Mat);
            let bhat := fun i x => ∑ j : Fin 4, (L.symm (dir j)).ofLp i • lower j (coord x);
            let chat := zero ∘ coord;
            let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
            let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi};
            IsOpen Uhat ∧ 0 ∈ Uhat ∧ Ghat 0 = mOne ∧
            ContDiffOn ℝ ∞ Ghat Uhat ∧ (∀ x ∈ Uhat, Matrix.PosDef (Ghat x)) ∧
            (∀ i, ContDiffOn ℝ ∞ (bhat i) Uhat) ∧ ContDiffOn ℝ ∞ chat Uhat ∧
            0 < jac ∧ Measure.map coord (volume : Measure V) = ENNReal.ofReal jac⁻¹ • volume ∧
            (∀ f : V → ad, ContDiff ℝ ∞ f → ∀ x ∈ Uhat,
              op Ghat bhat chat (f ∘ coord) x = op gram lower zero f (coord x)) ∧
            ∃ Vsmall : Set V, IsOpen Vsmall ∧ 0 ∈ Vsmall ∧ IsCompact (closure Vsmall) ∧
              closure Vsmall ⊆ Uhat ∩ box ∧
              (∀ i j z, z ∈ Vsmall → |mOne i j - mi (Ghat z) i j| ≤ ε) ∧
              ∃ r R : ℝ, 0 < r ∧ r < R ∧
                let Q := Metric.closedBall x₀ R;
                let μQ := (volume : Measure V).restrict Q;
                IsCompact Q ∧ Q ⊆ U ∧ back '' Q ⊆ Vsmall ∧
                (∀ h : Gamma, MapsTo (h.val.1 : V → V) Q Q ∧
                  MeasurePreserving (h.val.1.symm : V → V) μQ μQ) ∧
                ∃ (χ η : V → ℝ) (Φ : M → ℝ),
                  let Aχ := F '' tsupport χ;
                  let plate := F '' (U ∩ interior {z : V | χ z = 1});
                  ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η ∧
                  (∀ z : V, χ z ∈ Icc (0 : ℝ) 1 ∧ η z ∈ Icc (0 : ℝ) 1) ∧
                  (∀ z ∈ Metric.ball x₀ r, χ z = 1) ∧
                  tsupport χ ⊆ interior {z : V | η z = 1} ∧
                  tsupport η ⊆ interior Q ∧ tsupport χ ⊆ interior Q ∧
                  (∀ (k : ℤ) (z : V), χ (ASDAdjoint.deckCoordinates ν k z) = χ z ∧
                    η (ASDAdjoint.deckCoordinates ν k z) = η z) ∧
                  IsCompact Aχ ∧ IsOpen plate ∧ Completion.surfaceMap disk s ∈ plate ∧
                  Continuous Φ ∧ (∀ p : M, 0 ≤ Φ p) ∧ tsupport Φ ⊆ Aχ ∧
                  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => Φ p.val) ∧
                  (∀ p ∈ plate, Φ p = 1) ∧ (∀ z ∈ U, Φ (F z) = (χ z)^2) ∧
                  ∀ t : Completion.Surface disk,
                    let Ct := S.atlas.charts t;
                    let Ut := ASDGeometry.uniformizingSource G ν Ct.chart;
                    let Ft := ASDGeometry.uniformizingMap G ν Ct.chart;
                    let f := Φ ∘ Ft;
                    ContDiffOn ℝ ∞ f Ut ∧
                    ∀ k : ℤ, Set.EqOn (f ∘ ASDAdjoint.deckCoordinates ν k) f Ut := by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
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
  run_tac liftM (recordBoundary "NATIVE_INSTANCES_BOUND")
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      let target ← Lean.Meta.whnfR (← goal.getType)
      Lean.Elab.Tactic.replaceMainGoal [← goal.change target]
  intro hGeom s C U dir _pc EndA gram lower zero hGram hGramPos hLower hZero
  intro V x₀ F Mat mi mOne bin op
  obtain ⟨hx₀, hAxis, hCenter, Gamma, finiteGamma, hToInt, hFromInt, hMoves, hFree, hMeasure⟩ :=
    same_original_axis_chart_has_its_actual_finite_free_punctured_deck S s
  refine ⟨hx₀, hAxis, hCenter, ?_⟩
  intro ε hε hSmall
  refine ⟨Gamma, finiteGamma, hToInt, hFromInt, hFree, ?_⟩
  let D (k : ℤ) : V ≃ₗᵢ[ℝ] V := (Classical.choose (hFromInt k)).val.1
  have hDFixes (k : ℤ) : D k x₀ = x₀ := (hMoves (Classical.choose (hFromInt k))).1
  have hDRead (k : ℤ) (z : V) : D k z = ASDAdjoint.deckCoordinates ν k z :=
    (Classical.choose_spec (hFromInt k)).1 z
  run_tac liftM (recordBoundary "SAME_B1204_AXIS_CENTER_AND_ACTUAL_INTEGER_DECK")
  let ad := ASDAdjoint.AdjointModel
  have hNorm :=
    same_normalized_body_chart_has_nested_physical_cutoffs_in_its_small_cell
      ad U x₀ C.uniformizing_open hx₀ gram lower zero hGram hGramPos hLower hZero D hDFixes
      ε hε hSmall
  run_tac liftM (recordBoundary "B1205_APPLIED_TO_ABSTRACT_EXACT_FIELDS")
  obtain ⟨L, hUhat, hUhat0, hOne, hGhat, hGhatPos, hBhat, hChat, hJac, hHaar, hOp,
    _hDeckHat, hCell⟩ := hNorm
  run_tac liftM (recordBoundary "B1205_EXACT_OUTPUT_DECOMPOSED")
  refine ⟨L, ?_⟩
  intro coord back Uhat Ghat bhat chat jac box
  refine ⟨hUhat, hUhat0, hOne, hGhat, hGhatPos, hBhat, hChat, hJac, hHaar, hOp, ?_⟩
  run_tac liftM (recordBoundary "B1205_NORMALIZATION_LITERALLY_RETAINED")
  obtain ⟨Vsmall, hVO, hV0, hVC, hVIn, hError,
    r, R, hr, hrR, hQ, hQU, hBackQ, _hMapsQ, χ, η, hχ, hη, hRange, hBall, hχη,
    hηQ, hχQ, hDeckI⟩ := hCell
  refine ⟨Vsmall, hVO, hV0, hVC, hVIn, hError, r, R, hr, hrR, hQ, hQU, hBackQ,
    (hMeasure R (hr.trans hrR)).2, ?_⟩
  let Q := Metric.closedBall x₀ R
  have hχQ' : tsupport χ ⊆ Q := hχQ.trans interior_subset
  have hCutDeck (k : ℤ) (z : V) :
      χ (ASDAdjoint.deckCoordinates ν k z) = χ z ∧
      η (ASDAdjoint.deckCoordinates ν k z) = η z := by
    rw [← hDRead k z]
    exact hDeckI k z
  run_tac liftM (recordBoundary "SAME_B1205_AFFINE_CELL_AND_SHARED_CLOSED_BALL_CUTOFFS")
  obtain ⟨v, _hv, _hFix, hAmbient⟩ :=
    same_full_axis_scalar_bump_has_the_literal_ambient_plateau_and_all_its_native_lifts S hGeom s
  have hAmbientExact := hAmbient Q hQ hQU χ hχ hχQ' (fun k z => (hCutDeck k z).1)
  obtain ⟨hAχ, hφ, _hφPos, _hφZero, _hφRead, Φ, hΦ, _hΦComp, hΦSupp, hΦPos,
    hΦEq, hΦRead, hPlate, hPlateOne, hLifts⟩ := hAmbientExact
  have hΦSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => Φ p.val) :=
    hφ.congr hΦEq
  have hBallPlate : Metric.ball x₀ r ⊆ {z : V | χ z = 1} := fun z hz => hBall z hz
  have hCenterInterior : x₀ ∈ interior {z : V | χ z = 1} :=
    interior_maximal hBallPlate Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hCenterPlate : Completion.surfaceMap disk s ∈ F '' (U ∩ interior {z : V | χ z = 1}) :=
    ⟨x₀, ⟨hx₀, hCenterInterior⟩, hCenter⟩
  run_tac liftM (recordBoundary "SAME_B1210_ACTUAL_AMBIENT_OPEN_PLATEAU")
  refine ⟨χ, η, Φ, hχ, hη, hRange, hBall, hχη, hηQ, hχQ, hCutDeck, hAχ, hPlate,
    hCenterPlate, hΦ, hΦPos, hΦSupp, hΦSmooth, hPlateOne, hΦRead, ?_⟩
  intro t Ct Ut Ft f
  obtain ⟨ft, hft, _hftPos, hftInv, _hftRead, _hftSelected, hftEq⟩ := hLifts t
  refine ⟨hft.congr (fun _ hx => (hftEq hx).symm), ?_⟩
  intro k x hx
  have hDeckU : ASDAdjoint.deckCoordinates ν k x ∈ Ut := Ct.deck_source k x hx
  exact (hftEq hDeckU).symm.trans ((hftInv k x hx).trans (hftEq hx))

private theorem normalizedAtomNamedTail
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk)
    (gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (lower : Fin 4 → Model 4 → ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (zero : Model 4 → ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (hGeom : S.GeometryConditions)
    (hGram : ContDiffOn ℝ ∞ gram (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart))
    (hGramPos : ∀ x ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart,
      Matrix.PosDef (gram x))
    (hLower : ∀ i, ContDiffOn ℝ ∞ (lower i)
      (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart))
    (hZero : ContDiffOn ℝ ∞ zero (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart)) :
    normalizedAtomOutcome S s gram lower zero :=
  normalizedAtomTail S hGeom s gram lower zero hGram hGramPos hLower hZero

run_cmd recordBoundary "NAMED_SUFFIX_CHECKED_ON_SYMBOLIC_FIELDS"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem each_original_axis_point_has_a_same_metric_normalized_body_atom_and_open_plateau : literalOriginalJudgment.{u} := by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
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
  run_tac liftM (recordBoundary "NATIVE_INSTANCES_BOUND")
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      let target ← Lean.Meta.whnfR (← goal.getType)
      Lean.Elab.Tactic.replaceMainGoal [← goal.change target]
  intro hGeom hwSmooth hWeights s C U dir pc EndA
  obtain ⟨w, hw, hwPos, hwRead⟩ := hWeights s
  have hCoefficient :=
    the_actual_normalized_reference_scalar_laplacian_has_its_same_full_cover_principal_and_lower_fields
      S hGeom hwSmooth s w hw hwPos hwRead
  obtain ⟨gc, B, hConnect, hMetric, hGram, hGramPos, hLower, hZero, hPhysical⟩ := hCoefficient
  run_tac liftM (recordBoundary "SAME_POSITIVE_WEIGHT_AND_ACTUAL_B1156_COEFFICIENTS")
  refine ⟨w, hw, hwPos, hwRead, gc, B, hConnect, hMetric, ?_⟩
  intro gram Γ I Bφ lower zero
  refine ⟨hGram, hGramPos, hLower, hZero, hPhysical, ?_⟩
  run_tac liftM (recordBoundary "SAME_PUBLIC_B1156_NATIVE_DATA_FORWARDED")
  exact normalizedAtomNamedTail S s gram lower zero hGeom hGram hGramPos hLower hZero

run_cmd recordBoundary "SOURCE_EOF"
#print axioms each_original_axis_point_has_a_same_metric_normalized_body_atom_and_open_plateau

end KnotHolonomy.ProofExecution20261113.OriginalASDAxisBodyPatchesHaveTheirSameActualNormalizedAtoms
