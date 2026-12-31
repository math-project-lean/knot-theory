import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteBodyAtlasUsesItsSameChosenRegularCells
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedRegularPatchHasBothNativeDefectsWithTheSameInverse

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFiniteBodyAtlasSuppliesEveryActualOrdinaryDefect

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1266:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9b5ba2d1ec3e_B1266_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"



set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_finite_body_atlas_has_actual_ordinary_native_defects :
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
  S.GeometryConditions →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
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
  let ActualCell := fun (a : P) (Ureg : Set V) =>
    let I := fun k : ℕ => TensorHSReadout.Index 4 ASDDomains.coefficientDimension k;
    let W := fun k : ℕ => EuclideanSpace ℝ (I k);
    let c := extChartAt (𝓡 4) a;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let locWeight := S.weight ∘ c.symm;
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let bF := stdOrthonormalBasis ℝ ad;
    let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF;
    let op := fun k => AdjointTensorLocalOperator.tensorOperator E J g Aref Dref a bF k;
    let tr := fun (v : W 2) => (WithLp.toLp 2 (fun j : I 0 =>
      -(∑ l : Fin 4, v (![l,l], j.2))) : W 0);
    let N := fun (f : V → W 0) (z : V) =>
      (locWeight z)⁻¹ • tr (op 1 (op 0 (fun x => locWeight x • f x)) z);
    let C := fun (i j : Fin 4) (x : V) => (ChartSmoothMetricFrame.frameCoeff g a x i).ofLp j;
    let K := fun x : V => ((fun i j : Fin 4 =>
      ∑ l : Fin 4, C l i x * C l j x) : Matrix (Fin 4) (Fin 4) ℝ);
    IsOpen U ∧ c a ∈ U ∧ ContDiffOn ℝ ∞ locWeight U ∧ (∀ x ∈ U, 0 < locWeight x) ∧
    ContDiffOn ℝ ∞ (fun x => (K x : Matrix (Fin 4) (Fin 4) ℝ)) U ∧
    (∀ z ∈ U, Matrix.PosDef (K z : Matrix (Fin 4) (Fin 4) ℝ)) ∧
    (∀ T : ASDAdjoint.CovariantTensor E 0,
      CovariantSobolev.SmoothTensor ad T →
      ∀ z ∈ U,
        N (read0 T) z =
          (locWeight z)⁻¹ • read0 (scalarNativeDeltaCore E J g Aref Dref
            (fun q => S.weight q • T q)) z) ∧
    ∃ (lower : Fin 4 → V → W 0 →L[ℝ] W 0) (zero : V → W 0 →L[ℝ] W 0),
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
      (∀ (f : V → W 0), ContDiffOn ℝ ∞ f U → ∀ z ∈ U,
        N f z = -(∑ i : Fin 4, ∑ j : Fin 4, K z i j •
          fderiv ℝ (fun x => fderiv ℝ f x (d j)) z (d i)) +
          (∑ i : Fin 4, lower i z (fderiv ℝ f z (d i))) + zero z (f z)) ∧
      let x0 := c a;
      let Mat := Matrix (Fin 4) (Fin 4) ℝ;
      let gram := fun x : V => (CovariantSobolev.chartMetric g a x : Mat);
      let mi := fun (Gm : Mat) => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv Gm;
      let unit : Mat := fun i j => if i = j then 1 else 0;
      let bin := fun (Gm : Mat) (v w : V) =>
        ∑ i : Fin 4, ∑ j : Fin 4, v.ofLp i * Gm i j * w.ofLp j;
      ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U, Matrix.PosDef (gram x)) ∧
      (∀ x ∈ U, K x = mi (gram x)) ∧
      ∃ L : V ≃L[ℝ] V,
          let coord := fun x : V => x0 + L x;
          let back := fun x : V => L.symm (x - x0);
          let Uhat := coord ⁻¹' U;
          let Ghat := fun x : V => (fun i j => bin (gram (coord x)) (L (d i)) (L (d j)) : Mat);
          let bhat := fun i x => ∑ j : Fin 4, (L.symm (d j)).ofLp i • lower j (coord x);
          let chat := zero ∘ coord;
          let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi};
          let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
          let normalized := fun (f : V → W 0) (x : V) =>
            -(∑ i : Fin 4, ∑ j : Fin 4, mi (Ghat x) i j •
              fderiv ℝ (fun z => fderiv ℝ f z (d j)) x (d i)) +
            (∑ i : Fin 4, bhat i x (fderiv ℝ f x (d i))) + chat x (f x);
          IsOpen Uhat ∧ 0 ∈ Uhat ∧ Ghat 0 = unit ∧
          ContDiffOn ℝ ∞ Ghat Uhat ∧ (∀ x ∈ Uhat, Matrix.PosDef (Ghat x)) ∧
          (∀ i, ContDiffOn ℝ ∞ (bhat i) Uhat) ∧ ContDiffOn ℝ ∞ chat Uhat ∧
          0 < jac ∧ Measure.map coord (volume : Measure V) = ENNReal.ofReal jac⁻¹ • volume ∧
          (∀ (f : V → W 0), ContDiffOn ℝ ∞ f U → ∀ x ∈ Uhat,
            normalized (f ∘ coord) x = N f (coord x)) ∧
          ∃ Vsmall : Set V, IsOpen Vsmall ∧ 0 ∈ Vsmall ∧ IsCompact (closure Vsmall) ∧
            closure Vsmall ⊆ Uhat ∩ box ∧
            (∀ i j x, x ∈ Vsmall → |unit i j - mi (Ghat x) i j| ≤ ε) ∧
            Ureg = coord '' Vsmall ∧
            IsOpen Ureg ∧ c a ∈ Ureg ∧ Ureg ⊆ U ∧
            ∀ Q : Set V, Q ⊆ Ureg → back '' Q ⊆ Vsmall ∧ Q ⊆ coord '' box;
  ∃ Ureg : P → Set V,
    (∀ a : P, ActualCell a (Ureg a)) ∧
    let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
    let height := actualCompletedHeight disk;
    let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
    let χ := fun t : ℝ => Real.sin (angle t);
    let ζ := fun t : ℝ => Real.cos (angle t);
    S.EndWeightConditions reducible ∧
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight ∧
    (∀ p : P, 0 < S.weight p ∧ S.weight p ≤ 1) ∧
    ∃ weightLift : Completion.Surface disk → V → ℝ,
      (∀ s : Completion.Surface disk,
        let C := S.atlas.charts s;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let F := ASDGeometry.uniformizingMap G ν C.chart;
        let w := weightLift s;
        ContDiffOn ℝ ∞ w U ∧ (∀ x ∈ U, 0 < w x) ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          w z.val = S.weight (ASDAdjoint.coverPoint ν C.chart z)) ∧
        (∀ (k : ℤ) x, x ∈ U → w (ASDAdjoint.deckCoordinates ν k x) = w x) ∧
        ∀ e : Bool,
          let O := U ∩ F ⁻¹' (em e '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val});
          let κ := @ite ℝ (reducible e) (Classical.propDecidable _) (-(S.delta e)) 0;
          Set.EqOn w (fun x => Real.exp (κ * height (F x))) O) ∧
      ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ζ ∧
    (∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1) ∧
    (∀ t : ℝ, 0 ≤ ζ t ∧ ζ t ≤ 1) ∧
    (∀ t : ℝ, t ≤ 2 → χ t = 0 ∧ ζ t = 1) ∧
    (∀ t : ℝ, 3 ≤ t → χ t = 1 ∧ ζ t = 0) ∧
    tsupport χ ⊆ Set.Ioi 1 ∧
    tsupport (deriv χ) ⊆ Set.Icc 2 3 ∧ HasCompactSupport (deriv χ) ∧
    ∃ (endWeight : Bool → M → ℝ) (bodyWeight : M → ℝ),
      (∀ e : Bool, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (endWeight e)) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ bodyWeight ∧ HasCompactSupport bodyWeight ∧
      (∀ e x, 0 ≤ endWeight e x ∧ endWeight e x ≤ 1) ∧
      (∀ x, 0 ≤ bodyWeight x ∧ bodyWeight x ≤ 1) ∧
      (∀ e (z : UnitS3 × Completion.PositiveTime),
        endWeight e (em e z) = χ z.2.val ∧ endWeight (!e) (em e z) = 0 ∧
        bodyWeight (em e z) = ζ z.2.val) ∧
      (∀ (x : M), x ∉ Set.range (em false) ∪ Set.range (em true) →
        bodyWeight x = 1 ∧ ∀ e, endWeight e x = 0) ∧
      (∀ (x : M), bodyWeight x ^ 2 + (endWeight false x)^2 + (endWeight true x)^2 = 1) ∧
      tsupport bodyWeight ⊆ {x : M | height x ≤ 3} ∧
      (∀ e, tsupport (endWeight e) ⊆ actualFarAmbient disk e 2) ∧
      (∀ s : Completion.Surface disk,
        let C := S.atlas.charts s;
        let V := Model 4;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let F := ASDGeometry.uniformizingMap G ν C.chart;
        let time := height ∘ F;
        let bodyLift := bodyWeight ∘ F;
        let endLift := fun e => endWeight e ∘ F;
        ContDiffOn ℝ ∞ bodyLift U ∧ (∀ e, ContDiffOn ℝ ∞ (endLift e) U) ∧
        (∀ k : ℤ, Set.EqOn (bodyLift ∘ ASDAdjoint.deckCoordinates ν k) bodyLift U ∧
          ∀ e, Set.EqOn ((endLift e) ∘ ASDAdjoint.deckCoordinates ν k) (endLift e) U) ∧
        (∀ z ∈ U, F z ∉ tsupport bodyWeight → bodyLift z = 0) ∧
        ∀ e : Bool,
          let O := U ∩ F ⁻¹' (em e '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val});
          ∃ gc : SmoothMetric (n := 4) V,
            let m := fun (x u v : V) =>
              gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
            let H := fun (a : V → ℝ) (x u v : V) =>
              (fderiv ℝ (fderiv ℝ a) x) u v -
                fderiv ℝ a x (originalCoverChristoffelLinear gc x u v);
            (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ u v : V,
              m z.val u v = S.metricData.metric.tensor (ASDAdjoint.coverPoint ν C.chart z)
                (ASDAdjoint.coverTangent ν C.chart z u) (ASDAdjoint.coverTangent ν C.chart z v)) ∧
            IsOpen O ∧ ContDiffOn ℝ ∞ time O ∧
            Set.EqOn (endLift e) (χ ∘ time) O ∧ Set.EqOn bodyLift (ζ ∘ time) O ∧
            ∀ x ∈ O, ∀ u v : V,
              (fderiv ℝ time x v)^2 ≤ m x v v ∧
              fderiv ℝ (endLift e) x v = deriv χ (time x) * fderiv ℝ time x v ∧
              fderiv ℝ bodyLift x v = deriv ζ (time x) * fderiv ℝ time x v ∧
              H (endLift e) x u v =
                deriv (deriv χ) (time x) * fderiv ℝ time x u * fderiv ℝ time x v ∧
              H bodyLift x u v =
                deriv (deriv ζ) (time x) * fderiv ℝ time x u * fderiv ℝ time x v) ∧
  
      let A := tsupport bodyWeight;
      let liftOn := fun (f : P → ℝ) (s : Completion.Surface disk) (v : V → ℝ) =>
        let C := S.atlas.charts s;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        ContDiffOn ℝ ∞ v U ∧
        (∀ (k : ℤ) (x : V), x ∈ U → v (ASDAdjoint.deckCoordinates ν k x) = v x) ∧
        ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          v z.val = f (ASDAdjoint.coverPoint ν C.chart z);
      ∃ (n : ℕ) (center : Fin n → M) (plates : Fin n → Set M)
        (bumps : Fin n → M → ℝ) (wides : Fin n → Set M)
        (sites : Fin n → Option (Completion.Surface disk))
        (smallQs : Fin n → Set V) (seeds : Fin n → V → ℝ),
        let β := fun p : P => bodyWeight p.val;
        let ψ := fun i (p : P) => bumps i p.val;
        let normSq := fun p : P => ∑ i, (ψ i p)^2;
        let χ := fun i p => β p * ψ i p / Real.sqrt (normSq p);
        A ⊆ (⋃ i : Fin n, plates i) ∧
        (∀ i,
          let z := center i;
          let plate := plates i;
          let Φ := bumps i;
          let wide := wides i;
          let smallQ := smallQs i;
          let seed := seeds i;
          z ∈ A ∧ z ∈ plate ∧
          ((∃ s : Completion.Surface disk,
            sites i = some s ∧ z = Completion.surfaceMap disk s ∧
              let C := S.atlas.charts s;
              let U := ASDGeometry.uniformizingSource G ν C.chart;
              let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
              let pc := fun z : ASDAdjoint.OffAxisSource (G := G) ν C.chart =>
                ASDAdjoint.coverPoint ν C.chart z;
              let EndA := ad →L[ℝ] ad;
              ∃ w : Model 4 → ℝ, ContDiffOn ℝ ∞ w U ∧ (∀ x ∈ U, 0 < w x) ∧
                (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, w z.val = S.weight (pc z)) ∧
                Set.EqOn w (weightLift s) U ∧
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
                          ∃ (χ₀ η : V → ℝ),
                            let Aχ₀ := F '' tsupport χ₀;
                            plate = F '' (U ∩ interior {z : V | χ₀ z = 1}) ∧
                            wide = Aχ₀ ∧ smallQ = tsupport χ₀ ∧ seed = (fun x => (χ₀ x)^2) ∧
                            ContDiff ℝ ∞ χ₀ ∧ ContDiff ℝ ∞ η ∧
                            (∀ z : V, χ₀ z ∈ Icc (0 : ℝ) 1 ∧ η z ∈ Icc (0 : ℝ) 1) ∧
                            (∀ z ∈ Metric.ball x₀ r, χ₀ z = 1) ∧
                            tsupport χ₀ ⊆ interior {z : V | η z = 1} ∧
                            tsupport η ⊆ interior Q ∧ tsupport χ₀ ⊆ interior Q ∧
                            (∀ (k : ℤ) (z : V), χ₀ (ASDAdjoint.deckCoordinates ν k z) = χ₀ z ∧
                              η (ASDAdjoint.deckCoordinates ν k z) = η z) ∧
                            IsCompact Aχ₀ ∧ IsOpen plate ∧ Completion.surfaceMap disk s ∈ plate ∧
                            Continuous Φ ∧ (∀ p : M, 0 ≤ Φ p) ∧ tsupport Φ ⊆ Aχ₀ ∧
                            ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => Φ p.val) ∧
                            (∀ p ∈ plate, Φ p = 1) ∧ (∀ z ∈ U, Φ (F z) = (χ₀ z)^2) ∧
                            (∀ t : Completion.Surface disk,
                              let Ct := S.atlas.charts t;
                              let Ut := ASDGeometry.uniformizingSource G ν Ct.chart;
                              let Ft := ASDGeometry.uniformizingMap G ν Ct.chart;
                              let f := Φ ∘ Ft;
                              ContDiffOn ℝ ∞ f Ut ∧
                              ∀ k : ℤ, Set.EqOn (f ∘ ASDAdjoint.deckCoordinates ν k) f Ut) ∧
                            ∃ cut : V → ℝ,
                              liftOn (χ i) s cut ∧ ContDiff ℝ ∞ cut ∧
                              tsupport cut ⊆ tsupport χ₀ ∧ tsupport cut ⊆ Q ∧
                              (∀ (k : ℤ) x, cut (ASDAdjoint.deckCoordinates ν k x) = cut x) ∧
                              ∀ x ∈ tsupport cut, η =ᶠ[𝓝 x] (fun _ => 1)
  
            ) ∨ (∃ p : P, sites i = none ∧ z = p.val ∧
              let c := extChartAt (𝓡 4) p;
              let toAmbient := (Subtype.val : P → M) ∘ c.symm;
              ∃ (Q : Set V) (χ₁ η : V → ℝ) (Ψ : M → ℝ),
                let Aχ₁ := toAmbient '' tsupport χ₁;
                let Aη := toAmbient '' tsupport η;
                IsCompact Q ∧ Q ⊆ c.target ∩ Ureg p ∧ toAmbient '' Q ⊆ W p ∧
                ContDiff ℝ ∞ χ₁ ∧ ContDiff ℝ ∞ η ∧
                (∀ z : V, χ₁ z ∈ Icc (0 : ℝ) 1 ∧ η z ∈ Icc (0 : ℝ) 1) ∧
                tsupport χ₁ ⊆ interior {z : V | η z = 1} ∧ tsupport η ⊆ interior Q ∧ tsupport χ₁ ⊆ interior Q ∧
                IsCompact Aχ₁ ∧ IsCompact Aη ∧
                ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Ψ ∧
                (∀ x : M, Φ x ∈ Icc (0 : ℝ) 1 ∧ Ψ x ∈ Icc (0 : ℝ) 1) ∧
                tsupport Φ ⊆ Aχ₁ ∧ tsupport Ψ ⊆ Aη ∧
                (∀ q : P, q ∈ c.source → Φ q.val = χ₁ (c q) ∧ Ψ q.val = η (c q)) ∧
                wide = Aχ₁ ∧ smallQ = tsupport χ₁ ∧ seed = χ₁ ∧
                IsOpen plate ∧ p.val ∈ plate ∧ plate ⊆ Aχ₁ ∧ (∀ x ∈ plate, Φ x = 1) ∧
                (∀ s : Completion.Surface disk,
                  let C := S.atlas.charts s;
                  let Us := ASDGeometry.uniformizingSource G ν C.chart;
                  let F := ASDGeometry.uniformizingMap G ν C.chart;
                  let lift := fun u : M → ℝ => u ∘ F;
                  ContDiffOn ℝ ∞ (lift Φ) Us ∧ ContDiffOn ℝ ∞ (lift Ψ) Us ∧
                  (∀ k : ℤ, Set.EqOn ((lift Φ) ∘ ASDAdjoint.deckCoordinates ν k) (lift Φ) Us ∧
                    Set.EqOn ((lift Ψ) ∘ ASDAdjoint.deckCoordinates ν k) (lift Ψ) Us) ∧
                  ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
                    lift Φ z.val = Φ (ASDAdjoint.coverPoint ν C.chart z).val ∧
                    lift Ψ z.val = Ψ (ASDAdjoint.coverPoint ν C.chart z).val) ∧
                ∃ cut : V → ℝ,
                  ContDiff ℝ ∞ cut ∧ tsupport cut ⊆ tsupport χ₁ ∧ tsupport cut ⊆ Q ∧
                  Set.EqOn cut (χ i ∘ c.symm) c.target ∧
                  (∀ q : P, q ∈ c.source → cut (c q) = χ i q) ∧
                  (∀ x ∈ tsupport cut, η =ᶠ[𝓝 x] (fun _ => 1)) ∧
                  (∀ q : P, q ∉ c.source ∩ (trivializationAt ad Adj p).baseSet → χ i q = 0) ∧
                  ∃ (B : Y →L[ℝ] X) (CutX EX : X →L[ℝ] X) (CutY EY : Y →L[ℝ] Y),
                    CutX - B.comp N0 = EX ∧ CutY - N0.comp B = EY ∧
                    IsCompactOperator EX ∧ IsCompactOperator EY ∧
                    (∀ (s : Core 2) (x : X), x.val = coreJet 2 s →
                      ∃ v : Core 2, v.val.val = (fun q : P => (χ i q)^2 • s.val.val q) ∧
                        (CutX x).val = coreJet 2 v) ∧
                    (∀ (s : Core 0) (y : Y), y.val = coreJet 0 s →
                      ∃ v : Core 0, v.val.val = (fun q : P => (χ i q)^2 • s.val.val q) ∧
                        (CutY y).val = coreJet 0 v)
            ))) ∧
        (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧ ∀ p, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧
        (∀ i (p : P), p.val ∉ A ∩ wides i → χ i p = 0) ∧
        (∀ p : P, (∑ i, (χ i p)^2) + (endWeight false p.val)^2 +
          (endWeight true p.val)^2 = 1) ∧
        (∀ i s, ∃ cv : V → ℝ, liftOn (χ i) s cv) ∧
        ∀ i s, sites i = some s → ∃ ci : V → ℝ,
          liftOn (χ i) s ci ∧ ContDiff ℝ ∞ ci ∧ tsupport ci ⊆ smallQs i


:= by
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
  intro E J g Aref Dref ad hGeom reducible hRegular ε hε hεSmall W hW
    Adj Tan AdjMap TanMap adjPreferred tanFixed hAdj hTan μ Core Native Jet coreJet
    X Y hX hY N0 hNative ActualCell
  have atlas :=
    OriginalASDFiniteBodyAtlasUsesItsSameChosenRegularCells.the_same_original_selected_body_atlas_uses_its_actual_regular_small_cells
      S hGeom reducible hRegular ε hε hεSmall W hW
  obtain ⟨Ureg, hActual, hEndConditions, hWeightSmooth, hWeightBounds, weightLift, hWeightLift, hAngles⟩ := atlas
  obtain ⟨hSin, hCos, hSinBounds, hCosBounds, hLow, hHigh, hSinSupport, hDerivSupport, hDerivCompact,
    endWeight, bodyWeight, hWeights⟩ := hAngles
  obtain ⟨hEndSmooth, hBodySmooth, hBodyCompact, hEndBounds, hBodyBounds, hEndValues, hOutsideEnds,
    hWeightSquares, hBodySupport, hEndSupport, hAxisJets, hFinite⟩ := hWeights
  obtain ⟨n, center, plates, bumps, wides, sites, smallQs, seeds, hCover, hAtoms,
    hChiSmooth, hChiSupport, hSquares, hAllLifts, hAxisCuts⟩ := hFinite
  run_tac liftM (recordBoundary "SAME_ACTUAL_B1229_SELECTED_BODY_AND_END_ATLAS")
  refine ⟨Ureg, hActual, hEndConditions, hWeightSmooth, hWeightBounds, weightLift, hWeightLift,
    hSin, hCos, hSinBounds, hCosBounds, hLow, hHigh, hSinSupport, hDerivSupport, hDerivCompact,
    endWeight, bodyWeight, hEndSmooth, hBodySmooth, hBodyCompact, hEndBounds, hBodyBounds,
    hEndValues, hOutsideEnds, hWeightSquares, hBodySupport, hEndSupport, hAxisJets,
    n, center, plates, bumps, wides, sites, smallQs, seeds, hCover, ?_,
    hChiSmooth, hChiSupport, hSquares, hAllLifts, hAxisCuts⟩
  intro i
  obtain ⟨hiBody, hiPlate, hBranch⟩ := hAtoms i
  refine ⟨hiBody, hiPlate, ?_⟩
  rcases hBranch with hAxis | hOrd
  · exact Or.inl hAxis
  · apply Or.inr
    obtain ⟨p, hSite, hCenter, Q, χ₁, η, Ψ, hQ, hQSub, hWQ, hχ₁, hη, hBounds,
      hPlateauη, hηQ, hχ₁Q, hCompactχ₁, hCompactη, hSmoothΦ, hSmoothΨ, hBoundsAmbient,
      hSupportΦ, hSupportΨ, hSourceRead, hWide, hSmallQ, hSeed, hOpenPlate, hAtPlate,
      hPlateSupport, hPlateauΦ, hUniformizingLifts, hCutData⟩ := hOrd
    obtain ⟨cut, hCut, hCutSmall, hCutQ, hCutEqOn, hCutOn, hNear⟩ := hCutData
    refine ⟨p, hSite, hCenter, Q, χ₁, η, Ψ, hQ, hQSub, hWQ, hχ₁, hη, hBounds,
      hPlateauη, hηQ, hχ₁Q, hCompactχ₁, hCompactη, hSmoothΦ, hSmoothΨ, hBoundsAmbient,
      hSupportΦ, hSupportΨ, hSourceRead, hWide, hSmallQ, hSeed, hOpenPlate, hAtPlate,
      hPlateSupport, hPlateauΦ, hUniformizingLifts, cut, hCut, hCutSmall, hCutQ,
      hCutEqOn, hCutOn, hNear, ?_⟩
    have cell := hActual p
    obtain ⟨_, _, _, _, _, _, _, lower, zero, hLower, hZero, hPhys, _, hGramPos, hKInv,
      Laff, _, _, _, hGcov, hGcovPos, hBhat, hChat, hJac, hVol, hHat,
      Vsmall, hVOpen, _, _, hSmallSub, hEstimate, hRegEq, _, _, hRegSub, _⟩ := cell
    let c := extChartAt (𝓡 4) p
    let trv := trivializationAt ad Adj p
    let U := AdjointTensorChartReadout.chartDomain E J p
    let coord (z : V) := c p + Laff z
    let box : Set V := {z | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi}
    let χ (q : P) := bodyWeight q.val * bumps i q.val /
      Real.sqrt (∑ j : Fin n, (bumps j q.val)^2)
    have hQReg : Q ⊆ Ureg p := fun x hx => (hQSub hx).2
    have hQImage : Q ⊆ coord '' Vsmall := hRegEq ▸ hQReg
    have hVInside : Vsmall ⊆ (coord ⁻¹' U) ∩ box := subset_closure.trans hSmallSub
    have hVPhys : Vsmall ⊆ coord ⁻¹' U := fun x hx => (hVInside hx).1
    have hχOutside (q : P) (hq : q ∉ c.source ∩ trv.baseSet) : χ q = 0 := by
      apply hChiSupport i q
      intro hqIn
      have hImage : q.val ∈ ((Subtype.val : P → M) ∘ c.symm) '' tsupport χ₁ :=
        hWide ▸ hqIn.2
      obtain ⟨z, hz, heq⟩ := hImage
      have hzU : z ∈ U :=
        hRegSub (hQReg (interior_subset (hχ₁Q hz)))
      have hzBoth : z ∈ c.target ∩ c.symm ⁻¹' trv.baseSet := by
        change z ∈ AdjointTensorChartReadout.chartDomain E J p at hzU
        rw [AdjointTensorChartReadout.chartDomain_full_value] at hzU
        exact hzU
      have hPoint : c.symm z = q := Subtype.ext heq
      have hSource : c.symm z ∈ c.source := c.map_target hzBoth.1
      exact hq ⟨hPoint ▸ hSource, hPoint ▸ hzBoth.2⟩
    refine ⟨hχOutside, ?_⟩
    let χphys (q : P) : ℝ :=
      @ite ℝ (q ∈ c.source ∧ q ∈ trv.baseSet) (Classical.propDecidable _) (cut (c q)) 0
    have hCutEq : χphys = χ := by
      funext q
      by_cases hq : q ∈ c.source ∩ trv.baseSet
      · exact (ite_eq_left hq).trans (hCutOn q hq.1)
      · exact (ite_eq_right hq).trans (hχOutside q hq).symm
    run_tac liftM (recordBoundary "SAME_NORMALIZED_ORDINARY_CELL_AND_LITERAL_PHYSICAL_CUTOFF")
    let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0
    let r := Fintype.card I0
    let ads : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ I0 :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin I0).symm
    have patch :=
      OriginalASDSelectedRegularPatchHasBothNativeDefectsWithTheSameInverse.the_same_selected_regular_patch_has_its_actual_native_two_sided_parametrix
        S hGeom hWeightSmooth (fun q => (hWeightBounds q).1) hAdj hTan p
        (fun z hz => ⟨hGramPos z hz, hKInv z hz⟩)
        lower zero hLower hZero hPhys Laff hJac hVol
        Vsmall hVOpen hVInside (hGcov.mono hVPhys) (fun z hz => hGcovPos z (hVPhys hz))
        (fun j => (hBhat j).mono hVPhys) (hChat.mono hVPhys)
        (fun f hf z hz => hHat f hf z (hVPhys hz))
        ε hε hεSmall hEstimate Q hQ hQImage cut η hCut hCutQ hη (hηQ.trans interior_subset) hNear
        X Y hX hY N0 hNative r ads
    obtain ⟨OrdRead, readY, J0, Ret, IY, Inv, Mcut, hReadX, hReadY, hFourier, hRet0, hRetSupport,
      hIY, hMcut, hInv, CutX, EX, CutY, EY, hEX, hEY, hCompactEX, hCompactEY, hCoreX, hCoreY⟩ := patch
    let B := Ret.comp (Inv.comp (Mcut.comp IY))
    run_tac liftM (recordBoundary "ACTUAL_B1261_BOTH_DEFECTS_ON_ONE_SELECTED_ORDINARY_PATCH")
    refine ⟨B, CutX, EX, CutY, EY, hEX, hEY, hCompactEX, hCompactEY, ?_, ?_⟩
    · intro s x hx
      obtain ⟨v, hValue, hJet⟩ := hCoreX s x hx
      refine ⟨v, hValue.trans ?_, hJet⟩
      exact congrArg (fun f : P → ℝ => fun q : P => (f q)^2 • s.val.val q) hCutEq
    · intro s y hy
      obtain ⟨v, hValue, hJet⟩ := hCoreY s y hy
      refine ⟨v, hValue.trans ?_, hJet⟩
      exact congrArg (fun f : P → ℝ => fun q : P => (f q)^2 • s.val.val q) hCutEq
  run_tac liftM (recordBoundary "SAME_BODY_ATLAS_AND_BOTH_EXACT_CORE_SQUARES")

run_cmd recordBoundary "DECLARATION_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDFiniteBodyAtlasSuppliesEveryActualOrdinaryDefect
