import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceParametrixSuppliesTheActualScalarFredholmWithItsCartanColumn
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedExtendedScalarLaplacianHasTrivialActualKernel
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceOperatorsHaveTheSamePointwisePhysicalCoreAndClosedDomains
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameFredholmAndHarmonicGraphHasTheActualClosedRangeInverse

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1358:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b068f1fcb482_B1358_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem closed_range_inverse {D Y : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (L : D →L[ℝ] Y) (hInjective : Function.Injective L)
    (hClosed : IsClosed (L.range : Set Y)) :
    ∃ R : D ≃L[ℝ] L.range,
      (∀ x : D, (R x : Y) = L x) ∧
      (∀ y : L.range, L (R.symm y) = y.val) ∧
      (∃ C > (0 : ℝ), ∀ y : L.range, ‖R.symm y‖ ≤ C * ‖y‖) ∧
      (L.rangeᗮ = ⊥ →
        ∃ Rfull : D ≃L[ℝ] Y,
          (∀ x : D, Rfull x = L x) ∧
          (∀ y : L.range, Rfull.symm y.val = R.symm y) ∧
          ∀ y : Y, L (Rfull.symm y) = y) := by
  have hRange : IsClosed (Set.range L) := hClosed
  let R := L.equivRange hInjective hRange
  have hApply (x : D) : (R x : Y) = L x := rfl
  have hInverse (y : L.range) : L (R.symm y) = y.val :=
    congrArg Subtype.val (R.apply_symm_apply y)
  refine ⟨R,hApply,hInverse,?_,?_⟩
  · let C := ‖R.symm.toContinuousLinearMap‖ + 1
    refine ⟨C,by dsimp [C]; positivity,?_⟩
    intro y
    exact (R.symm.toContinuousLinearMap.le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (norm_nonneg y))
  · intro hOrth
    let : CompleteSpace L.range := hClosed.completeSpace_coe
    have hTop : L.range = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hOrth
    have hKer : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr hInjective
    let Rfull := ContinuousLinearEquiv.ofBijective L hKer hTop
    have hFull (x : D) : Rfull x = L x := rfl
    have hFullInv (y : Y) : L (Rfull.symm y) = y :=
      (hFull (Rfull.symm y)).symm.trans (Rfull.apply_symm_apply y)
    refine ⟨Rfull,hFull,?_,hFullInv⟩
    intro y
    exact hInjective ((hFullInv y.val).trans (hInverse y).symm)

run_cmd recordBoundary "BOUNDED_INVERSE_ON_THE_ACTUAL_CLOSED_RANGE"

set_option linter.style.haveILetI false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_original_extended_scalar_laplacian_is_injective_fredholm_with_its_closed_range_inverse :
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
    (∀ e, Measurable (r e)) →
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
          (∀ (x : D) (T : Tensor 0),
            Phys 0 2 S.weight (encX (WithLp.ofLp x).1) T →
            CovariantSobolev.SmoothTensor Adj T →
            ∀ᵐ q ∂μ, readY (L x) q 0 = ΔA (T + (WithLp.ofLp x).2 • cR) q 0) ∧
          let rA := ASDDomains.coefficientDimension;
          let GradF := EuclideanSpace ℝ (Fin (4 * rA));
          let Mid := Lp GradF 2 μ;
          let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2;
          let J := fun z : Tensor 0 => CovariantSobolev.weightedJet Adj g DA.val b (fun _ => 1) z (1 : ℕ);
          let grad := fun (z : Tensor 0) (q : P) => KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalScalarGradientCoefficientIsometry rA (J z q);
          let liftCore := fun (a : Core) => encX.symm
            (ASDDomains.ofCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2 a);
          ∃ (dX : X →L[ℝ] Mid) (dR : ℝ →L[ℝ] Mid) (dA : D →L[ℝ] Mid),
            (∀ x : D, dA x = dX (WithLp.ofLp x).1 + dR (WithLp.ofLp x).2) ∧
            (∀ t : Core, (fun q : P => dX (liftCore t) q) =ᵐ[μ]
              grad (fun q => S.weight q • t.val.val q)) ∧
            (∀ c : ℝ, (fun q : P => dR c q) =ᵐ[μ] grad (c • cR)) ∧
            (∀ (t : Core) (c : ℝ), (fun q : P => dA (WithLp.toLp 2 (liftCore t,c)) q) =ᵐ[μ]
              grad ((fun q => S.weight q • t.val.val q) + c • cR)) ∧
            let ambient := fun q : P => (q.val : Completion.Ambient disk);
            let ZF := EuclideanSpace ℝ ((Fin 0 → Fin 4) × Fin rA);
            let ZL := Lp ZF 2 μ;
            let iso := originalScalarGradientCoefficientIsometry rA;
            let zero := fun (T : Tensor 0) => CovariantWeakSobolev.weightedTensor Adj g b (fun _ => 1) T;
            ∃ ZY : Y → ZL,
              Continuous ZY ∧ (∀ y : Y, (fun q : P => ZY y q) =ᵐ[μ] zero (readY y)) ∧
              (∀ χA : Completion.Ambient disk → ℝ,
                ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χA → HasCompactSupport χA →
                let χ := fun p : P => χA (ambient p);
                let μK := μ.restrict (ambient ⁻¹' tsupport χA);
                (∀ p : P, 0 ≤ χ p ∧ χ p ≤ 1) →
                (∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin 4) (p : P),
                  |mvfderiv (𝓡 4) χ p (CovariantSobolev.metricFrame g p i)| ≤ C) →
                MemLp (zero cR) 2 μK →
                let cut := fun (T : Tensor 0) (p : P) => iso (WithLp.toLp 2
                  (fun i : CovariantSobolev.JetIndex (n := 4) (r := rA) 0 1 =>
                    mvfderiv (𝓡 4) χ p (CovariantSobolev.metricFrame g p (i.1 ⟨0, by decide⟩)) * zero T p (0,i.2)));
                ∃ (Zχ : D → ZL) (Mχ : D → Mid),
                  Continuous Zχ ∧ Continuous Mχ ∧
                  (∀ x : D, (fun p : P => Zχ x p) =ᵐ[μ] (fun p : P => (χ p)^2 • zero (readD x) p)) ∧
                  (∀ x : D, (fun p : P => Mχ x p) =ᵐ[μ] (fun p : P =>
                    (χ p)^2 • dA x p + (2 * χ p) • cut (readD x) p)) ∧
                  ∀ x : D, inner ℝ (ZY (L x)) (Zχ x) = inner ℝ (dA x) (Mχ x)) ∧
              (∀ x : D, L x = 0 → dA x = 0) ∧
              Function.Injective L ∧
              L.ker = ⊥ ∧
              ∃ R : D ≃L[ℝ] L.range,
                (∀ x : D, (R x : Y) = L x) ∧
                (∀ y : L.range, L (R.symm y) = y.val) ∧
                (∃ C > (0 : ℝ), ∀ y : L.range, ‖R.symm y‖ ≤ C * ‖y‖) ∧
                (L.rangeᗮ = ⊥ →
                  ∃ Rfull : D ≃L[ℝ] Y,
                    (∀ x : D, Rfull x = L x) ∧
                    (∀ y : L.range, Rfull.symm y.val = R.symm y) ∧
                    ∀ y : Y, L (Rfull.symm y) = y)


:= by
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
  intro W Tensor Phys cyl off g ad region r hOpen hDisjoint hRegion hTime hTimeMeas
  intro A aRef aH hAReal hAWeighted Aref Dref Ac Aactual hAc DA model
  intro X Y _ _ _ _ _ _ encX encY readX readY hPhysX hPhysY hLinearX hLinearY
  intro Δref ΔA Core2 liftCore physicalCore hCore Nref Qref hNref hQx hQy ζ hζ hPar hUnit μ b D
  obtain ⟨χR,hχR,hχSupp,hχBound,hχOff,hχPlateau,hχTime,hFred⟩ :=
    OriginalASDReferenceParametrixSuppliesTheActualScalarFredholmWithItsCartanColumn.the_actual_connection_and_cartan_column_preserve_both_compact_parametrix_defects
      S hGeom hFlat hWeight hFrames hLift region r hOpen hDisjoint hRegion hTime
      A aRef aH hAReal hAWeighted Aactual hAc DA model
      X Y encX encY readX readY hPhysX hPhysY hLinearX hLinearY hCore
      Nref Qref hNref hQx hQy ζ hζ hPar hUnit
  obtain ⟨χH,_,_,_,hχHOff,_,hχHTime,hHarm⟩ :=
    OriginalASDClosedExtendedScalarLaplacianHasTrivialActualKernel.same_original_extended_scalar_laplacian_is_injective
      S hGeom hFlat hWeight hFrames hLift region r hOpen hDisjoint hRegion hTime hTimeMeas
      A aRef aH hAReal hAWeighted Aactual hAc DA model
      X Y encX encY readX readY hPhysX hPhysY hLinearX hLinearY ζ hζ hPar hUnit
  have hCut : χH = χR := by
    funext q
    by_cases hq : q ∈ region false
    · obtain ⟨z,hz,ht,rfl⟩ := (hRegion false q).mp hq
      exact (hχHTime z hz ht).trans (hχTime z hz ht).symm
    · exact (hχHOff q hq).trans (hχOff q hq).symm
  subst χH
  refine ⟨χR,hχR,hχSupp,hχBound,hχOff,hχPlateau,hχTime,?_⟩
  intro cR readD
  obtain ⟨L₀,Lref,Pert,gR,L,hcR,hLap,hDecomp,hReadOp,hL,hgR,hReadD,hDefects⟩ := hFred
  obtain ⟨Lh₀,Lhref,Perth,gRh,Lh,_,_,_,hHRead,hHL,hHg,_,hReadNative,hGrad⟩ := hHarm
  run_tac liftM (recordBoundary "SAME_ACTUAL_FREDHOLM_AND_HARMONIC_CUTOFF")
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
  let zeroJet (y : Y) : Lp Z 2 μ :=
    ASDDomains.zeroJet S.bundle S.adjoint S.atlas g μ Aref Dref 0 0 (encY y)
  let zeroRead (T : Tensor 0) := CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T
  have hTargetRead (y : Y) : zeroRead (readY y) =ᵐ[μ] fun q => S.weight q • zeroJet y q :=
    hPhysY y
  have hWeightNZ (q : P) : S.weight q ≠ 0 := (hWeight.1.2.1 q).1.ne'
  have hTargetInj (y y' : Y) (he : ∀ᵐ q ∂μ, readY y q 0 = readY y' q 0) : y = y' := by
    have hZ : zeroJet y = zeroJet y' := by
      apply Lp.ext
      filter_upwards [he,hTargetRead y,hTargetRead y'] with q hq hy hy'
      have ht : readY y q = readY y' q := by
        apply ContinuousMultilinearMap.ext
        intro z
        rw [show z = 0 from Subsingleton.elim _ _]
        exact hq
      have hc : zeroRead (readY y) q = zeroRead (readY y') q := by
        apply PiLp.ext
        intro i
        change 1 * CovariantSobolev.metricFiberCoefficient ad b q
            (readY y q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2 =
          1 * CovariantSobolev.metricFiberCoefficient ad b q
            (readY y' q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2
        rw [ht]
      change zeroRead (readY y) q = S.weight q • zeroJet y q at hy
      change zeroRead (readY y') q = S.weight q • zeroJet y' q at hy'
      exact smul_right_injective Z (hWeightNZ q) (hy.symm.trans (hc.trans hy'))
    apply encY.injective
    apply Subtype.ext
    apply PiLp.ext
    intro i
    have hi : i = 0 := by
      apply Fin.ext
      exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)
    subst i
    exact hZ
  have hCoreDense : DenseRange (ASDDomains.ofCore S.bundle S.adjoint S.atlas
      g μ Aref Dref 0 2 : Core2 → W 0 2) := by
    intro x
    rw [closure_subtype]
    let O : Core2 → W 0 2 := ASDDomains.ofCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2
    let j := ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ Aref Dref 0 2
    have hImage : Subtype.val '' range O = range j := by
      ext p
      constructor
      · rintro ⟨y,⟨a,rfl⟩,hp⟩
        exact ⟨a,hp⟩
      · rintro ⟨a,rfl⟩
        exact ⟨O a,⟨a,rfl⟩,rfl⟩
    rw [hImage]
    exact x.property
  have hDense : DenseRange liftCore :=
    encX.symm.surjective.denseRange.comp hCoreDense encX.symm.continuous
  have hLzero : Lh₀ = L₀ := by
    apply ContinuousLinearMap.ext
    apply congrFun (hDense.equalizer Lh₀.continuous L₀.continuous ?_)
    funext a
    have hSm : CovariantSobolev.SmoothTensor ad (readX (liftCore a)) :=
      (hCore a).1.symm ▸ (hCore a).2
    apply hTargetInj
    filter_upwards [hHRead (liftCore a) hSm,hReadOp (liftCore a) hSm] with q hh hf
    exact hh.2.2.trans hf.2.2.symm
  have hColumn : gRh = gR := by
    apply ContinuousLinearMap.ext
    intro c
    apply hTargetInj
    filter_upwards [hHg c,hgR c] with q hh hf
    exact hh.trans hf.symm
  have hExtended : Lh = L := by
    ext1 x
    rw [hHL x,hL x,hLzero,hColumn]
  subst Lh
  run_tac liftM (recordBoundary "SAME_ACTUAL_OPERATOR_ON_THE_DENSE_CORE_AND_EXTENSION")
  refine ⟨L₀,Lref,Pert,gR,L,hcR,hLap,hDecomp,hReadOp,hL,hgR,hReadD,?_⟩
  intro Kpert Qx Qy split PX PC IX IC Qext
  obtain ⟨hPertEq,hPertCmp,hDX,hDY,hDL,hDLY,hCmpX,hCmpY,hFredBase,hFredExt⟩ := hDefects
  refine ⟨hPertEq,hPertCmp,hDX,hDY,hDL,hDLY,hCmpX,hCmpY,hFredBase,hFredExt,hReadNative,?_⟩
  intro rA GradF Mid Core J grad liftCore'
  obtain ⟨dX,dR,dA,hDA,hDXcore,hDR,hDAcore,hPairData⟩ := hGrad
  refine ⟨dX,dR,dA,hDA,hDXcore,hDR,hDAcore,?_⟩
  intro ambient ZF ZL iso zero
  obtain ⟨ZY,hZYcont,hZY,hGreen,hZero,hInjective⟩ := hPairData
  have hKer : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr hInjective
  refine ⟨ZY,hZYcont,hZY,hGreen,hZero,hInjective,hKer,?_⟩
  exact closed_range_inverse L hInjective hFredExt.isClosed_range

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameFredholmAndHarmonicGraphHasTheActualClosedRangeInverse
