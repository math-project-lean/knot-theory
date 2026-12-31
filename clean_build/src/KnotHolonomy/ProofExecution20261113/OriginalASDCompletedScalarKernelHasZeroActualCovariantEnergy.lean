import KnotHolonomy.ProofExecution20261113.OriginalASDClosedScalarGraphSatisfiesItsActualCompactGreenIdentity
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAmbientTimeCutoffsHaveCompactSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanEnergyVanishesFromItsActualSignedCutoffIdentities
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanCorrectedScalarHasLocalL2OnItsActualFiniteEndBands

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option debug.skipKernelTC false
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompletedScalarKernelHasZeroActualCovariantEnergy

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"B1090:{stage}:NOT_PASS"
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem signed_energy_from_actual_test
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {μ : Measure P} (G M : Lp F 2 μ) (χ : P → ℝ) (cut : P → F)
    (hχ : Measurable χ) (hRange : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    (hRead : (fun p : P => M p) =ᵐ[μ] (fun p : P =>
      (χ p)^2 • G p + (2 * χ p) • cut p)) (hGreen : inner ℝ G M = 0) :
    let flux := fun p : P => χ p * inner ℝ (G p) (cut p)
    let energy := fun p : P => (χ p)^2 * ‖G p‖^2
    Integrable flux μ ∧ Integrable energy μ ∧
      (∫ p, energy p ∂μ) = -2 * ∫ p, flux p ∂μ := by
  intro flux energy
  have hBase : Integrable (fun p : P => ‖G p‖^2) μ :=
    (Lp.memLp G).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hEnergy : Integrable energy μ := by
    refine hBase.mono' ((hχ.pow_const 2).aestronglyMeasurable.mul hBase.aestronglyMeasurable) ?_
    apply Eventually.of_forall
    intro p
    have hSq : (χ p)^2 ≤ 1 := by
      simpa using (sq_le_sq₀ (hRange p).1 zero_le_one).mpr (hRange p).2
    rw [show energy p = (χ p)^2 * ‖G p‖^2 from rfl,
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) hSq
  have hSplit : (fun p : P => inner ℝ (G p) (M p)) =ᵐ[μ] fun p => energy p + 2 * flux p := by
    filter_upwards [hRead] with p hp
    rw [hp]
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, energy, flux]
    ring
  have hPairInt : Integrable (fun p : P => inner ℝ (G p) (M p)) μ :=
    L2.integrable_inner (𝕜 := ℝ) G M
  have hFlux : Integrable flux μ := by
    apply ((hPairInt.sub hEnergy).const_mul (1/2 : ℝ)).congr
    filter_upwards [hSplit] with p hp
    change (1/2 : ℝ) * (inner ℝ (G p) (M p) - energy p) = flux p
    rw [hp]
    ring
  have hSum : (∫ p, energy p + 2 * flux p ∂μ) = 0 :=
    (integral_congr_ae hSplit).symm.trans ((L2.inner_def (𝕜 := ℝ) G M).symm.trans hGreen)
  have hIntegral : (∫ p, energy p + 2 * flux p ∂μ) =
      (∫ p, energy p ∂μ) + ∫ p, 2 * flux p ∂μ := integral_add hEnergy (hFlux.const_mul 2)
  have hSum' : (∫ p, energy p ∂μ) + 2 * (∫ p, flux p ∂μ) = 0 := by
    rwa [hIntegral, integral_const_mul] at hSum
  exact ⟨hFlux,hEnergy,by linarith⟩

run_cmd recordBoundary "EXACT_SIGNED_L2_PAIRING_DONE"

theorem same_original_completed_scalar_laplacian_kernel_has_zero_gradient :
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
              (∀ x : D, L x = 0 → dA x = 0) := by
  classical
  intro K disk ν omega S hGeom hFlat hW P
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames hLift
    W Tensor Phys cyl off g ad region time hOpen hDisj hRegion hTime hTimeMeas
    A aRef aH hAReal hAWeighted Aref Dref Ac Aactual hAc DA model
    X Y _ _ _ _ _ _ encX encY readX readY hPhysX hPhysY hLinearX hLinearY
    Δref ΔA ζ hζ hPar hUnit μ b D
  let E := S.bundle
  let Eadj := S.adjoint
  obtain ⟨χR,hχR,hχSupp,hχBound,hχOff,hχPlateau,hχTime,hOriginal⟩ :=
    OriginalASDClosedScalarGraphSatisfiesItsActualCompactGreenIdentity.same_completed_original_scalar_graph_has_its_actual_cutoff_Green_identity
      S hGeom hFlat hW hFrames hLift region time hOpen hDisj hRegion hTime
      A aRef aH hAReal hAWeighted Aactual hAc DA model
      X Y encX encY readX readY hPhysX hPhysY hLinearX hLinearY ζ hζ hPar hUnit
  refine ⟨χR,hχR,hχSupp,hχBound,hχOff,hχPlateau,hχTime,?_⟩
  intro cR readD
  obtain ⟨L₀,Lref,Pert,gR,L,hcR,hLapInt,hDecomp,hReadX,hL,hgR,hReadD,hReadAll,hGrad⟩ := hOriginal
  refine ⟨L₀,Lref,Pert,gR,L,hcR,hLapInt,hDecomp,hReadX,hL,hgR,hReadD,hReadAll,?_⟩
  intro rA GradF Mid JCore jet grad liftCore
  obtain ⟨dX,dR,dA,hdA,hdX,hdR,hdCore,hPair⟩ := hGrad
  refine ⟨dX,dR,dA,hdA,hdX,hdR,hdCore,?_⟩
  intro ambient ZF ZL iso zero
  obtain ⟨ZY,hZY,hZYRead,hGreen⟩ := hPair
  refine ⟨ZY,hZY,hZYRead,hGreen,?_⟩
  intro x hx
  let T := readD x
  let V := readX (WithLp.ofLp x).1
  let c := (WithLp.ofLp x).2
  let F := dA x
  have hGrad₂ : MemLp (fun p : P => F p) 2 μ := Lp.memLp F
  let R₀ (p : P) := CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) Adj g p b
  have hZeroRead (V : Tensor 0) (p : P) : zero V p = R₀ p (V p) := by
    apply PiLp.ext
    intro i
    change 1 * _ = _
    rw [one_mul]
    rfl
  have hZeroZero : zero (0 : Tensor 0) = (0 : P → ZF) := by
    funext p
    rw [hZeroRead]
    exact map_zero (R₀ p)
  have hζUnit (p : P) (hp : p ∈ region false) : ‖zero ζ p‖ ≤ 1 := by
    rw [hZeroRead]
    exact (original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm E Eadj g p (ζ p)).le.trans
      (hUnit p hp).le
  have hY0 : readY (0 : Y) = 0 := by
    have hy : readY (0 : Y) = readY 0 + readY 0 := by
      simpa only [one_smul,zero_add] using hLinearY 0 0 1
    have hs := congrArg (fun t => t - readY 0) hy
    simpa only [sub_self, add_sub_cancel_right] using hs.symm
  have hZY0 : ZY (0 : Y) = 0 := by
    apply Lp.ext
    have h0 : (fun p : P => ZY (0 : Y) p) =ᵐ[μ] zero (readY (0 : Y)) := hZYRead 0
    rw [hY0,hZeroZero] at h0
    exact h0.trans (Lp.coeFn_zero ZF 2 μ).symm
  let X0 := ASDDomains.zeroJet E Eadj S.atlas g μ Aref Dref 0 2 (encX (WithLp.ofLp x).1)
  have h0Lp : MemLp (fun p : P => X0 p) 2 μ := Lp.memLp X0
  have hφ : Measurable S.weight := hW.1.1.continuous.measurable
  have hφLp : MemLp (fun p : P => S.weight p • X0 p) 2 μ := by
    refine h0Lp.of_le_mul (c := 1)
      (hφ.aestronglyMeasurable.smul h0Lp.aestronglyMeasurable) ?_
    apply Eventually.of_forall
    intro p
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hW.1.2.1 p).1, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hW.1.2.1 p).2
  have hV₂ : MemLp (zero V) 2 μ := (memLp_congr_ae (hPhysX (WithLp.ofLp x).1)).mpr hφLp
  obtain ⟨Λ, _, hΛ, _, hLχ, hLEv, ⟨B, hB, hLUnit⟩, _⟩ :=
    OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column
      S hGeom region time hOpen hDisj hRegion hTime
  let χA (n : ℕ) (q : Completion.Ambient disk) :=
    1 - Λ false (3+(n : ℝ)) q - Λ true (3+(n : ℝ)) q
  let χ (n : ℕ) (p : P) := χA n (ambient p)
  let slab := fun e (n : ℕ) =>
    {p : P | p ∈ region e ∧ time e p ∈ Icc (3+(n : ℝ)) (4+(n : ℝ))}
  let shell : ℕ → Set P := fun n => {p | ∃ e : Bool, p ∈ slab e n}
  let I := CovariantSobolev.JetIndex (n := 4) (r := rA) 0 1
  let derivative := fun n (p : P) (i : I) =>
    mvfderiv (𝓡 4) (χ n) p (CovariantSobolev.metricFrame g p (i.1 ⟨0, by decide⟩))
  let cut := fun (n : ℕ) (p : P) => iso (WithLp.toLp 2
    (fun i : I => derivative n p i * zero T p (0,i.2)))
  let flux := fun (n : ℕ) (p : P) => χ n p * inner ℝ (F p) (cut n p)
  let energy := fun (n : ℕ) (p : P) => (χ n p)^2 * ‖F p‖^2
  have hSmooth (n : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ n) := (hLχ n).1
  have hRange (n : ℕ) (p : P) : 0 ≤ χ n p ∧ χ n p ≤ 1 := (hLχ n).2.1 p
  have hEv (p : P) : ∀ᶠ n in atTop, χ n p = 1 := (hLEv p).mono fun _ h => h.eq_of_nhds
  have hDO (n : ℕ) (p : P) (hp : p ∉ shell n) : mvfderiv (𝓡 4) (χ n) p = 0 :=
    (hLχ n).2.2.2.2 p (fun e h => hp ⟨e,h⟩)
  have hDBound (n : ℕ) (i : Fin 4) (p : P) :
      |mvfderiv (𝓡 4) (χ n) p (CovariantSobolev.metricFrame g p i)| ≤ B :=
    hLUnit n p _ (original_preferred_metric_frame_has_native_unit_length g p i)
  have hDerivative (n : ℕ) (p : P) (i : I) : |derivative n p i| ≤ B :=
    hDBound n (i.1 ⟨0, by decide⟩) p
  let step : Bool → ℝ → P → ℝ := fun e a p =>
    if p ∈ region e then Real.smoothTransition (time e p - a) else 0
  have hχREq (p : P) : χR p = step false 2 p := by
    by_cases hp : p ∈ region false
    · obtain ⟨z,hz,hzt,rfl⟩ := (hRegion false p).mp hp
      rw [hχTime z hz hzt]
      simp only [step,ite_eq_left hp,hTime false z hz hzt]
    · simpa only [step,ite_eq_right hp] using hχOff p hp
  have hZeroLin (p : P) : zero T p = zero V p + (c * χR p) • zero ζ p := by
    simp only [hZeroRead]
    change R₀ p (V p + c • (χR p • ζ p)) = _
    rw [smul_smul,map_add,map_smul]
  have hZeroBound (p : P) : ‖zero T p‖ ≤ ‖zero V p‖ + |c| := by
    rw [hZeroLin p]
    by_cases hp : p ∈ region false
    · calc
        _ ≤ ‖zero V p‖ + ‖(c * χR p) • zero ζ p‖ := norm_add_le _ _
        _ = ‖zero V p‖ + |c| * (χR p * ‖zero ζ p‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχBound p).1, mul_assoc]
        _ ≤ _ := add_le_add_right (mul_le_of_le_one_right (abs_nonneg c) <|
          (mul_le_of_le_one_left (norm_nonneg _) (hχBound p).2).trans (hζUnit p hp)) _
    · rw [hχOff p hp, mul_zero, zero_smul, add_zero]
      exact le_add_of_nonneg_right (abs_nonneg _)
  let smoothA : E.SmoothConnection := ⟨Ac, by
    rw [← hAc]
    exact Aactual.val.property⟩
  have hSmoothConnection : Aactual.val = smoothA := Subtype.ext hAc
  let Aphys : ASDConfiguration.SmoothSU2Connection E :=
    ⟨smoothA, hSmoothConnection ▸ Aactual.property⟩
  let jZero := fun (T : Tensor 0) =>
    CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) T (0 : ℕ)
  have hJZero (T : Tensor 0) : jZero T = zero T :=
    original_zero_weighted_jet_eq_weighted_tensor E Eadj g Ac DA T
  have hJZero0 : MemLp (jZero (0 : Tensor 0)) 2 μ := by
    rw [hJZero, hZeroZero]
    exact MemLp.zero
  have hCartanValue : cR = fun p => (0 : Tensor 0) p + (1 : ℝ) • (step false 2 p • ζ p) := by
    funext p
    change χR p • ζ p = _ 
    rw [hχREq,Pi.zero_apply,zero_add,one_smul]
  have hGreenSigned (n : ℕ) : Integrable (flux n) μ ∧ Integrable (energy n) μ ∧
      (∫ p, energy n p ∂μ) = -2 * ∫ p, flux n p ∂μ := by
    let a : ℝ := 3 + (n : ℝ)
    have ha : 1 < a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨_,hAmbient,hCompact,hSupp,hBand⟩ :=
      OriginalASDSameAmbientTimeCutoffsHaveCompactSupport.the_same_two_original_ambient_time_profiles_give_a_smooth_compact_cutoff
        disk S.completion a ha (fun e => Λ e a) (fun e => hΛ e a ha)
    let K₀ := ambient ⁻¹' tsupport (χA n)
    have hK₀Closed : IsClosed K₀ := (isClosed_tsupport (χA n)).preimage continuous_subtype_val
    have hK₀ : MeasurableSet K₀ := hK₀Closed.measurableSet
    have hTimeBound : ∀ p ∈ K₀, p ∈ region false → time false p ≤ 4 + (n : ℝ) := by
      intro p hp hin
      obtain ⟨z,hz,hzt,rfl⟩ := (hRegion false p).mp hin
      rw [hTime false z hz hzt]
      have hb := (hBand false z).mp (hSupp hp)
      dsimp [a] at hb
      linarith
    have hCartan : MemLp (zero cR) 2 (μ.restrict K₀) := by
      rw [← hJZero]
      apply OriginalASDCartanCorrectedScalarHasLocalL2OnItsActualFiniteEndBands.the_same_cartan_corrected_zero_jet_is_l2_on_the_original_restricted_finite_time_band
        S (fun a => (hFrames a).1) hGeom Aphys DA region time hOpen hDisj hRegion hTime hTimeMeas
        cR 0 ζ 1 hCartanValue
      · intro p hp
        change ‖jZero ζ p‖ ≤ 1
        rw [hJZero]
        exact hζUnit p hp
      · exact hcR
      · exact hJZero0
      · exact (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) ≤ 4 + (n : ℝ))
      · exact hK₀
      · exact hTimeBound
    obtain ⟨Zχ,Mχ,_,_,_,hMχRead,hEq⟩ :=
      hGreen (χA n) hAmbient hCompact (hRange n) ⟨B,hB.le,hDBound n⟩ hCartan
    have hGreen0 : inner ℝ F (Mχ x) = 0 := by
      change inner ℝ (dA x) (Mχ x) = 0
      rw [← hEq x,hx,hZY0,inner_zero_left]
    exact signed_energy_from_actual_test F (Mχ x) (χ n) (cut n)
      (hSmooth n).continuous.measurable (hRange n) (hMχRead x) hGreen0
  let C := Real.sqrt (Fintype.card I : ℝ) * B
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) hB.le
  have hCutBound (n : ℕ) (p : P) : ‖cut n p‖ ≤ C * ‖zero T p‖ := by
    have hc (i : I) : ‖derivative n p i * zero T p (0,i.2)‖ ≤
        B * ‖zero T p‖ := by
      rw [norm_mul, Real.norm_eq_abs (derivative n p i)]
      exact mul_le_mul (hDerivative n p i) (PiLp.norm_apply_le (zero T p) _)
        (norm_nonneg _) hB.le
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    change ‖iso (WithLp.toLp 2 _)‖ ^ 2 ≤ _
    rw [iso.norm_map, PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _i : I, (B * ‖zero T p‖)^2 :=
        Finset.sum_le_sum fun i _ =>
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB.le (norm_nonneg _))).mpr (hc i)
      _ = (C * ‖zero T p‖)^2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [C, mul_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hFluxOff (n : ℕ) (p : P) (hp : p ∉ shell n) : flux n p = 0 := by
    have hCut : cut n p = 0 := by
      change iso (WithLp.toLp 2 _) = 0
      rw [← iso.map_zero]
      congr 1
      apply PiLp.ext
      intro i
      change derivative n p i * zero T p (0,i.2) = 0
      simp only [derivative, hDO n p hp, zero_apply, zero_mul]
    change χ n p * inner ℝ (F p) (cut n p) = _
    rw [hCut, inner_zero_right, mul_zero]
  have hFluxBound (n : ℕ) (p : P) :
      ‖flux n p‖ ≤ C * (‖F p‖ * (‖zero V p‖ + |c|)) := by
    calc
      _ ≤ |inner ℝ (F p) (cut n p)| := by
        change ‖χ n p * inner ℝ (F p) (cut n p)‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hRange n p).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hRange n p).2
      _ ≤ ‖F p‖ * ‖cut n p‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖F p‖ * (C * (‖zero V p‖ + |c|)) :=
        mul_le_mul_of_nonneg_left ((hCutBound n p).trans
          (mul_le_mul_of_nonneg_left (hZeroBound p) hC)) (norm_nonneg _)
      _ = _ := by ring
  have hSlabMeas (e : Bool) (n : ℕ) : MeasurableSet (slab e n) :=
    (hOpen e).measurableSet.inter ((hTimeMeas e) measurableSet_Icc)
  have hShellEq (n : ℕ) : shell n = slab false n ∪ slab true n := by
    ext p
    constructor
    · rintro ⟨e, hp⟩
      cases e
      · exact Or.inl hp
      · exact Or.inr hp
    · rintro (hp | hp)
      · exact ⟨false, hp⟩
      · exact ⟨true, hp⟩
  have hShellMeas (n : ℕ) : MeasurableSet (shell n) :=
    hShellEq n ▸ (hSlabMeas false n).union (hSlabMeas true n)
  obtain ⟨_, _, _, _, _, M, hM, hVol⟩ :=
    OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct.same_physical_end_measure_is_the_actual_boundary_cone_times_Lebesgue
      S hGeom region time hOpen hRegion hTime
  have hShellBound (n : ℕ) : μ (shell n) ≤ M + M := by
    rw [hShellEq n]
    exact (measure_union_le _ _).trans (add_le_add (hVol false n) (hVol true n))
  have hOff (p : P) : ∀ᶠ n in atTop, p ∉ shell n := by
    have hLarge : ∀ᶠ n : ℕ in atTop, max (time false p) (time true p) < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop _
    filter_upwards [hLarge] with n hn
    rintro ⟨e, _, ht, _⟩
    have hle : time e p ≤ max (time false p) (time true p) := by
      cases e
      · exact le_max_left _ _
      · exact le_max_right _ _
    linarith
  have hFluxLim := (cartan1055% "shell_integrals_tend_to_zero") shell hShellMeas hOff (M + M)
    (ENNReal.add_ne_top.mpr ⟨hM.ne, hM.ne⟩) hShellBound
    (fun p => ‖F p‖) (fun p => ‖zero V p‖) hGrad₂.norm hV₂.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    C |c| hC (abs_nonneg _) flux (fun n => (hGreenSigned n).1) hFluxOff hFluxBound
  have hGradInt : Integrable (fun p => ‖F p‖^2) μ :=
    hGrad₂.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hEnergyLim := (cartan1055% "energy_integrals_recover_full_energy") χ
    (fun n => (hSmooth n).continuous.measurable) hRange hEv _ hGradInt (fun _ => sq_nonneg _)
  have hEnergyZero : Tendsto (fun n => ∫ p, energy n p ∂μ) atTop (𝓝 0) := by
    have h := hFluxLim.const_mul (-2)
    simp only [mul_zero] at h
    exact h.congr (fun n => (hGreenSigned n).2.2.symm)
  have hZero : (∫ p, ‖F p‖^2 ∂μ) = 0 := tendsto_nhds_unique hEnergyLim hEnergyZero
  have hFzero : ∀ᵐ p ∂μ, F p = 0 := by
    have hz := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg (‖F p‖)) hGradInt).mp hZero
    filter_upwards [hz] with p hp
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
  apply Lp.ext
  filter_upwards [hFzero, Lp.coeFn_zero GradF 2 μ] with p hp h0
  exact hp.trans h0.symm

run_cmd recordBoundary "SAME_CLOSED_SCALAR_ZERO_GRADIENT_DONE"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompletedScalarKernelHasZeroActualCovariantEnergy
