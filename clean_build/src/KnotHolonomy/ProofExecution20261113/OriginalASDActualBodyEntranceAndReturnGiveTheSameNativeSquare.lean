import KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeReadAndHaarRestoreAgreeInAllTwentyOneSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2EntersTheSameAffinePeriodicJetGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeLeftReturnIsItsActualPhysicalCutoffSquare

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 520000
set_option maxHeartbeats 28000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyEntranceAndReturnGiveTheSameNativeSquare

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1212:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3c8c4ff14d57_B1212_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem same_original_body_sources_enter_and_return_with_the_exact_physical_square :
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  ∀ hGeom : S.GeometryConditions,
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
    ∀ (basePoint : P) (Q : Set (Model 4)), IsCompact Q → Q ⊆ U →
    let V := Model 4;
    let Ctor := EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension);
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
    let Tor := UnitAddTorus (Fin 4);
    let muT := (volume : Measure Tor);
    let H := Lp Ctor 2 muT;
    let HC := Lp ℂ 2 muT;
    let F : HilbertBasis (Fin 4 → ℤ) ℂ HC := UnitAddTorus.mFourierBasis;
    let coeff := fun k : Fin ASDDomains.coefficientDimension =>
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) k)).compLpL 2 muT;
    let q := fun k : Fin 4 → ℤ => 1 + ∑ i : Fin 4, (k i : ℝ)^2;
    let period := 2 * Real.pi;
    let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun i => period * (n i : ℝ)) : V);
    let physRead := fun z : Tor => (WithLp.toLp 2
      (period • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : V);
    let box : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi};
    let Jnative := ASDDomains.JetSpace μ 0 2;
    let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
    let Cf := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) ad;
    let muQ := (volume : Measure V).restrict Q;
    let LQ := Lp Cf 2 muQ;
    let Z := LQ × ((Fin 4 → LQ) × (Fin 4 → Fin 4 → LQ));
    ∀ (X : Submodule ℝ Jnative), (X : Set Jnative) = Xnative →
      ∃ (read : X →L[ℝ] Z),
        (∀ (a : Core) (x : X),
          x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 a →
          ∀ theta : V → Cf, ContDiffOn ℝ ∞ theta U →
            (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → V),
              theta z.val v = C.fiberIsometry z
                (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
                  (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
            (fun z : V => (read x).1 z) =ᵐ[muQ] theta ∧
            (∀ i : Fin 4, (fun z : V => (read x).2.1 i z) =ᵐ[muQ]
              (fun z => fderiv ℝ theta z (dir i))) ∧
            ∀ i j : Fin 4, (fun z : V => (read x).2.2 i j z) =ᵐ[muQ]
              (fun z => fderiv ℝ (fun y => fderiv ℝ theta y (dir j)) z (dir i))) ∧
        ∀ (ads : Ctor ≃ₗᵢ[ℝ] ad) (x0 : V) (L : V ≃L[ℝ] V),
      let coord := fun x : V => x0 + L x;
      let back := fun x : V => L.symm (x-x0);
      let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
      0 < jac → Measure.map coord (volume : Measure V) = ENNReal.ofReal (jac⁻¹) • volume →
      Q ⊆ coord '' box →
      ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
        (∀ h : Gamma, MapsTo (h.val.1 : V → V) Q Q ∧ MeasurePreserving (h.val.1.symm : V → V)
          ((volume : Measure V).restrict Q) ((volume : Measure V).restrict Q)) →
        (∀ j : ℤ, ∃ h : Gamma,
          (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
          (∀ a : ad, h.val.2 a = C.isotropy j a)) →
        (∀ h : Gamma, ∃ j : ℤ,
          (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
          (∀ a : ad, h.val.2 a = C.isotropy j a)) →
        ∀ chi : V → ℝ, ContDiff ℝ ∞ chi → tsupport chi ⊆ Q →
        (∀ (j : ℤ) (x : V), chi (ASDAdjoint.deckCoordinates ν j x) = chi x) →
        ∀ (J0 : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
          (∀ (f : H) k m, F.repr (coeff k (J0 f)) m = ((q m : ℂ)⁻¹) * F.repr (coeff k f) m) →
          (∀ (f : H) k i m, F.repr (coeff k (D i f)) m =
            (Complex.I * (m i : ℂ)) * F.repr (coeff k (J0 f)) m) →
          (∀ (f : H) k i j m, F.repr (coeff k (T i j f)) m =
            (Complex.I * (m i : ℂ)) * (Complex.I * (m j : ℂ)) * F.repr (coeff k (J0 f)) m) →
          let tor := fun (x : V) (i : Fin 4) => ((x.ofLp i / (2 * Real.pi) : ℝ) : UnitAddCircle);
          let tau := tor ∘ back;
          let enc := fun (c : Ctor) => ContinuousMultilinearMap.uncurry0 ℝ V (ads c);
          let fd := fun (f : H) (x u : V) =>
            ∑ j : Fin 4, (L.symm u).ofLp j • D j f (tau x);
          let fdd := fun (f : H) (x u v : V) =>
            ∑ i : Fin 4, ∑ j : Fin 4, ((L.symm u).ofLp i * (L.symm v).ofLp j) • T i j f (tau x);
          let val0 := fun (f : H) (x : V) => enc ((chi x) • J0 f (tau x));
          let val1 := fun (f : H) (x u : V) =>
            enc ((chi x) • fd f x u + (fderiv ℝ chi x u) • J0 f (tau x));
          let val2 := fun (f : H) (x u v : V) =>
            enc ((chi x) • fdd f x u v +
              (fderiv ℝ chi x u) • fd f x v + (fderiv ℝ chi x v) • fd f x u +
              (fderiv ℝ (fun y => fderiv ℝ chi y v) x u) • J0 f (tau x));
          let avg1 := fun (f : H) (i : Fin 4) (x : V) =>
            (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, fullCoverTensorDeckValue 0 h.val
              (val1 f (h.val.1.symm x) (h.val.1.symm (dir i)));
          let avg2 := fun (f : H) (i j : Fin 4) (x : V) =>
            (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, fullCoverTensorDeckValue 0 h.val
              (val2 f (h.val.1.symm x) (h.val.1.symm (dir i)) (h.val.1.symm (dir j)));
          ∃ R : H →L[ℝ] X,
            (∀ f : H,
              (fun x : V => (read (R f)).1 x) =ᵐ[muQ] fullCoverTensorDeckAverage 0 Gamma (val0 f) ∧
              (∀ i : Fin 4, (fun x : V => (read (R f)).2.1 i x) =ᵐ[muQ] avg1 f i) ∧
              (∀ i j : Fin 4, (fun x : V => (read (R f)).2.2 i j x) =ᵐ[muQ] avg2 f i j) ∧
            ∃ a : ℕ → Core,
              (∀ n (p : P), p.val ∉ ASDGeometry.uniformizingMap G ν C.chart '' Q → (a n).val.val p = 0) ∧
              Tendsto (fun n => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 (a n))
                atTop (𝓝 ((R f).val))) ∧
          let chart := coord ∘ physRead;
          let region := chart ⁻¹' Q;
          let v0 := fun (x : X) (y : V) => (read x).1 y (0 : Fin 0 → V);
          let v1 := fun (x : X) (y u : V) =>
            ∑ i : Fin 4, u.ofLp i • (read x).2.1 i y (0 : Fin 0 → V);
          let v2 := fun (x : X) (y u v : V) =>
            ∑ i : Fin 4, ∑ j : Fin 4, (u.ofLp i * v.ofLp j) • (read x).2.2 i j y (0 : Fin 0 → V);
          let dchi := fun y u : V => fderiv ℝ chi y u;
          let ddchi := fun y u v : V => fderiv ℝ (fun t => dchi t v) y u;
          let u0 := fun x y => ads.symm (chi y • v0 x y);
          let u1 := fun x y u => ads.symm (chi y • v1 x y u + dchi y u • v0 x y);
          let u2 := fun x y u v => ads.symm
            (chi y • v2 x y u v + dchi y u • v1 x y v + (dchi y v • v1 x y u + ddchi y u v • v0 x y));
          ∃ In : X →L[ℝ] H,
            (∀ x : X,
              (fun z : Tor => J0 (In x) z) =ᵐ[muT] region.indicator (fun z => u0 x (chart z)) ∧
              (∀ i, (fun z : Tor => D i (In x) z) =ᵐ[muT]
                region.indicator (fun z => u1 x (chart z) (L (dir i)))) ∧
              ∀ i j, (fun z : Tor => T i j (In x) z) =ᵐ[muT]
                region.indicator (fun z => u2 x (chart z) (L (dir i)) (L (dir j)))) ∧
          let sq := fun z : V => (chi z)^2;
          let crop := fun (θ : V → Cf) (z : V) =>
            @ite Cf (z ∈ U) (Classical.propDecidable _) (sq z • θ z) 0;
          ∃ CutSquare : X →L[ℝ] X,
            R.comp In = CutSquare ∧
            ∀ (a : Core) (x : X),
              x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 a →
              ∀ θ : V → Cf, ContDiffOn ℝ ∞ θ U →
                (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → V),
                  θ z.val v = C.fiberIsometry z (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
                    (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
                ∃ aχ : Core,
                  aχ.val.val = actualOriginalCoverTensorDescend S hGeom s 0 (crop θ) ∧
                  (CutSquare x).val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 aχ
:= by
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
  letI : MeasurableSpace P := borel P
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩


  intro E J g Aref Dref b ad μ hGeom Adj Tan AdjMap TanMap hAdj hTan s C U dir Core
    basePoint Q hQ hQU V Ctor Tor muT H HC F coeff q period lattice physRead box
    Jnative Xnative Cf muQ LQ Z X hX
  run_tac liftM (recordBoundary "ORIGINAL_NATIVE_SOURCE_TELESCOPE_OPENED")
  have hReadGeometry :=
    @OriginalASDSameNativeReadAndHaarRestoreAgreeInAllTwentyOneSlots.the_same_native_return_and_forward_read_agree_in_all_literal_chart_jet_slots.{u}
      K disk ν omega S hGeom hAdj hTan s basePoint Q hQ hQU
  obtain ⟨read, hRead, hReturn⟩ := hReadGeometry X hX
  refine ⟨read, hRead, ?_⟩
  run_tac liftM (recordBoundary "PUBLISHED_READ_IN_ALL_TWENTY_ONE_SLOTS_ATTACHED")
  intro ads x0 L coord back jac hjac hvol hBox Gamma instGamma hGamma hRealize hActual
    chi hChi hChiQ hChiDeck J0 D T hJ hD hT tor tau enc fd fdd val0 val1 val2 avg1 avg2
  have hBoxIoc : Q ⊆ coord '' {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hBox hy
    exact ⟨x, fun i => ⟨(hx i).1, (hx i).2.le⟩, rfl⟩
  have hReturnAffine := hReturn ads x0 L hjac hvol hBoxIoc
  have hReturnDeck := @hReturnAffine Gamma instGamma hGamma hRealize
  obtain ⟨R, hR⟩ := hReturnDeck chi hChi hChiQ J0 D T hJ hD hT
  refine ⟨R, hR, ?_⟩
  run_tac liftM (recordBoundary "PUBLISHED_RETURN_HAS_ITS_SAME_SLOTS_AND_SUPPORTED_CORE_APPROXIMANTS")
  intro chart region v0 v1 v2 dchi ddchi u0 u1 u2
  have hEntranceGeometry :=
    @OriginalASDNativeH2EntersTheSameAffinePeriodicJetGraph.the_actual_native_H2_enters_the_identical_affine_periodic_value_and_two_jet_graph.{u}
      K disk ν omega S hGeom s Q hQ hQU
  have hEntranceRead := hEntranceGeometry X hX read hRead ASDDomains.coefficientDimension
  have hEntranceAffine := hEntranceRead ads x0 L hjac hvol hBox
  obtain ⟨In, hIn⟩ := hEntranceAffine chi hChi hChiQ J0 D T hJ hD hT
  refine ⟨In, hIn, ?_⟩
  run_tac liftM (recordBoundary "PUBLISHED_ENTRANCE_USES_THE_SAME_READ_AND_PERIODIC_GRAPH")
  have hSquareGeometry :=
    @OriginalASDSameNativeLeftReturnIsItsActualPhysicalCutoffSquare.same_native_return_after_the_same_periodic_entrance_is_the_actual_cutoff_square.{u}
      K disk ν omega S hGeom hAdj hTan s basePoint Q hQ hQU
  have hSquareRead := hSquareGeometry X hX read hRead
  have hSquareAffine := hSquareRead ads x0 L hjac hvol hBox
  have hSquareDeck := @hSquareAffine Gamma instGamma hGamma hRealize hActual
  have hSquareGraph := hSquareDeck chi hChi hChiQ hChiDeck J0 D T hJ hD hT
  exact hSquareGraph R hR In hIn

run_cmd recordBoundary "SAME_ACTUAL_ENTRANCE_AND_RETURN_GIVE_THE_NATIVE_SQUARE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyEntranceAndReturnGiveTheSameNativeSquare
