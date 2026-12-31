import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyEntranceAndReturnGiveTheSameNativeSquare
import KnotHolonomy.ProofExecution20261113.OriginalASDLeftPhysicalScalarGraphHasTheSameCompactPeriodicComparison
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBodyDefectsUseTheActualScalarTargetReadAndReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2EntersTheSameAffinePeriodicJetGraph

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 520000
set_option maxHeartbeats 28000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyEntranceAndReturnHaveTheSameLeftDefect

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1216:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2c42be33a6ce_B1216_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem compact_left_defect
    {X Y H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (R : H →L[ℝ] X) (In : X →L[ℝ] H) (CutSquare : X →L[ℝ] X)
    (N0 : X →L[ℝ] Y) (IY : Y →L[ℝ] H) (M Pper : H →L[ℝ] H)
    (W : X →L[ℝ] H) (Inv : H →L[ℝ] H)
    (hSquare : R.comp In = CutSquare) (hGraph : Pper.comp In = M.comp (IY.comp N0) + W)
    (hW : IsCompactOperator W) :
    let KL := ContinuousLinearMap.id ℝ H - Inv.comp Pper
    IsCompactOperator KL →
    let B := R.comp (Inv.comp (M.comp IY))
    let KX := R.comp (KL.comp In + Inv.comp W)
    CutSquare - B.comp N0 = KX ∧ IsCompactOperator KX := by
  intro KL hKL B KX
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    have hReturnAt : R (In x) = CutSquare x := DFunLike.congr_fun hSquare x
    have hGraphAt : Pper (In x) = M (IY (N0 x)) + W x := DFunLike.congr_fun hGraph x
    change CutSquare x - R (Inv (M (IY (N0 x)))) =
      R (In x - Inv (Pper (In x)) + Inv (W x))
    rw [← hReturnAt, hGraphAt]
    simp only [map_add, map_sub]
    abel
  · have hLead : IsCompactOperator (KL.comp In) := hKL.comp_clm In
    have hCorrection : IsCompactOperator (Inv.comp W) := hW.clm_comp Inv
    exact (hLead.add hCorrection).clm_comp R

run_cmd recordBoundary "LEFT_DEFECT_ALGEBRA_AND_COMPACTNESS_CHECKED"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_original_body_inverse_uses_the_actual_ingress_and_left_compact_defect :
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
            (∀ (a : Core) (x : X),
              x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 a →
              ∀ θ : V → Cf, ContDiffOn ℝ ∞ θ U →
                (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → V),
                  θ z.val v = C.fiberIsometry z (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
                    (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
                ∃ aχ : Core,
                  aχ.val.val = actualOriginalCoverTensorDescend S hGeom s 0 (crop θ) ∧
                  (CutSquare x).val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 aχ) ∧
            let YJet := ASDDomains.JetSpace μ 0 0;
            let Ynative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 0;
            let Mat := Matrix (Fin 4) (Fin 4) ℝ;
            let mi := fun (Gm : Mat) => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv Gm;
            let eval0 := fun (f : LQ) (z : Model 4) => f z (0 : Fin 0 → Model 4);
            ∀ (Y : Submodule ℝ YJet), (Y : Set YJet) = Ynative →
            ∀ (readY : Y →L[ℝ] LQ) (N0 : X →L[ℝ] Y) (Eval : Z →L[ℝ] LQ),
              readY.comp N0 = Eval.comp read →
            ∀ (gram : Model 4 → Mat) (lower : Fin 4 → Model 4 → ad →L[ℝ] ad)
              (zero : Model 4 → ad →L[ℝ] ad),
              (∀ z ∈ Q, Matrix.PosDef (gram z)) →
              (∀ v : Z, (fun z => eval0 (Eval v) z) =ᵐ[muQ]
                (fun z => -(∑ i : Fin 4, ∑ j : Fin 4, mi (gram z) i j • eval0 (v.2.2 i j) z) +
                  (∑ i : Fin 4, lower i z (eval0 (v.2.1 i) z)) + zero z (eval0 v.1 z))) →
            ∀ η : Model 4 → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Q →
              (∀ z ∈ tsupport chi, η =ᶠ[𝓝 z] (fun _ => 1)) →
              IsCompactOperator J0 → (∀ i, IsCompactOperator (D i)) →
              let d := fun (κ : Model 4 → ℝ) y u => fderiv ℝ κ y u;
              let dd := fun (κ : Model 4 → ℝ) y u v => fderiv ℝ (fun t => d κ t v) y u;
              let u0 := fun (κ : Model 4 → ℝ) x y => ads.symm (κ y • v0 x y);
              let u1 := fun (κ : Model 4 → ℝ) x y u =>
                ads.symm (κ y • v1 x y u + d κ y u • v0 x y);
              let u2 := fun (κ : Model 4 → ℝ) x y u v => ads.symm
                (κ y • v2 x y u v + d κ y u • v1 x y v + (d κ y v • v1 x y u + dd κ y u v • v0 x y));
              let Reads := fun (κ : Model 4 → ℝ) (In : X →L[ℝ] H) =>
                ∀ x : X,
                  (fun z : Tor => J0 (In x) z) =ᵐ[muT] region.indicator (fun z => u0 κ x (chart z)) ∧
                  (∀ i, (fun z : Tor => D i (In x) z) =ᵐ[muT]
                    region.indicator (fun z => u1 κ x (chart z) (L (dir i)))) ∧
                  ∀ i j, (fun z : Tor => T i j (In x) z) =ᵐ[muT]
                    region.indicator (fun z => u2 κ x (chart z) (L (dir i)) (L (dir j)));
              ∃ Bigger : X →L[ℝ] H, Reads η Bigger ∧
              let ghat := fun y : Model 4 => (fun i j : Fin 4 =>
                ∑ k : Fin 4, ∑ l : Fin 4,
                  (L (dir i)).ofLp k * gram (coord y) k l * (L (dir j)).ofLp l : Mat);
              let bhat := fun i y =>
                ∑ j : Fin 4, (L.symm (dir j)).ofLp i • lower j (coord y);
              ∀ (a : Fin 4 → Fin 4 → Model 4 → ℝ)
                (b : Fin 4 → Model 4 → Ctor →L[ℝ] Ctor) (c : Model 4 → Ctor →L[ℝ] Ctor),
                (∀ y : Model 4, coord y ∈ Q →
                  (∀ i j, a i j y = (if i = j then 1 else 0) - mi (ghat y) i j) ∧
                  (∀ (i : Fin 4) (v : Ctor), b i y v = ads.symm (bhat i y (ads v))) ∧
                  (∀ v : Ctor, c y v = ads.symm (zero (coord y) (ads v)))) →
              ∀ (Au : Fin 4 → Fin 4 → H →L[ℝ] H) (Bu : Fin 4 → H →L[ℝ] H) (Cu M : H →L[ℝ] H),
                (∀ (f : H) i j, (fun z : Tor => Au i j f z) =ᵐ[muT] fun z => a i j (physRead z) • f z) →
                (∀ (f : H) i, (fun z : Tor => Bu i f z) =ᵐ[muT] fun z => b i (physRead z) (f z)) →
                (∀ f : H, (fun z : Tor => Cu f z) =ᵐ[muT] fun z => c (physRead z) (f z)) →
                (∀ f : H, (fun z : Tor => M f z) =ᵐ[muT] fun z => chi (chart z) • f z) →
                let Pper := -(∑ i : Fin 4, T i i) +
                  (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
                  (∑ i : Fin 4, (Bu i).comp (D i)) + Cu.comp J0;
                ∃ (IY : Y →L[ℝ] H) (W : X →L[ℝ] H),
                  (∀ y : Y, (fun z : Tor => IY y z) =ᵐ[muT]
                    region.indicator (fun z => ads.symm (eval0 (readY y) (chart z)))) ∧
                  Pper.comp In = M.comp (IY.comp N0) + W ∧ IsCompactOperator W ∧
                  ∀ Inv : H →L[ℝ] H,
                    let KL := ContinuousLinearMap.id ℝ H - Inv.comp Pper;
                    IsCompactOperator KL →
                    let B := R.comp (Inv.comp (M.comp IY));
                    let KX := R.comp (KL.comp In + Inv.comp W);
                    CutSquare - B.comp N0 = KX ∧ IsCompactOperator KX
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
  have hBodyGeometry :=
    @OriginalASDActualBodyEntranceAndReturnGiveTheSameNativeSquare.same_original_body_sources_enter_and_return_with_the_exact_physical_square.{u}
      K disk ν omega S hGeom hAdj hTan s basePoint Q hQ hQU
  obtain ⟨read, hRead, hBody⟩ := hBodyGeometry X hX
  refine ⟨read, hRead, ?_⟩
  intro ads x0 L coord back jac hjac hvol hBox Gamma instGamma hGamma hRealize hActual
    chi hChi hChiQ hChiDeck J0 D T hJ hD hT tor tau enc fd fdd val0 val1 val2 avg1 avg2
  have hBodyAffine := hBody ads x0 L hjac hvol hBox
  have hBodyDeck := @hBodyAffine Gamma instGamma hGamma hRealize hActual
  obtain ⟨R, hR, In, hIn, CutSquare, hSquare, hSquareCore⟩ :=
    hBodyDeck chi hChi hChiQ hChiDeck J0 D T hJ hD hT
  refine ⟨R, hR, ?_⟩
  intro chart region v0 v1 v2 dchi ddchi u0 u1 u2
  refine ⟨In, hIn, ?_⟩
  intro sq crop
  refine ⟨CutSquare, hSquare, hSquareCore, ?_⟩
  run_tac liftM (recordBoundary "PUBLISHED_READ_RETURN_ENTRANCE_AND_SQUARE_ATTACHED")
  intro YJet Ynative Mat mi eval0 Y hY readY N0 Eval hInter gram lower zero hPos hEval
    η hη hηQ hNear hCJ hCD d dd u0η u1η u2η Reads
  have hEntranceGeometry :=
    @OriginalASDNativeH2EntersTheSameAffinePeriodicJetGraph.the_actual_native_H2_enters_the_identical_affine_periodic_value_and_two_jet_graph.{u}
      K disk ν omega S hGeom s Q hQ hQU
  have hEntranceRead := hEntranceGeometry X hX read hRead ASDDomains.coefficientDimension
  have hEntranceAffine := hEntranceRead ads x0 L hjac hvol hBox
  obtain ⟨Bigger, hBigger⟩ := hEntranceAffine η hη hηQ J0 D T hJ hD hT
  refine ⟨Bigger, hBigger, ?_⟩
  run_tac liftM (recordBoundary "PUBLISHED_LARGER_CUTOFF_USES_SAME_READ_AND_GRAPH")
  intro ghat bhat aCoef bCoef cCoef hCoef Au Bu Cu M hAu hBu hCu hM Pper
  have hComparisonGeometry :=
    @OriginalASDLeftPhysicalScalarGraphHasTheSameCompactPeriodicComparison.same_physical_native_operator_and_periodic_graph_have_the_literal_compact_left_comparison.{u}
      K disk ν omega S hGeom s Q hQ hQU
  have hComparisonReads := hComparisonGeometry X hX read hRead Y hY readY N0 Eval hInter
  have hComparisonMetric := hComparisonReads gram lower zero hPos hEval ASDDomains.coefficientDimension
  have hComparisonAffine := hComparisonMetric ads x0 L hjac hvol hBox
  have hComparisonGraph :=
    hComparisonAffine chi η hChi hη hChiQ hηQ hNear J0 D T hJ hD hT hCJ hCD
  have hComparisonEntrances := hComparisonGraph In Bigger hIn hBigger
  obtain ⟨IY, W, hIY, hGraph, hW⟩ :=
    hComparisonEntrances aCoef bCoef cCoef hCoef Au Bu Cu M hAu hBu hCu hM
  refine ⟨IY, W, hIY, hGraph, hW, ?_⟩
  run_tac liftM (recordBoundary "PUBLISHED_HAAR_PULL_AND_COMPACT_COMPARISON_ATTACHED")
  intro Inv
  exact compact_left_defect R In CutSquare N0 IY M Pper W Inv hSquare hGraph hW

run_cmd recordBoundary "ORIGINAL_NATIVE_LEFT_DEFECT_AND_ITS_COMPACTNESS_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyEntranceAndReturnHaveTheSameLeftDefect
