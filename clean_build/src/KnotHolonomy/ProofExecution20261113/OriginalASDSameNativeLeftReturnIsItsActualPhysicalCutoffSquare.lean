import KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeReadAndHaarRestoreAgreeInAllTwentyOneSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2CutoffIsTheSameActualCoverProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2EntersTheSameAffinePeriodicJetGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2ReadDeterminesItsActualCompactlySupportedCompletion
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDeckAveragingPreservesAllThreeMeasuredJets
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 520000
set_option maxHeartbeats 28000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeLeftReturnIsItsActualPhysicalCutoffSquare

universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeReadAndHaarRestoreAgreeInAllTwentyOneSlots
open KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2CutoffIsTheSameActualCoverProduct
open KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2EntersTheSameAffinePeriodicJetGraph
open KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2ReadDeterminesItsActualCompactlySupportedCompletion
open KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing
open KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDeckAveragingPreservesAllThreeMeasuredJets
open KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1193:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e1cae25b60e1_B1193_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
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
      ∀ (read : X →L[ℝ] Z),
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
              (fun z => fderiv ℝ (fun y => fderiv ℝ theta y (dir j)) z (dir i))) →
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
          ∀ R : H →L[ℝ] X,
            (∀ f : H,
              (fun x : V => (read (R f)).1 x) =ᵐ[muQ] fullCoverTensorDeckAverage 0 Gamma (val0 f) ∧
              (∀ i : Fin 4, (fun x : V => (read (R f)).2.1 i x) =ᵐ[muQ] avg1 f i) ∧
              (∀ i j : Fin 4, (fun x : V => (read (R f)).2.2 i j x) =ᵐ[muQ] avg2 f i j) ∧
            ∃ a : ℕ → Core,
              (∀ n (p : P), p.val ∉ ASDGeometry.uniformizingMap G ν C.chart '' Q → (a n).val.val p = 0) ∧
              Tendsto (fun n => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 (a n))
                atTop (𝓝 ((R f).val))) →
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
          ∀ In : X →L[ℝ] H,
            (∀ x : X,
              (fun z : Tor => J0 (In x) z) =ᵐ[muT] region.indicator (fun z => u0 x (chart z)) ∧
              (∀ i, (fun z : Tor => D i (In x) z) =ᵐ[muT]
                region.indicator (fun z => u1 x (chart z) (L (dir i)))) ∧
              ∀ i j, (fun z : Tor => T i j (In x) z) =ᵐ[muT]
                region.indicator (fun z => u2 x (chart z) (L (dir i)) (L (dir j)))) →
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

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"


private abbrev V := Model 4
private abbrev Tensor := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) ASDAdjoint.AdjointModel
private abbrev Color := EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)
private abbrev direction (i : Fin 4) : V := EuclideanSpace.single i (1 : ℝ)
private abbrev axis := EuclideanSpace.basisFun (Fin 4) ℝ

private theorem axis_direction (i : Fin 4) : axis i = direction i := by
  ext j
  simp [axis, direction, EuclideanSpace.basisFun_apply]

private abbrev along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (w : V) (x : V) : F := fderiv ℝ f x w

private theorem along_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (w : V) : ContDiff ℝ ∞ (along f w) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem along_smoothOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {f : V → F} (hf : ContDiffOn ℝ ∞ f U) (w : V) :
    ContDiffOn ℝ ∞ (along f w) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem derivative_congr_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {f g : V → F} (hEq : EqOn f g U) (w : V) :
    EqOn (along f w) (along g w) U := by
  intro z hz
  have hu : ∀ᶠ x in 𝓝 z, x ∈ U := hU.mem_nhds hz
  have he : f =ᶠ[𝓝 z] g := hu.mono hEq
  exact congrArg (fun A : V →L[ℝ] F => A w) he.fderiv_eq

private theorem along_smul_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {chi : V → ℝ} {f : V → F} {z : V}
    (hc : DifferentiableAt ℝ chi z) (hf : DifferentiableAt ℝ f z) (w : V) :
    along (fun x => chi x • f x) w z = chi z • along f w z + along chi w z • f z := by
  change fderiv ℝ (chi • f) z w = _
  rw [fderiv_smul hc hf]
  simp [along]

private theorem along_add_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : V → F} {z : V} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (w : V) :
    along (fun x => f x + g x) w z = along f w z + along g w z := by
  change fderiv ℝ (f + g) z w = _
  rw [fderiv_add hf hg]
  rfl

private def cutBy {F : Type*} [Zero F] [SMul ℝ F]
    (U : Set V) (chi : V → ℝ) (f : V → F) (z : V) : F :=
  @ite F (z ∈ U) (Classical.propDecidable _) (chi z • f z) 0

private theorem chi_zero_outside {U : Set V} {chi : V → ℝ}
    (hSub : tsupport chi ⊆ U) {z : V} (hz : z ∉ U) : chi z = 0 := by
  by_contra hn
  exact hz (hSub (subset_closure hn))

private theorem cutBy_eq_product {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} {chi : V → ℝ} (hSub : tsupport chi ⊆ U) (f : V → F) :
    cutBy U chi f = fun z => chi z • f z := by
  funext z
  by_cases hz : z ∈ U
  · exact ite_eq_left hz
  · rw [cutBy, ite_eq_right hz, chi_zero_outside hSub hz, zero_smul]

private theorem cutBy_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {chi : V → ℝ} (hc : ContDiff ℝ ∞ chi)
    (hSub : tsupport chi ⊆ U) {f : V → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (cutBy U chi f) := by
  rw [cutBy_eq_product hSub f]
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact (hc.contDiffOn.smul hf).contDiffAt (hU.mem_nhds hx)
  · have hx' : x ∈ (tsupport chi)ᶜ := fun hn => hx (hSub hn)
    have hc' : IsClosed (tsupport chi) := isClosed_tsupport chi
    have hh : ∀ᶠ z in 𝓝 x, z ∈ (tsupport chi)ᶜ :=
      hc'.isOpen_compl.mem_nhds hx'
    have he : (fun z => chi z • f z) =ᶠ[𝓝 x] fun _ => (0 : F) :=
      hh.mono fun z hz => by
        change chi z • f z = 0
        rw [chi_zero_outside (Subset.rfl : tsupport chi ⊆ tsupport chi) hz, zero_smul]
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : V => (0 : F)) x).congr_of_eventuallyEq he


private theorem exact_core_dense {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {B : Type*} (X : Submodule ℝ A) (jet : B → A)
    (hX : (X : Set A) = closure (Set.range jet)) :
    ∃ entry : B → X, DenseRange entry ∧ ∀ a, (entry a).val = jet a := by
  let entry (a : B) : X := ⟨jet a, by
    change jet a ∈ (X : Set A)
    rw [hX]
    exact subset_closure (Set.mem_range_self a)⟩
  refine ⟨entry, ?_, fun _ => rfl⟩
  intro x
  rw [closure_subtype]
  have hx : x.val ∈ closure (Set.range jet) := by
    rw [← hX]
    exact x.property
  apply closure_mono _ hx
  rintro _ ⟨a,rfl⟩
  exact ⟨entry a, Set.mem_range_self a, rfl⟩

private def rankZeroColor {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (ads : C ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) : Tensor →L[ℝ] C :=
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) ASDAdjoint.AdjointModel
    (0 : Fin 0 → V)
  ads.symm.toLinearIsometry.toContinuousLinearMap.comp ev

private theorem rankZeroColor_value {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (ads : C ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) (f : Tensor) :
    rankZeroColor ads f = ads.symm (f 0) := rfl

private theorem along_linear {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : V → F} (hf : ContDiff ℝ ∞ f)
    (k : F →L[ℝ] G) (w x : V) : along (k ∘ f) w x = k (along f w x) := by
  have hh := (k.hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)).fderiv
  exact congrArg (fun a : V →L[ℝ] G => a w) hh



private theorem along_product_local {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {chi : V → ℝ} (hChi : ContDiff ℝ ∞ chi)
    {f : V → F} (hf : ContDiffOn ℝ ∞ f U) {z : V} (hz : z ∈ U) (w v : V) :
    along (fun x => chi x • f x) w z = chi z • along f w z + along chi w z • f z ∧
      along (along (fun x => chi x • f x) v) w z =
        chi z • along (along f v) w z + along chi w z • along f v z +
        (along chi v z • along f w z + along (along chi v) w z • f z) := by
  have diff {x : V} (hx : x ∈ U) {g : V → F} (hg : ContDiffOn ℝ ∞ g U) :
      DifferentiableAt ℝ g x :=
    (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hFirst (a : V) : EqOn (along (fun x => chi x • f x) a)
      (fun x => chi x • along f a x + along chi a x • f x) U :=
    fun x hx => along_smul_at (hChi.differentiable (by simp) x) (diff hx hf) a
  have hLeft : ContDiffOn ℝ ∞ (fun x => chi x • along f v x) U :=
    hChi.contDiffOn.smul (along_smoothOn hU hf _)
  have hRight : ContDiffOn ℝ ∞ (fun x => along chi v x • f x) U :=
    (along_smooth hChi _).contDiffOn.smul hf
  refine ⟨hFirst w hz, (derivative_congr_on hU (hFirst v) w hz).trans ?_⟩
  exact (along_add_at (diff hz hLeft) (diff hz hRight) w).trans
    (congrArg₂ (· + ·)
      (along_smul_at (hChi.differentiable (by simp) z) (diff hz (along_smoothOn hU hf v)) w)
      (along_smul_at ((along_smooth hChi v).differentiable (by simp) z) (diff hz hf) w))

private theorem along_twice_local {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {f : V → F} (hf : ContDiffOn ℝ ∞ f U)
    {x : V} (hx : x ∈ U) (w z : V) :
    along (along f z) w x = (fderiv ℝ (fderiv ℝ f) x w) z := by
  let ev := ContinuousLinearMap.apply ℝ F z
  have hs : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have hd := (hs.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  exact congrArg (fun L : V →L[ℝ] F => L w) (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv

private theorem basis_read_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V ≃L[ℝ] V) (A : V →L[ℝ] F) (w : V) :
    (∑ i : Fin 4, (L.symm w).ofLp i • A (L (direction i))) = A w := by
  have h := full_cover_linear_map_basis_expansion (A.comp L.toContinuousLinearMap) (L.symm w)
  rw [show (A.comp L.toContinuousLinearMap) (L.symm w) = A w from
      congrArg A (L.apply_symm_apply w)] at h
  simpa only [axis_direction, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using h.symm

private theorem along_first_expand {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V ≃L[ℝ] V) (f : V → F) (w x : V) :
    (∑ i : Fin 4, (L.symm w).ofLp i • along f (L (direction i)) x) = along f w x :=
  basis_read_affine L (fderiv ℝ f x) w

private theorem along_second_expand {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {f : V → F} (hf : ContDiffOn ℝ ∞ f U)
    {x : V} (hx : x ∈ U) (L : V ≃L[ℝ] V) (w v : V) :
    (∑ i : Fin 4, ∑ j : Fin 4, ((L.symm w).ofLp i * (L.symm v).ofLp j) •
      along (along f (L (direction j))) (L (direction i)) x) = along (along f v) w x := by
  let B := fderiv ℝ (fderiv ℝ f) x
  simp_rw [along_twice_local hU hf hx]
  change (∑ i : Fin 4, ∑ j : Fin 4, ((L.symm w).ofLp i * (L.symm v).ofLp j) •
    B (L (direction i)) (L (direction j))) = B w v
  calc
    _ = ∑ i : Fin 4, (L.symm w).ofLp i • B (L (direction i)) v := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← basis_read_affine L (B (L (direction i))) v, Finset.smul_sum]
      simp only [smul_smul]
    _ = _ := basis_read_affine L ((ContinuousLinearMap.apply ℝ F v).comp B) w

private def colorTensor (ads : Color ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) : Color →L[ℝ] Tensor :=
  let asTensor : ASDAdjoint.AdjointModel →L[ℝ] Tensor :=
    (continuousMultilinearCurryFin0 ℝ V ASDAdjoint.AdjointModel).symm.toLinearIsometry.toContinuousLinearMap
  asTensor.comp ads.toLinearIsometry.toContinuousLinearMap

private theorem colorTensor_value (ads : Color ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) (a : Color) :
    colorTensor ads a = ContinuousMultilinearMap.uncurry0 ℝ V (ads a) := rfl

private theorem colorTensor_rankZero (ads : Color ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) (t : Tensor) :
    colorTensor ads (rankZeroColor ads t) = t := by
  rw [colorTensor_value,rankZeroColor_value,ads.apply_symm_apply]
  exact ContinuousMultilinearMap.apply_zero_uncurry0 t

private def squareCut (chi : V → ℝ) (f : V → Tensor) : V → Tensor :=
  fun x => (chi x)^2 • f x

private theorem squareCut_support {Q : Set V} (hQ : IsCompact Q) {chi : V → ℝ}
    (hChiQ : tsupport chi ⊆ Q) (f : V → Tensor) :
    tsupport (fun z => (chi z)^2) ⊆ Q ∧ tsupport (squareCut chi f) ⊆ Q := by
  constructor <;> apply closure_minimal _ hQ.isClosed
  · intro x hx
    by_contra h
    apply hx
    change (chi x)^2 = 0
    simp [chi_zero_outside hChiQ h]
  · intro x hx
    by_contra h
    apply hx
    have hs : (chi x)^2 = 0 := by simp [chi_zero_outside hChiQ h]
    change (chi x)^2 • f x = 0
    exact hs ▸ zero_smul ℝ (f x)

private theorem pull_actual_haar_slot {A F : Type*} [MeasurableSpace A]
    {μ : Measure A} {Q : Set V} {chart : A → V} (hQ : MeasurableSet Q)
    (hEmb : MeasurableEmbedding chart) {m : ℝ≥0∞} (hm : m ≠ 0)
    (hMp : MeasurePreserving chart (μ.restrict (chart ⁻¹' Q))
      (m • (volume : Measure V).restrict Q))
    (tau : V → A) (hLeft : ∀ z, tau (chart z) = z) [Zero F]
    {f : A → F} {g : V → F}
    (h : f =ᵐ[μ] (chart ⁻¹' Q).indicator (g ∘ chart)) :
    f ∘ tau =ᵐ[(volume : Measure V).restrict Q] g := by
  have hr : ∀ᵐ z ∂μ.restrict (chart ⁻¹' Q), f z = (chart ⁻¹' Q).indicator (g ∘ chart) z :=
    ae_restrict_of_ae h
  have hp : ∀ᵐ z ∂μ.restrict (chart ⁻¹' Q), (f ∘ tau) (chart z) = g (chart z) := by
    filter_upwards [hr, ae_restrict_mem (μ := μ) (hEmb.measurable hQ)] with z hz hmem
    change f (tau (chart z)) = g (chart z)
    rw [hLeft]
    exact hz.trans (Set.indicator_of_mem hmem _)
  have hh := (hEmb.ae_map_iff (p := fun x => (f ∘ tau) x = g x)).mpr hp
  rwa [hMp.map_eq, Measure.ae_ennreal_smul_measure_eq hm] at hh

run_cmd recordBoundary "AFFINE_DIRECTION_CANCELLATION_AND_ACTUAL_HAAR_RESTRICTION"



private def affineFirst (L : V ≃L[ℝ] V) (d : Fin 4 → V → Color) (x w : V) : Color :=
  ∑ j : Fin 4, (L.symm w).ofLp j • d j x

private def affineSecond (L : V ≃L[ℝ] V) (t : Fin 4 → Fin 4 → V → Color)
    (x w v : V) : Color :=
  ∑ i : Fin 4, ∑ j : Fin 4, ((L.symm w).ofLp i * (L.symm v).ofLp j) • t i j x

private def returned0 (out : Color →L[ℝ] Tensor) (chi : V → ℝ)
    (p : V → Color) (x : V) : Tensor :=
  out (chi x • p x)

private def returned1 (out : Color →L[ℝ] Tensor) (chi : V → ℝ) (L : V ≃L[ℝ] V)
    (p : V → Color) (d : Fin 4 → V → Color) (x w : V) : Tensor :=
  out (chi x • affineFirst L d x w + along chi w x • p x)

private def returned2 (out : Color →L[ℝ] Tensor) (chi : V → ℝ) (L : V ≃L[ℝ] V)
    (p : V → Color) (d : Fin 4 → V → Color) (t : Fin 4 → Fin 4 → V → Color)
    (x w v : V) : Tensor :=
  out (chi x • affineSecond L t x w v +
    along chi w x • affineFirst L d x v +
    along chi v x • affineFirst L d x w + along (along chi v) w x • p x)

private theorem inverse_affine_returned_jets
    {μ : Measure V} (ads : Color ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)
    {chi : V → ℝ} (hChi : ContDiff ℝ ∞ chi) (L : V ≃L[ℝ] V)
    (p : V → Color) (d : Fin 4 → V → Color) (t : Fin 4 → Fin 4 → V → Color)
    {g : V → Tensor} (hg : ContDiff ℝ ∞ g)
    (p0 : p =ᵐ[μ] rankZeroColor ads ∘ g)
    (p1 : ∀ i, d i =ᵐ[μ] along (rankZeroColor ads ∘ g) (L (direction i)))
    (p2 : ∀ i j, t i j =ᵐ[μ] along (along (rankZeroColor ads ∘ g) (L (direction j))) (L (direction i))) :
    ∀ᵐ x ∂μ, returned0 (colorTensor ads) chi p x = chi x • g x ∧
      (∀ w, returned1 (colorTensor ads) chi L p d x w = along (fun y => chi y • g y) w x) ∧
      ∀ w v, returned2 (colorTensor ads) chi L p d t x w v =
        along (along (fun y => chi y • g y) v) w x := by
  let k := rankZeroColor ads
  let o : Color →L[ℝ] Tensor := colorTensor ads
  let ψ := k ∘ g
  let prod := fun y => chi y • ψ y
  have hψ : ContDiff ℝ ∞ ψ := k.contDiff.comp hg
  have hProd : ContDiff ℝ ∞ prod := hChi.smul hψ
  have hEq : o ∘ prod = fun y => chi y • g y := funext (fun y => by
    change o (chi y • k (g y)) = chi y • g y
    rw [map_smul]
    exact congrArg (fun a : Tensor => chi y • a) (colorTensor_rankZero ads (g y)))
  have hDer (w : V) : along (o ∘ prod) w = o ∘ along prod w := by
    funext x
    change along (o ∘ prod) w x = o (along prod w x)
    exact along_linear (F := Color) (G := Tensor) (f := prod) hProd o w x
  have h1 : ∀ᵐ x ∂μ, ∀ i, d i x = along ψ (L (direction i)) x := ae_all_iff.mpr p1
  have h2 : ∀ᵐ x ∂μ, ∀ i j, t i j x = along (along ψ (L (direction j))) (L (direction i)) x :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (p2 i))
  filter_upwards [p0,h1,h2] with x hx0 hx1 hx2
  have first (w : V) : affineFirst L d x w = along ψ w x := by
    unfold affineFirst
    simp only [hx1]
    exact along_first_expand L ψ w x
  have second (w v : V) : affineSecond L t x w v = along (along ψ v) w x := by
    unfold affineSecond
    simp only [hx2]
    exact along_second_expand isOpen_univ hψ.contDiffOn (Set.mem_univ x) L w v
  refine ⟨?_,?_,?_⟩
  · change o (chi x • p x) = chi x • g x
    exact (congrArg (fun c : Color => o (chi x • c)) hx0).trans (congrFun hEq x)
  · intro w
    change o (chi x • affineFirst L d x w + along chi w x • p x) = _
    rw [first,hx0,← hEq]
    change o (chi x • along ψ w x + along chi w x • ψ x) = _
    rw [← (along_product_local isOpen_univ hChi hψ.contDiffOn (Set.mem_univ x) w w).1]
    exact (congrFun (hDer w) x).symm
  · intro w v
    change o (chi x • affineSecond L t x w v + along chi w x • affineFirst L d x v +
      along chi v x • affineFirst L d x w + along (along chi v) w x • p x) = _
    rw [second,first,first,hx0,← hEq,hDer v]
    change o (chi x • along (along ψ v) w x + along chi w x • along ψ v x +
      along chi v x • along ψ w x + along (along chi v) w x • ψ x) =
      along (o ∘ along prod v) w x
    have hTwice : along (o ∘ along prod v) w x = o (along (along prod v) w x) :=
      along_linear (F := Color) (G := Tensor) (f := along prod v) (along_smooth hProd v) o w x
    rw [hTwice]
    apply congrArg o
    rw [(along_product_local isOpen_univ hChi hψ.contDiffOn (Set.mem_univ x) w v).2]
    exact add_assoc _ _ _

private abbrev DeckType := (V ≃ₗᵢ[ℝ] V) × (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)

private theorem fixed_deck_first (h : DeckType) {a : V → Tensor} (ha : ContDiff ℝ ∞ a)
    (hfix : fullCoverTensorDeckTransform 0 h a = a) (w : V) :
    fullCoverTensorDeckTransform 0 h (along a (h.1.symm w)) = along a w := by
  funext x
  have hd := full_cover_tensor_deck_transform_fderiv 0 h a x w
    (ha.differentiable (by simp) (h.1.symm x))
  rw [hfix] at hd
  exact hd.symm

private theorem fixed_deck_second (h : DeckType) {a : V → Tensor} (ha : ContDiff ℝ ∞ a)
    (hfix : fullCoverTensorDeckTransform 0 h a = a) (w v : V) :
    fullCoverTensorDeckTransform 0 h (along (along a (h.1.symm v)) (h.1.symm w)) =
      along (along a v) w := by
  funext x
  have hs := along_smooth ha (h.1.symm v)
  have hd := full_cover_tensor_deck_transform_fderiv 0 h
    (along a (h.1.symm v)) x w (hs.differentiable (by simp) (h.1.symm x))
  rw [fixed_deck_first h ha hfix v] at hd
  exact hd.symm

private def average1 (Gamma : Subgroup DeckType) [Fintype Gamma]
    (d : V → V → Tensor) (w x : V) : Tensor :=
  (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma,
    fullCoverTensorDeckValue 0 h.val (d (h.val.1.symm x) (h.val.1.symm w))

private def average2 (Gamma : Subgroup DeckType) [Fintype Gamma]
    (d : V → V → V → Tensor) (w v x : V) : Tensor :=
  (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma,
    fullCoverTensorDeckValue 0 h.val (d (h.val.1.symm x) (h.val.1.symm w) (h.val.1.symm v))

private theorem normalized_constant_sum (Gamma : Subgroup DeckType) [Fintype Gamma]
    (a : Tensor) : (Fintype.card Gamma : ℝ)⁻¹ • (∑ _ : Gamma, a) = a := by
  have hc : (Fintype.card Gamma : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hc,one_smul]

private theorem exact_averaged_slots {μ : Measure V}
    (Gamma : Subgroup DeckType) [Fintype Gamma]
    (hMp : ∀ h : Gamma, MeasurePreserving (h.val.1.symm : V → V) μ μ)
    {a : V → Tensor} (ha : ContDiff ℝ ∞ a)
    (hfix : ∀ h : Gamma, fullCoverTensorDeckTransform 0 h.val a = a)
    (q0 : V → Tensor) (q1 : V → V → Tensor) (q2 : V → V → V → Tensor)
    (hq : ∀ᵐ x ∂μ, q0 x = a x ∧ (∀ w, q1 x w = along a w x) ∧
      ∀ w v, q2 x w v = along (along a v) w x) :
    fullCoverTensorDeckAverage 0 Gamma q0 =ᵐ[μ] a ∧
    (∀ w, average1 Gamma q1 w =ᵐ[μ] along a w) ∧
    ∀ w v, average2 Gamma q2 w v =ᵐ[μ] along (along a v) w := by
  have hall : ∀ᵐ x ∂μ, ∀ h : Gamma,
      q0 (h.val.1.symm x) = a (h.val.1.symm x) ∧
      (∀ w, q1 (h.val.1.symm x) w = along a w (h.val.1.symm x)) ∧
      ∀ w v, q2 (h.val.1.symm x) w v = along (along a v) w (h.val.1.symm x) :=
    ae_all_iff.mpr (fun h => (hMp h).quasiMeasurePreserving.ae hq)
  refine ⟨?_,?_,?_⟩
  · refine hall.mono fun x hx => ?_
    unfold fullCoverTensorDeckAverage
    rw [show (∑ h : Gamma, fullCoverTensorDeckTransform 0 h.val q0 x) = ∑ _ : Gamma, a x by
      apply Finset.sum_congr rfl
      intro h _
      change fullCoverTensorDeckValue 0 h.val (q0 (h.val.1.symm x)) = a x
      rw [(hx h).1]
      exact congrFun (hfix h) x]
    exact normalized_constant_sum Gamma (a x)
  · intro w
    refine hall.mono fun x hx => ?_
    unfold average1
    rw [show (∑ h : Gamma, fullCoverTensorDeckValue 0 h.val (q1 (h.val.1.symm x) (h.val.1.symm w))) =
      ∑ _ : Gamma, along a w x by
      apply Finset.sum_congr rfl
      intro h _
      rw [(hx h).2.1]
      exact congrFun (fixed_deck_first h.val ha (hfix h) w) x]
    exact normalized_constant_sum Gamma (along a w x)
  · intro w v
    refine hall.mono fun x hx => ?_
    unfold average2
    rw [show (∑ h : Gamma, fullCoverTensorDeckValue 0 h.val
          (q2 (h.val.1.symm x) (h.val.1.symm w) (h.val.1.symm v))) =
        ∑ _ : Gamma, along (along a v) w x by
      apply Finset.sum_congr rfl
      intro h _
      rw [(hx h).2.2]
      exact congrFun (fixed_deck_second h.val ha (hfix h) w v) x]
    exact normalized_constant_sum Gamma (along (along a v) w x)

run_cmd recordBoundary "EXACT_RAW_RETURN_AND_DERIVATIVES_FIXED_BY_THE_ACTUAL_DECK_AVERAGE"



private def input0 (ads : Color ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)
    (chi : V → ℝ) (v0 : V → Tensor) (x : V) : Color :=
  ads.symm (chi x • v0 x 0)

private def sampleFirst (v1 : Fin 4 → V → Tensor) (x w : V) : ASDAdjoint.AdjointModel :=
  ∑ i : Fin 4, w.ofLp i • v1 i x (0 : Fin 0 → V)

private def sampleSecond (v2 : Fin 4 → Fin 4 → V → Tensor) (x w v : V) :
    ASDAdjoint.AdjointModel :=
  ∑ i : Fin 4, ∑ j : Fin 4, (w.ofLp i * v.ofLp j) • v2 i j x (0 : Fin 0 → V)

private def input1 (ads : Color ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) (chi : V → ℝ)
    (v0 : V → Tensor) (v1 : Fin 4 → V → Tensor) (x w : V) : Color :=
  ads.symm (chi x • sampleFirst v1 x w + along chi w x • v0 x 0)

private def input2 (ads : Color ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) (chi : V → ℝ)
    (v0 : V → Tensor) (v1 : Fin 4 → V → Tensor) (v2 : Fin 4 → Fin 4 → V → Tensor)
    (x w v : V) : Color :=
  ads.symm (chi x • sampleSecond v2 x w v + along chi w x • sampleFirst v1 x v +
    (along chi v x • sampleFirst v1 x w + along (along chi v) w x • v0 x 0))

private theorem ingress_cut_reads
    {Q U : Set V} (hQ : MeasurableSet Q) (hQU : Q ⊆ U) (hU : IsOpen U)
    (ads : Color ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)
    {chi : V → ℝ} (hChi : ContDiff ℝ ∞ chi) (hSupp : tsupport chi ⊆ U)
    {a : V → Tensor} (ha : ContDiffOn ℝ ∞ a U)
    {v0 : V → Tensor} {v1 : Fin 4 → V → Tensor} {v2 : Fin 4 → Fin 4 → V → Tensor}
    (h0 : v0 =ᵐ[(volume : Measure V).restrict Q] a)
    (h1 : ∀ i, v1 i =ᵐ[(volume : Measure V).restrict Q] along a (direction i))
    (h2 : ∀ i j, v2 i j =ᵐ[(volume : Measure V).restrict Q] along (along a (direction j)) (direction i)) :
    let p := rankZeroColor ads ∘ cutBy U chi a
    let μ := (volume : Measure V).restrict Q
    input0 ads chi v0 =ᵐ[μ] p ∧
    (∀ w, (fun x => input1 ads chi v0 v1 x w) =ᵐ[μ] along p w) ∧
    ∀ w v, (fun x => input2 ads chi v0 v1 v2 x w v) =ᵐ[μ] along (along p v) w := by
  let cut := cutBy U chi a
  let μ := (volume : Measure V).restrict Q
  let k := rankZeroColor ads
  have he : cut = fun x => chi x • a x := cutBy_eq_product hSupp a
  have hc : ContDiff ℝ ∞ cut := cutBy_smooth hU hChi hSupp ha
  have hEval (t : Tensor) : k t = ads.symm (t 0) := rankZeroColor_value ads t
  have hm : ∀ᵐ x ∂μ, x ∈ U :=
    (ae_restrict_mem (μ := (volume : Measure V)) hQ).mono hQU
  have first (x w : V) (hx : ∀ i, v1 i x = along a (direction i) x) :
      sampleFirst v1 x w = (along a w x) 0 := by
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) ASDAdjoint.AdjointModel
      (0 : Fin 0 → V)
    have hd := basis_read_affine (ContinuousLinearEquiv.refl ℝ V) (ev.comp (fderiv ℝ a x)) w
    unfold sampleFirst
    simp only [hx]
    exact hd
  have second (x w v : V) (hxu : x ∈ U)
      (hx : ∀ i j, v2 i j x = along (along a (direction j)) (direction i) x) :
      sampleSecond v2 x w v = (along (along a v) w x) 0 := by
    let ev : Tensor →L[ℝ] ASDAdjoint.AdjointModel :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) ASDAdjoint.AdjointModel (0 : Fin 0 → V)
    have eval (v : Tensor) : ev v = v (0 : Fin 0 → V) := rfl
    have he' := along_second_expand hU ha hxu (ContinuousLinearEquiv.refl ℝ V) w v
    have hd := congrArg (fun t : Tensor => ev t) he'
    unfold sampleSecond
    simp only [hx]
    simp only [map_sum, map_smul, ContinuousLinearEquiv.refl_symm,
      ContinuousLinearEquiv.refl_apply] at hd
    simpa only [eval] using hd
  have hav1 : ∀ᵐ x ∂μ, ∀ i, v1 i x = along a (direction i) x := ae_all_iff.mpr h1
  have hav2 : ∀ᵐ x ∂μ, ∀ i j, v2 i j x = along (along a (direction j)) (direction i) x :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (h2 i))
  refine ⟨?_,?_,?_⟩
  · refine h0.mono fun x hx => ?_
    change input0 ads chi v0 x = k (cut x)
    rw [congrFun he x,hEval]
    rw [input0,hx]
    rfl
  · intro w
    filter_upwards [h0,hav1,hm] with x hx0 hx1 hxu
    change input1 ads chi v0 v1 x w = along (k ∘ cut) w x
    rw [along_linear hc k w x, hEval, he,(along_product_local hU hChi ha hxu w w).1]
    simp only [_root_.add_apply, _root_.smul_apply, input1, hx0, first x w hx1]
  · intro w v
    filter_upwards [h0,hav1,hav2,hm] with x hx0 hx1 hx2 hxu
    have hd : along (k ∘ cut) v = k ∘ along cut v := funext (along_linear hc k v)
    change input2 ads chi v0 v1 v2 x w v = along (along (k ∘ cut) v) w x
    rw [hd,along_linear (along_smooth hc v) k w x,hEval,he,(along_product_local hU hChi ha hxu w v).2]
    simp only [_root_.add_apply,_root_.smul_apply,input2,hx0,first x w hx1,first x v hx1,
      second x w v hxu hx2]

private theorem measured_jet_unique {μ : Measure V} {f : V → Tensor}
    {x y : Lp Tensor 2 μ × (Fin 4 → Lp Tensor 2 μ) × (Fin 4 → Fin 4 → Lp Tensor 2 μ)}
    (hx : (fun z => x.1 z) =ᵐ[μ] f ∧
      (∀ i, (fun z => x.2.1 i z) =ᵐ[μ] along f (direction i)) ∧
      ∀ i j, (fun z => x.2.2 i j z) =ᵐ[μ] along (along f (direction j)) (direction i))
    (hy : (fun z => y.1 z) =ᵐ[μ] f ∧
      (∀ i, (fun z => y.2.1 i z) =ᵐ[μ] along f (direction i)) ∧
      ∀ i j, (fun z => y.2.2 i j z) =ᵐ[μ] along (along f (direction j)) (direction i)) :
    x = y :=
  Prod.ext (Lp.ext (hx.1.trans hy.1.symm)) (Prod.ext
    (funext fun i => Lp.ext ((hx.2.1 i).trans (hy.2.1 i).symm))
    (funext fun i => funext fun j => Lp.ext ((hx.2.2 i j).trans (hy.2.2 i j).symm)))

run_cmd recordBoundary "NATIVE_SMOOTH_CORE_GIVES_THE_EXACT_TWENTY_ONE_COLOR_INGRESS_SLOTS"


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem same_native_return_after_the_same_periodic_entrance_is_the_actual_cutoff_square : literalOriginalJudgment.{u} := by

  unfold literalOriginalJudgment
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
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
  dsimp only
  intro hGeom hAdj hTan s _basePoint Q hQ hQU X hX read hRead ads x0 L hjac hVol hBox
    Gamma instGamma hGamma hRealize hActual chi hChi hChiQ hChiDeck J0 D T _hJ _hD _hT R hR In hIn
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2
  let Native := ASDDomains.JetSpace μ 0 2
  let coreJet : Core → Native := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2
  let covered : Set P := Subtype.val ⁻¹' (ASDGeometry.uniformizingMap G ν C.chart '' Q)
  let coreSet : Set X := {x | ∃ a : Core, x.val = coreJet a ∧ ∀ p : P, p ∉ covered → a.val.val p = 0}
  let Supported := closure coreSet
  let qμ := (volume : Measure V).restrict Q
  let sq : V → ℝ := fun x => (chi x)^2
  let H := Lp Color 2 (volume : Measure (UnitAddTorus (Fin 4)))
  let descend : (V → Tensor) → ASDAdjoint.CovariantTensor E 0 :=
    actualOriginalCoverTensorDescend S hGeom s 0
  have hClosure : (X : Set Native) = closure (Set.range coreJet) := hX
  obtain ⟨entry,hd,hEntry⟩ := exact_core_dense X coreJet hClosure
  have hU : IsOpen U := C.uniformizing_open
  have hChiU : tsupport chi ⊆ U := hChiQ.trans hQU
  have hSq : ContDiff ℝ ∞ sq := hChi.pow 2
  have hSqQ : tsupport sq ⊆ Q := (squareCut_support hQ hChiQ (0 : V → Tensor)).1
  have hSqDeck (k : ℤ) (z : V) : sq (ASDAdjoint.deckCoordinates ν k z) = sq z := by
    change (chi (ASDAdjoint.deckCoordinates ν k z))^2 = (chi z)^2
    rw [hChiDeck]
  obtain ⟨_,Cut,_,_,hCut⟩ :=
    @OriginalASDNativeH2CutoffIsTheSameActualCoverProduct.same_native_H2_cutoff_has_the_literal_product_in_each_of_its_actual_slots.{u}
      K disk ν omega S hGeom hAdj hTan s Q hQ hQU X hX read hRead sq hSq hSqQ hSqDeck
  have hDeckQ (k : ℤ) : MapsTo (ASDAdjoint.deckCoordinates ν k) Q Q := by
    obtain ⟨p,hp,_⟩ := hRealize k
    intro y hy
    rw [← hp y]
    exact (hGamma p).1 hy
  have injective (x y : X) (hx : x ∈ Supported) (hy : y ∈ Supported) (he : read x = read y) : x = y :=
    @OriginalASDNativeH2ReadDeterminesItsActualCompactlySupportedCompletion.same_native_H2_read_is_injective_on_the_actual_physically_supported_core_completion.{u}
      K disk ν omega S hGeom hAdj hTan s Q hQ hQU hDeckQ X hX read hRead x y hx hy he
  have hReturnSupported (f : H) : R f ∈ Supported := by
    obtain ⟨ap,hp,ht⟩ := (hR f).2.2.2
    apply mem_closure_of_tendsto (f := fun n => entry (ap n)) (b := atTop)
    · apply tendsto_subtype_rng.mpr
      change Tendsto (fun n => (entry (ap n)).val) atTop (𝓝 (R f).val)
      simpa only [hEntry] using ht
    · exact Filter.Eventually.of_forall fun n => ⟨ap n,hEntry _,hp n⟩
  run_tac liftM (recordBoundary "ACTUAL_B1186_SQUARE_AND_B1192_SAME_SUPPORTED_CLOSURE")
  let Tor := UnitAddTorus (Fin 4)
  let muT := (volume : Measure Tor)
  let physRead : Tor → V := fun z => WithLp.toLp 2
    ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
  let coord : V → V := fun y => x0 + L y
  let chart := coord ∘ physRead
  let tau : V → Tor := fun x i => (((L.symm (x-x0)).ofLp i / (2*Real.pi) : ℝ) : UnitAddCircle)
  let mass := ((2 * Real.pi)^4)⁻¹ * |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹
  have hBox' : Q ⊆ coord '' {y : V | ∀ i : Fin 4, y.ofLp i ∈ Ioc (-Real.pi) Real.pi} := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := hBox hz
    exact ⟨v,(fun i => ⟨(hv i).1,(hv i).2.le⟩),rfl⟩
  obtain ⟨hEmb0,hMp0,hLeft0,_hRight,_⟩ :=
    OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing.actual_affine_return_and_read_preserve_the_same_restricted_weak_test_pairing
      Color x0 L hjac hVol Q hQ hBox'
  have hEmb : MeasurableEmbedding chart := hEmb0
  have hMp : MeasurePreserving chart (muT.restrict (chart ⁻¹' Q)) (ENNReal.ofReal mass • qμ) := hMp0
  have hLeft (z : Tor) : tau (chart z) = z := hLeft0 z
  have hm : 0 < mass :=
    mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)) (inv_pos.mpr hjac)
  run_tac liftM (recordBoundary "ACTUAL_B1174_RESTRICTED_HAAR_INVERSE_FOR_THE_IDENTICAL_AFFINE_CHART")
  have oneCore (a : Core) : R (In (entry a)) = Cut (entry a) := by
    obtain ⟨theta,hTheta,hThetaRead,hThetaDeck⟩ := a.property s
    let x := entry a
    let firstCut := cutBy U chi theta
    let square := squareCut chi theta
    let c0 : V → Tensor := fun z => (read x).1 z
    let c1 (i : Fin 4) : V → Tensor := fun z => (read x).2.1 i z
    let c2 (i j : Fin 4) : V → Tensor := fun z => (read x).2.2 i j z
    have hFirst : ContDiff ℝ ∞ firstCut := cutBy_smooth hU hChi hChiU hTheta
    have eqSquare : cutBy U sq theta = square := cutBy_eq_product (hSqQ.trans hQU) theta
    have hSquare : ContDiff ℝ ∞ square := eqSquare ▸ cutBy_smooth hU hSq (hSqQ.trans hQU) hTheta
    have hSquareQ : tsupport square ⊆ Q := (squareCut_support hQ hChiQ theta).2
    have hMultiply : (fun z => chi z • firstCut z) = square := by
      funext z
      change chi z • cutBy U chi theta z = (chi z)^2 • theta z
      rw [congrFun (cutBy_eq_product hChiU theta) z,smul_smul,pow_two]
    have hSqDeckVal (k : ℤ) (z : V) (vs : Fin 0 → V) :
        square (ASDAdjoint.deckCoordinates ν k z)
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (vs i)) =
        C.isotropy k (square z vs) := by
      change (sq (ASDAdjoint.deckCoordinates ν k z) • theta (ASDAdjoint.deckCoordinates ν k z))
        (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (vs i)) =
        C.isotropy k ((sq z • theta z) vs)
      rw [hSqDeck]
      by_cases hz : z ∈ U
      · have he := hThetaDeck k z hz vs
        change theta (ASDAdjoint.deckCoordinates ν k z)
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (vs i)) =
          C.isotropy k (theta z vs) at he
        simp only [_root_.smul_apply,he,map_smul]
      · have hs : sq z = 0 := chi_zero_outside (hSqQ.trans hQU) hz
        have hLeftVal : sq z • theta (ASDAdjoint.deckCoordinates ν k z) = (0 : Tensor) :=
          hs ▸ zero_smul ℝ (theta (ASDAdjoint.deckCoordinates ν k z))
        have hRightVal : sq z • theta z = (0 : Tensor) := hs ▸ zero_smul ℝ (theta z)
        rw [hLeftVal,hRightVal]
        change 0 = C.isotropy k 0
        exact (map_zero (C.isotropy k)).symm
    have hFixed (p : Gamma) : fullCoverTensorDeckTransform 0 p.val square = square := by
      obtain ⟨k,hp,hc⟩ := hActual p
      funext z
      apply ContinuousMultilinearMap.ext
      intro v
      have leftInput : (fun i : Fin 0 => fderiv ℝ (ASDAdjoint.deckCoordinates ν k)
          (p.val.1.symm z) (v i)) = v := Subsingleton.elim _ _
      have rightInput : (fun i : Fin 0 => p.val.1.symm (v i)) = v := Subsingleton.elim _ _
      have hv := hSqDeckVal k (p.val.1.symm z) v
      rw [leftInput, ← hp (p.val.1.symm z), p.val.1.apply_symm_apply, ← hc] at hv
      change fullCoverTensorDeckValue 0 p.val (square (p.val.1.symm z)) v = square z v
      rw [full_cover_tensor_deck_value_apply, rightInput]
      exact hv.symm
    obtain ⟨aCut, hCutVal, hCutJet⟩ := hCut a x (hEntry a) theta hTheta hThetaRead
    have hCutExact : aCut.val.val = descend square := hCutVal.trans (congrArg descend eqSquare)
    have hCompact : HasCompactSupport square :=
      hQ.of_isClosed_subset (isClosed_tsupport square) hSquareQ
    have hDesc :=
      @OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas.the_same_full_axis_equivariant_scalar_cutoff_descends_and_is_smooth_in_the_actual_atlas.{u}
        K disk ν omega S hGeom s square hSquare hCompact (hSquareQ.trans hQU) hSqDeckVal
    have hCutSupported : Cut x ∈ Supported := by
      apply subset_closure
      refine ⟨aCut,hCutJet,fun p hp => ?_⟩
      rw [hCutExact]
      exact hDesc.2.1 p (fun h => hp (Set.image_mono hSquareQ h))
    have hCutRead : (fun z => (read (Cut x)).1 z) =ᵐ[qμ] square ∧
        (∀ i, (fun z => (read (Cut x)).2.1 i z) =ᵐ[qμ] along square (direction i)) ∧
        ∀ i j, (fun z => (read (Cut x)).2.2 i j z) =ᵐ[qμ]
          along (along square (direction j)) (direction i) :=
      hRead aCut (Cut x) hCutJet square hSquare.contDiffOn (fun z v => by
        rw [hCutExact]
        exact (hDesc.2.2.2.2 z v).symm)
    run_tac liftM (recordBoundary "SAME_NATIVE_CUT_CORE_HAS_ORIGINAL_DESCENT_AND_ALL_TWENTY_ONE_SLOTS")
    have hc := hRead a x (hEntry a) theta hTheta hThetaRead
    have hEnterCore := ingress_cut_reads hQ.measurableSet hQU hU ads hChi hChiU hTheta
      (v0 := c0) (v1 := c1) (v2 := c2) hc.1 hc.2.1 hc.2.2
    let p0 : V → Color := (fun t : Tor => J0 (In x) t) ∘ tau
    let p1 (i : Fin 4) : V → Color := (fun t : Tor => D i (In x) t) ∘ tau
    let p2 (i j : Fin 4) : V → Color := (fun t : Tor => T i j (In x) t) ∘ tau
    have hp0 : p0 =ᵐ[qμ] input0 ads chi c0 :=
      pull_actual_haar_slot hQ.measurableSet hEmb (ENNReal.ofReal_pos.mpr hm).ne' hMp tau hLeft (hIn x).1
    have hp1 (i : Fin 4) : p1 i =ᵐ[qμ] fun z => input1 ads chi c0 c1 z (L (direction i)) :=
      pull_actual_haar_slot hQ.measurableSet hEmb (ENNReal.ofReal_pos.mpr hm).ne' hMp tau hLeft
        ((hIn x).2.1 i)
    have hp2 (i j : Fin 4) : p2 i j =ᵐ[qμ]
        fun z => input2 ads chi c0 c1 c2 z (L (direction i)) (L (direction j)) :=
      pull_actual_haar_slot hQ.measurableSet hEmb (ENNReal.ofReal_pos.mpr hm).ne' hMp tau hLeft
        ((hIn x).2.2 i j)
    let out := colorTensor ads
    have hRealJets : ∀ᵐ z ∂qμ,
        returned0 out chi p0 z = square z ∧
        (∀ w, returned1 out chi L p0 p1 z w = along square w z) ∧
        ∀ w v, returned2 out chi L p0 p1 p2 z w v = along (along square v) w z := by
      rw [← hMultiply]
      exact inverse_affine_returned_jets ads hChi L p0 p1 p2 hFirst
        (hp0.trans hEnterCore.1)
        (fun i => (hp1 i).trans (hEnterCore.2.1 _))
        (fun i j => (hp2 i j).trans (hEnterCore.2.2 _ _))
    have hAvg := exact_averaged_slots Gamma (fun p => (hGamma p).2) hSquare hFixed
      (returned0 out chi p0) (returned1 out chi L p0 p1) (returned2 out chi L p0 p1 p2) hRealJets
    have hs := hR (In x)
    have hReturnRead : (fun z => (read (R (In x))).1 z) =ᵐ[qμ] square ∧
        (∀ i, (fun z => (read (R (In x))).2.1 i z) =ᵐ[qμ] along square (direction i)) ∧
        ∀ i j, (fun z => (read (R (In x))).2.2 i j z) =ᵐ[qμ]
          along (along square (direction j)) (direction i) :=
      ⟨hs.1.trans hAvg.1,fun i => (hs.2.1 i).trans (hAvg.2.1 (direction i)),
        fun i j => (hs.2.2.1 i j).trans (hAvg.2.2 (direction i) (direction j))⟩
    exact injective _ _ (hReturnSupported (In x)) hCutSupported (measured_jet_unique hReturnRead hCutRead)
  run_tac liftM (recordBoundary "B1192_IDENTIFIES_BOTH_NATIVE_RETURNS_FROM_THE_SAME_TWENTY_ONE_SLOTS")
  have hEq : R.comp In = Cut := by
    apply ContinuousLinearMap.ext
    intro x
    exact hd.induction_on (p := fun y => R (In y) = Cut y) x
      (isClosed_eq (R.continuous.comp In.continuous) Cut.continuous) oneCore
  exact ⟨Cut,hEq,hCut⟩

  run_tac liftM (recordBoundary "THE_EXACT_NATIVE_LEFT_SQUARE_ON_THE_ORIGINAL_COMPLETION")

run_cmd recordBoundary "SOURCE_EOF"
#print axioms same_native_return_after_the_same_periodic_entrance_is_the_actual_cutoff_square

end KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeLeftReturnIsItsActualPhysicalCutoffSquare
