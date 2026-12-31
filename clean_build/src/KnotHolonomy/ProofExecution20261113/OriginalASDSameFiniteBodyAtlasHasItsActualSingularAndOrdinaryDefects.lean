import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSingularCoresHaveTheSamePhysicalSquareCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDSingularBodyCellHasItsTwoActualCutsAndPeriodicDefects
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSingularCoefficientsHaveTheirExactReadAndDeckLaw
import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyEntranceAndReturnHaveTheSameLeftDefect
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeOperatorOfTheSamePeriodicReturnIsItsDeckAveragedValue
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBodyDefectsUseTheActualScalarTargetReadAndReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetHasItsActualLocalInvariantCoverRead

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameFiniteBodyAtlasHasItsActualSingularAndOrdinaryDefects

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1275:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a3b8d59718c6_B1275_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem equal_reads_on_jet_closure {A E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace F] [T2Space F] [AddCommMonoid F] [Module ℝ F]
    (Y : Submodule ℝ E) (jet : A → E) (hY : (Y : Set E) = closure (Set.range jet))
    (left right : Y →L[ℝ] F)
    (hCore : ∀ a y, y.val = jet a → left y = right y) : left = right := by
  have hMem (a : A) : jet a ∈ Y := by
    change jet a ∈ (Y : Set E)
    rw [hY]
    exact subset_closure (Set.mem_range_self a)
  let entry (a : A) : Y := ⟨jet a, hMem a⟩
  have hImage : Subtype.val '' Set.range entry = Set.range jet := by
    rw [← Set.range_comp]
    rfl
  have hDense : DenseRange entry := by
    intro y
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hImage]
    exact hY ▸ y.property
  have hClosed : IsClosed {y : Y | left y = right y} :=
    isClosed_eq left.continuous right.continuous
  have hRange : Set.range entry ⊆ {y : Y | left y = right y} := by
    rintro y ⟨a, rfl⟩
    exact hCore a (entry a) rfl
  exact ContinuousLinearMap.ext fun y => hClosed.closure_subset (closure_mono hRange (hDense y))


private abbrev ChartSpace := Model 4
private abbrev AdjointValue := ASDAdjoint.AdjointModel
private abbrev CoefficientSpace := EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)

private def coefficientConjugation (e : CoefficientSpace ≃ₗᵢ[ℝ] AdjointValue) :
    (AdjointValue →L[ℝ] AdjointValue) →L[ℝ] CoefficientSpace →L[ℝ] CoefficientSpace :=
  (e.symm.toContinuousLinearEquiv.arrowCongr e.symm.toContinuousLinearEquiv).toContinuousLinearMap

private theorem coefficient_conjugation_apply (e : CoefficientSpace ≃ₗᵢ[ℝ] AdjointValue)
    (A : AdjointValue →L[ℝ] AdjointValue) (v : CoefficientSpace) :
    coefficientConjugation e A v = e.symm (A (e v)) := by
  simp [coefficientConjugation]

private theorem derivative_coefficient_read (e : CoefficientSpace ≃ₗᵢ[ℝ] AdjointValue)
    {f : ChartSpace → AdjointValue} (hf : Differentiable ℝ f) (x v : ChartSpace) :
    fderiv ℝ (e.symm ∘ f) x v = e.symm (fderiv ℝ f x v) := by
  have he := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    (x := f x)
  exact congrArg (fun A : ChartSpace →L[ℝ] CoefficientSpace => A v)
    (he.comp x (hf x).hasFDerivAt).fderiv

private theorem second_derivative_coefficient_read
    (e : CoefficientSpace ≃ₗᵢ[ℝ] AdjointValue)
    {f : ChartSpace → AdjointValue} (hf : ContDiff ℝ ∞ f) (x v w : ChartSpace) :
    fderiv ℝ (fun y => fderiv ℝ (e.symm ∘ f) y w) x v =
      e.symm (fderiv ℝ (fun y => fderiv ℝ f y w) x v) := by
  rw [show (fun y => fderiv ℝ (e.symm ∘ f) y w) =
    e.symm ∘ (fun y => fderiv ℝ f y w) from
      funext fun y => derivative_coefficient_read e (hf.differentiable (by simp)) y w]
  apply derivative_coefficient_read
  exact ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)

private theorem physical_read_in_closed_box (z : UnitAddTorus (Fin 4)) :
    (WithLp.toLp 2 ((2 * Real.pi) •
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) :
        ChartSpace) ∈ {x | ∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi} := by
  let w := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z
  intro i
  have hi := w.property i
  change -(1/2 : ℝ) < w.val i ∧ w.val i ≤ -(1/2 : ℝ) + 1 at hi
  change -Real.pi ≤ (2 * Real.pi) * w.val i ∧ (2 * Real.pi) * w.val i ≤ Real.pi
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hi.1.le hπ]
  · nlinarith [mul_le_mul_of_nonneg_left hi.2 hπ]

private theorem same_cutoff_germ_jets {f g : ChartSpace → ℝ} {x : ChartSpace}
    (h : f =ᶠ[𝓝 x] g) (v w : ChartSpace) :
    f x = g x ∧
    fderiv ℝ f x v = fderiv ℝ g x v ∧
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = fderiv ℝ (fun y => fderiv ℝ g y w) x v := by
  have hFirstGerm := (h.fderiv (𝕜 := ℝ)).fun_comp (fun p : ChartSpace →L[ℝ] ℝ => p w)
  exact ⟨h.eq_of_nhds, congrArg (fun p : ChartSpace →L[ℝ] ℝ => p v) h.fderiv_eq,
    congrArg (fun p : ChartSpace →L[ℝ] ℝ => p v) hFirstGerm.fderiv_eq⟩

set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
private theorem singular_patch_defects :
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
  ∀ hGeom : S.GeometryConditions,
  ∀ ε : ℝ, 0 < ε → ε < 1 / 16 →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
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
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let F := ASDGeometry.uniformizingMap G ν C.chart;
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let Mat := Matrix (Fin 4) (Fin 4) ℝ;
    let mi := fun (Gm : Mat) => @Inv.inv Mat Matrix.inv Gm;
    ∀ (gram : V → Mat) (lower : Fin 4 → V → ad →L[ℝ] ad) (zero : V → ad →L[ℝ] ad),
      ContDiffOn ℝ ∞ gram U → (∀ x ∈ U, Matrix.PosDef (gram x)) →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      let op := fun (A : V → Mat) (b : Fin 4 → V → ad →L[ℝ] ad) (c : V → ad →L[ℝ] ad)
          (f : V → ad) (x : V) =>
        -(∑ i : Fin 4, ∑ j : Fin 4, mi (A x) i j •
          fderiv ℝ (fun z => fderiv ℝ f z (dir j)) x (dir i)) +
          (∑ i : Fin 4, b i x (fderiv ℝ f x (dir i))) + c x (f x);
      (∀ (T : ASDAdjoint.CovariantTensor E 0) (θ : V → ad),
        CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ θ U →
        (∀ z : Off, θ z.val = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z) 0)) →
        ∀ z : Off,
          C.fiberIsometry z (((S.weight (ASDAdjoint.coverPoint ν C.chart z))⁻¹) •
              scalarNativeDeltaCore E J g Aref Dref (fun p => S.weight p • T p)
                (ASDAdjoint.coverPoint ν C.chart z) 0) = op gram lower zero θ z.val) →
      ∀ (x₀ : V), x₀ ∈ U →
      ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) (_ : Fintype Gamma),
        let same := fun (h : Gamma) (j : ℤ) =>
          (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
          (∀ v : ad, h.val.2 v = C.isotropy j v);
        (∀ h : Gamma, ∃ j : ℤ, same h j) → (∀ j : ℤ, ∃ h : Gamma, same h j) →
        (∀ (z : Off) (h : Gamma), h.val.1 z.val = z.val → h = 1) →
      ∀ Laff : V ≃L[ℝ] V,
        let coord := fun x : V => x₀ + Laff x;
        let back := fun x : V => Laff.symm (x - x₀);
        let Uhat := coord ⁻¹' U;
        let Ghat := fun z : V => (fun i j =>
          ∑ k : Fin 4, ∑ l : Fin 4, (Laff (dir i)).ofLp k * gram (coord z) k l *
            (Laff (dir j)).ofLp l : Mat);
        let bhat := fun i z => ∑ j : Fin 4, (Laff.symm (dir j)).ofLp i • lower j (coord z);
        let chat := zero ∘ coord;
        let jac := |LinearMap.det Laff.toLinearEquiv.toLinearMap|;
        let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi};
        ContDiffOn ℝ ∞ Ghat Uhat → (∀ x ∈ Uhat, Matrix.PosDef (Ghat x)) →
        (∀ i, ContDiffOn ℝ ∞ (bhat i) Uhat) → ContDiffOn ℝ ∞ chat Uhat →
        0 < jac → Measure.map coord (volume : Measure V) = ENNReal.ofReal jac⁻¹ • volume →
        (∀ f : V → ad, ContDiff ℝ ∞ f → ∀ x ∈ Uhat,
          op Ghat bhat chat (f ∘ coord) x = op gram lower zero f (coord x)) →
        ∀ Vsmall : Set V, IsOpen Vsmall → closure Vsmall ⊆ Uhat ∩ box →
        (∀ i j z, z ∈ Vsmall → |(if i = j then 1 else 0) - mi (Ghat z) i j| ≤ ε) →
        ∀ Q : Set V, IsCompact Q → Q ⊆ U → back '' Q ⊆ Vsmall →
        (∀ h : Gamma, MapsTo (h.val.1 : V → V) Q Q ∧
          MeasurePreserving (h.val.1.symm : V → V) ((volume : Measure V).restrict Q)
            ((volume : Measure V).restrict Q)) →
        ∀ (cut η : V → ℝ) (χ : P → ℝ),
          ContDiff ℝ ∞ cut → tsupport cut ⊆ Q →
          (∀ (j : ℤ) x, cut (ASDAdjoint.deckCoordinates ν j x) = cut x) →
          ContDiff ℝ ∞ η → tsupport η ⊆ interior Q →
          (∀ x ∈ tsupport cut, η =ᶠ[𝓝 x] (fun _ => 1)) →
          let Cf := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) ad;
          (∀ (k : ℕ) (a : Core k) (θ : V → Cf),
            ContDiffOn ℝ ∞ θ U →
            (∀ (z : Off) (v : Fin 0 → V),
              θ z.val v = C.fiberIsometry z
                (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
                  (fun j => ASDAdjoint.coverTangent ν C.chart z (v j)))) →
            let crop := fun x : V =>
              @ite Cf (x ∈ U) (Classical.propDecidable _) ((cut x)^2 • θ x) 0;
            actualOriginalCoverTensorDescend S hGeom s 0 crop =
              (fun p : P => (χ p)^2 • a.val.val p)) →
          ∃ (B : Y →L[ℝ] X) (CutX EX : X →L[ℝ] X) (CutY EY : Y →L[ℝ] Y),
            CutX - B.comp N0 = EX ∧ CutY - N0.comp B = EY ∧
            IsCompactOperator EX ∧ IsCompactOperator EY ∧
            (∀ (a : Core 2) (x : X), x.val = coreJet 2 a →
              ∃ v : Core 2, v.val.val = (fun p : P => (χ p)^2 • a.val.val p) ∧
                (CutX x).val = coreJet 2 v) ∧
            (∀ (a : Core 0) (y : Y), y.val = coreJet 0 a →
              ∃ v : Core 0, v.val.val = (fun p : P => (χ p)^2 • a.val.val p) ∧
                (CutY y).val = coreJet 0 v)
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
  intro E J g Aref Dref ad hGeom ε hε hεSmall hWeightSmooth
    Adj Tan AdjMap TanMap adjPreferred tanFixed hAdj hTan μ Core Native Jet coreJet
    X Y hX hY N0 hNative s C U F Off dir Mat mi gram lower zero hGram hGramPos hLower hZero
    op hOp x₀ hAt Gamma hFinGamma same hFromDeck hToDeck hFree Laff coord back Uhat
    Ghat bhat chat jac box hGhat hGhatPos hBhat hChat hJac hMap hNormalized
    Vsmall hVOpen hVSubset hEstimate Q hQ hQU hBack hQDeck
    cut η χ hCut hCutQ hCutDeck hη hηQ hNear Cf hCrop
  run_tac liftM (recordBoundary "FIXED_SINGULAR_LOCAL_INPUTS")
  let boxIoc : Set V := {x | ∀ j : Fin 4, x.ofLp j ∈ Ioc (-Real.pi) Real.pi}
  let Khat := back '' Q
  let ads : CoefficientSpace ≃ₗᵢ[ℝ] ad := (stdOrthonormalBasis ℝ ad).repr.symm
  let bnorm (j : Fin 4) (z : V) := coefficientConjugation ads (bhat j z)
  let cnorm (z : V) := coefficientConjugation ads (chat z)
  let cutN := cut ∘ coord
  let etaN := η ∘ coord
  letI : Fintype Gamma := hFinGamma
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  run_tac liftM (recordBoundary "SAME_SINGULAR_AFFINE_DEFINITIONS")
  have hCoordBack (y : V) : coord (back y) = y := by simp [coord, back]
  have hBackCoord (y : V) : back (coord y) = y := by simp [coord, back, add_comm]
  have hKhat : IsCompact Khat :=
    hQ.image (Laff.symm.continuous.comp (continuous_id.sub continuous_const))
  have hKhatEq : Khat = coord ⁻¹' Q := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change coord (back z) ∈ Q
      rwa [hCoordBack]
    · intro hy
      exact ⟨coord y, hy, hBackCoord y⟩
  have hSmallU : Vsmall ⊆ Uhat := fun y hy => (hVSubset (subset_closure hy)).1
  have hSmallBox : Vsmall ⊆ box := fun y hy => (hVSubset (subset_closure hy)).2
  have hBoxQ : Q ⊆ coord '' box := fun z hz =>
    ⟨back z, hSmallBox (hBack ⟨z, hz, rfl⟩), hCoordBack z⟩
  have hBoxIocQ : Q ⊆ coord '' boxIoc :=
    hBoxQ.trans (image_mono (fun _ hy j => ⟨(hy j).1, (hy j).2.le⟩))
  have hCoordSmooth : ContDiff ℝ ∞ coord := contDiff_const.add Laff.contDiff
  have hEtaSub : tsupport η ⊆ Q := hηQ.trans interior_subset
  have hPullSupport (f : V → ℝ) (hf : tsupport f ⊆ Q) : tsupport (f ∘ coord) ⊆ Khat := by
    rw [hKhatEq]
    exact closure_minimal (fun z hz => hf (subset_closure hz))
      (hQ.isClosed.preimage hCoordSmooth.continuous)
  run_tac liftM (recordBoundary "SAME_AFFINE_COMPACT_CELL_AND_CUTOFF_SUPPORT")
  have hBNorm j : ContDiffOn ℝ ∞ (bnorm j) Vsmall :=
    (coefficientConjugation ads).contDiff.comp_contDiffOn ((hBhat j).mono hSmallU)
  have hCNorm : ContDiffOn ℝ ∞ cnorm Vsmall :=
    (coefficientConjugation ads).contDiff.comp_contDiffOn (hChat.mono hSmallU)
  run_tac liftM (recordBoundary "SAME_SINGULAR_AFFINE_COORDINATE_AND_COMPACT_CELL")
  have hPeriodic :=
    OriginalASDSingularBodyCellHasItsTwoActualCutsAndPeriodicDefects.the_same_normalized_body_cell_has_one_inverse_and_two_exact_periodic_cuts
      ASDDomains.coefficientDimension Vsmall hVOpen hSmallBox Ghat bnorm cnorm
      (hGhat.mono hSmallU) (fun z hz => hGhatPos z (hSmallU hz))
      hBNorm hCNorm ε hε hεSmall hEstimate Khat hKhat hBack cutN etaN
      (hCut.comp hCoordSmooth) (hPullSupport cut hCutQ)
      (hη.comp hCoordSmooth) (hPullSupport η hEtaSub)
  obtain ⟨_, plateau, _, _, _, _, hPlateau, a, b, c, _, _, _, _, _, _, hCoeffs, hPeriodicFormula,
    Au, Bu, _, Cu, _, _, hAu, hBu, _, hCu, _, J0, D, T, _, _, _, hJ, hD, hT,
    _, hJCompact, hDCompact, Inv, _, hKL, _, hCutSlots⟩ := hPeriodic
  obtain ⟨per, Mcut, Scut, _, M1, M2, hPer, hPerPeriodic, _, hGerm,
    hM, hM1, hM2, hS0, hS1, hS2, _, _, _, hER⟩ := hCutSlots false
  have hPhysicalCoeffs (y : V) (hy : coord y ∈ Q) :
      (∀ i j, a i j y = (if i = j then 1 else 0) - mi (Ghat y) i j) ∧
      (∀ i v, b i y v = ads.symm (bhat i y (ads v))) ∧
      (∀ v, c y v = ads.symm (zero (coord y) (ads v))) := by
    have hk : y ∈ Khat := by rw [hKhatEq]; exact hy
    have hb := hSmallBox (hBack hk)
    have hc : y ∈ {z : V | ∀ j : Fin 4, z.ofLp j ∈ Icc (-Real.pi) Real.pi} :=
      fun j => ⟨(hb j).1.le, (hb j).2.le⟩
    have hp : plateau y = 1 := by
      change y ∈ {z : V | plateau z = 1}
      exact interior_subset (hPlateau hk)
    obtain ⟨ha, hb, hc⟩ := hCoeffs y hc
    refine ⟨fun i j => ?_, fun i v => ?_, fun v => ?_⟩
    · simpa only [hp, one_mul] using ha i j
    · rw [hb i, hp, one_smul]
      exact coefficient_conjugation_apply ads (bhat i y) v
    · rw [hc, hp, one_smul]
      exact coefficient_conjugation_apply ads (chat y) v
  run_tac liftM (recordBoundary "SAME_B1270_PERIODIC_FOURIER_JETS_AND_ONE_INVERSE")

  have hDeckU (h : Gamma) : MapsTo (h.val.1 : V → V) U U := by
    obtain ⟨j, hj, _⟩ := hFromDeck h
    intro z hz
    rw [hj]
    exact C.deck_source j z hz
  have hGramSupport :=
    OriginalASDSelectedSingularCoefficientsHaveTheirExactReadAndDeckLaw.the_same_selected_singular_coefficients_have_the_actual_native_evaluation_and_deck_law
      S hGeom hWeightSmooth s gram lower zero hGram hGramPos hLower hZero hOp
  obtain ⟨hDeckOp, hEvalSetup⟩ := hGramSupport
  obtain ⟨Eval, hEval, hNativeEval⟩ := hEvalSetup Q hQ hQU
  have hOpDeck := @hDeckOp Gamma hFinGamma hDeckU hFromDeck hToDeck hFree
  have hCov (f : V → ad) (hf : ContDiff ℝ ∞ f) := (hOpDeck f hf).2.2
  have hOffNonempty : (Off : Set V).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hx : x₀ ∈ closure (Off : Set V) :=
      actual_full_source_subset_closure_off_axis ν C.chart hAt
    simp [h] at hx
  let q₀ : P := ASDAdjoint.coverPoint ν C.chart ⟨hOffNonempty.choose, hOffNonempty.choose_spec⟩
  obtain ⟨_, _, readY, _, hReadY, _⟩ :=
    OriginalASDNativeScalarTargetHasItsActualLocalInvariantCoverRead.same_native_zero_target_has_its_literal_local_deck_invariant_L2_read
      S hGeom s q₀ Q hQ hQU Y hY
  have hSource :=
    OriginalASDActualBodyEntranceAndReturnHaveTheSameLeftDefect.the_same_original_body_inverse_uses_the_actual_ingress_and_left_compact_defect
      S hGeom hAdj hTan s q₀ Q hQ hQU X hX
  obtain ⟨read, hRead, hLeftSetup⟩ := hSource
  have hInter : readY.comp N0 = Eval.comp read :=
    hNativeEval X Y hX hY read readY N0
      (fun a x hx θ hθ => hRead a x hx θ hθ.1 hθ.2)
      (fun a y hy θ hθ => hReadY a y hy θ hθ.1 hθ.2) hNative
  have hLeftAffine := hLeftSetup ads x₀ Laff hJac hMap hBoxQ
  have hLeftDeck := @hLeftAffine Gamma hFinGamma hQDeck hToDeck hFromDeck
  obtain ⟨Rnat, hRnat, In, _, CutX, hCutX, hCutXCore, hLeft⟩ :=
    hLeftDeck cut hCut hCutQ hCutDeck J0 D T hJ hD hT
  run_tac liftM (recordBoundary "SAME_B1216_READ_RETURN_AND_B1272_LITERAL_NATIVE_EVAL")
  obtain ⟨_, _, hLeftComparison⟩ :=
    hLeft Y hY readY N0 Eval hInter gram lower zero (fun z hz => hGramPos z (hQU hz))
      hEval η hη hEtaSub hNear hJCompact hDCompact
  obtain ⟨IY, Wdef, hIY, hGraph, hWdef, _⟩ :=
    hLeftComparison a b c hPhysicalCoeffs Au Bu Cu Mcut hAu hBu hCu hM
  let Tor := UnitAddTorus (Fin 4)
  let muT := (volume : Measure Tor)
  let H := Lp CoefficientSpace 2 muT
  let physRead (z : Tor) : V := WithLp.toLp 2 ((2 * Real.pi) •
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
  let closedBox : Set V := {z | ∀ j : Fin 4, z.ofLp j ∈ Icc (-Real.pi) Real.pi}
  have hAtRead (z : Tor) : per =ᶠ[𝓝 (physRead z)] cutN :=
    hGerm (physRead z) (physical_read_in_closed_box z)
  have hMper (f : H) : (fun z : Tor => Mcut f z) =ᵐ[muT] fun z => per (physRead z) • f z := by
    filter_upwards [hM f] with z hz
    rw [hz, (hAtRead z).eq_of_nhds]
    simp only [Bool.false_eq_true, ite_false, physRead]
  have hM1per (f : H) (i : Fin 4) :
      (fun z : Tor => M1 i f z) =ᵐ[muT]
        fun z => fderiv ℝ per (physRead z) (dir i) • f z := by
    filter_upwards [hM1 f i] with z hz
    rw [hz, (same_cutoff_germ_jets (hAtRead z) (dir i) (dir i)).2.1]
    simp only [Bool.false_eq_true, ite_false, physRead, dir]
  have hM2per (f : H) (i j : Fin 4) :
      (fun z : Tor => M2 i j f z) =ᵐ[muT]
        fun z => fderiv ℝ (fun y => fderiv ℝ per y (dir j)) (physRead z) (dir i) • f z := by
    filter_upwards [hM2 f i j] with z hz
    rw [hz, (same_cutoff_germ_jets (hAtRead z) (dir i) (dir j)).2.2]
    simp only [Bool.false_eq_true, ite_false, physRead, dir]
  have hGermQ (x : V) (hx : coord x ∈ Q) : per =ᶠ[𝓝 x] cutN := by
    have hk : x ∈ Khat := by rw [hKhatEq]; exact hx
    have hb := hSmallBox (hBack hk)
    exact hGerm x (show x ∈ closedBox from fun k => ⟨(hb k).1.le, (hb k).2.le⟩)
  let Pcover (f : V → ad) (x : V) :=
    -(∑ i : Fin 4, ∑ j : Fin 4, mi (gram x) i j •
      fderiv ℝ (fun y => fderiv ℝ f y (dir j)) x (dir i)) +
      (∑ i : Fin 4, lower i x (fderiv ℝ f x (dir i))) + zero x (f x)
  let PperReal (f : V → CoefficientSpace) (x : V) :=
    -(∑ i : Fin 4, fderiv ℝ (fun y => fderiv ℝ f y (dir i)) x (dir i)) +
    (∑ i : Fin 4, ∑ j : Fin 4, a i j x • fderiv ℝ (fun y => fderiv ℝ f y (dir j)) x (dir i)) +
    (∑ i : Fin 4, b i x (fderiv ℝ f x (dir i))) + c x (f x)
  have hNorm (θ : V → ad) (hθ : ContDiff ℝ ∞ θ) (x : V) (hx : coord x ∈ Q) :
      ads (PperReal (ads.symm ∘ θ ∘ coord) x) = Pcover θ (coord x) := by
    let f := θ ∘ coord
    let fC := ads.symm ∘ f
    have hf : ContDiff ℝ ∞ f := hθ.comp hCoordSmooth
    have hk : x ∈ Khat := by rw [hKhatEq]; exact hx
    have hRead₁ (j : Fin 4) : fderiv ℝ fC x (dir j) = ads.symm (fderiv ℝ f x (dir j)) :=
      derivative_coefficient_read ads (hf.differentiable (by simp)) x (dir j)
    have hRead₂ (i j : Fin 4) :
        fderiv ℝ (fun y => fderiv ℝ fC y (dir j)) x (dir i) =
          ads.symm (fderiv ℝ (fun y => fderiv ℝ f y (dir j)) x (dir i)) :=
      second_derivative_coefficient_read ads hf x (dir i) (dir j)
    let Pnorm (v : V → CoefficientSpace) (z : V) :=
      -(∑ i : Fin 4, ∑ j : Fin 4, mi (Ghat z) i j •
        fderiv ℝ (fun y => fderiv ℝ v y (dir j)) z (dir i)) +
        (∑ i : Fin 4, bnorm i z (fderiv ℝ v z (dir i))) + cnorm z (v z)
    have hSamePeriodic : PperReal fC x = Pnorm fC x := hPeriodicFormula fC x hk
    have hRead₀ : ads (fC x) = f x := ads.apply_symm_apply _
    have hReadNormalized : ads (Pnorm fC x) = op Ghat bhat chat f x := by
      simp only [Pnorm, op, hRead₂, hRead₁, bnorm, cnorm, coefficient_conjugation_apply,
        map_add, map_neg, map_sum, map_smul, ads.apply_symm_apply, hRead₀]
    exact (congrArg (fun v : CoefficientSpace => ads v) hSamePeriodic).trans
      (hReadNormalized.trans (hNormalized θ hθ x (hQU hx)))
  run_tac liftM (recordBoundary "SAME_PHYSICAL_AFFINE_AND_PERIODIC_OPERATOR_IN_COEFFICIENT_BASIS")
  have hRightGeometry :=
    OriginalASDNativeOperatorOfTheSamePeriodicReturnIsItsDeckAveragedValue.same_native_operator_after_the_literal_periodic_return_is_its_deck_averaged_cut_value
      S hGeom hAdj hTan s q₀ Q hQ hQU
  have hRightSource := hRightGeometry X hX read hRead
  have hRightAffine := hRightSource ads x₀ Laff hJac hMap hBoxIocQ
  have hRightDeck := @hRightAffine Gamma hFinGamma hQDeck hToDeck
  have hRightReturn := hRightDeck cut hCut hCutQ J0 D T hJ hD hT Rnat
    (fun f => ⟨(hRnat f).1, (hRnat f).2.1, (hRnat f).2.2.1⟩)
  have hRightNative := hRightReturn Y hY readY N0 Eval hInter gram lower zero hEval hCov
  have hRightPeriodic := hRightNative a b c hNorm Au Bu Cu hAu hBu hCu
  have hRightOperator := hRightPeriodic per hPer hPerPeriodic hGermQ Mcut M1 M2 Scut
    hMper hM1per hM2per hS0 hS1 hS2
  run_tac liftM (recordBoundary "SAME_B1190_RIGHT_OPERATOR_FROM_NATIVE_RETURN")

  let covered : Set P := Subtype.val ⁻¹' (F '' Q)
  have hF : ContinuousOn F U :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hz => hz)
  have hCovered : IsClosed covered :=
    (hQ.image_of_continuousOn (hF.mono hQU)).isClosed.preimage continuous_subtype_val
  have hNativeSupports :=
    (OriginalASDNativeScalarOperatorPreservesTheActualPhysicalSupport.same_normalized_native_scalar_operator_preserves_support_of_the_actual_closed_core_limit
      S covered hCovered).2 X Y hX hY N0 hNative
  have hSupport (f : H) :
      (fun p : P => (N0 (Rnat f)).val 0 p) =ᵐ[μ.restrict coveredᶜ] 0 := by
    obtain ⟨aa, hSupp, hLim⟩ := (hRnat f).2.2.2
    exact hNativeSupports (Rnat f) aa hSupp hLim
  have hAssemblyGeometry :=
    OriginalASDNativeBodyDefectsUseTheActualScalarTargetReadAndReturn.same_original_native_body_defects_use_the_constructed_target_read_and_return
      S hGeom hAdj hTan s Q hQ hQU
  obtain ⟨_, otherRead, _, _, hOtherCore, hAssembly⟩ := hAssemblyGeometry Y hY
  have hSameRead : otherRead = readY := by
    refine equal_reads_on_jet_closure Y (coreJet 0) hY otherRead readY ?_
    intro a y hy
    obtain ⟨θ, hTheta, hValue, _⟩ := a.property s
    exact Lp.ext ((hOtherCore a y hy θ ⟨hTheta, hValue⟩).trans
      (hReadY a y hy θ hTheta hValue).symm)
  rw [hSameRead] at hAssembly
  have hEtaOne : Set.EqOn η (fun _ => 1) (tsupport cut) :=
    fun z hz => (hNear z hz).eq_of_nhds
  have hAssemblyDeck :=
    @hAssembly Gamma hFinGamma (fun h => (hQDeck h).1) (fun h => (hQDeck h).2)
      hToDeck hFromDeck cut η hCut hCutQ hCutDeck hη hEtaSub hEtaOne
  obtain ⟨_, _, _, _, _, _, hBoth⟩ := hAssemblyDeck
  have hBothDomain := hBoth X hX ads x₀ Laff hJac hMap hBoxIocQ Rnat N0 IY hIY hSupport
  have hBothCoeffs := hBothDomain J0 D T a b c Au Bu Cu hAu hBu hCu
  obtain ⟨CutY, EY, hDefX, hCompactX, hDefY, hCompactY, _, hCutYCore⟩ :=
    hBothCoeffs Mcut Scut Inv M1 M2 hM hM1 hM2 hS0 hS1 hS2 hRightOperator hER
      In CutX Wdef hCutX (fun a x hx θ hθ => hCutXCore a x hx θ hθ.1 hθ.2) hGraph hWdef hKL
  run_tac liftM (recordBoundary "ONE_ACTUAL_INVERSE_BOTH_COMPACT_NATIVE_DEFECTS")
  refine ⟨Rnat.comp (Inv.comp (Mcut.comp IY)), CutX, _, CutY, EY,
    hDefX, hDefY, hCompactX, hCompactY, ?_, ?_⟩
  · intro a x hx
    obtain ⟨θ, hθ, hθValue, _⟩ := a.property s
    obtain ⟨aCut, haCut, hReadCut⟩ := hCutXCore a x hx θ hθ hθValue
    exact ⟨aCut, haCut.trans (hCrop 2 a θ hθ hθValue), hReadCut⟩
  · intro a y hy
    obtain ⟨θ, hθ, hθValue, _⟩ := a.property s
    obtain ⟨aCut, haCut, hReadCut⟩ := hCutYCore a y hy θ ⟨hθ, hθValue⟩
    exact ⟨aCut, haCut.trans (hCrop 0 a θ hθ hθValue), hReadCut⟩
run_cmd recordBoundary "EXACT_SINGULAR_DEFECT_HELPER_CHECKED"


local elab "apply_exact_singular_defects" : tactic =>
  Lean.Elab.Tactic.closeMainGoalUsing `applyExactSingularDefects fun goal _ => do
    let names := #[`K, `disk, `ν, `omega, `S, `hGeom, `ε, `hε, `hεSmall, `hWeightSmooth,
      `hAdj, `hTan, `X, `Y, `hX, `hY, `N0, `hNative,
      `s, `gram, `lower, `zero, `hGram, `hGramPos, `hLower, `hZero, `hOp,
      `x₀, `hAt, `Gamma, `hFinGamma, `hFromDeck, `hToDeck, `hFree, `Laff,
      `hGhat, `hGhatPos, `hBhat, `hChat, `hJac, `hMap, `hNormalized,
      `Vsmall, `hVOpen, `hVSubset, `hEstimate, `Q, `hQ, `hQU, `hBack, `hQDeck,
      `cut, `η, `χ, `hCut, `hCutQ, `hCutDeck, `hη, `hηQ, `hNear, `hCropEq]
    let args ← names.mapM fun name => do
      return Lean.mkFVar (← Lean.Meta.getLocalDeclFromUserName name).fvarId
    let singular := Lean.mkConst ``singular_patch_defects [Lean.Level.param `u]
    let proof := Lean.mkAppN singular args
    liftM (recordBoundary "SINGULAR_BODY_PROOF_APPLICATION_ASSEMBLED")
    let proofType ← Lean.Meta.inferType proof
    let now ← liftM IO.getNumHeartbeats
    let exactType ← withTheReader Lean.Core.Context
      (fun ctx => { ctx with initHeartbeats := now, maxHeartbeats := 50000000 })
      (Lean.Meta.withReducible (Lean.Meta.isDefEq proofType goal))
    unless exactType do
      throwError "The singular-patch theorem does not prove the exact selected B1275 slot"
    liftM (recordBoundary "SINGULAR_BODY_PROOF_APPLICATION_MATCHES_EXACT_SLOT")
    pure proof

set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_finite_body_atlas_has_both_actual_native_defects_at_every_slot :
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
  ∀ hGeom : S.GeometryConditions,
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
                              (∀ x ∈ tsupport cut, η =ᶠ[𝓝 x] (fun _ => 1)) ∧
                              (∀ p : P, p.val ∉ F '' U → χ i p = 0) ∧
                              let Cf := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) ad;
                              (∀ (k : ℕ) (a : Core k) (θ : V → Cf),
                                ContDiffOn ℝ ∞ θ U →
                                (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
                                    (v : Fin 0 → V),
                                  θ z.val v = C.fiberIsometry z
                                    (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
                                      (fun j => ASDAdjoint.coverTangent ν C.chart z (v j)))) →
                                let crop := fun x : V =>
                                  @ite Cf (x ∈ U) (Classical.propDecidable _) ((cut x)^2 • θ x) 0;
                                ContDiff ℝ ∞ crop ∧ HasCompactSupport crop ∧ tsupport crop ⊆ Q ∧
                                (∀ (j : ℤ) (x : V) (v : Fin 0 → V),
                                  crop (ASDAdjoint.deckCoordinates ν j x)
                                    (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) x (v o)) =
                                  C.isotropy j (crop x v)) ∧
                                actualOriginalCoverTensorDescend S hGeom s 0 crop =
                                  (fun p : P => (χ i p)^2 • a.val.val p)) ∧
                              ∃ (B : Y →L[ℝ] X) (CutX EX : X →L[ℝ] X)
                                (CutY EY : Y →L[ℝ] Y),
                                CutX - B.comp N0 = EX ∧ CutY - N0.comp B = EY ∧
                                IsCompactOperator EX ∧ IsCompactOperator EY ∧
                                (∀ (s : Core 2) (x : X), x.val = coreJet 2 s →
                                  ∃ v : Core 2,
                                    v.val.val = (fun p : P => (χ i p)^2 • s.val.val p) ∧
                                    (CutX x).val = coreJet 2 v) ∧
                                (∀ (s : Core 0) (y : Y), y.val = coreJet 0 s →
                                  ∃ v : Core 0,
                                    v.val.val = (fun p : P => (χ i p)^2 • s.val.val p) ∧
                                    (CutY y).val = coreJet 0 v)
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
    OriginalASDSelectedSingularCoresHaveTheSamePhysicalSquareCutoff.the_same_finite_atlas_singular_cutoff_square_is_the_original_physical_core_multiplier
      S hGeom reducible hRegular ε hε hεSmall W hW hAdj hTan X Y hX hY N0 hNative
  obtain ⟨Ureg, hActual, hEndConditions, hWeightSmooth, hWeightBounds, weightLift, hWeightLift, hAngles⟩ := atlas
  obtain ⟨hSin, hCos, hSinBounds, hCosBounds, hLow, hHigh, hSinSupport, hDerivSupport, hDerivCompact,
    endWeight, bodyWeight, hWeights⟩ := hAngles
  obtain ⟨hEndSmooth, hBodySmooth, hBodyCompact, hEndBounds, hBodyBounds, hEndValues, hOutsideEnds,
    hWeightSquares, hBodySupport, hEndSupport, hAxisJets, hFinite⟩ := hWeights
  obtain ⟨n, center, plates, bumps, wides, sites, smallQs, seeds, hCover, hAtoms,
    hChiSmooth, hChiSupport, hSquares, hAllLifts, hAxisCuts⟩ := hFinite
  run_tac liftM (recordBoundary "SAME_B1274_ATLAS_AND_ORDINARY_DEFECTS")
  refine ⟨Ureg, hActual, hEndConditions, hWeightSmooth, hWeightBounds, weightLift, hWeightLift,
    ?_⟩
  run_tac liftM (recordBoundary "SAME_WEIGHT_LIFTS_ATTACHED")
  refine ⟨hSin, hCos, hSinBounds, hCosBounds, hLow, hHigh, hSinSupport, hDerivSupport, hDerivCompact,
    endWeight, bodyWeight, hEndSmooth, hBodySmooth, hBodyCompact, hEndBounds, hBodyBounds,
    hEndValues, hOutsideEnds, hWeightSquares, hBodySupport, hEndSupport, hAxisJets, ?_⟩
  run_tac liftM (recordBoundary "SAME_END_BODY_PARTITION_ATTACHED")
  refine ⟨n, center, plates, bumps, wides, sites, smallQs, seeds, hCover, ?_⟩
  refine ⟨?_, hChiSmooth, hChiSupport, hSquares, hAllLifts, hAxisCuts⟩
  run_tac liftM (recordBoundary "EXACT_OUTER_ATLAS_WITNESS_REATTACHED")
  intro i
  obtain ⟨hiBody, hiPlate, hBranch⟩ := hAtoms i
  refine ⟨hiBody, hiPlate, ?_⟩
  run_tac liftM (recordBoundary "ATLAS_SLOT_MEMBERSHIP_ATTACHED")
  refine Or.imp ?_ id hBranch
  intro hAxis
  run_tac liftM (recordBoundary "SAME_SINGULAR_BRANCH_SELECTED")
  obtain ⟨s, hSite, hCenter, w, hwSmooth, hwPos, hwRead, hwLift, hScalarData⟩ := hAxis
  obtain ⟨gc, connection, hConnection, hMetric, hGram, hGramPos, hLower, hZero, hOp,
    hAt, hNormal, hBase, hDeckData⟩ := hScalarData
  run_tac liftM (recordBoundary "SINGULAR_SCALAR_DATA_UNPACKED")
  obtain ⟨Gamma, hFinGamma, hFromDeck, hToDeck, hFree, Laff, hUhat, hUhatZero, hUnit,
    hGhat, hGhatPos, hBhat, hChat, hJac, hMap, hNormalized, hSmallData⟩ := hDeckData
  run_tac liftM (recordBoundary "SINGULAR_DECK_NORMALIZATION_UNPACKED")
  obtain ⟨Vsmall, hVOpen, hVZero, hVCompact, hVSubset, hEstimate, r, R, hr, hrR,
    hQ, hQU, hBack, hQDeck, χ₀, η, hPlateEq, hWide, hSmallEq, hSeed, hχ₀, hη,
    hRange, hBallPlateau, hPlateauη, hηQ, hχ₀Q, hCutoffDeck, hCompactImage, hOpenPlate,
    hAtPlate, hContΦ, hNonnegΦ, hSupportΦ, hSmoothΦ, hΦPlateau, hΦRead, hUniformLifts,
    hCutData⟩ := hSmallData
  run_tac liftM (recordBoundary "ACTUAL_SINGULAR_GEOMETRY_UNPACKED")
  obtain ⟨cut, hLift, hCut, hCutSmall, hCutQ, hCutDeck, hNear, hChiOutside, hCrop⟩ := hCutData
  refine ⟨s, hSite, hCenter, w, hwSmooth, hwPos, hwRead, hwLift, gc, connection, hConnection, hMetric,
    hGram, hGramPos, hLower, hZero, hOp, hAt, hNormal, hBase, ?_⟩
  run_tac liftM (recordBoundary "SAME_SINGULAR_SCALAR_OPERATOR_ATTACHED")
  refine ⟨Gamma, hFinGamma, hFromDeck, hToDeck, hFree, Laff, hUhat, hUhatZero, hUnit,
    hGhat, hGhatPos, hBhat, hChat, hJac, hMap, hNormalized, ?_⟩
  run_tac liftM (recordBoundary "SAME_DECK_AND_NORMALIZATION_ATTACHED")
  refine ⟨Vsmall, hVOpen, hVZero, hVCompact, hVSubset, hEstimate, r, R, hr, hrR,
    hQ, hQU, hBack, hQDeck, χ₀, η, hPlateEq, hWide, hSmallEq, hSeed, hχ₀, hη,
    hRange, hBallPlateau, hPlateauη, hηQ, hχ₀Q, hCutoffDeck, hCompactImage, hOpenPlate,
    hAtPlate, hContΦ, hNonnegΦ, hSupportΦ, hSmoothΦ, hΦPlateau, hΦRead, hUniformLifts, ?_⟩
  run_tac liftM (recordBoundary "SAME_NORMALIZED_SMALL_REGION_ATTACHED")
  refine ⟨cut, hLift, hCut, hCutSmall, hCutQ, hCutDeck, hNear, hChiOutside, ?_⟩
  run_tac liftM (recordBoundary "SAME_ORIGINAL_CUTOFF_ATTACHED")
  refine And.intro ?_ ?_
  · intro k a θ hθ hθValue
    exact hCrop k a θ hθ hθValue
  run_tac liftM (recordBoundary "SAME_ORIGINAL_CROP_LAW_ATTACHED")
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s)
  let Q := Metric.closedBall x₀ R
  let dir (j : Fin 4) : V := EuclideanSpace.single j 1
  let Mat := Matrix (Fin 4) (Fin 4) ℝ
  let mi (A : Mat) : Mat := @Inv.inv Mat Matrix.inv A
  let gram (x : V) : Mat := fun j k =>
    gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir k))
  let Γ (j k l : Fin 4) (x : V) :=
    (originalCoverChristoffelLinear gc x (dir j) (dir k)).ofLp l
  let I := ContinuousLinearMap.id ℝ ad
  let Bφ (j : Fin 4) (x : V) :=
    connection x (dir j) + ((w x)⁻¹ * fderiv ℝ w x (dir j)) • I
  let lower (k : Fin 4) (x : V) :=
    (-∑ i : Fin 4, ∑ j : Fin 4, mi (gram x) i j •
      (((if j = k then Bφ i x else 0) + (if i = k then Bφ j x else 0)) -
        Γ i j k x • I) : ad →L[ℝ] ad)
  let zero (x : V) :=
    (-∑ i : Fin 4, ∑ j : Fin 4, mi (gram x) i j •
      (fderiv ℝ (Bφ j) x (dir i) + (Bφ i x).comp (Bφ j x) -
        ∑ k : Fin 4, Γ i j k x • Bφ k x) : ad →L[ℝ] ad)
  let χ (q : P) := bodyWeight q.val * bumps i q.val /
    Real.sqrt (∑ j : Fin n, (bumps j q.val)^2)
  have hCropEq (k : ℕ) (a : Core k) (θ : V → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) ad)
      hθ hθValue := (hCrop k a θ hθ hθValue).2.2.2.2
  run_tac liftM (recordBoundary "SAME_CROP_EQUALITY_PROJECTED")
  apply_exact_singular_defects
  run_tac liftM (recordBoundary "EXACT_PHYSICAL_SQUARES_OF_BOTH_ORIGINAL_CORES")

run_cmd recordBoundary "DECLARATION_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameFiniteBodyAtlasHasItsActualSingularAndOrdinaryDefects
