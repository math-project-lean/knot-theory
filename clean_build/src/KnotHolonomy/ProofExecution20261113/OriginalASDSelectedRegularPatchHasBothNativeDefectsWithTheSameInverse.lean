import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedRegularCellHasTheSamePeriodicInverseAndCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularPeriodicEntranceAndReturnGiveItsActualPhysicalCutoffSquare
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularCompactJetReturnPreservesItsExactReadAndOperatorSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularNativeScalarOperatorIsItsActualChartJetEvaluation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularNativeZeroTargetReadsAndReturnsItsActualCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularPeriodicCutoffOperatorEqualsItsExactPhysicalJetEvaluation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularActualPeriodicEntranceHasItsLeftCompactDefect
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularActualPeriodicReturnHasItsRightCompactDefect
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularRankZeroReturnIsTheSamePhysicalSquareOnItsCore

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSelectedRegularPatchHasBothNativeDefectsWithTheSameInverse

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1261:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_01714541c268_B1261_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev V4 := Model 4
private abbrev axis (i : Fin 4) : V4 := EuclideanSpace.single i (1 : ℝ)
private abbrev openCell : Set V4 := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi}
private abbrev closedCell : Set V4 := {x | ∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi}

private def affineHomeo (x0 : V4) (L : V4 ≃L[ℝ] V4) : V4 ≃ₜ V4 where
  toFun := fun y => x0 + L y
  invFun := fun x => L.symm (x - x0)
  left_inv := fun y => by simp
  right_inv := fun x => by
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    abel
  continuous_toFun := continuous_const.add L.continuous
  continuous_invFun := L.symm.continuous.comp (continuous_id.sub continuous_const)

private theorem dcomp (x0 : V4) (L : V4 ≃L[ℝ] V4) {f : V4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (x w : V4) :
    fderiv ℝ (f ∘ affineHomeo x0 L) x w =
      fderiv ℝ f (affineHomeo x0 L x) (L w) := by
  have hL : HasFDerivAt (affineHomeo x0 L) L.toContinuousLinearMap x :=
    L.toContinuousLinearMap.hasFDerivAt.const_add x0
  rw [((hf.differentiable (by simp) _).hasFDerivAt.comp x hL).fderiv]
  rfl

private theorem derivative_smooth {f : V4 → ℝ} (hf : ContDiff ℝ ∞ f) (w : V4) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x w) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem ddcomp (x0 : V4) (L : V4 ≃L[ℝ] V4) {f : V4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (x u v : V4) :
    fderiv ℝ (fun y => fderiv ℝ (f ∘ affineHomeo x0 L) y v) x u =
      fderiv ℝ (fun y => fderiv ℝ f y (L v)) (affineHomeo x0 L x) (L u) := by
  have hfun : (fun y => fderiv ℝ (f ∘ affineHomeo x0 L) y v) =
      (fun y => fderiv ℝ f y (L v)) ∘ affineHomeo x0 L := funext fun y => dcomp x0 L hf y v
  rw [hfun, dcomp x0 L (derivative_smooth hf (L v))]

private theorem open_cell_isOpen : IsOpen openCell := by
  have he : openCell = ⋂ i : Fin 4, (fun x : V4 => x.ofLp i) ⁻¹' Ioo (-Real.pi) Real.pi := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iInter.mpr fun i => hx i
    · intro hx i
      exact (Set.mem_iInter.mp hx) i
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private theorem open_cell_closure : closure openCell = closedCell := by
  let h := PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)
  have hOpen : openCell = h ⁻¹' (univ.pi (fun _ : Fin 4 => Ioo (-Real.pi) Real.pi)) := by
    ext x
    exact ⟨fun hx i _ => hx i, fun hx i => hx i (Set.mem_univ i)⟩
  have hClosed : closedCell = h ⁻¹' (univ.pi (fun _ : Fin 4 => Icc (-Real.pi) Real.pi)) := by
    ext x
    exact ⟨fun hx i _ => hx i, fun hx i => hx i (Set.mem_univ i)⟩
  rw [hOpen, hClosed, ← h.preimage_closure, closure_pi_set]
  have hπ : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  simp only [closure_Ioo hπ.ne]

private theorem periodized_cell_derivatives {f g : V4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (he : EqOn f g closedCell) :
    (∀ i : Fin 4, EqOn (fun x => fderiv ℝ f x (axis i)) (fun x => fderiv ℝ g x (axis i)) closedCell) ∧
      ∀ i j : Fin 4, EqOn (fun x => fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i))
        (fun x => fderiv ℝ (fun y => fderiv ℝ g y (axis j)) x (axis i)) closedCell := by
  have hgerm (x : V4) (hx : x ∈ openCell) : f =ᶠ[𝓝 x] g := by
    have hnear : ∀ᶠ y in 𝓝 x, y ∈ openCell := open_cell_isOpen.mem_nhds hx
    exact hnear.mono fun y hy => he (fun i => ⟨(hy i).1.le, (hy i).2.le⟩)
  rw [← open_cell_closure]
  constructor
  · intro i
    have hd : EqOn (fun x => fderiv ℝ f x (axis i)) (fun x => fderiv ℝ g x (axis i)) openCell :=
      fun x hx => congrArg (fun A : V4 →L[ℝ] ℝ => A (axis i)) (hgerm x hx).fderiv_eq
    exact hd.closure (derivative_smooth hf _).continuous (derivative_smooth hg _).continuous
  · intro i j
    have hd : EqOn (fun x => fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i))
        (fun x => fderiv ℝ (fun y => fderiv ℝ g y (axis j)) x (axis i)) openCell := by
      intro x hx
      have hFirst : (fun y => fderiv ℝ f y (axis j)) =ᶠ[𝓝 x] (fun y => fderiv ℝ g y (axis j)) :=
        ((hgerm x hx).fderiv (𝕜 := ℝ)).fun_comp (fun A : V4 →L[ℝ] ℝ => A (axis j))
      exact congrArg (fun A : V4 →L[ℝ] ℝ => A (axis i)) hFirst.fderiv_eq
    exact hd.closure (derivative_smooth (derivative_smooth hf _) _).continuous
      (derivative_smooth (derivative_smooth hg _) _).continuous

private theorem physical_read_in_cell (z : UnitAddTorus (Fin 4)) :
    (WithLp.toLp 2 ((2 * Real.pi) •
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : V4) ∈ closedCell := by
  let w := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z
  intro i
  have hi := w.property i
  change -(1/2 : ℝ) < w.val i ∧ w.val i ≤ -(1/2 : ℝ) + 1 at hi
  change -Real.pi ≤ (2 * Real.pi) * w.val i ∧ (2 * Real.pi) * w.val i ≤ Real.pi
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hi.1.le hπ]
  · nlinarith [mul_le_mul_of_nonneg_left hi.2 hπ]

run_cmd recordBoundary "AFFINE_TARGET_DERIVATIVES_AND_CLOSED_CELL_JETS"

set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_selected_regular_patch_has_its_actual_native_two_sided_parametrix :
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
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  (∀ p : P, 0 < S.weight p) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  ∀ a : P,
    let V := Model 4;
    let I := fun k : ℕ => TensorHSReadout.Index 4 ASDDomains.coefficientDimension k;
    let W := fun k : ℕ => EuclideanSpace ℝ (I k);
    let c := extChartAt (𝓡 4) a;
    let trv := trivializationAt ad (ASDAdjoint.Fiber E) a;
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
    let Mat := Matrix (Fin 4) (Fin 4) ℝ;
    let mi := fun (M : Mat) => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv M;
    let gram := fun y : V => (CovariantSobolev.chartMetric g a y : Mat);
    let bin := fun (M : Mat) (v w : V) => ∑ i : Fin 4, ∑ j : Fin 4, v.ofLp i * M i j * w.ofLp j;
    (∀ y ∈ U, Matrix.PosDef (gram y) ∧ K y = mi (gram y)) →
    ∀ (lower : Fin 4 → V → W 0 →L[ℝ] W 0) (zero : V → W 0 →L[ℝ] W 0),
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      let Phys := fun (f : V → W 0) (z : V) =>
        -(∑ i : Fin 4, ∑ j : Fin 4, K z i j •
          fderiv ℝ (fun x => fderiv ℝ f x (d j)) z (d i)) +
        (∑ i : Fin 4, lower i z (fderiv ℝ f z (d i))) + zero z (f z);
      (∀ (f : V → W 0), ContDiffOn ℝ ∞ f U → ∀ z ∈ U, N f z = Phys f z) →
    ∀ (Laff : V ≃L[ℝ] V),
      let coord := fun x : V => c a + Laff x;
      let jac := |LinearMap.det Laff.toLinearEquiv.toLinearMap|;
      0 < jac → Measure.map coord (volume : Measure V) = ENNReal.ofReal jac⁻¹ • volume →
      let Gcov := fun x : V => (fun i j => bin (gram (coord x)) (Laff (d i)) (Laff (d j)) : Mat);
      let Bhat := fun (i : Fin 4) (x : V) => ∑ j : Fin 4, (Laff.symm (d j)).ofLp i • lower j (coord x);
      let Chat := zero ∘ coord;
      let openBox : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi};
      let closedBox : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi};
      let Hat := fun (f : V → W 0) (x : V) =>
        -(∑ i : Fin 4, ∑ j : Fin 4, mi (Gcov x) i j • fderiv ℝ
          (fun y => fderiv ℝ f y (d j)) x (d i)) +
        (∑ i : Fin 4, Bhat i x (fderiv ℝ f x (d i))) + Chat x (f x);
      ∀ (Vsmall : Set V), IsOpen Vsmall → Vsmall ⊆ (coord ⁻¹' U) ∩ openBox →
        ContDiffOn ℝ ∞ Gcov Vsmall → (∀ x ∈ Vsmall, Matrix.PosDef (Gcov x)) →
        (∀ i, ContDiffOn ℝ ∞ (Bhat i) Vsmall) → ContDiffOn ℝ ∞ Chat Vsmall →
        (∀ (f : V → W 0), ContDiffOn ℝ ∞ f U → ∀ x ∈ Vsmall, Hat (f ∘ coord) x = N f (coord x)) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 16 →
        (∀ i j x, x ∈ Vsmall → |(if i = j then 1 else 0) - mi (Gcov x) i j| ≤ ε) →
      ∀ Q : Set V, IsCompact Q → Q ⊆ coord '' Vsmall →
      ∀ (χ η : V → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
        ContDiff ℝ ∞ η → tsupport η ⊆ Q →
        (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) →
      let Pq := c.source ∩ c ⁻¹' Q;
      let μQ := (volume : Measure V).restrict Q;
      let L := Lp (W 0) 2 μQ;
      let JetOrd := L × ((Fin 4 → L) × (Fin 4 → Fin 4 → L));
      let χphys := fun p : P =>
        @ite ℝ (p ∈ c.source ∧ p ∈ trv.baseSet) (Classical.propDecidable _) (χ (c p)) 0;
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
      ∀ r : ℕ,
        let A := EuclideanSpace ℝ (Fin r);
        ∀ (ads : A ≃ₗᵢ[ℝ] W 0),
          letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
          let Tor := UnitAddTorus (Fin 4);
          let muT := (volume : Measure Tor);
          let H := Lp A 2 muT;
          let LC := Lp ℂ 2 muT;
          let F : HilbertBasis (Fin 4 → ℤ) ℂ LC := UnitAddTorus.mFourierBasis;
          let coeff := fun i : Fin r =>
            (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)).compLpL 2 muT;
          let qFreq := fun k : Fin 4 → ℤ => 1 + ∑ i : Fin 4, (k i : ℝ)^2;
          let physRead := fun z : Tor => (WithLp.toLp 2 ((2 * Real.pi) •
            (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : V);
          let chart := coord ∘ physRead;
          let chartInv := fun x : V => fun i : Fin 4 =>
            ((((Laff.symm (x - c a)).ofLp i) / (2 * Real.pi) : ℝ) : UnitAddCircle);
          let region := chart ⁻¹' Q;
          ∃ (OrdRead : X →L[ℝ] JetOrd) (readY : Y →L[ℝ] L)
            (J0 : H →L[ℝ] H) (Ret : H →L[ℝ] X) (IY : Y →L[ℝ] H)
            (Inv M : H →L[ℝ] H),
            (∀ (s : Core 2) (x : X), x.val = coreJet 2 s →
              let f0 := read0
                (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref s.val.val s.val.property.1 0);
              (fun z : V => (OrdRead x).1 z) =ᵐ[μQ] f0 ∧
              (∀ i, (fun z : V => (OrdRead x).2.1 i z) =ᵐ[μQ] fun z => fderiv ℝ f0 z (d i)) ∧
              ∀ i j, (fun z : V => (OrdRead x).2.2 i j z) =ᵐ[μQ]
                fun z => fderiv ℝ (fun y => fderiv ℝ f0 y (d j)) z (d i)) ∧
            (∀ (s : Core 0) (y : Y), y.val = coreJet 0 s →
              (fun z : V => readY y z) =ᵐ[μQ] read0 s.val.val) ∧
            (∀ (f : H) k m, F.repr (coeff k (J0 f)) m = ((qFreq m : ℂ)⁻¹) * F.repr (coeff k f) m) ∧
            (∀ f : H, (fun x : V => (OrdRead (Ret f)).1 x) =ᵐ[μQ] fun x => χ x • ads (J0 f (chartInv x))) ∧
            (∀ (f : H) (k : Fin 3), (fun p : P => (Ret f).val k p) =ᵐ[μ.restrict Pqᶜ] fun _ => 0) ∧
            (∀ y : Y, (fun z : Tor => IY y z) =ᵐ[muT]
              region.indicator (fun z => ads.symm (readY y (chart z)))) ∧
            (∀ f : H, (fun z : Tor => M f z) =ᵐ[muT] fun z => χ (chart z) • f z) ∧
            ‖Inv‖ ≤ (1 - 16 * ε)⁻¹ ∧
            let B := Ret.comp (Inv.comp (M.comp IY));
            ∃ (CutX KX : X →L[ℝ] X) (CutY KY : Y →L[ℝ] Y),
              CutX - B.comp N0 = KX ∧ CutY - N0.comp B = KY ∧ IsCompactOperator KX ∧ IsCompactOperator KY ∧
              (∀ (s : Core 2) (x : X), x.val = coreJet 2 s →
                ∃ v : Core 2, v.val.val = (fun p : P => (χphys p)^2 • s.val.val p) ∧
                  (CutX x).val = coreJet 2 v) ∧
              ∀ (s : Core 0) (y : Y), y.val = coreJet 0 s →
                ∃ v : Core 0, v.val.val = (fun p : P => (χphys p)^2 • s.val.val p) ∧
                  (CutY y).val = coreJet 0 v


:= by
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
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let ad := ASDAdjoint.AdjointModel
  let μ := S.measure
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      let target ← Lean.Meta.whnfR (← goal.getType)
      Lean.Elab.Tactic.replaceMainGoal [← goal.change target]
  intro hGeom hw hwPos hAdj hTan a V II W c trv U locWeight d bF read0 op tr N C Kmat
    Mat mi gram bin hGram lower zero hLower hZero Phys hPhys Laff coord jac hJac hVol
    Gcov Bhat Chat openBox _closedBox Hat Vsmall hVsmall hVInside hGcov hGPos hBhat hChat hHat
    ε hε hεSmall hError Q hQ hQImage χ η hχ hχQ hη hηQ hNear Pq μQ L JetOrd χphys
    Core Native Jet coreJet X Y hX hY N0 hNative r A ads
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  intro Tor muT H LC F coeff qFreq physRead chart chartInv region
  have hQU : Q ⊆ U := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hQImage hx
    exact (hVInside hy).1
  have hQBox : Q ⊆ coord '' openBox :=
    hQImage.trans (Set.image_mono fun x hx => (hVInside hx).2)
  run_tac liftM (recordBoundary "SAME_ORIGINAL_CELL_AND_NATIVE_GRAPH")
  have cell :=
    OriginalASDSelectedRegularCellHasTheSamePeriodicInverseAndCutoff.the_same_actual_regular_cell_has_the_periodic_operator_and_both_defects
      S hGeom hw hwPos a hGram lower zero hPhys Laff Vsmall hVsmall hVInside hGcov hGPos hBhat hChat
      hHat ε hε hεSmall hError Q hQ hQImage χ hχ hχQ r ads
  obtain ⟨ap, bp, cp, hCoef, hPnorm, hOperators⟩ := cell
  obtain ⟨Au, Bu, Cu, J0, D, T, _, hAu, hBu, hCu, hJ, hD, hT, _, hCompactJ, hCompactD, _, hCutOps⟩ :=
    hOperators
  obtain ⟨χper, M, Scut, Inv, M1, M2, hχper, _, hχclosed, hχgerm, hM, hM1, hM2,
    hJcut, hDcut, hTcut, hInv, hKL, hER⟩ := hCutOps
  run_tac liftM (recordBoundary "ACTUAL_B1258_SAME_INVERSE_AND_BOTH_PERIODIC_DEFECTS")
  have ingress :=
    OriginalASDRegularPeriodicEntranceAndReturnGiveItsActualPhysicalCutoffSquare.the_same_regular_periodic_entrance_and_return_compose_to_the_literal_cutoff_square
      S hGeom hw hwPos hAdj hTan a Q hQ hQU X hX
  obtain ⟨OrdRead, hOrd, hEntrance⟩ := ingress
  have smallCut := hEntrance r ads (c a) Laff hJac hVol hQBox χ hχ hχQ J0 D T hJ hD hT
  obtain ⟨_hRight, jetRead, R, hSlot0, hSlot1, hSlot2, hCoreR,
    Rnative, hNativeR, _, hSupportR, In, hIn, CutX, hCutValue, hCutCore⟩ := smallCut
  have largeCut := hEntrance r ads (c a) Laff hJac hVol hQBox η hη hηQ J0 D T hJ hD hT
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, Bigger, hBigger, _⟩ := largeCut
  run_tac liftM (recordBoundary "ACTUAL_B1249_ONE_ORDINARY_READ_TWO_CUTOFF_ENTRANCES")
  have lifts :=
    OriginalASDRegularCompactJetReturnPreservesItsExactReadAndOperatorSupport.the_same_regular_compact_jet_return_is_read_exactly_and_preserves_target_support
      S hGeom a Q hQ hQU X hX OrdRead hOrd R hCoreR
  obtain ⟨liftR, hLiftValue, hLiftRead, hLiftSupport⟩ := lifts
  let Ret : H →L[ℝ] X := liftR.comp jetRead
  have hRetValue (f : H) : (Ret f).val = Rnative f := by
    change (liftR (jetRead f)).val = Rnative f
    exact (hLiftValue (jetRead f)).trans (congrArg (fun A : H →L[ℝ] Jet 2 => A f) hNativeR).symm
  have hRetRead (f : H) : OrdRead (Ret f) = (jetRead f).val := hLiftRead _
  have hRetSupport (f : H) (k : Fin 3) :
      (fun p : P => (Ret f).val k p) =ᵐ[μ.restrict Pqᶜ] fun _ => 0 := by
    rw [hRetValue f]
    exact hSupportR f k
  have hOperatorSupport (f : H) :
      (fun p : P => (N0 (Ret f)).val 0 p) =ᵐ[μ.restrict Pqᶜ] fun _ => 0 :=
    hLiftSupport Y hY N0 hNative (jetRead f)
  have hCutComp : Ret.comp In = CutX :=
    ContinuousLinearMap.ext fun x => Subtype.ext ((hRetValue (In x)).trans (hCutValue x).symm)
  run_tac liftM (recordBoundary "ACTUAL_B1252_SAME_RETURN_READ_AND_OPERATOR_SUPPORT")
  have target :=
    OriginalASDRegularNativeZeroTargetReadsAndReturnsItsActualCutoff.the_same_regular_native_zero_target_reads_and_returns_the_literal_cutoff
      S hGeom hAdj hTan a Q hQ hQU Y hY
  obtain ⟨_, _, readY, _, hYRead, _, _⟩ := target
  have eval :=
    OriginalASDRegularNativeScalarOperatorIsItsActualChartJetEvaluation.the_same_regular_native_scalar_operator_is_literal_compact_jet_evaluation
      S hGeom hw hwPos a lower zero hLower hZero hPhys Q hQ hQU
  obtain ⟨Eval, hEval, hCompat⟩ := eval
  have hReadOperator : readY.comp N0 = Eval.comp OrdRead :=
    hCompat X Y hX hY OrdRead readY N0 hOrd hYRead hNative
  let returnedJets : H →L[ℝ] JetOrd := (Submodule.subtypeL _).comp jetRead
  have hκ : ContDiff ℝ ∞ (χ ∘ coord) := hχ.comp (contDiff_const.add Laff.contDiff)
  obtain ⟨hClosed1, hClosed2⟩ := periodized_cell_derivatives hχper hκ hχclosed
  have hClosed (z : Tor) : physRead z ∈ closedCell := physical_read_in_cell z
  have hMPer (f : H) :
      (fun z : Tor => M f z) =ᵐ[muT] fun z => χper (physRead z) • f z := by
    filter_upwards [hM f] with z hz
    exact hz.trans (congrArg (fun t : ℝ => t • f z) (hχclosed (hClosed z)).symm)
  have hM1Per (f : H) (i : Fin 4) :
      (fun z : Tor => M1 i f z) =ᵐ[muT] fun z => fderiv ℝ χper (physRead z) (d i) • f z := by
    filter_upwards [hM1 f i] with z hz
    exact hz.trans (congrArg (fun t : ℝ => t • f z) (hClosed1 i (hClosed z)).symm)
  have hM2Per (f : H) (i j : Fin 4) :
      (fun z : Tor => M2 i j f z) =ᵐ[muT]
        fun z => fderiv ℝ (fun w => fderiv ℝ χper w (d j)) (physRead z) (d i) • f z := by
    filter_upwards [hM2 f i j] with z hz
    exact hz.trans (congrArg (fun t : ℝ => t • f z) (hClosed2 i j (hClosed z)).symm)
  have hM1Phys (f : H) (i : Fin 4) :
      (fun z : Tor => M1 i f z) =ᵐ[muT]
        fun z => fderiv ℝ χ (chart z) (Laff (d i)) • f z := by
    filter_upwards [hM1 f i] with z hz
    exact hz.trans (congrArg (fun t : ℝ => t • f z) (dcomp (c a) Laff hχ (physRead z) (d i)))
  have hM2Phys (f : H) (i j : Fin 4) :
      (fun z : Tor => M2 i j f z) =ᵐ[muT]
        fun z => fderiv ℝ (fun w => fderiv ℝ χ w (Laff (d j)))
          (chart z) (Laff (d i)) • f z := by
    filter_upwards [hM2 f i j] with z hz
    exact hz.trans (congrArg (fun t : ℝ => t • f z) (ddcomp (c a) Laff hχ (physRead z) (d i) (d j)))
  run_tac liftM (recordBoundary "EXACT_B1250_AND_B1258_AFFINE_CUTOFF_JETS")
  have returnedOp :=
    OriginalASDRegularPeriodicCutoffOperatorEqualsItsExactPhysicalJetEvaluation.the_same_regular_periodic_operator_of_the_cutoff_is_the_literal_physical_jet_evaluation
      r ads (c a) Laff hJac hVol Q hQ hQBox χ hχ hχQ J0 D T hJ hD hT
      returnedJets hSlot0 hSlot1 hSlot2 Kmat lower zero Eval hEval ap bp cp hPnorm Au Bu Cu hAu hBu hCu
      χper hχper hχgerm M Scut M1 M2 hMPer hM1Per hM2Per hJcut hDcut hTcut
  let Pper := -(∑ i : Fin 4, T i i) +
    (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) + (∑ i : Fin 4, (Bu i).comp (D i)) + Cu.comp J0
  have hActualRead (f : H) :
      (fun x : V => readY (N0 (Ret f)) x) =ᵐ[μQ] fun x => ads (Pper (Scut f) (chartInv x)) := by
    have hAt : readY (N0 (Ret f)) = Eval (OrdRead (Ret f)) :=
      congrArg (fun T : X →L[ℝ] L => T (Ret f)) hReadOperator
    rw [hAt, hRetRead f]
    exact returnedOp.2 f
  run_tac liftM (recordBoundary "ACTUAL_B1253_NATIVE_RETURNED_OPERATOR_READ")
  have left :=
    OriginalASDRegularActualPeriodicEntranceHasItsLeftCompactDefect.the_same_regular_physical_ingress_gives_the_exact_left_compact_defect
      S hGeom hw hwPos a Q hQ hQU X hX Y hY OrdRead readY N0 Eval hReadOperator lower zero hEval
      r ads (c a) Laff hJac hVol hQBox J0 D T hJ hD hT hCompactJ hCompactD
      χ η hχ hη hχQ hηQ hNear In Bigger hIn hBigger ap bp cp hCoef Au Bu Cu M M1 M2
      hAu hBu hCu hM hM1Phys hM2Phys
  obtain ⟨IY, hIY, _, _, hLeft⟩ := left
  obtain ⟨hLeftEq, hLeftCompact⟩ := hLeft Ret CutX hCutComp Inv hKL
  run_tac liftM (recordBoundary "ACTUAL_B1254_LEFT_DEFECT_USES_SAME_NATIVE_INVERSE")
  have right :=
    OriginalASDRegularActualPeriodicReturnHasItsRightCompactDefect.the_same_regular_physical_return_gives_the_exact_right_compact_defect
      S hGeom hAdj hTan a Q hQ hQU Y hY readY hYRead X hX N0
      r ads (c a) Laff hJac hVol hQBox χ η hχ hχQ hη hηQ hNear Ret hOperatorSupport IY hIY
      J0 D T ap bp cp Au Bu Cu hAu hBu hCu M Scut Inv M1 M2 hM hM1 hM2
      hJcut hDcut hTcut hActualRead hER
  obtain ⟨Back, Retη, CutY, _, _, hRightEq, hRightCompact, _, hCutYCore⟩ := right
  run_tac liftM (recordBoundary "ACTUAL_B1256_RIGHT_DEFECT_USES_SAME_NATIVE_INVERSE")
  have hCoreY :=
    (OriginalASDRegularRankZeroReturnIsTheSamePhysicalSquareOnItsCore.the_regular_target_return_is_the_same_original_physical_square_on_the_native_core
      S hGeom hAdj hTan a Q hQ hQU χ hχ hχQ).2 Y hY readY CutY hYRead hCutYCore
  let Iden := ContinuousLinearMap.id ℝ H
  let A0 (i j : Fin 4) := Au i j - if i = j then Iden else 0
  let K0 := (∑ i : Fin 4, ∑ j : Fin 4, (A0 i j).comp (M2 i j)) +
    (∑ i : Fin 4, (Bu i).comp (M1 i))
  let K1 (j : Fin 4) := ∑ i : Fin 4, (A0 i j + A0 j i).comp (M1 i)
  let commutator := K0.comp (J0.comp Bigger) + ∑ j : Fin 4, (K1 j).comp ((D j).comp Bigger)
  let KL := Iden - Inv.comp Pper
  let ER := M.comp M - Pper.comp (Scut.comp (Inv.comp M))
  let KX := Ret.comp (KL.comp In + Inv.comp commutator)
  let KY := Retη.comp (Back.comp (ER.comp IY))
  refine ⟨OrdRead, readY, J0, Ret, IY, Inv, M, hOrd, hYRead, hJ, ?_, hRetSupport, hIY, hM, hInv,
    CutX, KX, CutY, KY, hLeftEq, hRightEq, hLeftCompact, hRightCompact, ?_, hCoreY⟩
  · intro f
    rw [hRetRead f]
    exact hSlot0 f
  · intro s x hx
    obtain ⟨v, hv, hvJet⟩ := hCutCore s x hx
    refine ⟨v, ?_, hvJet⟩
    funext p
    apply ContinuousMultilinearMap.ext
    exact hv p
  run_tac liftM (recordBoundary "ONE_B_AND_BOTH_ORIGINAL_PHYSICAL_CORE_SQUARES")

run_cmd recordBoundary "DECLARATION_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSelectedRegularPatchHasBothNativeDefectsWithTheSameInverse
