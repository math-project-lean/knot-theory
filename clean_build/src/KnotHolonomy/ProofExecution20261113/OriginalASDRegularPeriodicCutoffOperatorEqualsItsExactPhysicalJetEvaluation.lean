import KnotHolonomy.ProofExecution20261113.OriginalASDRegularPeriodicH2ReturnsByItsSamePhysicalCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularPeriodicCutoffOperatorEqualsItsExactPhysicalJetEvaluation

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1253:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_71c76c3831c3_B1253_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
let V := Model 4;
let W0 := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0);
let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      ∀ r : ℕ,
      let A := EuclideanSpace ℝ (Fin r);
      letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
      let Tor := UnitAddTorus (Fin 4);
      let muT := (volume : Measure Tor);
      let H := Lp A 2 muT;
      let LC := Lp ℂ 2 muT;
      let F : HilbertBasis (Fin 4 → ℤ) ℂ LC := UnitAddTorus.mFourierBasis;
      let coeff := fun k : Fin r =>
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) k)).compLpL 2 muT;
      let q := fun m : Fin 4 → ℤ => 1 + ∑ i : Fin 4, (m i : ℝ)^2;
      let physRead := fun z : Tor => (WithLp.toLp 2 ((2 * Real.pi) •
        (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : Model 4);
      let box : Set (Model 4) := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi};
      ∀ (ads : A ≃ₗᵢ[ℝ] W0) (x0 : Model 4) (Laff : Model 4 ≃L[ℝ] Model 4),
        let coord := fun x : Model 4 => x0 + Laff x;
        let jac := |LinearMap.det Laff.toLinearEquiv.toLinearMap|;
        0 < jac → Measure.map coord (volume : Measure (Model 4)) = ENNReal.ofReal jac⁻¹ • volume →
        ∀ Q : Set V, IsCompact Q → Q ⊆ coord '' box →
        let muHaar := (volume : Measure V).restrict Q;
        let L := Lp W0 2 muHaar;
        let Local := L × ((Fin 4 → L) × (Fin 4 → Fin 4 → L));
        let chart := coord ∘ physRead;
        let chartInv := fun x : V => fun i : Fin 4 =>
          ((((Laff.symm (x - x0)).ofLp i) / (2 * Real.pi) : ℝ) : UnitAddCircle);
        ∀ (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
        ∀ (J0 : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
          (∀ (f : H) k m, F.repr (coeff k (J0 f)) m = ((q m : ℂ)⁻¹) * F.repr (coeff k f) m) →
          (∀ (f : H) k i m, F.repr (coeff k (D i f)) m =
            (Complex.I * (m i : ℂ)) * F.repr (coeff k (J0 f)) m) →
          (∀ (f : H) k i j m, F.repr (coeff k (T i j f)) m =
            (Complex.I * (m i : ℂ)) * (Complex.I * (m j : ℂ)) * F.repr (coeff k (J0 f)) m) →
          let dχ := fun x (u : V) => fderiv ℝ χ x u;
          let ddχ := fun x (u v : V) => fderiv ℝ (fun y => dχ y v) x u;
          let c0 := fun (f : H) (x : V) => ads (J0 f (chartInv x));
          let c1 := fun (f : H) (x u : V) =>
            ads (∑ i : Fin 4, (Laff.symm u).ofLp i • D i f (chartInv x));
          let c2 := fun (f : H) (x u v : V) =>
            ads (∑ i : Fin 4, ∑ j : Fin 4,
              ((Laff.symm u).ofLp i * (Laff.symm v).ofLp j) • T i j f (chartInv x));
          ∀ returnedJets : H →L[ℝ] Local,
            (∀ f : H, (fun x : V => (returnedJets f).1 x) =ᵐ[muHaar] fun x => χ x • c0 f x) →
            (∀ (f : H) (i : Fin 4), (fun x : V => (returnedJets f).2.1 i x) =ᵐ[muHaar]
              fun x => χ x • c1 f x (dir i) + dχ x (dir i) • c0 f x) →
            (∀ (f : H) (i j : Fin 4), (fun x : V => (returnedJets f).2.2 i j x) =ᵐ[muHaar]
              fun x => χ x • c2 f x (dir i) (dir j) +
                dχ x (dir i) • c1 f x (dir j) +
                (dχ x (dir j) • c1 f x (dir i) + ddχ x (dir i) (dir j) • c0 f x)) →
          ∀ (G : V → Matrix (Fin 4) (Fin 4) ℝ)
            (lower : Fin 4 → V → W0 →L[ℝ] W0) (zero : V → W0 →L[ℝ] W0),
            let Pphys := fun (θ : V → W0) (x : V) =>
              -(∑ i : Fin 4, ∑ j : Fin 4, G x i j •
                fderiv ℝ (fun y => fderiv ℝ θ y (dir j)) x (dir i)) +
              (∑ i : Fin 4, lower i x (fderiv ℝ θ x (dir i))) + zero x (θ x);
          ∀ Eval : Local →L[ℝ] L,
            (∀ v : Local, (fun x : V => Eval v x) =ᵐ[muHaar]
              fun x => -(∑ i : Fin 4, ∑ j : Fin 4, G x i j • v.2.2 i j x) +
                (∑ i : Fin 4, lower i x (v.2.1 i x)) + zero x (v.1 x)) →
          ∀ (a : Fin 4 → Fin 4 → V → ℝ)
            (b : Fin 4 → V → A →L[ℝ] A) (c : V → A →L[ℝ] A),
            let Pnorm := fun (f : V → A) (x : V) =>
              -(∑ i : Fin 4, fderiv ℝ (fun y => fderiv ℝ f y (dir i)) x (dir i)) +
              (∑ i : Fin 4, ∑ j : Fin 4, a i j x •
                fderiv ℝ (fun y => fderiv ℝ f y (dir j)) x (dir i)) +
              (∑ i : Fin 4, b i x (fderiv ℝ f x (dir i))) + c x (f x);
            (∀ (θ : V → W0), ContDiff ℝ ∞ θ → ∀ x : V, coord x ∈ Q →
              ads (Pnorm (ads.symm ∘ θ ∘ coord) x) = Pphys θ (coord x)) →
          ∀ (Au : Fin 4 → Fin 4 → H →L[ℝ] H) (Bu : Fin 4 → H →L[ℝ] H) (Cu : H →L[ℝ] H),
            (∀ (f : H) i j, (fun z : Tor => Au i j f z) =ᵐ[muT] fun z => a i j (physRead z) • f z) →
            (∀ (f : H) i, (fun z : Tor => Bu i f z) =ᵐ[muT] fun z => b i (physRead z) (f z)) →
            (∀ f : H, (fun z : Tor => Cu f z) =ᵐ[muT] fun z => c (physRead z) (f z)) →
            let Pper := -(∑ i : Fin 4, T i i) +
              (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
              (∑ i : Fin 4, (Bu i).comp (D i)) + Cu.comp J0;
          ∀ (χper : V → ℝ), ContDiff ℝ ∞ χper →
            (∀ x : V, coord x ∈ Q → χper =ᶠ[𝓝 x] χ ∘ coord) →
          ∀ (M Scut : H →L[ℝ] H) (M1 : Fin 4 → H →L[ℝ] H) (M2 : Fin 4 → Fin 4 → H →L[ℝ] H),
            (∀ f : H, (fun z : Tor => M f z) =ᵐ[muT] fun z => χper (physRead z) • f z) →
            (∀ (f : H) i, (fun z : Tor => M1 i f z) =ᵐ[muT]
              fun z => fderiv ℝ χper (physRead z) (dir i) • f z) →
            (∀ (f : H) i j, (fun z : Tor => M2 i j f z) =ᵐ[muT]
              fun z => fderiv ℝ (fun y => fderiv ℝ χper y (dir j)) (physRead z) (dir i) • f z) →
            J0.comp Scut = M.comp J0 →
            (∀ i, (D i).comp Scut = M.comp (D i) + (M1 i).comp J0) →
            (∀ i j, (T i j).comp Scut = M.comp (T i j) +
              ((M1 i).comp (D j) + (M1 j).comp (D i) + (M2 i j).comp J0)) →
            (∀ x : V, x ∈ Q → chart (chartInv x) = x) ∧
            ∀ f : H, (fun x : V => Eval (returnedJets f) x) =ᵐ[muHaar]
              fun x => ads (Pper (Scut f) (chartInv x))


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private abbrev V4 := Model 4
private abbrev Slots (A : Type*) := A × (Fin 4 → A) × (Fin 4 → Fin 4 → A)
private abbrev axisDir (i : Fin 4) : V4 := EuclideanSpace.single i (1 : ℝ)

private abbrev along {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : V4 → A) (w x : V4) : A := fderiv ℝ f x w

private def pointJets {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : V4 → A) (x : V4) : Slots A :=
  (f x, fun i => along f (axisDir i) x,
    fun i j => along (along f (axisDir j)) (axisDir i) x)

private def cutoffJets {A : Type*} [AddCommGroup A] [Module ℝ A]
    (c : Slots ℝ) (v : Slots A) : Slots A :=
  (c.1 • v.1, fun i => c.1 • v.2.1 i + c.2.1 i • v.1,
    fun i j => c.1 • v.2.2 i j + c.2.1 i • v.2.1 j +
      (c.2.1 j • v.2.1 i + c.2.2 i j • v.1))

private def affineJets {A W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V4 ≃L[ℝ] V4) (out : A →L[ℝ] W)
    (v : Slots A) : Slots W :=
  (out v.1, fun i =>
    out (∑ k : Fin 4, (L.symm (axisDir i)).ofLp k • v.2.1 k),
    fun i j => out (∑ k : Fin 4, ∑ l : Fin 4,
      ((L.symm (axisDir i)).ofLp k * (L.symm (axisDir j)).ofLp l) • v.2.2 k l))

private def normJetEval {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (a : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → A →L[ℝ] A) (c : A →L[ℝ] A)
    (v : Slots A) : A :=
  -(∑ i : Fin 4, v.2.2 i i) + (∑ i : Fin 4, ∑ j : Fin 4, a i j • v.2.2 i j) +
    (∑ i : Fin 4, b i (v.2.1 i)) + c v.1

private def physJetEval {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (G : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 4 → A →L[ℝ] A) (c : A →L[ℝ] A)
    (v : Slots A) : A :=
  -(∑ i : Fin 4, ∑ j : Fin 4, G i j • v.2.2 i j) +
    (∑ i : Fin 4, b i (v.2.1 i)) + c v.1

private theorem cutoffJets_continuous {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (c : Slots ℝ) : Continuous (cutoffJets c : Slots A → Slots A) := by
  unfold cutoffJets
  fun_prop

private theorem affineJets_continuous {A W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V4 ≃L[ℝ] V4) (out : A →L[ℝ] W) :
    Continuous (affineJets L out) := by
  unfold affineJets
  fun_prop

private theorem normJetEval_continuous {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (a : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → A →L[ℝ] A) (c : A →L[ℝ] A) :
    Continuous (normJetEval a b c) := by
  unfold normJetEval
  fun_prop

private theorem physJetEval_continuous {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (a : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 4 → A →L[ℝ] A) (c : A →L[ℝ] A) :
    Continuous (physJetEval a b c) := by
  unfold physJetEval
  fun_prop

private theorem pointJets_congr {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f g : V4 → A} {x : V4} (h : f =ᶠ[𝓝 x] g) : pointJets f x = pointJets g x := by
  apply Prod.ext h.eq_of_nhds
  apply Prod.ext
  · funext i
    exact congrArg (fun D : V4 →L[ℝ] A => D (axisDir i)) h.fderiv_eq
  · funext i j
    have h' : along f (axisDir j) =ᶠ[𝓝 x] along g (axisDir j) :=
      (h.fderiv (𝕜 := ℝ)).fun_comp (fun D : V4 →L[ℝ] A => D (axisDir j))
    exact congrArg (fun D : V4 →L[ℝ] A => D (axisDir i)) h'.fderiv_eq


open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

private abbrev V := Model 4
private abbrev direction (i : Fin 4) : V := EuclideanSpace.single i (1 : ℝ)
private abbrev axis := EuclideanSpace.basisFun (Fin 4) ℝ

private theorem axis_direction (i : Fin 4) : axis i = direction i := by
  ext j
  simp [axis, direction, EuclideanSpace.basisFun_apply]


private theorem along_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (w : V) : ContDiff ℝ ∞ (along f w) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private def reconstruct {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Fin 4 → F) : V →L[ℝ] F :=
  ∑ i : Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (a i)

private theorem reconstruct_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Fin 4 → F) (w : V) : reconstruct a w = ∑ i : Fin 4, w i • a i := by
  simp [reconstruct, ContinuousLinearMap.smulRight_apply]

private theorem reconstruct_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : V →L[ℝ] F) (w : V) : reconstruct (fun i => A (direction i)) w = A w := by
  rw [reconstruct_apply, full_cover_linear_map_basis_expansion A w]
  simp only [axis_direction]

private theorem first_reconstruct {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (w x : V) :
    reconstruct (fun i => along f (direction i) x) w = along f w x :=
  reconstruct_eq (fderiv ℝ f x) w

private theorem second_reconstruct {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (w z x : V) :
    reconstruct (fun i => reconstruct
      (fun j => along (along f (direction j)) (direction i) x) z) w =
      along (along f z) w x := by
  have hv (a b : V) :
      along (along f b) a x = (fderiv ℝ (fderiv ℝ f) x a) b := by
    let ev := ContinuousLinearMap.apply ℝ F b
    have hs : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    exact congrArg (fun L : V →L[ℝ] F => L a)
      (ev.hasFDerivAt.comp x ((hs.differentiable (by simp) x).hasFDerivAt)).fderiv
  simp only [hv, reconstruct_eq]
  exact reconstruct_eq ((ContinuousLinearMap.apply ℝ F z).comp (fderiv ℝ (fderiv ℝ f) x)) w


private theorem along_linear {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : V → F} (hf : ContDiff ℝ ∞ f)
    (k : F →L[ℝ] G) (w x : V) : along (k ∘ f) w x = k (along f w x) := by
  have hh := (k.hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)).fderiv
  exact congrArg (fun a : V →L[ℝ] G => a w) hh

private def affineBack (L : V ≃L[ℝ] V) (x0 x : V) : V := L.symm (x - x0)

private theorem affineBack_smooth (L : V ≃L[ℝ] V) (x0 : V) :
    ContDiff ℝ ∞ (affineBack L x0) :=
  L.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)

private theorem along_back {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (L : V ≃L[ℝ] V) (x0 w x : V) :
    along (f ∘ affineBack L x0) w x = along f (L.symm w) (affineBack L x0 x) := by
  have hback : HasFDerivAt (affineBack L x0) L.symm.toContinuousLinearMap x :=
    L.symm.toContinuousLinearMap.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x0)
  have hh := (((hf.differentiable (by simp) (affineBack L x0 x)).hasFDerivAt).comp x hback).fderiv
  exact congrArg (fun a : V →L[ℝ] F => a w) hh

private theorem along_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : V → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w x : V) :
    along (fun y => f y + g y) w x = along f w x + along g w x := by
  change fderiv ℝ (f + g) x w = _
  rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private theorem along_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} {a : V → ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f)
    (w x : V) :
    along (fun y => a y • f y) w x = a x • along f w x + along a w x • f x := by
  change fderiv ℝ (a • f) x w = _
  rw [fderiv_smul (ha.differentiable (by simp) x) (hf.differentiable (by simp) x)]
  simp [along]


private theorem pointJets_affine {A W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V4 ≃L[ℝ] V4) (x0 : V4)
    (out : A →L[ℝ] W) {f : V4 → A} (hf : ContDiff ℝ ∞ f) (x : V4) :
    pointJets (out ∘ f ∘ affineBack L x0) x =
      affineJets L out (pointJets f (affineBack L x0 x)) := by
  have h₁ (w x : V4) : along (out ∘ f ∘ affineBack L x0) w x =
      out (along f (L.symm w) (affineBack L x0 x)) := by
    rw [along_linear (hf.comp (affineBack_smooth L x0)), along_back hf]
  have h₂ (w z x : V4) : along (along (out ∘ f ∘ affineBack L x0) z) w x =
      out (along (along f (L.symm z)) (L.symm w) (affineBack L x0 x)) := by
    rw [show along (out ∘ f ∘ affineBack L x0) z =
      out ∘ along f (L.symm z) ∘ affineBack L x0 from funext (h₁ z)]
    rw [along_linear ((along_smooth hf _).comp (affineBack_smooth L x0)),
      along_back (along_smooth hf _)]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    change along (out ∘ f ∘ affineBack L x0) (axisDir i) x = _
    rw [h₁, ← first_reconstruct f]
    rfl
  · funext i j
    change along (along (out ∘ f ∘ affineBack L x0) (axisDir j)) (axisDir i) x = _
    rw [h₂, ← second_reconstruct hf (L.symm (axisDir i)) (L.symm (axisDir j))]
    simp only [reconstruct_apply, Finset.smul_sum, smul_smul, axisDir, direction]
    rfl

private theorem pointJets_cutoff {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : V4 → A} {χ : V4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) (x : V4) :
    pointJets (fun y => χ y • f y) x = cutoffJets (pointJets χ x) (pointJets f x) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    exact along_mul hχ hf _ _
  · funext i j
    change along (along (fun y => χ y • f y) (axisDir j)) (axisDir i) x = _
    rw [show along (fun y => χ y • f y) (axisDir j) =
        fun y => χ y • along f (axisDir j) y + along χ (axisDir j) y • f y
      from funext (along_mul hχ hf _)]
    have hL := hχ.smul (along_smooth hf (axisDir j))
    have hR := (along_smooth hχ (axisDir j)).smul hf
    exact (along_add hL hR (axisDir i) x).trans
      (congrArg₂ (· + ·) (along_mul hχ (along_smooth hf (axisDir j)) (axisDir i) x)
        (along_mul (along_smooth hχ (axisDir j)) hf (axisDir i) x))

run_cmd recordBoundary "CONTINUOUS_JET_EVALUATION_AND_EXACT_SMOOTH_CHAIN_LEIBNIZ"


private theorem finite_ae_subsequence {X A I : Type*} [MeasurableSpace X]
    [NormedAddCommGroup A] [Fintype I] (μ : Measure X)
    (v : I → ℕ → Lp A 2 μ) (lim : I → Lp A 2 μ)
    (h : ∀ j, Tendsto (v j) atTop (𝓝 (lim j))) :
    ∃ p : ℕ → ℕ, StrictMono p ∧
      ∀ᵐ x ∂μ, ∀ j, Tendsto (fun n => v j (p n) x) atTop (𝓝 (lim j x)) := by
  classical
  have hFin (s : Finset I) : ∃ p : ℕ → ℕ, StrictMono p ∧
      ∀ᵐ x ∂μ, ∀ j ∈ s, Tendsto (fun n => v j (p n) x) atTop (𝓝 (lim j x)) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨id, strictMono_id, Eventually.of_forall (by simp)⟩
    | @insert j s _ ih =>
      obtain ⟨p,hp,hBefore⟩ := ih
      obtain ⟨q,hq,hNew⟩ :=
        (tendstoInMeasure_of_tendsto_Lp ((h j).comp hp.tendsto_atTop)).exists_seq_tendsto_ae
      refine ⟨p ∘ q, hp.comp hq, ?_⟩
      filter_upwards [hBefore,hNew] with x hx hj
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hj
      · exact (hx i hi).comp hq.tendsto_atTop
  obtain ⟨p,hp,he⟩ := hFin Finset.univ
  exact ⟨p,hp,he.mono fun x hx i => hx i (Finset.mem_univ i)⟩

private theorem transport_affine_ae {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {Q : Set V4} {chart : T → V4} {inv : V4 → T} {mass : ℝ}
    (hm : 0 < mass) (hEmb : MeasurableEmbedding chart)
    (hMP : MeasurePreserving chart (μ.restrict (chart ⁻¹' Q))
      (ENNReal.ofReal mass • (volume : Measure V4).restrict Q))
    (hLeft : ∀ z, inv (chart z) = z) {p : T → Prop} (hp : ∀ᵐ z ∂μ, p z) :
    ∀ᵐ x ∂(volume : Measure V4).restrict Q, p (inv x) := by
  have hs : ∀ᵐ z ∂μ.restrict (chart ⁻¹' Q), p (inv (chart z)) :=
    (ae_restrict_of_ae hp).mono fun z hz => by simpa only [hLeft z] using hz
  have ht := (hEmb.ae_map_iff (p := fun x => p (inv x))).2 hs
  rwa [hMP.map_eq, Measure.ae_ennreal_smul_measure_iff
    (ENNReal.ofReal_pos.mpr hm).ne'] at ht

private theorem smooth_normalized_cutoff_identity
    {A W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V4 ≃L[ℝ] V4) (x₀ y : V4) (ads : A ≃ₗᵢ[ℝ] W)
    {χ χper : V4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχper : ContDiff ℝ ∞ χper)
    (hGerm : χper =ᶠ[𝓝 y] fun w => χ (x₀ + L w))
    (a : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → A →L[ℝ] A) (c : A →L[ℝ] A)
    (G : Matrix (Fin 4) (Fin 4) ℝ) (lower : Fin 4 → W →L[ℝ] W) (zero : W →L[ℝ] W)
    (hLaw : ∀ θ : V4 → W, ContDiff ℝ ∞ θ →
      ads (normJetEval a b c (pointJets (fun w => ads.symm (θ (x₀ + L w))) y)) =
        physJetEval G lower zero (pointJets θ (x₀ + L y)))
    (f : V4 → A) (hf : ContDiff ℝ ∞ f) :
    ads (normJetEval a b c (cutoffJets (pointJets χper y) (pointJets f y))) =
      physJetEval G lower zero (cutoffJets (pointJets χ (x₀ + L y))
        (affineJets L ads.toLinearIsometry.toContinuousLinearMap (pointJets f y))) := by
  let out := ads.toLinearIsometry.toContinuousLinearMap
  let θ : V4 → W := fun x => χ x • (out ∘ f ∘ affineBack L x₀) x
  have hBack (w : V4) : affineBack L x₀ (x₀ + L w) = w := by simp [affineBack]
  have hInner : ContDiff ℝ ∞ (out ∘ f ∘ affineBack L x₀) :=
    out.contDiff.comp (hf.comp (affineBack_smooth L x₀))
  have hRel : (fun w => ads.symm (θ (x₀ + L w))) =ᶠ[𝓝 y]
      fun w => χper w • f w := by
    filter_upwards [hGerm] with w hw
    change χper w = χ (x₀ + L w) at hw
    change ads.symm (χ (x₀ + L w) • ads (f (affineBack L x₀ (x₀ + L w)))) =
      χper w • f w
    rw [hBack, map_smul, ads.symm_apply_apply, hw]
  have h := hLaw θ (hχ.smul hInner)
  rw [pointJets_congr hRel, pointJets_cutoff hχper hf] at h
  have hθ : pointJets θ (x₀ + L y) =
      cutoffJets (pointJets χ (x₀ + L y)) (affineJets L out (pointJets f y)) := by
    change pointJets (fun x => χ x • (out ∘ f ∘ affineBack L x₀) x) (x₀ + L y) = _
    rw [pointJets_cutoff hχ hInner, pointJets_affine L x₀ out hf, hBack]
  rw [hθ] at h
  exact h

private theorem normalized_cutoff_identity_of_limit
    {A W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V4 ≃L[ℝ] V4) (out : A →L[ℝ] W) (c₀ c₁ : Slots ℝ)
    (a : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → A →L[ℝ] A) (c : A →L[ℝ] A)
    (G : Matrix (Fin 4) (Fin 4) ℝ) (lower : Fin 4 → W →L[ℝ] W) (zero : W →L[ℝ] W)
    (j : ℕ → Slots A) (t : Slots A) (hj : Tendsto j atTop (𝓝 t))
    (hEq : ∀ n, out (normJetEval a b c (cutoffJets c₀ (j n))) =
      physJetEval G lower zero (cutoffJets c₁ (affineJets L out (j n)))) :
    out (normJetEval a b c (cutoffJets c₀ t)) =
      physJetEval G lower zero (cutoffJets c₁ (affineJets L out t)) := by
  have hL := out.continuous.comp ((normJetEval_continuous a b c).comp (cutoffJets_continuous c₀))
  have hR := (physJetEval_continuous G lower zero).comp
    ((cutoffJets_continuous c₁).comp (affineJets_continuous L out))
  exact tendsto_nhds_unique_of_forall (hL.continuousAt.tendsto.comp hj)
    (hR.continuousAt.tendsto.comp hj) hEq

run_cmd recordBoundary "ACTUAL_AFFINE_HAAR_AND_CLOSED_FINITE_JET_IDENTITY"


private theorem ae_lp_add {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
    {a b : Lp F 2 μ} {f g : X → F}
    (ha : (fun x => a x) =ᵐ[μ] f) (hb : (fun x => b x) =ᵐ[μ] g) :
    (fun x => (a + b) x) =ᵐ[μ] fun x => f x + g x :=
  (Lp.coeFn_add a b).trans (ha.add hb)

private theorem ae_lp_sum {I X F : Type*} [MeasurableSpace X] [Fintype I] [NormedAddCommGroup F]
    {μ : Measure X} (a : I → Lp F 2 μ) (f : I → X → F)
    (ha : ∀ i, (fun x => a i x) =ᵐ[μ] f i) :
    (fun x => (∑ i, a i) x) =ᵐ[μ] fun x => ∑ i, f i x :=
  (Lp.coeFn_finsetSum _ a).trans <| by
    have hh : ∀ᵐ x ∂μ, ∀ i, a i x = f i x := ae_all_iff.mpr ha
    filter_upwards [hh] with x hx
    simp only [Finset.sum_apply, hx]


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_regular_periodic_operator_of_the_cutoff_is_the_literal_physical_jet_evaluation : literalOriginalJudgment := by
  classical
  intro r A
  let V := Model 4
  let W0 := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0)
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  intro Tor muT H LC F coeff q physRead box ads x0 Laff coord jac hJac hMeasure Q hQ hQbox
    muHaar L Local chart chartInv χ hχ _hSupport J0 D T hJ hD hT dχ ddχ c0 c1 c2
    returnedJets hR0 hR1 hR2 G lower zero Pphys Eval hEval a b c Pnorm hNorm
    Au Bu Cu hAu hBu hCu Pper χper hχper hχg M Scut M1 M2 hM hM1 hM2 hSc0 hSc1 hSc2
  have hQbox' : Q ⊆ coord '' {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hQbox hx
    exact ⟨y,fun i => ⟨(hy i).1,(hy i).2.le⟩,he⟩
  obtain ⟨hEmb,hMeasureChart,hLeft,hRight,_⟩ :=
    OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing.actual_affine_return_and_read_preserve_the_same_restricted_weak_test_pairing
      A x0 Laff hJac hMeasure Q hQ hQbox'
  have hMass : 0 < ((2 * Real.pi)^4)⁻¹ * jac⁻¹ :=
    mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)) (inv_pos.mpr hJac)
  have hAE {p : Tor → Prop} (hp : ∀ᵐ z ∂muT, p z) : ∀ᵐ x ∂muHaar, p (chartInv x) :=
    transport_affine_ae hMass hEmb hMeasureChart hLeft hp
  have hBack (x : V) (hx : x ∈ Q) : physRead (chartInv x) = affineBack Laff x0 x := by
    have he : x0 + Laff (physRead (chartInv x)) = x := hRight x hx
    have hh := congrArg (fun y : V => Laff.symm (y - x0)) he
    simpa only [add_sub_cancel_left, Laff.symm_apply_apply, affineBack] using hh
  refine ⟨hRight,?_⟩
  intro f
  run_tac liftM (recordBoundary "ACTUAL_B1174_HAAR_AND_EXACT_AFFINE_RIGHT_INVERSE")
  let coreJet (g : H) (z : Tor) : Slots A :=
    (J0 g z, fun i => D i g z, fun i j => T i j g z)
  have hScut : ∀ᵐ z ∂muT,
      coreJet (Scut f) z = cutoffJets (pointJets χper (physRead z)) (coreJet f z) := by
    have h0 : (fun z => J0 (Scut f) z) =ᵐ[muT]
        fun z => χper (physRead z) • J0 f z := by
      rw [show J0 (Scut f) = M (J0 f) from DFunLike.congr_fun hSc0 f]
      exact hM _
    have h1 (i : Fin 4) : (fun z => D i (Scut f) z) =ᵐ[muT] fun z =>
        χper (physRead z) • D i f z + along χper (dir i) (physRead z) • J0 f z := by
      rw [show D i (Scut f) = M (D i f) + M1 i (J0 f) from DFunLike.congr_fun (hSc1 i) f]
      exact ae_lp_add (hM _) (hM1 _ _)
    have h2 (i j : Fin 4) : (fun z => T i j (Scut f) z) =ᵐ[muT] fun z =>
      χper (physRead z) • T i j f z + along χper (dir i) (physRead z) • D j f z +
        (along χper (dir j) (physRead z) • D i f z +
          along (along χper (dir j)) (dir i) (physRead z) • J0 f z) := by
      rw [show T i j (Scut f) =
        M (T i j f) + ((M1 i (D j f) + M1 j (D i f)) + M2 i j (J0 f))
        from DFunLike.congr_fun (hSc2 i j) f]
      have hz := ae_lp_add (hM (T i j f))
        (ae_lp_add (ae_lp_add (hM1 (D j f) i) (hM1 (D i f) j)) (hM2 (J0 f) i j))
      simpa only [along, dir, add_assoc] using hz
    filter_upwards [h0,ae_all_iff.mpr h1,
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (h2 i))] with z hz0 hz1 hz2
    exact Prod.ext hz0 (Prod.ext (funext hz1) (funext fun i => funext (hz2 i)))
  have hPer (g : H) : ∀ᵐ z ∂muT, Pper g z =
      normJetEval (fun i j => a i j (physRead z)) (fun i => b i (physRead z)) (c (physRead z))
        (coreJet g z) := by
    have hDiag := ae_lp_sum (μ := muT) (fun i : Fin 4 => T i i g)
      (fun i z => T i i g z) (fun _ => Filter.EventuallyEq.rfl)
    have hPrincipal := ae_lp_sum (μ := muT) (fun i => ∑ j, Au i j (T i j g))
      (fun i z => ∑ j, a i j (physRead z) • T i j g z)
      (fun i => ae_lp_sum _ _ (fun j => hAu (T i j g) i j))
    have hFirst := ae_lp_sum (μ := muT) (fun i => Bu i (D i g))
      (fun i z => b i (physRead z) (D i g z)) (fun i => hBu (D i g) i)
    have hn := (Lp.coeFn_neg (∑ i : Fin 4, T i i g)).trans (hDiag.neg)
    have h := ae_lp_add (ae_lp_add (ae_lp_add hn hPrincipal) hFirst) (hCu (J0 g))
    have hOp : Pper g = -(∑ i : Fin 4, T i i g) +
        (∑ i : Fin 4, ∑ j : Fin 4, Au i j (T i j g)) +
        (∑ i : Fin 4, Bu i (D i g)) + Cu (J0 g) := by
      simp only [Pper, add_apply, neg_apply, sum_apply, ContinuousLinearMap.comp_apply]
    filter_upwards [h] with z hz
    rw [hOp]
    simpa only [Pi.add_apply, Pi.neg_apply, normJetEval, coreJet] using hz
  run_tac liftM (recordBoundary "SAME_SCUT_AND_ACTUAL_PERIODIC_EVALUATION_READ")
  obtain ⟨v,U,U1,U2,hSmooth,hRead,hRead1,hRead2,_,hLim,hLim1,hLim2⟩ :=
    OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores.the_same_real_periodic_H2_resolvent_has_an_actual_smooth_physical_core
      r J0 D T hJ hD hT f
  let Idx := Unit ⊕ (Fin 4 ⊕ (Fin 4 × Fin 4))
  let seq : Idx → ℕ → H := Sum.elim (fun _ => U)
    (Sum.elim U1 (fun p : Fin 4 × Fin 4 => U2 p.1 p.2))
  let sLim : Idx → H := Sum.elim (fun _ => J0 f)
    (Sum.elim (fun i => D i f) (fun p : Fin 4 × Fin 4 => T p.1 p.2 f))
  have hEach (i : Idx) : Tendsto (seq i) atTop (𝓝 (sLim i)) := by
    rcases i with _ | (i | ⟨i,j⟩)
    · exact hLim
    · exact hLim1 i
    · exact hLim2 i j
  obtain ⟨ns,_,hSub⟩ := finite_ae_subsequence muT seq sLim hEach
  have hMeasJets (n : ℕ) : ∀ᵐ z ∂muT,
      (U n z, (fun i => U1 i n z), fun i j => U2 i j n z) =
        pointJets (v n) (physRead z) := by
    filter_upwards [hRead n,ae_all_iff.mpr (fun i => hRead1 i n),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => hRead2 i j n))]
      with z hz0 hz1 hz2
    exact Prod.ext hz0 (Prod.ext (funext hz1) (funext fun i => funext (hz2 i)))
  have hConvergence : ∀ᵐ z ∂muT,
      Tendsto (fun n => pointJets (v (ns n)) (physRead z)) atTop (𝓝 (coreJet f z)) := by
    filter_upwards [hSub,ae_all_iff.mpr hMeasJets] with z hz hMeas
    have h0 : Tendsto (fun n => U (ns n) z) atTop (𝓝 (J0 f z)) := hz (.inl ())
    have h1 (i : Fin 4) : Tendsto (fun n => U1 i (ns n) z) atTop (𝓝 (D i f z)) :=
      hz (.inr (.inl i))
    have h2 (i j : Fin 4) : Tendsto (fun n => U2 i j (ns n) z) atTop (𝓝 (T i j f z)) :=
      hz (.inr (.inr (i,j)))
    have hMain := h0.prodMk_nhds ((tendsto_pi_nhds.mpr h1).prodMk_nhds
      (tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (h2 i))))
    exact hMain.congr' (Eventually.of_forall fun n => hMeas (ns n))
  run_tac liftM (recordBoundary "ACTUAL_B1149_SIMULTANEOUS_21_SLOT_AE_SUBSEQUENCE")
  have hOnQ : ∀ᵐ x ∂muHaar, x ∈ Q := ae_restrict_mem hQ.isClosed.measurableSet
  filter_upwards [hOnQ, hAE hConvergence, hAE hScut, hAE (hPer (Scut f)),
    hEval (returnedJets f), hR0 f, ae_all_iff.mpr (hR1 f),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hR2 f i))]
    with x hx hConv hCutAt hPerAt hEvalAt hv0 hv1 hv2
  let y := affineBack Laff x0 x
  have hReadBack : physRead (chartInv x) = y := hBack x hx
  have hCoord : x0 + Laff y = x := by
    change x0 + Laff (Laff.symm (x-x0)) = x
    rw [Laff.apply_symm_apply]
    abel
  have hCoordIn : coord y ∈ Q := by
    change x0 + Laff y ∈ Q
    rw [hCoord]
    exact hx
  have hLaw (θ : V → W0) (hθ : ContDiff ℝ ∞ θ) :
      ads (normJetEval (fun i j => a i j y) (fun i => b i y) (c y)
        (pointJets (fun w => ads.symm (θ (x0 + Laff w))) y)) =
        physJetEval (G x) (fun i => lower i x) (zero x) (pointJets θ (x0 + Laff y)) := by
    have h := hNorm θ hθ y hCoordIn
    change ads (normJetEval (fun i j => a i j y) (fun i => b i y) (c y)
      (pointJets (fun w => ads.symm (θ (x0 + Laff w))) y)) =
        physJetEval (G (x0 + Laff y)) (fun i => lower i (x0 + Laff y))
          (zero (x0 + Laff y)) (pointJets θ (x0 + Laff y)) at h
    rw [hCoord] at h ⊢
    exact h
  let out : A →L[ℝ] W0 := ads.toLinearIsometry.toContinuousLinearMap
  let current := coreJet f (chartInv x)
  let measured : Slots W0 := ((returnedJets f).1 x, fun i => (returnedJets f).2.1 i x,
    fun i j => (returnedJets f).2.2 i j x)
  have hReturn : measured = cutoffJets (pointJets χ x) (affineJets Laff out current) :=
    Prod.ext hv0 (Prod.ext (funext hv1) (funext fun i => funext (hv2 i)))
  have hS :
      Tendsto (fun n => pointJets (v (ns n)) y) atTop (𝓝 current) := by
    rw [← hReadBack]
    exact hConv
  have hCutNormalized : coreJet (Scut f) (chartInv x) = cutoffJets (pointJets χper y) current := by
    rw [← hReadBack]
    exact hCutAt
  have hOperator : Pper (Scut f) (chartInv x) =
      normJetEval (fun i j => a i j y) (fun i => b i y) (c y) (cutoffJets (pointJets χper y) current) := by
    change Pper (Scut f) (chartInv x) = _ at hPerAt
    rw [hReadBack, hCutNormalized] at hPerAt
    exact hPerAt
  have hLimit := normalized_cutoff_identity_of_limit Laff out (pointJets χper y) (pointJets χ x)
    (fun i j => a i j y) (fun i => b i y) (c y) (G x) (fun i => lower i x) (zero x)
    (fun n => pointJets (v (ns n)) y) current hS (fun n => by
      have h := smooth_normalized_cutoff_identity Laff x0 y ads hχ hχper (hχg y hCoordIn)
        (fun i j => a i j y) (fun i => b i y) (c y) (G x) (fun i => lower i x) (zero x)
        hLaw (v (ns n)) (hSmooth (ns n)).1
      rw [hCoord] at h
      exact h)
  calc
    Eval (returnedJets f) x = physJetEval (G x) (fun i => lower i x) (zero x) measured := hEvalAt
    _ = ads (normJetEval (fun i j => a i j y) (fun i => b i y) (c y)
      (cutoffJets (pointJets χper y) current)) := by
        rw [hReturn]
        exact hLimit.symm
    _ = ads (Pper (Scut f) (chartInv x)) := congrArg ads hOperator.symm


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_regular_periodic_operator_of_the_cutoff_is_the_literal_physical_jet_evaluation

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularPeriodicCutoffOperatorEqualsItsExactPhysicalJetEvaluation
