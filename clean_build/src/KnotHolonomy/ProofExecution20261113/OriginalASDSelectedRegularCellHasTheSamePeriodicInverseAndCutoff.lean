import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryBodyCoefficientsNormalizeInTheirSameActualSmallCell
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFixedBodyCellSuppliesTheSamePeriodicCoefficientsAndCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyPeriodicInversePreservesActualRealCoefficientJets
import KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicBodyHasItsExactTwoSquareCutoffDefects

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSelectedRegularCellHasTheSamePeriodicInverseAndCutoff

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1258:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0bb942ff95e5_B1258_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev Vec := EuclideanSpace ℝ (Fin 4)
private abbrev Matrix4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev invMatrix (G : Matrix4) : Matrix4 := @Inv.inv Matrix4 Matrix.inv G
private abbrev axis (i : Fin 4) : Vec := EuclideanSpace.single i (1 : ℝ)
private abbrev openCell : Set Vec := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi}
private abbrev closedCell : Set Vec := {x | ∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi}

private theorem affine_inverse_entries (L : Vec ≃L[ℝ] Vec) (G : Matrix4)
    (hG : G.PosDef) (K : Matrix4) (hK : K = invMatrix G) (i j : Fin 4) :
    invMatrix (fun s t => ∑ k : Fin 4, ∑ l : Fin 4,
      (L (axis s)).ofLp k * G k l * (L (axis t)).ofLp l) i j =
    ∑ k : Fin 4, ∑ l : Fin 4, (L.symm (axis k)).ofLp i * K k l * (L.symm (axis l)).ofLp j := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let A : Matrix4 := LinearMap.toMatrix e e L.toLinearEquiv.toLinearMap
  let R : Matrix4 := LinearMap.toMatrix e e L.symm.toLinearEquiv.toLinearMap
  have hA (k l : Fin 4) : A k l = (L (axis l)).ofLp k := by
    simp only [A, LinearMap.toMatrix_apply, e, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    rfl
  have hR (k l : Fin 4) : R k l = (L.symm (axis l)).ofLp k := by
    simp only [R, LinearMap.toMatrix_apply, e, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    rfl
  have hRA : R * A = 1 := by
    dsimp only [R, A]
    rw [← LinearMap.toMatrix_comp e e e]
    have h : L.symm.toLinearEquiv.toLinearMap.comp L.toLinearEquiv.toLinearMap =
        LinearMap.id (R := ℝ) (M := Vec) :=
      LinearMap.ext fun z => L.symm_apply_apply z
    rw [h, LinearMap.toMatrix_id]
  have hAR : A * R = 1 := by
    dsimp only [R, A]
    rw [← LinearMap.toMatrix_comp e e e]
    have h : L.toLinearEquiv.toLinearMap.comp L.symm.toLinearEquiv.toLinearMap =
        LinearMap.id (R := ℝ) (M := Vec) :=
      LinearMap.ext fun z => L.apply_symm_apply z
    rw [h, LinearMap.toMatrix_id]
  have hCov : (fun s t => ∑ k : Fin 4, ∑ l : Fin 4,
      (L (axis s)).ofLp k * G k l * (L (axis t)).ofLp l) = A.transpose * G * A := by
    ext s t
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, hA]
    exact Finset.sum_comm
  have hGK : G * K = 1 := by
    rw [hK]
    exact Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit)
  have hProduct : (A.transpose * G * A) * (R * K * R.transpose) = 1 := by
    calc
      _ = (A.transpose * G) * (A * R) * K * R.transpose := by
        simp only [Matrix.mul_assoc]
      _ = A.transpose * R.transpose := by
        rw [hAR, Matrix.mul_one, Matrix.mul_assoc A.transpose G K, hGK, Matrix.mul_one]
      _ = 1 := by rw [← Matrix.transpose_mul, hRA, Matrix.transpose_one]
  rw [hCov, (show invMatrix (A.transpose * G * A) = R * K * R.transpose from
    Matrix.inv_eq_right_inv hProduct)]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, hR]
  exact Finset.sum_comm

run_cmd recordBoundary "MATRIX_INVERSE_ON_THE_SAME_AFFINE_CELL"

private abbrev firstDir {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : Vec → F) (x : Vec) : F := fderiv ℝ f x (axis i)

private theorem smooth_direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec → F} (h : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (firstDir i f) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

private def conjugateEnd {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : A ≃ₗᵢ[ℝ] F) :
    (F →L[ℝ] F) →L[ℝ] (A →L[ℝ] A) :=
  ((ContinuousLinearMap.compL ℝ A F A) e.symm.toLinearIsometry.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ A F F).flip e.toLinearIsometry.toContinuousLinearMap)

private theorem conjugateEnd_apply {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : A ≃ₗᵢ[ℝ] F) (L : F →L[ℝ] F) (v : A) :
    conjugateEnd e L v = e.symm (L (e v)) := rfl

private abbrev differentialAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : Matrix4) (b : Fin 4 → F →L[ℝ] F) (c : F →L[ℝ] F) (f : Vec → F) (x : Vec) : F :=
  -(∑ i : Fin 4, ∑ j : Fin 4, G i j • firstDir i (firstDir j f) x) +
    (∑ i : Fin 4, b i (firstDir i f x)) + c (f x)

private theorem conjugate_differential {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : A ≃ₗᵢ[ℝ] F)
    (G : Matrix4) (b : Fin 4 → F →L[ℝ] F) (c : F →L[ℝ] F)
    (f : Vec → F) (hf : ContDiff ℝ ∞ f) (x : Vec) :
    e (differentialAt G (fun i => conjugateEnd e (b i)) (conjugateEnd e c) (e.symm ∘ f) x) =
      differentialAt G b c f x := by
  have hDir (g : Vec → F) (hg : Differentiable ℝ g) (i : Fin 4) (y : Vec) :
      firstDir i (e.symm ∘ g) y = e.symm (firstDir i g y) :=
    congrArg (fun L : Vec →L[ℝ] A => L (axis i))
      (e.symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp y (hg y).hasFDerivAt).fderiv
  have h1 (i : Fin 4) : firstDir i (e.symm ∘ f) = e.symm ∘ firstDir i f :=
    funext (hDir f (hf.differentiable (by simp)) i)
  have h2 (i j : Fin 4) :
      firstDir i (firstDir j (e.symm ∘ f)) x = e.symm (firstDir i (firstDir j f) x) := by
    rw [h1 j]
    exact hDir _ ((smooth_direction hf j).differentiable (by simp)) i x
  have hPrincipal :
      (∑ i : Fin 4, ∑ j : Fin 4, G i j • e (firstDir i (firstDir j (e.symm ∘ f)) x)) =
      ∑ i : Fin 4, ∑ j : Fin 4, G i j • firstDir i (firstDir j f) x := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h2 i j, LinearIsometryEquiv.apply_symm_apply]
  have hLower :
      (∑ i : Fin 4, b i (e (firstDir i (e.symm ∘ f) x))) =
      ∑ i : Fin 4, b i (firstDir i f x) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hDir f (hf.differentiable (by simp)) i x, LinearIsometryEquiv.apply_symm_apply]
  simp only [differentialAt, map_add, map_neg, map_sum, map_smul, conjugateEnd_apply,
    Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [hPrincipal, hLower]

private theorem openCell_closure : closure openCell = closedCell := by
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

private theorem closed_cutoff_derivatives {f g : Vec → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : ∀ x ∈ openCell, f =ᶠ[𝓝 x] g) :
    (∀ i, EqOn (firstDir i f) (firstDir i g) closedCell) ∧
      ∀ i j, EqOn (firstDir i (firstDir j f)) (firstDir i (firstDir j g)) closedCell := by
  rw [← openCell_closure]
  constructor
  · intro i
    have he : EqOn (firstDir i f) (firstDir i g) openCell := fun x hx =>
      congrArg (fun L : Vec →L[ℝ] ℝ => L (axis i)) (h x hx).fderiv_eq
    exact he.closure (smooth_direction hf i).continuous (smooth_direction hg i).continuous
  · intro i j
    have he : EqOn (firstDir i (firstDir j f)) (firstDir i (firstDir j g)) openCell := by
      intro x hx
      have hFirst : firstDir j f =ᶠ[𝓝 x] firstDir j g :=
        ((h x hx).fderiv (𝕜 := ℝ)).fun_comp (fun L : Vec →L[ℝ] ℝ => L (axis j))
      exact congrArg (fun L : Vec →L[ℝ] ℝ => L (axis i)) hFirst.fderiv_eq
    exact he.closure (smooth_direction (smooth_direction hf j) i).continuous
      (smooth_direction (smooth_direction hg j) i).continuous

elab "sameCutoffLemma% " key:str : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicBodyHasItsExactTwoSquareCutoffDefects
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore mod (mod.str key.getString))

run_cmd recordBoundary "ACTUAL_COMPONENT_TRANSPORT_AND_CLOSED_CELL_JETS"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_actual_regular_cell_has_the_periodic_operator_and_both_defects :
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
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  (∀ p : P, 0 < S.weight p) →
  ∀ a : P,
    let V := Model 4;
    let I := fun k : ℕ => TensorHSReadout.Index 4 ASDDomains.coefficientDimension k;
    let W := fun k : ℕ => EuclideanSpace ℝ (I k);
    let c := extChartAt (𝓡 4) a;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let locWeight := S.weight ∘ c.symm;
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let bF := stdOrthonormalBasis ℝ ad;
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
      let Phys := fun (f : V → W 0) (z : V) =>
        -(∑ i : Fin 4, ∑ j : Fin 4, K z i j •
          fderiv ℝ (fun x => fderiv ℝ f x (d j)) z (d i)) +
        (∑ i : Fin 4, lower i z (fderiv ℝ f z (d i))) + zero z (f z);
      (∀ (f : V → W 0), ContDiffOn ℝ ∞ f U → ∀ z ∈ U, N f z = Phys f z) →
    ∀ (Laff : V ≃L[ℝ] V),
      let coord := fun x : V => c a + Laff x;
      let back := fun x : V => Laff.symm (x - c a);
      let Gcov := fun x : V => (fun i j => bin (gram (coord x)) (Laff (d i)) (Laff (d j)) : Mat);
      let Bhat := fun (i : Fin 4) (x : V) => ∑ j : Fin 4, (Laff.symm (d j)).ofLp i • lower j (coord x);
      let Chat := zero ∘ coord;
      let Ginv := fun (x : V) (i j : Fin 4) =>
        ∑ k : Fin 4, ∑ l : Fin 4, (Laff.symm (d k)).ofLp i * K (coord x) k l * (Laff.symm (d l)).ofLp j;
      let openBox : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi};
      let closedBox : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi};
      let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun i => (2 * Real.pi) * (n i : ℝ)) : V);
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
      ∀ (χ : V → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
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
          let κ := χ ∘ coord;
          let dκ := fun i x => fderiv ℝ κ x (d i);
          let ddκ := fun i j x => fderiv ℝ (dκ j) x (d i);
          ∃ (a : Fin 4 → Fin 4 → V → ℝ) (b : Fin 4 → V → A →L[ℝ] A) (z0 : V → A →L[ℝ] A),
            (∀ x : V, coord x ∈ Q →
              (∀ i j, a i j x = (if i = j then 1 else 0) - Ginv x i j) ∧
              (∀ i (v : A), b i x v = ads.symm (Bhat i x (ads v))) ∧
              (∀ v : A, z0 x v = ads.symm (zero (coord x) (ads v)))) ∧
            let Pnorm := fun (f : V → A) (x : V) =>
              -(∑ i : Fin 4, fderiv ℝ (fun y => fderiv ℝ f y (d i)) x (d i)) +
              (∑ i : Fin 4, ∑ j : Fin 4, a i j x •
                fderiv ℝ (fun y => fderiv ℝ f y (d j)) x (d i)) +
              (∑ i : Fin 4, b i x (fderiv ℝ f x (d i))) + z0 x (f x);
            (∀ (θ : V → W 0), ContDiff ℝ ∞ θ → ∀ x : V, coord x ∈ Q →
              ads (Pnorm (ads.symm ∘ θ ∘ coord) x) = Phys θ (coord x)) ∧
            ∃ (Au : Fin 4 → Fin 4 → H →L[ℝ] H) (Bu : Fin 4 → H →L[ℝ] H)
              (Cu J0 : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
              (∀ i j, ‖Au i j‖ ≤ ε) ∧
              (∀ (f : H) i j, (fun z : Tor => Au i j f z) =ᵐ[muT] fun z => a i j (physRead z) • f z) ∧
              (∀ (f : H) i, (fun z : Tor => Bu i f z) =ᵐ[muT] fun z => b i (physRead z) (f z)) ∧
              (∀ f : H, (fun z : Tor => Cu f z) =ᵐ[muT] fun z => z0 (physRead z) (f z)) ∧
              (∀ f : H, ∀ k m, F.repr (coeff k (J0 f)) m = ((qFreq m : ℂ)⁻¹) * F.repr (coeff k f) m) ∧
              (∀ f : H, ∀ k i m, F.repr (coeff k (D i f)) m =
                (Complex.I * (m i : ℂ)) * F.repr (coeff k (J0 f)) m) ∧
              (∀ f : H, ∀ k i j m, F.repr (coeff k (T i j f)) m =
                (Complex.I * (m i : ℂ)) * (Complex.I * (m j : ℂ)) * F.repr (coeff k (J0 f)) m) ∧
              let I := ContinuousLinearMap.id ℝ H;
              J0 - (∑ i : Fin 4, T i i) = I ∧ IsCompactOperator J0 ∧
              (∀ i, IsCompactOperator (D i)) ∧ (∀ i j, ‖T i j‖ ≤ 1) ∧
              let Pper := -(∑ i : Fin 4, T i i) +
                (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
                (∑ i : Fin 4, (Bu i).comp (D i)) + Cu.comp J0;
              ∃ (χper : V → ℝ) (M Scut Inv : H →L[ℝ] H)
                 (M1 : Fin 4 → H →L[ℝ] H) (M2 : Fin 4 → Fin 4 → H →L[ℝ] H),
                ContDiff ℝ ∞ χper ∧ (∀ n x, χper (x + lattice n) = χper x) ∧
                Set.EqOn χper κ closedBox ∧ (∀ x : V, coord x ∈ Q → χper =ᶠ[𝓝 x] κ) ∧
                (∀ f : H, (fun z : Tor => M f z) =ᵐ[muT] fun z => χ (chart z) • f z) ∧
                (∀ (f : H) i, (fun z : Tor => M1 i f z) =ᵐ[muT] fun z => dκ i (physRead z) • f z) ∧
                (∀ (f : H) i j, (fun z : Tor => M2 i j f z) =ᵐ[muT] fun z => ddκ i j (physRead z) • f z) ∧
                J0.comp Scut = M.comp J0 ∧
                (∀ i, (D i).comp Scut = M.comp (D i) + (M1 i).comp J0) ∧
                (∀ i j, (T i j).comp Scut = M.comp (T i j) +
                  ((M1 i).comp (D j) + (M1 j).comp (D i) + (M2 i j).comp J0)) ∧
                ‖Inv‖ ≤ (1 - 16 * ε)⁻¹ ∧
                IsCompactOperator (I - Inv.comp Pper : H →L[ℝ] H) ∧
                IsCompactOperator (M.comp M - Pper.comp (Scut.comp (Inv.comp M)) : H →L[ℝ] H) := by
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
  intro E J g Aref Dref ad _hGeom _hWeight _hWeightPos a V II W c U locWeight d bF op tr N C Kmat
    Mat mi gram bin hGram lower zero Phys hPhys Laff coord back Gcov Bhat Chat Ginv openBox closedBox
    lattice Hat Vsmall hVsmall hVInside hGcov hGPos hBhat hChat hHat ε hε hεSmall hError Q hQ hQImage
    χ hχ hχSupport r A ads
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  intro Tor muT H LC F coeff qFreq physRead chart κ dκ ddκ
  have hLeft (x : V) : back (coord x) = x := by
    change Laff.symm (c a + Laff x - c a) = x
    rw [add_comm (c a) (Laff x), add_sub_cancel_right, Laff.symm_apply_apply]
  have hContinuousBack : Continuous back :=
    Laff.symm.continuous.comp (continuous_id.sub continuous_const)
  let Knorm : Set V := back '' Q
  have hKnorm : IsCompact Knorm := hQ.image hContinuousBack
  have hMemK (x : V) (hx : coord x ∈ Q) : x ∈ Knorm :=
    ⟨coord x, hx, hLeft x⟩
  have hKInside : Knorm ⊆ Vsmall := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hQImage hx
    rwa [hLeft]
  have hSmallBox : Vsmall ⊆ openBox := fun _ hx => (hVInside hx).2
  have hKOpen : Knorm ⊆ openBox := hKInside.trans hSmallBox
  have hKClosed : Knorm ⊆ closedBox := fun _ hx i =>
    ⟨(hKOpen hx i).1.le, (hKOpen hx i).2.le⟩
  have hCoordSmooth : ContDiff ℝ ∞ coord := contDiff_const.add Laff.contDiff
  have hκ : ContDiff ℝ ∞ κ := hχ.comp hCoordSmooth
  have hSupp : tsupport κ ⊆ Knorm := by
    have hSuppPre : tsupport κ ⊆ coord ⁻¹' Q := by
      apply closure_minimal _ (hQ.isClosed.preimage hCoordSmooth.continuous)
      intro x hx
      exact hχSupport (subset_tsupport χ hx)
    exact fun x hx => hMemK x (hSuppPre hx)
  have hGinv (x : V) (hx : x ∈ Vsmall) (i j : Fin 4) :
      mi (Gcov x) i j = Ginv x i j :=
    affine_inverse_entries Laff (gram (coord x)) (hGram (coord x) (hVInside hx).1).1
      (Kmat (coord x)) (hGram (coord x) (hVInside hx).1).2 i j
  let bModel (i : Fin 4) : V → A →L[ℝ] A := fun x => conjugateEnd ads (Bhat i x)
  let cModel : V → A →L[ℝ] A := fun x => conjugateEnd ads (Chat x)
  have hbModel (i : Fin 4) : ContDiffOn ℝ ∞ (bModel i) Vsmall :=
    (conjugateEnd ads).contDiff.comp_contDiffOn (hBhat i)
  have hcModel : ContDiffOn ℝ ∞ cModel Vsmall :=
    (conjugateEnd ads).contDiff.comp_contDiffOn hChat
  run_tac liftM (recordBoundary "SAME_NORMALIZED_COMPACT_AND_PHYSICAL_COEFFICIENTS")
  have hCell :=
    OriginalASDScalarFixedBodyCellSuppliesTheSamePeriodicCoefficientsAndCutoff.the_same_selected_body_cell_has_its_actual_periodic_coefficients_multipliers_and_cutoff
      r Vsmall hVsmall hSmallBox Gcov bModel cModel hGcov hGPos hbModel hcModel ε hε hεSmall
      hError Knorm hKnorm hKInside
  obtain ⟨hCutoff, ρ, _hρSmooth, _hρCompact, _hρSupport, _hρRange, hρOne,
    ap, bp, zp, _hap, _hbp, _hzp, _hPeriodic, _hBoundA, _hBoundBC, hCoefficients,
    hDifferential, Au, Bu, _Bs, Cu, _Cs, hAuBound, hAu, hBu, _hBs, hCu, _hCs⟩ := hCell
  obtain ⟨χper,hχper,hχPeriod,hχClosed,hχGerm⟩ := hCutoff κ hκ hSupp
  refine ⟨ap,bp,zp,?_,?_⟩
  · intro x hx
    have hK := hMemK x hx
    have hsmall := hKInside hK
    have hPlateauPoint : x ∈ {y : V | ρ y = 1} := interior_subset (hρOne hK)
    have hOne : ρ x = 1 := hPlateauPoint
    obtain ⟨ha,hb,hc⟩ := hCoefficients x (hKClosed hK)
    refine ⟨?_,?_,?_⟩
    · intro i j
      have hs := ha i j
      rw [hOne, one_mul] at hs
      exact hs.trans (congrArg (fun z : ℝ => (if i = j then 1 else 0) - z) (hGinv x hsmall i j))
    · intro i v
      rw [hb i, hOne, one_smul]
      exact conjugateEnd_apply ads (Bhat i x) v
    · intro v
      rw [hc, hOne, one_smul]
      exact conjugateEnd_apply ads (Chat x) v
  intro Pnorm
  refine ⟨?_,?_⟩
  · intro θ hθ x hx
    have hK := hMemK x hx
    have hFormula : Pnorm (ads.symm ∘ θ ∘ coord) x =
        differentialAt (mi (Gcov x)) (fun i => bModel i x) (cModel x) (ads.symm ∘ θ ∘ coord) x :=
      hDifferential _ x hK
    calc
      ads (Pnorm (ads.symm ∘ θ ∘ coord) x) =
          ads (differentialAt (mi (Gcov x)) (fun i => bModel i x) (cModel x) (ads.symm ∘ θ ∘ coord) x) :=
        congrArg ads hFormula
      _ = Hat (θ ∘ coord) x :=
        conjugate_differential ads (mi (Gcov x)) (fun i => Bhat i x) (Chat x)
          (θ ∘ coord) (hθ.comp hCoordSmooth) x
      _ = N θ (coord x) := hHat θ hθ.contDiffOn x (hKInside hK)
      _ = Phys θ (coord x) := hPhys θ hθ.contDiffOn (coord x) (hVInside (hKInside hK)).1
  run_tac liftM (recordBoundary "SAME_ORIGINAL_AND_NORMALIZED_DIFFERENTIAL")
  obtain ⟨J0,D,T,_hJNorm,_hDNorm,hTNorm,hJ,hD,hT,_hInverse,hId,hJCompact,hDCompact⟩ :=
    OriginalASDScalarBodyPeriodicInversePreservesActualRealCoefficientJets.periodic_scalar_H2_inverse_and_jets_act_on_the_same_real_coefficient_L2 r
  refine ⟨Au,Bu,Cu,J0,D,T,hAuBound,hAu,hBu,hCu,hJ,hD,hT,?_⟩
  intro IH
  refine ⟨hId,hJCompact,hDCompact,hTNorm,?_⟩
  intro Pper
  have hCut :=
    OriginalASDPeriodicBodyHasItsExactTwoSquareCutoffDefects.same_periodic_body_has_two_compact_defects_against_its_actual_square_cutoff
      r J0 D T hJ hD hT hId hJCompact hDCompact hTNorm χper hχper hχPeriod
  obtain ⟨M,M1,M2,hM,hM1,hM2,hJcut,hDcut,hTcut,hInv⟩ := hCut
  let Scut : H →L[ℝ] H :=
    M - 2 • (∑ i : Fin 4, (M1 i).comp (D i)) - (∑ i : Fin 4, (M2 i i).comp J0)
  have hSmall : 16 * ε < 1 := by linarith
  obtain ⟨_,_,Inv,hInvNorm,hCompactLeft,_,_,_,_,hCompactRight⟩ :=
    hInv ap bp zp Au Bu Cu hAu hBu hCu ε hε.le hSmall hAuBound
  have hRead (z : Tor) : physRead z ∈ closedBox := (sameCutoffLemma% "physicalRead_in_cell") z
  obtain ⟨hCut1,hCut2⟩ := closed_cutoff_derivatives hχper hκ hχGerm
  refine ⟨χper,M,Scut,Inv,M1,M2,hχper,hχPeriod,hχClosed,?_,?_,?_,?_,
    hJcut,hDcut,hTcut,hInvNorm,hCompactLeft,hCompactRight⟩
  · intro x hx
    exact hχGerm x (hKOpen (hMemK x hx))
  · intro f
    filter_upwards [hM f] with z hz
    exact hz.trans (congrArg (fun v : ℝ => v • f z) (hχClosed (hRead z)))
  · intro f i
    filter_upwards [hM1 f i] with z hz
    exact hz.trans (congrArg (fun v : ℝ => v • f z) (hCut1 i (hRead z)))
  · intro f i j
    filter_upwards [hM2 f i j] with z hz
    exact hz.trans (congrArg (fun v : ℝ => v • f z) (hCut2 i j (hRead z)))

run_cmd recordBoundary "SAME_PERIODIC_INVERSE_AND_BOTH_DEFECTS"

end KnotHolonomy.ProofExecution20261113.OriginalASDSelectedRegularCellHasTheSamePeriodicInverseAndCutoff
