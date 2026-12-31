import KnotHolonomy.ProofExecution20261113.OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientHigherJetL4Products

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 520000
set_option maxHeartbeats 28000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDThreeNativeJetsHaveTheirActualBoundedCubicProduct

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1482:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5ac14660b7e1_B1482_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open scoped NNReal

private theorem same_read_bound
    {P X F : Type*} [MeasurableSpace P] (μ : Measure P)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : X →L[ℝ] Lp F 2 μ) (W : X →L[ℝ] Lp F p μ) (C : ℝ)
    (hW : ‖W‖ ≤ C)
    (hRead : ∀ x, (fun q => W x q) =ᵐ[μ] fun q => L x q) :
    ∀ x, eLpNorm (L x) p μ ≤ ENNReal.ofReal (C * ‖x‖) := by
  intro x
  rw [← eLpNorm_congr_ae (hRead x), ← Lp.enorm_def (W x), ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal
    ((W.le_opNorm x).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg x)))

private theorem holder_four_four : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have h : ENNReal.ofReal ((4 : ℝ)⁻¹ + (4 : ℝ)⁻¹) = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
    norm_num
  rw [ENNReal.ofReal_add (by positivity) (by positivity)] at h
  simpa only [ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (4 : ℝ)),
    ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)), ENNReal.ofReal_ofNat] using h

private theorem ordered_product_holder
    {P F G H V : Type*} [MeasurableSpace P] {μ : Measure P}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p₁ p₂ p₃ p₁₂ : ℝ≥0∞) [ENNReal.HolderTriple p₁ p₂ p₁₂]
    [ENNReal.HolderTriple p₁₂ p₃ 2]
    (B : F →L[ℝ] G →L[ℝ] H →L[ℝ] V) (M : ℝ≥0)
    (hB : ∀ a b u, ‖B a b u‖ ≤ (M : ℝ) * ‖a‖ * ‖b‖ * ‖u‖)
    (f : Lp F 2 μ) (g : Lp G 2 μ) (h : Lp H 2 μ) :
    eLpNorm (fun q => B (f q) (g q) (h q)) 2 μ ≤
      (M : ℝ≥0∞) * eLpNorm f p₁ μ * eLpNorm g p₂ μ * eLpNorm h p₃ μ := by
  let bg := fun q : P => B (f q) (g q)
  have hbg : AEStronglyMeasurable bg μ :=
    B.aestronglyMeasurable_comp₂ (Lp.aestronglyMeasurable f) (Lp.aestronglyMeasurable g)
  have h₁ : eLpNorm bg p₁₂ μ ≤ (M : ℝ≥0∞) * eLpNorm f p₁ μ * eLpNorm g p₂ μ :=
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := p₁) (q := p₂) (r := p₁₂)
      (fun a b => B a b) M B.continuous₂
      (Lp.aestronglyMeasurable f) (Lp.aestronglyMeasurable g) (ae_of_all _ fun q =>
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hB (f q) (g q)))
  let eval : (H →L[ℝ] V) →L[ℝ] H →L[ℝ] V := (ContinuousLinearMap.apply ℝ V).flip
  have h₂ : eLpNorm (fun q => B (f q) (g q) (h q)) 2 μ ≤
      eLpNorm bg p₁₂ μ * eLpNorm h p₃ μ := by
    have hk := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
      (p := p₁₂) (q := p₃) (r := (2 : ℝ≥0∞)) (fun L u => eval L u)
      1 eval.continuous₂ hbg (Lp.aestronglyMeasurable h) (ae_of_all _ fun q => by
        change ‖bg q (h q)‖ ≤ (↑(1 : ℝ≥0) : ℝ) * ‖bg q‖ * ‖h q‖
        simpa only [NNReal.coe_one, one_mul] using (bg q).le_opNorm (h q))
    simpa only [eval, ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply, bg,
      ENNReal.coe_one, one_mul] using hk
  exact h₂.trans (mul_le_mul_left h₁ _)

private theorem bounded_measured_trilinear
    {P X Y U F G H V : Type*} [MeasurableSpace P] (μ : Measure P)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p₁ p₂ p₃ p₁₂ : ℝ≥0∞) [ENNReal.HolderTriple p₁ p₂ p₁₂] [ENNReal.HolderTriple p₁₂ p₃ 2]
    (L : X →L[ℝ] Lp F 2 μ) (R : Y →L[ℝ] Lp G 2 μ) (S : U →L[ℝ] Lp H 2 μ)
    (A C D : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hL : ∀ x, eLpNorm (L x) p₁ μ ≤ ENNReal.ofReal (A*‖x‖))
    (hR : ∀ y, eLpNorm (R y) p₂ μ ≤ ENNReal.ofReal (C*‖y‖))
    (hS : ∀ u, eLpNorm (S u) p₃ μ ≤ ENNReal.ofReal (D*‖u‖)) :
    ∃ K > (0 : ℝ),
      ∀ (B : F →L[ℝ] G →L[ℝ] H →L[ℝ] V)
        (M : ℝ), 0 ≤ M → (∀ a b u, ‖B a b u‖ ≤ M * ‖a‖ * ‖b‖ * ‖u‖) →
      ∃ Q : X →L[ℝ] Y →L[ℝ] U →L[ℝ] Lp V 2 μ,
        (∀ x y u, ‖Q x y u‖ ≤ K * M * ‖x‖ * ‖y‖ * ‖u‖) ∧
        ∀ x y u, (fun q => Q x y u q) =ᵐ[μ] fun q => B (L x q) (R y q) (S u q) := by
  let K := A*C*D+1
  have hK : 0 < K := by
    dsimp [K]
    positivity
  refine ⟨K,hK,?_⟩
  intro B M hM hB
  let m : ℝ≥0 := ⟨M,hM⟩
  let f (x : X) (y : Y) (u : U) (q : P) := B (L x q) (R y q) (S u q)
  let E (x : X) (y : Y) (u : U) : ℝ≥0∞ :=
    (m : ℝ≥0∞) * ENNReal.ofReal (A*‖x‖) * ENNReal.ofReal (C*‖y‖) * ENNReal.ofReal (D*‖u‖)
  have hE (x : X) (y : Y) (u : U) : E x y u ≠ ⊤ := by
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hBound (x : X) (y : Y) (u : U) : eLpNorm (f x y u) 2 μ ≤ E x y u := by
    refine (ordered_product_holder p₁ p₂ p₃ p₁₂ B m hB (L x) (R y) (S u)).trans ?_
    dsimp [E]
    exact mul_le_mul' (mul_le_mul' (mul_le_mul_right (hL x) _) (hR y)) (hS u)
  have hMem (x : X) (y : Y) (u : U) : MemLp (f x y u) 2 μ :=
    (hBound x y u).trans_lt (lt_top_iff_ne_top.mpr (hE x y u))
  let val (x : X) (y : Y) (u : U) := (hMem x y u).toLp (f x y u)
  have hRead (x : X) (y : Y) (u : U) : (fun q => val x y u q) =ᵐ[μ] f x y u :=
    (hMem x y u).coeFn_toLp
  have hNorm (x : X) (y : Y) (u : U) : ‖val x y u‖ ≤ K*M*‖x‖*‖y‖*‖u‖ := by
    change ‖(hMem x y u).toLp (f x y u)‖ ≤ _
    rw [Lp.norm_toLp]
    calc
      _ ≤ (E x y u).toReal := ENNReal.toReal_mono (hE x y u) (hBound x y u)
      _ = (A*C*D)*M*‖x‖*‖y‖*‖u‖ := by
        simp only [E, ENNReal.toReal_mul, ENNReal.coe_toReal,
          ENNReal.toReal_ofReal (mul_nonneg hA (norm_nonneg x)),
          ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg y)),
          ENNReal.toReal_ofReal (mul_nonneg hD (norm_nonneg u))]
        change M * (A*‖x‖) * (C*‖y‖) * (D*‖u‖) = _
        ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 from zero_le_one)) hM)
              (norm_nonneg x))
            (norm_nonneg y))
          (norm_nonneg u)
  let inner (x : X) (y : Y) : U →ₗ[ℝ] Lp V 2 μ :=
    { toFun := val x y
      map_add' := by
        intro u u'
        apply Lp.ext
        filter_upwards [hRead x y (u+u'),hRead x y u,hRead x y u',
          Lp.coeFn_add (val x y u) (val x y u'), Lp.coeFn_add (S u) (S u')] with q h₁ h₂ h₃ h₄ h₅
        change val x y (u+u') q = (val x y u + val x y u') q
        rw [h₁,h₄]
        simp only [Pi.add_apply,h₂,h₃,f,map_add,h₅]
      map_smul' := by
        intro t u
        apply Lp.ext
        filter_upwards [hRead x y (t • u), hRead x y u,
          Lp.coeFn_smul t (val x y u), Lp.coeFn_smul t (S u)] with q h₁ h₂ h₃ h₄
        change val x y (t • u) q = (t • val x y u) q
        rw [h₁,h₃]
        simp only [Pi.smul_apply,h₂,f,map_smul,h₄] }
  let mid (x : X) (y : Y) : U →L[ℝ] Lp V 2 μ :=
    (inner x y).mkContinuous (K*M*‖x‖*‖y‖) (hNorm x y)
  have hMid (x : X) (y : Y) : ‖mid x y‖ ≤ K*M*‖x‖*‖y‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hNorm x y)
  let bilinear : X →ₗ[ℝ] Y →ₗ[ℝ] U →L[ℝ] Lp V 2 μ := LinearMap.mk₂ ℝ mid
    (by
      intro x x' y
      apply ContinuousLinearMap.ext
      intro u
      apply Lp.ext
      filter_upwards [hRead (x+x') y u,hRead x y u,hRead x' y u,
        Lp.coeFn_add (val x y u) (val x' y u), Lp.coeFn_add (L x) (L x')] with q h₁ h₂ h₃ h₄ h₅
      change val (x+x') y u q = (val x y u + val x' y u) q
      rw [h₁,h₄]
      simp only [Pi.add_apply,h₂,h₃,f,map_add,h₅,add_apply])
    (by
      intro t x y
      apply ContinuousLinearMap.ext
      intro u
      apply Lp.ext
      filter_upwards [hRead (t • x) y u,hRead x y u,
        Lp.coeFn_smul t (val x y u), Lp.coeFn_smul t (L x)] with q h₁ h₂ h₃ h₄
      change val (t • x) y u q = (t • val x y u) q
      rw [h₁,h₃]
      simp only [Pi.smul_apply,h₂,f,map_smul,h₄,smul_apply])
    (by
      intro x y y'
      apply ContinuousLinearMap.ext
      intro u
      apply Lp.ext
      filter_upwards [hRead x (y+y') u,hRead x y u,hRead x y' u,
        Lp.coeFn_add (val x y u) (val x y' u), Lp.coeFn_add (R y) (R y')] with q h₁ h₂ h₃ h₄ h₅
      change val x (y+y') u q = (val x y u + val x y' u) q
      rw [h₁,h₄]
      simp only [Pi.add_apply,h₂,h₃,f,map_add,h₅,add_apply])
    (by
      intro t x y
      apply ContinuousLinearMap.ext
      intro u
      apply Lp.ext
      filter_upwards [hRead x (t • y) u,hRead x y u,
        Lp.coeFn_smul t (val x y u), Lp.coeFn_smul t (R y)] with q h₁ h₂ h₃ h₄
      change val x (t • y) u q = (t • val x y u) q
      rw [h₁,h₃]
      simp only [Pi.smul_apply,h₂,f,map_smul,h₄,smul_apply])
  exact ⟨bilinear.mkContinuous₂ (K*M) hMid,hNorm,hRead⟩

run_cmd recordBoundary "ORDERED_HOLDER_PRODUCT_AND_CURRIED_CONTINUOUS_LINEAR_MAP"

set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_two_connection_slots_and_scalar_slot_have_the_same_bounded_cubic_product :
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
  let μ := S.measure;
  S.GeometryConditions →
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let r := ASDDomains.coefficientDimension;
  let Z := fun p j : ℕ => CovariantSobolev.JetValue (n := 4) (r := r) p j;
  let s := S.order;
  let JA := ASDDomains.JetSpace μ 1 s;
  let JU := ASDDomains.JetSpace μ 0 (s+1);
  ∀ (q₀ : P) (XA : Submodule ℝ JA) (XU : Submodule ℝ JU),
    (XA : Set JA) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 s →
    (XU : Set JU) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 (s+1) →
    ∀ (jA jB jU jOut : ℕ) (h : jA+jB+jU+1 ≤ s),
      let iA : Fin (s+1) := ⟨jA,by omega⟩;
      let iB : Fin (s+1) := ⟨jB,by omega⟩;
      let iU : Fin (s+1+1) := ⟨jU,by omega⟩;
      ∃ C > (0 : ℝ),
        ∀ (B : Z 1 jA →L[ℝ] Z 1 jB →L[ℝ] Z 0 jU →L[ℝ] Z 0 jOut)
          (M : ℝ), 0 ≤ M →
          (∀ a b u, ‖B a b u‖ ≤ M * ‖a‖ * ‖b‖ * ‖u‖) →
          ∃ product : XA →L[ℝ] XA →L[ℝ] XU →L[ℝ] Lp (Z 0 jOut) 2 μ,
            (∀ a b u, ‖product a b u‖ ≤ C * M * ‖a‖ * ‖b‖ * ‖u‖) ∧
            ∀ a b u, (fun q : P => product a b u q) =ᵐ[μ]
              fun q => B (a.val.ofLp iA q) (b.val.ofLp iB q) (u.val.ofLp iU q) := by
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
  intro μ hGeom E J g Aref Dref r Z s JA JU q₀ XA XU hXA hXU jA jB jU jOut h iA iB iU
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let Jet (p k : ℕ) := ASDDomains.JetSpace μ p k
  let Native (p k : ℕ) := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k
  let proj (p k : ℕ) (X : Submodule ℝ (Jet p k)) (i : Fin (k+1)) :
      X →L[ℝ] Lp (Z p i.val) 2 μ :=
    (PiLp.proj 2 (fun t : Fin (k+1) => Lp (Z p t.val) 2 μ) i).domRestrict X
  have hFour (p k : ℕ) (X : Submodule ℝ (Jet p k)) (hX : (X : Set (Jet p k)) = Native p k)
      (i : Fin (k+1)) (hi : i.val+1 ≤ k) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, eLpNorm (proj p k X i x) 4 μ ≤ ENNReal.ofReal (C*‖x‖) := by
    obtain ⟨C,hC,hFour⟩ := same_original_raw_actual_Sobolev_higher_jet_L4_bound S hGeom p i.val
    have hB (x : X) : eLpNorm (proj p k X i x) 4 μ ≤ C * ENNReal.ofReal ‖x‖ := by
      let y : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
        ⟨x.val, by
          change x.val ∈ Native p k
          rw [← hX]
          exact x.property⟩
      exact hFour k hi y
    obtain ⟨W,hVal,hNorm⟩ := original_L2_clm_with_global_L4_bound_has_same_value_L4_clm
      μ (proj p k X i) C hC hB
    exact ⟨C.toReal,ENNReal.toReal_nonneg,same_read_bound μ 4 _ W C.toReal hNorm hVal⟩
  have hTop (p k : ℕ) (X : Submodule ℝ (Jet p k)) (hX : (X : Set (Jet p k)) = Native p k)
      (i : Fin (k+1)) (hi : i.val+4 ≤ k) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, eLpNorm (proj p k X i x) ∞ μ ≤ ENNReal.ofReal (C*‖x‖) := by
    obtain ⟨C,hC,hTop⟩ :=
      KnotHolonomy.ProofExecution20261113.OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty.the_actual_native_sobolev_slot_with_four_remaining_derivatives_has_a_bounded_Linfty_read
        S hGeom q₀ p i.val
    obtain ⟨W,hNorm,hVal⟩ := hTop k hi X hX
    exact ⟨C,hC.le,same_read_bound μ ∞ _ W C hNorm hVal⟩
  obtain ⟨A,hA,hL⟩ := hFour 1 s XA hXA iA (show jA+1 ≤ s by omega)
  obtain ⟨C,hC,hR⟩ := hFour 1 s XA hXA iB (show jB+1 ≤ s by omega)
  obtain ⟨D,hD,hS⟩ := hFour 0 (s+1) XU hXU iU (show jU+1 ≤ s+1 by omega)
  run_tac liftM (recordBoundary "ACTUAL_L4_PROJECTIONS_ON_THE_SAME_NATIVE_CARRIERS")
  letI : ENNReal.HolderTriple 4 4 2 := holder_four_four
  have hs : 4 ≤ s := hGeom.order_admissible
  by_cases ha : jA+4 ≤ s
  · obtain ⟨A',hA',hL'⟩ := hTop 1 s XA hXA iA ha
    exact bounded_measured_trilinear μ ∞ 4 4 4 (proj 1 s XA iA)
      (proj 1 s XA iB) (proj 0 (s+1) XU iU) A' C D hA' hC hD hL' hR hS
  by_cases hb : jB+4 ≤ s
  · obtain ⟨C',hC',hR'⟩ := hTop 1 s XA hXA iB hb
    exact bounded_measured_trilinear μ 4 ∞ 4 4 (proj 1 s XA iA)
      (proj 1 s XA iB) (proj 0 (s+1) XU iU) A C' D hA hC' hD hL hR' hS
  have hu : jU+4 ≤ s+1 := by omega
  obtain ⟨D',hD',hS'⟩ := hTop 0 (s+1) XU hXU iU hu
  exact bounded_measured_trilinear μ 4 4 ∞ 2 (proj 1 s XA iA)
    (proj 1 s XA iB) (proj 0 (s+1) XU iU) A C D' hA hC hD' hL hR hS'

run_cmd recordBoundary "EXACT_NATIVE_CUBIC_PRODUCT_AND_ALL_THREE_HOLDER_PLACEMENTS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDThreeNativeJetsHaveTheirActualBoundedCubicProduct
