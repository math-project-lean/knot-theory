import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryBodyChartHasItsActualWeightedScalarCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarChartsGiveActualNestedBodySupports
import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyAtomsGiveTheSameFinitePhysicalSquareAtlas

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryBodyCoefficientsNormalizeInTheirSameActualSmallCell

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1226:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_52065741de47_B1226_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113
open scoped Matrix InnerProductSpace

private abbrev V4 := Model 4
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev matInv := @Inv.inv Mat4 Matrix.inv
private def dir (i : Fin 4) : V4 := EuclideanSpace.single i (1 : ℝ)

private theorem inverse_gram_from_orthogonal_rows (F A : Mat4)
    (h : ∀ i j, VaryingMetricGramSchmidt.metricPair A
      (WithLp.toLp 2 (F i)) (WithLp.toLp 2 (F j)) = if i = j then 1 else 0) :
    ((fun i j => ∑ l : Fin 4, F l i * F l j) : Mat4) = matInv A := by
  have hEq : F * A * F.transpose = 1 := by
    ext i j
    rw [Matrix.one_apply, ← h i j]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, VaryingMetricGramSchmidt.metricPair,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hDet : F.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hEq
    rw [Matrix.det_mul, Matrix.det_mul, h0, zero_mul, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hLeft : matInv F * F = 1 :=
    Matrix.nonsing_inv_mul F (isUnit_iff_ne_zero.mpr hDet)
  have hRight : A * (F.transpose * F) = 1 := by
    calc
      A * (F.transpose * F) = (matInv F * F) * (A * (F.transpose * F)) := by
        rw [hLeft, one_mul]
      _ = (matInv F * (F * A * F.transpose)) * F := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hEq, Matrix.mul_one, hLeft]
  have hProduct : ((fun i j => ∑ l : Fin 4, F l i * F l j) : Mat4) =
      F.transpose * F := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact hProduct.trans (Matrix.inv_eq_right_inv hRight).symm

private theorem gram_positive (A : Mat4) (hSym : ∀ i j, A i j = A j i)
    (hPos : ∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, A i j * v i * v j) :
    A.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    change star (A j i) = A i j
    rw [star_trivial]
    exact hSym j i
  · intro v hv
    have hEq : v ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, A i j * v i * v j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hStar : star v = v := by
      funext i
      exact star_trivial (v i)
    rw [hStar, hEq]
    exact hPos v hv

run_cmd recordBoundary "ACTUAL_ORTHONORMAL_GRAM_INVERSE_AND_POSITIVITY"

private def bodyOperator {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : V4 → Mat4) (b : Fin 4 → V4 → F →L[ℝ] F) (c : V4 → F →L[ℝ] F)
    (f : V4 → F) (z : V4) : F :=
  -(∑ i : Fin 4, ∑ j : Fin 4, matInv (G z) i j •
    fderiv ℝ (fun x => fderiv ℝ f x (dir j)) z (dir i)) +
    (∑ i : Fin 4, b i z (fderiv ℝ f z (dir i))) + c z (f z)

private theorem bodyOperator_germ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : V4 → Mat4) (b : Fin 4 → V4 → F →L[ℝ] F) (c : V4 → F →L[ℝ] F)
    {f f' : V4 → F} {z : V4} (h : f =ᶠ[𝓝 z] f') :
    bodyOperator G b c f z = bodyOperator G b c f' z := by
  have hd : fderiv ℝ f z = fderiv ℝ f' z := h.fderiv_eq
  have hdd (j : Fin 4) :
      fderiv ℝ (fun x => fderiv ℝ f x (dir j)) z =
        fderiv ℝ (fun x => fderiv ℝ f' x (dir j)) z := by
    have hPart : (fun x => fderiv ℝ f x (dir j)) =ᶠ[𝓝 z]
        fun x => fderiv ℝ f' x (dir j) :=
      (h.fderiv (𝕜 := ℝ)).fun_comp (fun l : V4 →L[ℝ] F => l (dir j))
    exact hPart.fderiv_eq
  simp only [bodyOperator, hd, hdd, h.eq_of_nhds]

-- Use the two checked smooth-cutoff helpers already imported through B1205.
elab "ordinaryBodyLemma% " key:str : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyExtendsItsActualMetricCoefficientsPeriodically
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore mod (mod.str key.getString))

private theorem smooth_germ_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V4} (hU : IsOpen U) {f : V4 → F} (hf : ContDiffOn ℝ ∞ f U)
    {z : V4} (hz : z ∈ U) :
    ∃ f' : V4 → F, ContDiff ℝ ∞ f' ∧ f' =ᶠ[𝓝 z] f := by
  have hK : ({z} : Set V4) ⊆ U := singleton_subset_iff.mpr hz
  obtain ⟨θ, hθ, _, hSupport, _, hPlateau⟩ :=
    (ordinaryBodyLemma% "same_actual_cutoff") hU isCompact_singleton hK
  let f' := fun x => θ x • f x
  have hSmooth : ContDiff ℝ ∞ f' :=
    (ordinaryBodyLemma% "cutoff_smooth_on_whole_space") hU hθ hSupport hf
  refine ⟨f', hSmooth, ?_⟩
  have hNear : {x | θ x = 1} ∈ 𝓝 z :=
    mem_interior_iff_mem_nhds.mp (hPlateau (Set.mem_singleton z))
  filter_upwards [hNear] with x hx
  change θ x • f x = f x
  rw [(show θ x = 1 from hx), one_smul]

private theorem affine_cell_pullback (U Vsmall box : Set V4) (x0 : V4)
    (L : V4 ≃L[ℝ] V4) (hOpen : IsOpen Vsmall) (hZero : 0 ∈ Vsmall)
    (hInside : Vsmall ⊆ (fun x => x0 + L x) ⁻¹' U ∩ box) :
    let coord := fun x : V4 => x0 + L x
    let back := fun x : V4 => L.symm (x - x0)
    let Ureg := coord '' Vsmall
    IsOpen Ureg ∧ x0 ∈ Ureg ∧ Ureg ⊆ U ∧
      ∀ Q : Set V4, Q ⊆ Ureg → back '' Q ⊆ Vsmall ∧ Q ⊆ coord '' box := by
  intro coord back Ureg
  have hBackC (z : V4) : back (coord z) = z := by
    change L.symm (x0 + L z - x0) = z
    rw [add_comm x0 (L z), add_sub_cancel_right, L.symm_apply_apply]
  have hCBack (z : V4) : coord (back z) = z := by
    change x0 + L (L.symm (z - x0)) = z
    rw [L.apply_symm_apply, add_comm x0 (z - x0), sub_add_cancel]
  have hEq : Ureg = back ⁻¹' Vsmall := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change back (coord x) ∈ Vsmall
      rwa [hBackC]
    · intro hz
      exact ⟨back z, hz, hCBack z⟩
  have hOpenReg : IsOpen Ureg := by
    rw [hEq]
    exact hOpen.preimage (L.symm.continuous.comp (continuous_id.sub continuous_const))
  have hCoord0 : coord 0 = x0 := by
    change x0 + L 0 = x0
    rw [map_zero, add_zero]
  refine ⟨hOpenReg, ⟨0, hZero, hCoord0⟩, ?_, ?_⟩
  · rintro z ⟨x, hx, rfl⟩
    exact (hInside hx).1
  · intro Q hQ
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      have h := hQ hz
      rwa [hEq] at h
    · rintro z hz
      obtain ⟨x, hx, rfl⟩ := hQ hz
      exact ⟨x, (hInside hx).2, rfl⟩

run_cmd recordBoundary "LOCAL_TWO_JET_GERMS_AND_ACTUAL_AFFINE_CELL_INVERSE"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_actual_regular_scalar_chart_selects_its_normalized_physical_cell :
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
      ∀ ε : ℝ, 0 < ε → ε < 1 / 16 →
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
            let Ureg := coord '' Vsmall;
            IsOpen Ureg ∧ c a ∈ Ureg ∧ Ureg ⊆ U ∧
            ∀ Q : Set V, Q ⊆ Ureg → back '' Q ⊆ Vsmall ∧ Q ⊆ coord '' box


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
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      let target ← Lean.Meta.whnfR (← goal.getType)
      Lean.Elab.Tactic.replaceMainGoal [← goal.change target]
  intro hGeom hw hwPos a V I Wd c U locWeight d bF read0 op tr N C Kmat
  obtain ⟨hU, hCenter, hWeight, hPos, hKsm, hKpos, hCore,
      lower, zero, hLower, hZero, hN⟩ :=
    OriginalASDOrdinaryBodyChartHasItsActualWeightedScalarCoefficients.the_same_actual_ordinary_chart_reads_its_weighted_scalar_core_and_elliptic_coefficients
      S hGeom hw hwPos a
  run_tac liftM (recordBoundary "SAME_ACTUAL_ORDINARY_WEIGHTED_OPERATOR")
  refine ⟨hU, hCenter, hWeight, hPos, hKsm, hKpos, hCore,
    lower, zero, hLower, hZero, hN, ?_⟩
  intro x0 Mat gram mi unit bin
  have hGramSmooth : ContDiffOn ℝ ∞ gram U := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    exact (ChartMetricCoefficients.chartMetric_smooth g a i j).mono (fun _ hx => hx.1)
  have hGramPos (z : V) (hz : z ∈ U) : Matrix.PosDef (gram z) :=
    gram_positive (gram z) (ChartMetricCoefficients.chartMetric_symmetric g a z)
      (ChartMetricCoefficients.chartMetric_positive g a z hz.1)
  have hInv (z : V) (hz : z ∈ U) : Kmat z = mi (gram z) := by
    let F : Mat4 := fun i j => C i j z
    apply inverse_gram_from_orthogonal_rows F (CovariantSobolev.chartMetric g a z)
    intro i j
    exact VaryingMetricGramSchmidt.normalizedFrame_pair c.target
      (CovariantSobolev.chartMetric g a) (ChartSmoothMetricFrame.actual_sym g a)
      (ChartSmoothMetricFrame.actual_pos g a) z hz.1 i j
  have hLocalN (f : V → Wd 0) (hf : ContDiffOn ℝ ∞ f U) (z : V) (hz : z ∈ U) :
      N f z = bodyOperator gram lower zero f z := by
    have h : N f z = -(∑ i : Fin 4, ∑ j : Fin 4, Kmat z i j •
        fderiv ℝ (fun x => fderiv ℝ f x (d j)) z (d i)) +
        (∑ i : Fin 4, lower i z (fderiv ℝ f z (d i))) + zero z (f z) := hN f hf z hz
    rw [hInv z hz] at h
    exact h
  run_tac liftM (recordBoundary "SAME_PHYSICAL_MATRIX_AND_OPERATOR_ON_OPEN_CHART")
  refine ⟨hGramSmooth, hGramPos, hInv, ?_⟩
  intro ε hε hSmall
  obtain ⟨L, hOpen, h0, hOne, hGhat, hGhPos, hBhat, hChat, hJac, hVol, hGlobal,
      _hDeck, Vsmall, hVO, hV0, hVC, hVsub, hErr, _hCut⟩ :=
    OriginalASDScalarChartsGiveActualNestedBodySupports.same_normalized_body_chart_has_nested_physical_cutoffs_in_its_small_cell
      (Wd 0) U x0 hU hCenter gram lower zero hGramSmooth hGramPos hLower hZero
      (fun _ : ℤ => LinearIsometryEquiv.refl ℝ V) (fun _ => rfl) ε hε hSmall
  run_tac liftM (recordBoundary "B1205_SINGLE_ACTUAL_NORMALIZER_AND_SMALL_CELL")
  refine ⟨L, ?_⟩
  intro coord back Uhat Ghat bhat chat box jac normalized
  refine ⟨hOpen, h0, hOne, hGhat, hGhPos, hBhat, hChat, hJac, hVol, ?_, ?_⟩
  · intro f hf x hx
    have hxU : coord x ∈ U := hx
    obtain ⟨F, hF, hExt⟩ := smooth_germ_extension hU hf hxU
    have hCoord : Continuous coord := continuous_const.add L.continuous
    have hExtComp : F ∘ coord =ᶠ[𝓝 x] f ∘ coord :=
      hExt.comp_tendsto (hCoord.continuousAt.tendsto)
    change bodyOperator Ghat bhat chat (f ∘ coord) x = N f (coord x)
    calc
      bodyOperator Ghat bhat chat (f ∘ coord) x =
          bodyOperator Ghat bhat chat (F ∘ coord) x :=
        bodyOperator_germ Ghat bhat chat hExtComp.symm
      _ = bodyOperator gram lower zero F (coord x) := hGlobal F hF x hx
      _ = bodyOperator gram lower zero f (coord x) := bodyOperator_germ gram lower zero hExt
      _ = N f (coord x) := (hLocalN f hf _ hxU).symm
  · refine ⟨Vsmall, hVO, hV0, hVC, hVsub, hErr, ?_⟩
    exact affine_cell_pullback U Vsmall box x0 L hVO hV0 (subset_closure.trans hVsub)
  run_tac liftM (recordBoundary "EXACT_LOCAL_AFFINE_OPERATOR_AND_REGULAR_SUPPORT")

run_cmd recordBoundary "DECLARATION_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryBodyCoefficientsNormalizeInTheirSameActualSmallCell
