import KnotHolonomy.ProofExecution20261113.OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsGiveTheirPhysicalChartTests
universe u

private def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let Z := Model 4;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let r := ASDWeightedGauge.endCoefficientDimension;
  let g := S.metricData.metric;
  let DE := S.nativeEnd;
  ∀ (p : ℕ) (q : M)
    (a : CovariantSobolev.Tensor (n := 4) (V := Y) p)
    (da : CovariantSobolev.Tensor (n := 4) (V := Y) (p + 1)),
    CovariantWeakSobolev.WeakCovariantDerivative X g DE.val b a da →
    let P := EuclideanSpace ℝ ((Fin p → Fin 4) × Fin r);
    let domain := CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) q;
    let u : Z → P := fun y => WithLp.toLp 2 fun γ =>
      CovariantWeakSobolev.tensorCoefficient X b a q γ.1 γ.2 y;
    let du : Fin 4 → Z → P := fun i y => WithLp.toLp 2 fun γ =>
      CovariantWeakSobolev.weakPartialCoefficient X g DE.val b a da q i γ.1 γ.2 y;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    ∀ (e : OpenPartialHomeomorph Z Z) (W : Set Z), IsOpen W → IsCompact (closure W) →
      closure W ⊆ e.source → (e : Z → Z) '' closure W ⊆ domain →
      ContDiffOn ℝ ∞ (fun z : Z => e z) e.source →
      ContDiffOn ℝ ∞ (fun y : Z => e.symm y) e.target →
      ∀ A : Z → P →L[ℝ] X, ContDiffOn ℝ ∞ A e.source →
      ∀ ρ : Z → ℝ, ContDiffOn ℝ ∞ ρ e.source → (∀ z ∈ e.source, 0 < ρ z) →
      let V₀ := (e : Z → Z) '' W;
      let dx := (volume : Measure Z).restrict W;
      let dy := (volume : Measure Z).restrict V₀;
      let μ := dx.withDensity (fun z => ENNReal.ofReal (ρ z));
      let aW := fun z : Z => A z (u (e z));
      let daW := fun (i : Fin 4) (z : Z) =>
        fderiv ℝ A z (dir i) (u (e z)) +
          A z (∑ j : Fin 4, (fderiv ℝ (fun x : Z => e x) z (dir i)).ofLp j • du j (e z));
      MemLp u 2 dy ∧ (∀ i, MemLp (du i) 2 dy) ∧
      (∀ i (v : Z → P), ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ V₀ →
        (∫ y : Z, inner ℝ (du i y) (v y) ∂dy) =
          -(∫ y : Z, inner ℝ (u y) (fderiv ℝ v y (dir i)) ∂dy)) ∧
      MemLp aW 2 dx ∧ (∀ i, MemLp (daW i) 2 dx) ∧
      MemLp aW 2 μ ∧ (∀ i, MemLp (daW i) 2 μ) ∧
      ∀ i (v : Z → X), ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
        let Dρ := fun z => fderiv ℝ v z (dir i) + (fderiv ℝ ρ z (dir i) / ρ z) • v z;
        Integrable (fun z => inner ℝ (daW i z) (v z)) μ ∧
        Integrable (fun z => inner ℝ (aW z) (Dρ z)) μ ∧
        (∫ z : Z, inner ℝ (daW i z) (v z) ∂μ) =
          -(∫ z : Z, inner ℝ (aW z) (Dρ z) ∂μ)


private abbrev Space := Model 4
private abbrev dir (i : Fin 4) : Space := EuclideanSpace.single i (1 : ℝ)

open private TestOn dcoord dcoord_test test_zero_off test_from_local scalar_test apply_test
  test_memLp integrable_inner_fields
  from KnotHolonomy.ProofExecution20261113.OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets

private theorem memLp_mul_of_continuousOn_compact {K U : Set Space}
    (hK : IsCompact K) (hU : IsOpen U) (hUK : U ⊆ K)
    {a f : Space → ℝ} (ha : ContinuousOn a K) (hf : MemLp f 2 (volume.restrict U)) :
    MemLp (fun x => a x * f x) 2 (volume.restrict U) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha
  have ham : AEStronglyMeasurable a (volume.restrict U) :=
    (ha.mono hUK).aestronglyMeasurable hU.measurableSet
  apply hf.of_le_mul (c := C) (ham.mul hf.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hU.measurableSet (μ := (volume : Measure Space))] with x hx
  change ‖a x * f x‖ ≤ C * ‖f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x (hUK hx)) (norm_nonneg _)

private abbrev coordinate {ι : Type*} [Fintype ι] (j : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) j

private theorem euclidean_memLp_coordinatewise {ι : Type*} [Fintype ι]
    {M : Measure Space} {f : ι → Space → ℝ} (hf : ∀ j, MemLp (f j) 2 M) :
    MemLp (fun x => WithLp.toLp 2 fun j => f j x : Space → EuclideanSpace ℝ ι) 2 M := by
  classical
  let c (j : ι) : ℝ →L[ℝ] EuclideanSpace ℝ ι :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single j 1)
  have h : MemLp (fun x => ∑ j, c j (f j x)) 2 M :=
    memLp_finsetSum _ (fun j _ => (c j).comp_memLp' (hf j))
  have hEq : (fun x => WithLp.toLp 2 (fun j => f j x) : Space → EuclideanSpace ℝ ι) =
      (fun x => ∑ j, c j (f j x)) := by
    funext x
    ext j
    simp [c, Pi.single_apply, mul_ite]
  exact hEq ▸ h

private theorem restrictedScalarTest {U : Set Space} {a da t : Space → ℝ} (i : Fin 4)
    (ht : TestOn U t)
    (hWeak : (∫ x, da x * t x) = -(∫ x, a x * dcoord i t x)) :
    (∫ x, da x * t x ∂(volume.restrict U)) =
      -(∫ x, a x * dcoord i t x ∂(volume.restrict U)) := by
  have hL : (∫ x in U, da x * t x) = ∫ x, da x * t x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [test_zero_off ht hx, mul_zero]
  have hR : (∫ x in U, a x * dcoord i t x) = ∫ x, a x * dcoord i t x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [test_zero_off (dcoord_test ht i) hx, mul_zero]
  rw [hL, hR]
  exact hWeak

private theorem vector_test_of_native_coordinates {ι : Type*} [Fintype ι]
    {U domain : Set Space} (hU : IsOpen U) (hUD : U ⊆ domain)
    {f : ι → Space → ℝ} {df : Fin 4 → ι → Space → ℝ}
    (hf : ∀ j, MemLp (f j) 2 (volume.restrict U))
    (hdf : ∀ i j, MemLp (df i j) 2 (volume.restrict U))
    (hScalar : ∀ i j (t : Space → ℝ), TestOn domain t →
      (∫ x : Space, df i j x * t x) = -(∫ x : Space, f j x * dcoord i t x)) :
    ∀ i (v : Space → EuclideanSpace ℝ ι), TestOn U v →
      (∫ x, inner ℝ (WithLp.toLp 2 (fun j => df i j x) : EuclideanSpace ℝ ι) (v x)
        ∂(volume.restrict U)) =
      -(∫ x, inner ℝ (WithLp.toLp 2 (fun j => f j x) : EuclideanSpace ℝ ι) (dcoord i v x)
        ∂(volume.restrict U)) := by
  classical
  intro i v hv
  let t (j : ι) (x : Space) : ℝ := coordinate j (v x)
  have hT (j : ι) : TestOn U (t j) :=
    apply_test hU hv (A := fun _ => coordinate j) contDiffOn_const
  have hTV (j : ι) : TestOn domain (t j) :=
    ⟨(hT j).1, (hT j).2.1, (hT j).2.2.trans hUD⟩
  have hD (j : ι) (x : Space) : dcoord i (t j) x = coordinate j (dcoord i v x) := by
    have hvD := (hv.1.differentiable (by simp) x).hasFDerivAt
    have hComp := (coordinate j).hasFDerivAt.comp x hvD
    exact congrArg (fun L : Space →L[ℝ] ℝ => L (dir i)) hComp.fderiv
  have hLeft (x : Space) :
      inner ℝ (WithLp.toLp 2 (fun j => df i j x) : EuclideanSpace ℝ ι) (v x) =
        ∑ j, df i j x * t j x := by
    simp only [PiLp.inner_apply, Real.inner_apply, t]
    rfl
  have hRight (x : Space) :
      inner ℝ (WithLp.toLp 2 (fun j => f j x) : EuclideanSpace ℝ ι) (dcoord i v x) =
        ∑ j, f j x * dcoord i (t j) x := by
    simp only [PiLp.inner_apply, Real.inner_apply, hD]
    rfl
  have hLInt (j : ι) : Integrable (fun x => df i j x * t j x) (volume.restrict U) := by
    simpa only [Real.inner_apply] using
      integrable_inner_fields (hdf i j) (test_memLp (hT j) (volume.restrict U))
  have hRInt (j : ι) : Integrable (fun x => f j x * dcoord i (t j) x) (volume.restrict U) := by
    simpa only [Real.inner_apply] using
      integrable_inner_fields (hf j) (test_memLp (dcoord_test (hT j) i) (volume.restrict U))
  simp_rw [hLeft, hRight]
  rw [integral_finsetSum _ (fun j _ => hLInt j), integral_finsetSum _ (fun j _ => hRInt j),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _ =>
    restrictedScalarTest i (hT j) (hScalar i j (t j) (hTV j)))

private abbrev physical (W : Set Space) (ρ : Space → ℝ) : Measure Space :=
  (volume.restrict W).withDensity (fun x => ENNReal.ofReal (ρ x))

private theorem bounded_density (W : Set Space) (ρ : Space → ℝ)
    (hW : IsOpen W) (hK : IsCompact (closure W))
    (hρ : ContinuousOn ρ (closure W)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ physical W ρ ≤ C • (volume.restrict W) := by
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn hρ
  refine ⟨ENNReal.ofReal c, ENNReal.ofReal_ne_top, ?_⟩
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure Space))] with x hx
  exact ENNReal.ofReal_le_ofReal ((le_abs_self (ρ x)).trans (hc x (subset_closure hx)))

private theorem integral_physical (W : Set Space) (ρ f : Space → ℝ)
    (hW : IsOpen W) (hρ : ContinuousOn ρ W) (hPos : ∀ x ∈ W, 0 < ρ x) :
    (∫ x, f x ∂physical W ρ) = ∫ x in W, ρ x * f x := by
  have hm : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) (volume.restrict W) :=
    (hρ.aemeasurable hW.measurableSet).ennreal_ofReal
  rw [physical, integral_withDensity_eq_integral_toReal_smul₀ hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure Space))] with x hx
  simp [ENNReal.toReal_ofReal (hPos x hx).le, smul_eq_mul]

private abbrev weightedDirection {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : Space → ℝ) (i : Fin 4) (v : Space → F) (x : Space) :=
  dcoord i v x + (dcoord i ρ x / ρ x) • v x

private theorem weighted_testData {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set Space} (hW : IsOpen W) {ρ : Space → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ W) (hPos : ∀ x ∈ W, 0 < ρ x)
    {v : Space → F} (hv : TestOn W v) (i : Fin 4) :
    TestOn W (weightedDirection ρ i v) := by
  have hRatio : ContDiffOn ℝ ∞ (fun x => dcoord i ρ x / ρ x) W :=
    ((hρ.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const).div
      hρ (fun x hx => (hPos x hx).ne')
  have hContained : tsupport (weightedDirection ρ i v) ⊆ tsupport v :=
    (tsupport_add _ _).trans (union_subset (tsupport_fderiv_apply_subset ℝ (dir i))
      (tsupport_smul_subset_right _ v))
  exact test_from_local hW
    (((dcoord_test hv i).1.contDiffOn).add (hRatio.smul hv.1.contDiffOn))
    (hv.2.1.of_isClosed_subset (isClosed_tsupport _) hContained)
    (hContained.trans hv.2.2)

private theorem test_derivative_of_density {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {W : Set Space} (hW : IsOpen W)
    {ρ : Space → ℝ} (hρ : ContDiffOn ℝ ∞ ρ W) (hPos : ∀ x ∈ W, 0 < ρ x)
    {v : Space → F} (hv : ContDiff ℝ ∞ v) (i : Fin 4) {x : Space} (hx : x ∈ W) :
    dcoord i (fun z => ρ z • v z) x = ρ x • weightedDirection ρ i v x := by
  have hρd : DifferentiableAt ℝ ρ x :=
    ((hρ x hx).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hvd := hv.differentiable (by simp) x
  change fderiv ℝ (fun z => ρ z • v z) x (dir i) = _
  rw [fderiv_fun_smul hρd hvd]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, weightedDirection,
    smul_add, smul_smul]
  rw [show ρ x * (dcoord i ρ x / ρ x) = dcoord i ρ x by
    field_simp [(hPos x hx).ne']]

private theorem physical_tests_of_unweighted {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {W : Set Space} (hW : IsOpen W)
    {ρ : Space → ℝ} (hρ : ContDiffOn ℝ ∞ ρ W) (hPos : ∀ x ∈ W, 0 < ρ x)
    {f df : Space → F} (hf : MemLp f 2 (physical W ρ)) (hdf : MemLp df 2 (physical W ρ))
    (hLift : ∀ {v : Space → F}, MemLp v 2 (volume.restrict W) → MemLp v 2 (physical W ρ))
    (i : Fin 4)
    (hWeak : ∀ v : Space → F, TestOn W v →
      (∫ x, inner ℝ (df x) (v x) ∂(volume.restrict W)) =
        -(∫ x, inner ℝ (f x) (dcoord i v x) ∂(volume.restrict W))) :
    ∀ v : Space → F, TestOn W v →
      Integrable (fun x => inner ℝ (df x) (v x)) (physical W ρ) ∧
      Integrable (fun x => inner ℝ (f x) (weightedDirection ρ i v x)) (physical W ρ) ∧
      (∫ x, inner ℝ (df x) (v x) ∂physical W ρ) =
        -(∫ x, inner ℝ (f x) (weightedDirection ρ i v x) ∂physical W ρ) := by
  intro v hv
  have hWeighted := weighted_testData hW hρ hPos hv i
  refine ⟨integrable_inner_fields hdf (hLift (test_memLp hv (volume.restrict W))),
    integrable_inner_fields hf (hLift (test_memLp hWeighted (volume.restrict W))), ?_⟩
  let vρ (x : Space) := ρ x • v x
  have hvρ : TestOn W vρ := scalar_test hW hv hρ
  have hL : (∫ x, inner ℝ (df x) (v x) ∂physical W ρ) =
      ∫ x in W, inner ℝ (df x) (vρ x) := by
    rw [integral_physical _ _ _ hW hρ.continuousOn hPos]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by
      change ρ x * inner ℝ (df x) (v x) = inner ℝ (df x) (ρ x • v x)
      exact (real_inner_smul_right _ _ _).symm)
  have hR : (∫ x, inner ℝ (f x) (weightedDirection ρ i v x) ∂physical W ρ) =
      ∫ x in W, inner ℝ (f x) (dcoord i vρ x) := by
    rw [integral_physical _ _ _ hW hρ.continuousOn hPos]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure Space))] with x hx
    rw [show dcoord i vρ x = ρ x • weightedDirection ρ i v x from
      test_derivative_of_density hW hρ hPos hv.1 i hx, real_inner_smul_right]
  rw [hL, hR]
  exact hWeak vρ hvρ




set_option maxHeartbeats 1250000 in
set_option linter.style.haveILetI false in
theorem the_original_weak_covariant_tensors_have_their_actual_density_chart_identity :
    expectedType := by
  classical
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  intro Z b r g DE p q a da hWeak P domain u du d e W hW hCompact hClosure hImage
    hE hInv A hA ρ hρ hρPos V₀ dx dy μ aW daW
  obtain ⟨hTensor, hTensorDeriv, hNativeScalar⟩ := hWeak
  unfold CovariantWeakSobolev.LocallyL2 at hTensor hTensorDeriv
  let K₀ := (e : Z → Z) '' closure W
  have hK₀ : IsCompact K₀ :=
    hCompact.image_of_continuousOn (hE.continuousOn.mono hClosure)
  have hSV : V₀ ⊆ K₀ := Set.image_mono subset_closure
  have hVD : V₀ ⊆ domain := hSV.trans hImage
  have hV₀ : IsOpen V₀ := e.isOpen_image_of_subset_source hW (subset_closure.trans hClosure)
  have hdy : dy ≤ (volume : Measure Z).restrict K₀ :=
    Measure.restrict_mono hSV le_rfl

  let Index := (Fin p → Fin 4) × Fin r
  let f (γ : Index) : Z → ℝ :=
    CovariantWeakSobolev.tensorCoefficient (n := 4) (M := M) X (V := Y) b (p := p) a q γ.1 γ.2
  let next (β : Fin (p+1) → Fin 4) (l : Fin r) : Z → ℝ :=
    CovariantWeakSobolev.tensorCoefficient (n := 4) (M := M) X (V := Y)
      b (p := p+1) da q β l
  let df (i : Fin 4) (γ : Index) : Z → ℝ :=
    CovariantWeakSobolev.weakPartialCoefficient (n := 4) (M := M) X (V := Y)
      g DE.val b (p := p) a da q i γ.1 γ.2
  let conn (i : Fin 4) (l c : Fin r) : Z → ℝ :=
    CovariantWeakSobolev.connectionCoefficient (n := 4) (M := M) X (V := Y) DE.val b q i l c
  let christ (i j k : Fin 4) (z : Z) := CovariantSobolev.christoffel g q z j i k
  have hCoeff (γ : Index) : MemLp (f γ) 2 dy :=
    (hTensor q γ.1 γ.2 K₀ hK₀ hImage).mono_measure hdy
  have hConn (i : Fin 4) (l c : Fin r) : ContinuousOn (conn i l c) K₀ :=
    (EndTensorChartWeakGreen.nativeConnection_chartCoefficient_contDiffOn
      E H S.reference.val.val DE q b i l c).continuousOn.mono hImage
  have hChrist (i j k : Fin 4) : ContinuousOn (christ i j k) K₀ :=
    (EndTensorChartWeakGreen.christoffel_contDiffOn_chartDomain E H g q j i k).continuousOn.mono hImage
  have hNext (β : Fin (p+1) → Fin 4) (l : Fin r) : MemLp (next β l) 2 dy := by
    exact MemLp.mono_measure hdy (hTensorDeriv q β l K₀ hK₀ hImage)
  have hCorrected (i : Fin 4) (γ : Index) : MemLp (df i γ) 2 dy := by
    let β : Fin (p+1) → Fin 4 := Fin.cases (motive := fun _ => Fin 4) i γ.1
    have hLeading := hNext β γ.2
    have hBundle : MemLp (fun z => ∑ c : Fin r, conn i γ.2 c z * f (γ.1, c) z) 2 dy :=
      memLp_finsetSum _ (fun c _ => memLp_mul_of_continuousOn_compact hK₀ hV₀ hSV
        (hConn i γ.2 c) (hCoeff (γ.1, c)))
    have hTangent : MemLp (fun z => ∑ t : Fin p, ∑ j : Fin 4,
        christ i j (γ.1 t) z * f (Function.update γ.1 t j, γ.2) z) 2 dy :=
      memLp_finsetSum _ (fun t _ => memLp_finsetSum _ (fun j _ =>
        memLp_mul_of_continuousOn_compact hK₀ hV₀ hSV
          (hChrist i j (γ.1 t)) (hCoeff (Function.update γ.1 t j, γ.2))))
    change MemLp (fun z => next β γ.2 z -
      (∑ c : Fin r, conn i γ.2 c z * f (γ.1, c) z) +
      ∑ t : Fin p, ∑ j : Fin 4, christ i j (γ.1 t) z *
        f (Function.update γ.1 t j, γ.2) z) 2 dy
    exact (hLeading.sub hBundle).add hTangent
  have hu : MemLp u 2 dy := euclidean_memLp_coordinatewise hCoeff
  have hdu (i : Fin 4) : MemLp (du i) 2 dy := euclidean_memLp_coordinatewise (hCorrected i)
  have hScalar (i : Fin 4) (γ : Index) (t : Z → ℝ) (ht : TestOn domain t) :
      (∫ x, df i γ x * t x) = -(∫ x, f γ x * dcoord i t x) := by
    simpa only [EuclideanSpace.basisFun_apply] using
      hNativeScalar q i γ.1 γ.2 t ht.1 ht.2.1 ht.2.2
  have hVec (i : Fin 4) (v : Z → P) (hv : TestOn V₀ v) :
      (∫ x, inner ℝ (du i x) (v x) ∂dy) =
        -(∫ x, inner ℝ (u x) (fderiv ℝ v x (d i)) ∂dy) :=
    vector_test_of_native_coordinates hV₀ hVD hCoeff hCorrected hScalar i v hv

  obtain ⟨_, _, _, _, _, _, _, hTransport⟩ :=
    OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets.the_actual_nonlinear_chart_and_frame_transport_the_same_four_weak_jets
      P X e W hW hCompact hClosure hE hInv A hA
  obtain ⟨haW, hdaW, _, hPlain⟩ := hTransport u du hu hdu hVec
  have hρW : ContDiffOn ℝ ∞ ρ W := hρ.mono (subset_closure.trans hClosure)
  have hPosW (z : Z) (hz : z ∈ W) : 0 < ρ z := hρPos z (hClosure (subset_closure hz))
  obtain ⟨C, hC, hBound⟩ := bounded_density W ρ hW hCompact (hρ.continuousOn.mono hClosure)
  have hLift {v : Z → X} (h : MemLp v 2 dx) : MemLp v 2 μ :=
    h.of_measure_le_smul hC hBound
  have haμ : MemLp aW 2 μ := hLift haW
  have hdaμ (i : Fin 4) : MemLp (daW i) 2 μ := hLift (hdaW i)
  refine ⟨hu, hdu, (fun i v hv hc hs => hVec i v ⟨hv, hc, hs⟩), haW, hdaW, haμ, hdaμ, ?_⟩
  intro i v hv hc hs Dρ
  exact physical_tests_of_unweighted hW hρW hPosW haμ (hdaμ i) hLift i
    (fun t ht => (hPlain i t ht).2.2) v ⟨hv, hc, hs⟩



end KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakEndTensorsGiveTheirPhysicalChartTests
