import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCokernelEntersItsActualOrdinaryEllipticChart
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedScalarConnectionHasItsRegularCoordinateOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryBodyCoefficientsNormalizeInTheirSameActualSmallCell
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularLocalFunctionRestoresItsActualCompactCores
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualInhomogeneousWeakEquationEntersItsNormalizedRegularChart

universe u


open scoped InnerProductSpace
open _root_.Topology
open KnotHolonomy.ProofExecution20261113

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"AGY52_BOUNDARY {stage}"
  out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E4 := Model 4
private abbrev Matrix4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev dir (i : Fin 4) : E4 := EuclideanSpace.single i 1

private def conjugateCLM {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ F] [FiniteDimensional ℝ A]
    (iso : F ≃ₗᵢ[ℝ] A) :
    (F →L[ℝ] F) →L[ℝ] (A →L[ℝ] A) :=
  ((ContinuousLinearMap.compL ℝ A F A) iso.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ A F F).flip iso.symm.toContinuousLinearMap)

private theorem conjugateCLM_apply {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ F] [FiniteDimensional ℝ A]
    (iso : F ≃ₗᵢ[ℝ] A)
    (B : F →L[ℝ] F) (x : A) :
    conjugateCLM iso B x = iso (B (iso.symm x)) := rfl

private abbrev D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) (x : E4) : F := fderiv ℝ f x (dir i)

private abbrev primal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E4 → Matrix4) (b : Fin 4 → E4 → F →L[ℝ] F) (c : E4 → F →L[ℝ] F)
    (f : E4 → F) (x : E4) : F :=
  -(∑ i : Fin 4, ∑ j : Fin 4,
      (@Inv.inv Matrix4 Matrix.inv (g x)) i j • D i (D j f) x) +
    (∑ i : Fin 4, b i x (D i f x)) + c x (f x)

private theorem iso_deriv {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ F] [FiniteDimensional ℝ A]
    (iso : F ≃ₗᵢ[ℝ] A) {f : E4 → F} {x : E4}
    (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    D i (fun y => iso (f y)) x = iso (D i f x) :=
  congrArg (fun L : E4 →L[ℝ] A => L (dir i))
    (iso.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private theorem primal_conjugates {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ F] [FiniteDimensional ℝ A]
    (iso : F ≃ₗᵢ[ℝ] A) (g : E4 → Matrix4)
    (b : Fin 4 → E4 → F →L[ℝ] F) (c : E4 → F →L[ℝ] F)
    (f : E4 → F) {N : Set E4} (hN : IsOpen N) (hf : ContDiffOn ℝ ∞ f N) {x : E4} (hx : x ∈ N) :
    primal g (fun i y => conjugateCLM iso (b i y))
      (fun y => conjugateCLM iso (c y)) (fun y => iso (f y)) x =
        iso (primal g b c f x) := by
  have hD (i : Fin 4) (y : E4) (hy : y ∈ N) :
      D i (fun z => iso (f z)) y = iso (D i f y) :=
    iso_deriv iso ((hf.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)) i
  have hDD (i j : Fin 4) :
      D i (D j (fun y => iso (f y))) x = iso (D i (D j f) x) := by
    have he : D j (fun y => iso (f y)) =ᶠ[𝓝 x] (fun z => iso (D j f z)) :=
      Filter.mem_of_superset (hN.mem_nhds hx) (fun y hy => hD j y hy)
    have hs : ContDiffOn ℝ ∞ (D j f) N :=
      (hf.fderiv_of_isOpen hN (m := ∞) (by simp)).clm_apply contDiffOn_const
    change fderiv ℝ (D j (fun y => iso (f y))) x (dir i) = _
    rw [he.fderiv_eq]
    exact iso_deriv iso ((hs.contDiffAt (hN.mem_nhds hx)).differentiableAt (by simp)) i
  simp only [primal, hDD, hD _ _ hx, conjugateCLM_apply, iso.symm_apply_apply,
    map_add, map_neg, map_sum, map_smul]

private theorem map_with_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {f : X → Y} (hf : MeasurableEmbedding f) (w : Y → ℝ≥0∞) :
    Measure.map f (m.withDensity (fun x => w (f x))) = (Measure.map f m).withDensity w := by
  apply Measure.ext
  intro s hs
  rw [hf.map_apply, withDensity_apply _ (hf.measurable hs), withDensity_apply _ hs,
    Measure.restrict_map_of_aemeasurable hf.measurable.aemeasurable hs, hf.lintegral_map]

private theorem affine_weighted {X : Type*} [MeasurableSpace X] {m : Measure X}
    {f : X → X} (hf : MeasurableEmbedding f) {j : ℝ} (hj : 0 < j)
    (hMap : Measure.map f m = ENNReal.ofReal j⁻¹ • m)
    {N : Set X} (hN : MeasurableSet (f '' N)) (r : X → ℝ) :
    Measure.map f ((m.restrict N).withDensity (fun x => ENNReal.ofReal (j * r (f x)))) =
      (m.restrict (f '' N)).withDensity (fun x => ENNReal.ofReal (r x)) := by
  have hBase : Measure.map f (m.restrict N) = ENNReal.ofReal j⁻¹ • m.restrict (f '' N) := by
    calc
      Measure.map f (m.restrict N) = (Measure.map f m).restrict (f '' N) := by
        rw [Measure.restrict_map_of_aemeasurable hf.measurable.aemeasurable hN,
          hf.injective.preimage_image]
      _ = _ := by rw [hMap, Measure.restrict_smul]
  simp_rw [ENNReal.ofReal_mul hj.le]
  change Measure.map f ((m.restrict N).withDensity
    (ENNReal.ofReal j • (fun x => ENNReal.ofReal (r (f x))))) = _
  rw [withDensity_smul' _ _ ENNReal.ofReal_ne_top, Measure.map_smul, map_with_density hf (fun x => ENNReal.ofReal (r x)),
    hBase, withDensity_smul_measure, smul_smul, ← ENNReal.ofReal_mul hj.le, mul_inv_cancel₀ hj.ne',
    ENNReal.ofReal_one, one_smul]
  exact hf.measurable.aemeasurable

private abbrev RankZero :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0

private def rankZeroIndex :
    Fin ASDDomains.coefficientDimension ≃
      CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 0 0 where
  toFun i := (Fin.elim0,i)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j,i⟩
    apply Prod.ext
    · funext t
      exact Fin.elim0 t
    · rfl

private def rankZeroCoordinate :
    EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) ≃ₗᵢ[ℝ] RankZero :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ rankZeroIndex

private def readPairedFrame {I F : Type*} [Fintype I] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (b : I → F) (y : F × (F →L[ℝ] F)) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i => inner ℝ y.1 (y.2 (b i)))

private theorem readPairedFrame_continuous {I F : Type*} [Fintype I] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (b : I → F) : Continuous (readPairedFrame b) := by
  let coefficients := fun y : F × (F →L[ℝ] F) => fun i : I => inner ℝ y.1 (y.2 (b i))
  have hCoef : Continuous coefficients := by
    apply continuous_pi
    intro i
    have hCol : Continuous (fun y : F × (F →L[ℝ] F) => y.2 (b i)) :=
      (ContinuousLinearMap.apply ℝ F (b i)).continuous.comp continuous_snd
    exact (continuous_inner : Continuous (fun z : F × F => inner ℝ z.1 z.2)).comp
      (continuous_fst.prodMk hCol)
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm.continuous.comp hCoef)

private theorem smoothGerm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {f : E4 → F} (hf : ContDiffOn ℝ ∞ f U)
    {z : E4} (hz : z ∈ U) :
    ∃ f' : E4 → F, ContDiff ℝ ∞ f' ∧ f' =ᶠ[𝓝 z] f := by
  obtain ⟨radius, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  let θ : ContDiffBump z := ⟨radius / 4, radius / 2, by positivity, by linarith⟩
  have hθ : tsupport (θ : E4 → ℝ) ⊆ U := by
    rw [θ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show radius / 2 < radius by linarith)).trans hrU
  let f' := fun x => θ x • f x
  refine ⟨f', contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact ((θ.contDiff.contDiffOn.smul hf) x hx).contDiffAt (hU.mem_nhds hx)
    · apply (show ContDiffAt ℝ ∞ (fun _ : E4 => (0 : F)) x from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (θ : E4 → ℝ)).isOpen_compl.mem_nhds
        (fun h => hx (hθ h))] with y hy
      change θ y • f y = 0
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  · filter_upwards [Metric.ball_mem_nhds z (show 0 < radius / 4 by positivity)] with y hy
    change θ y • f y = f y
    rw [θ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul]

private theorem primalGerm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E4 → Matrix4) (b : Fin 4 → E4 → F →L[ℝ] F) (c : E4 → F →L[ℝ] F)
    {f k : E4 → F} {x : E4} (h : f =ᶠ[𝓝 x] k) :
    primal g b c f x = primal g b c k x := by
  have hd (i : Fin 4) : D i f x = D i k x :=
    congrArg (fun l : E4 →L[ℝ] F => l (dir i)) h.fderiv_eq
  have hdd (i j : Fin 4) : D i (D j f) x = D i (D j k) x := by
    have he : D j f =ᶠ[𝓝 x] D j k :=
      (h.fderiv (𝕜 := ℝ)).fun_comp (fun l : E4 →L[ℝ] F => l (dir j))
    exact congrArg (fun l : E4 →L[ℝ] F => l (dir i)) he.fderiv_eq
  simp only [primal, hd, hdd, h.eq_of_nhds]

private theorem integrableL2Pair {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure X} {f g : X → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  change inner ℝ ((hf.toLp f) x) ((hg.toLp g) x) = inner ℝ (f x) (g x)
  rw [hx, hy]

run_cmd recordBoundary "TRANSPORT_HELPERS_CHECKED"

theorem the_same_original_scalar_solution_and_its_source_enter_the_actual_normalized_regular_chart :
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
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  (∀ p : P, 0 < S.weight p) →
  let AAdj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad AAdj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad AAdj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let μ := S.measure;
  let φ := S.weight;
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  ∀ (Aactual : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J Aactual.val.val),
  let Δ := scalarNativeDeltaCore E J g Aactual.val.val DA;
  let adjTest := fun (v : Tensor) (p : P) =>
    φ p • Δ (fun q => (φ q)⁻¹ • v q) p;
  let coef := fun (T : Tensor) (p : P) =>
    CFCMetricReadout.originalTensorReadout (V := AAdj) (p := 0)
      ad g p ASDDomains.coefficientBasis (T p);
  let Test := fun (O : Set P) (v : Tensor) =>
    CovariantSobolev.SmoothTensor ad v ∧
    ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ O ∧ ∀ p : P, p ∉ Kc → v p = 0;
  ∀ a : P,
    let V := Model 4;
    let Mat := Matrix (Fin 4) (Fin 4) ℝ;
    let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0;
    let W0 := EuclideanSpace ℝ I0;
    let r := Fintype.card I0;
    let A := EuclideanSpace ℝ (Fin r);
    let c := extChartAt (𝓡 4) a;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a (stdOrthonormalBasis ℝ ad);
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
    ∃ (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] A) (Uhat : Set V),
      let coord := fun x : V => c a + L x;
      let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
      let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a (coord x);
      let phat := fun x : V => φ (c.symm (coord x));
      let phys := ((volume : Measure V).restrict Uhat).withDensity (fun x => ENNReal.ofReal (ρ x));
      IsOpen Uhat ∧ (0 : V) ∈ Uhat ∧ IsCompact (closure Uhat) ∧
      closure Uhat ⊆ (coord ⁻¹' U) ∩ box ∧
      ContDiffOn ℝ ∞ ρ Uhat ∧ (∀ x ∈ Uhat, 0 < ρ x) ∧
      ContDiffOn ℝ ∞ phat Uhat ∧ (∀ x ∈ Uhat, 0 < phat x) ∧
      Measure.map (fun x : V => c.symm (coord x)) phys =
        μ.restrict (c.source ∩ c ⁻¹' (coord '' Uhat)) ∧
      ∃ (gram : V → Mat) (lower : Fin 4 → V → A →L[ℝ] A) (zero : V → A →L[ℝ] A),
        ContDiffOn ℝ ∞ gram Uhat ∧ (∀ x ∈ Uhat, (gram x).PosDef) ∧ gram 0 = 1 ∧
        (∀ i, ContDiffOn ℝ ∞ (lower i) Uhat) ∧ ContDiffOn ℝ ∞ zero Uhat ∧
        let Pcover := fun (f : V → A) (x : V) =>
          -(∑ i : Fin 4, ∑ j : Fin 4,
            ((@Inv.inv Mat Matrix.inv (gram x)) i j) •
              fderiv ℝ (fun y => fderiv ℝ f y (d j)) x (d i)) +
          (∑ i : Fin 4, lower i x (fderiv ℝ f x (d i))) + zero x (f x);
        (∀ T : Tensor, CovariantSobolev.SmoothTensor ad T → ∀ x ∈ Uhat,
          Pcover (fun y => R (read0 T (coord y))) x =
            phat x • R (read0 (Δ (fun q => (φ q)⁻¹ • T q)) (coord x))) ∧
        let Ω := c.source ∩ c ⁻¹' (coord '' Uhat);
        IsOpen Ω ∧
        ∀ (u f : Tensor), MemLp (coef u) 2 μ → MemLp (coef f) 2 μ →
          (∀ v : Tensor, Test Ω v →
            MemLp (coef v) 2 μ ∧ MemLp (coef (adjTest v)) 2 μ ∧
            (∫ p : P, inner ℝ (coef u p) (coef (adjTest v) p) ∂(Measure.restrict μ Ω)) =
              ∫ p : P, inner ℝ (coef f p) (coef v p) ∂(Measure.restrict μ Ω)) →
          ∃ (uG fG : Lp A 2 phys),
            (fun x : V => uG x) =ᵐ[phys] (fun x => R (read0 u (coord x))) ∧
            (fun x : V => fG x) =ᵐ[phys] (fun x => R (read0 f (coord x))) ∧
            eLpNorm (fun x : V => uG x) 2 phys = eLpNorm (coef u) 2 (μ.restrict Ω) ∧
            eLpNorm (fun x : V => fG x) 2 phys = eLpNorm (coef f) 2 (μ.restrict Ω) ∧
            ∀ v : V → A, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Uhat →
              Integrable (fun x : V => inner ℝ (uG x) (Pcover v x)) phys ∧
              Integrable (fun x : V => inner ℝ (fG x) (v x)) phys ∧
              (∫ x : V, inner ℝ (uG x) (Pcover v x) ∂phys) =
                ∫ x : V, inner ℝ (fG x) (v x) ∂phys
 := by
  classical
  intro K disk ν omega S G P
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g ad hGeom hφ hφpos AAdj Tan AdjMap TanMap hAdj hTan μ φ Tensor
    Aactual DA Δ adjTest coef Test a V Mat I0 W0 r A c U read0 d box
  let bF := stdOrthonormalBasis ℝ ad
  let basis := ASDDomains.coefficientBasis
  let ψ : P → ℝ := fun p => (φ p)⁻¹
  have hψ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ :=
    hφ.inv₀ (fun p => (hφpos p).ne')
  have hψpos (p : P) : 0 < ψ p := inv_pos.mpr (hφpos p)
  obtain ⟨hU, hCenter, hWeight, hWeightPos, _, _, _, _, _, _, _, _, hGramSmooth, hGramPos, hInv, _⟩ :=
    OriginalASDOrdinaryBodyCoefficientsNormalizeInTheirSameActualSmallCell.the_same_actual_regular_scalar_chart_selects_its_normalized_physical_cell
      S hGeom hφ hφpos a
  obtain ⟨_, _, _, _, _, _, hActual, lower0, zero0, hLower0, hZero0, hActualCoords⟩ :=
    OriginalASDActualWeightedScalarConnectionHasItsRegularCoordinateOperator.the_same_actual_scalar_connection_has_its_conjugate_regular_coordinate_normal_form
      S hGeom Aactual DA ψ hψ hψpos a
  let gram0 : V → Mat := fun z => CovariantSobolev.chartMetric g a z
  obtain ⟨L, _, _, hG0, hGS, hGP, hbS, hcS, hJac, hHaar, hAffine, _, Uhat, hOpen, h0,
      hCompact, hInside, _, _⟩ :=
    OriginalASDScalarChartsGiveActualNestedBodySupports.same_normalized_body_chart_has_nested_physical_cutoffs_in_its_small_cell
      W0 U (c a) hU hCenter gram0 lower0 zero0 hGramSmooth hGramPos hLower0 hZero0
      (fun _ : ℤ => LinearIsometryEquiv.refl ℝ V) (fun _ => rfl)
      (1 / 32) (by norm_num) (by norm_num)
  run_tac liftM (recordBoundary "ACTUAL_CONNECTION_AND_NORMALIZER")
  let coord := fun x : V => c a + L x
  let back := fun z : V => L.symm (z - c a)
  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
  let rho0 := AdjointCoordinateDensity.density G g a
  let rho := fun x : V => jac * rho0 (coord x)
  let phat := fun x : V => φ (c.symm (coord x))
  let phys := ((volume : Measure V).restrict Uhat).withDensity (fun x => ENNReal.ofReal (rho x))
  let q := fun x : V => c.symm (coord x)
  let C := coord '' Uhat
  let Ps := c.source ∩ c ⁻¹' C
  let R : W0 ≃ₗᵢ[ℝ] A := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin I0)
  have hInside' : closure Uhat ⊆ (coord ⁻¹' U) ∩ box := hInside
  have hUhatU : MapsTo coord Uhat U := fun _ hx => (hInside' (subset_closure hx)).1
  have hUt : U ⊆ c.target := fun _ hx => hx.1
  have hCoordS : ContDiff ℝ ∞ coord := contDiff_const.add L.toContinuousLinearMap.contDiff
  have hBackS : ContDiff ℝ ∞ back :=
    L.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have hBack (x : V) : back (coord x) = x := by
    dsimp [back,coord]
    rw [add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
  have hCoord (z : V) : coord (back z) = z := by
    dsimp [back,coord]
    rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  let coordH : V ≃ₜ V :=
    { toEquiv := ⟨coord,back,hBack,hCoord⟩
      continuous_toFun := hCoordS.continuous
      continuous_invFun := hBackS.continuous }
  have hImageOpen : IsOpen C := coordH.isOpenMap _ hOpen
  have hJS : 0 < jac := hJac
  have hRhoS : ContDiffOn ℝ ∞ rho Uhat := by
    exact contDiffOn_const.mul (((AdjointCoordinateDensity.density_contDiffOn (G := G) g a).comp
      hCoordS.contDiffOn (fun _ hx => hUt (hUhatU hx))))
  have hRhoP (x : V) (hx : x ∈ Uhat) : 0 < rho x :=
    mul_pos hJS (AdjointCoordinateDensity.density_pos (G := G) g a (coord x) (hUt (hUhatU hx)))
  have hPhatS : ContDiffOn ℝ ∞ phat Uhat :=
    hWeight.comp hCoordS.contDiffOn hUhatU
  have hPhatP (x : V) (hx : x ∈ Uhat) : 0 < phat x := hWeightPos (coord x) (hUhatU hx)
  run_tac liftM (recordBoundary "SAME_ORDINARY_NORMALIZED_COEFFICIENTS")
  let Q := coord '' closure Uhat
  have hQC : IsCompact Q := hCompact.image hCoordS.continuous
  have hQU : Q ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hInside' hx).1
  have hCQ : C ⊆ Q := Set.image_mono subset_closure
  have hCt : C ⊆ c.target := fun _ hx => hUt (hQU (hCQ hx))
  let Pq := c.source ∩ c ⁻¹' Q
  let measC := ((volume : Measure V).restrict C).withDensity (fun z => ENNReal.ofReal (rho0 z))
  have hMapQ : Measure.map c (μ.restrict Pq) =
      ((volume : Measure V).restrict Q).withDensity (fun z => ENNReal.ofReal (rho0 z)) :=
    (OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension.the_actual_regular_chart_has_its_bounded_read_and_supported_zero_extension
        S hGeom a Q hQC (hQU.trans hUt)).2.1
  have hcAM : AEMeasurable c (μ.restrict Pq) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source (G := G) a μ).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)
  have hRestr : (μ.restrict Pq).restrict (c ⁻¹' C) = μ.restrict Ps := by
    rw [Measure.restrict_restrict₀ (hcAM.nullMeasurableSet_preimage hImageOpen.measurableSet)]
    congr 1
    ext z
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,⟨h.1,hCQ h.2⟩⟩⟩
  have hMapC : Measure.map c (μ.restrict Ps) = measC := by
    rw [← hRestr, ← Measure.restrict_map_of_aemeasurable hcAM hImageOpen.measurableSet, hMapQ,
      restrict_withDensity hImageOpen.measurableSet, Measure.restrict_restrict_of_subset hCQ]
  have hPsPq : Ps ⊆ Pq := fun _ h => ⟨h.1,hCQ h.2⟩
  have hcAMs : AEMeasurable c (μ.restrict Ps) := hcAM.mono_measure (Measure.restrict_mono hPsPq le_rfl)
  have hcsAM : AEMeasurable c.symm measC := by
    exact (((continuousOn_extChartAt_symm (I := 𝓡 4) a).mono hCt).aemeasurable
      hImageOpen.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have hMapInv : Measure.map c.symm measC = μ.restrict Ps := by
    rw [← hMapC]
    have hcsAM' : AEMeasurable c.symm (Measure.map c (μ.restrict Ps)) := hMapC.symm ▸ hcsAM
    rw [AEMeasurable.map_map_of_aemeasurable hcsAM' hcAMs]
    have hSrc : ∀ᵐ p ∂μ.restrict Ps, p ∈ c.source :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left
        (ae_restrict_mem (isOpen_extChartAt_source (I := 𝓡 4) a).measurableSet)
    have hInverse : (c.symm ∘ c) =ᵐ[μ.restrict Ps] id := by
      filter_upwards [hSrc] with p hp
      exact c.left_inv hp
    exact (Measure.map_congr hInverse).trans Measure.map_id
  have hMapAff : Measure.map coord phys = measC :=
    affine_weighted coordH.measurableEmbedding hJS hHaar hImageOpen.measurableSet rho0
  have hCoordAM : AEMeasurable coord phys := hCoordS.continuous.measurable.aemeasurable
  have hqAM : AEMeasurable q phys :=
    (hMapAff.symm ▸ hcsAM : AEMeasurable c.symm (Measure.map coord phys)).comp_aemeasurable hCoordAM
  have hMap : Measure.map q phys = μ.restrict Ps := by
    change Measure.map (c.symm ∘ coord) phys = _
    have hc' : AEMeasurable c.symm (Measure.map coord phys) := hMapAff.symm ▸ hcsAM
    rw [← AEMeasurable.map_map_of_aemeasurable hc' hCoordAM, hMapAff, hMapInv]
  have hAEU : ∀ᵐ x ∂phys, x ∈ Uhat :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hOpen.measurableSet)
  run_tac liftM (recordBoundary "SAME_PHYSICAL_RESTRICTED_MEASURE")

  let gram : V → Mat := fun x i j =>
    ∑ m : Fin 4, ∑ n : Fin 4, (L (d i)).ofLp m * gram0 (coord x) m n * (L (d j)).ofLp n
  let lowerH : Fin 4 → V → W0 →L[ℝ] W0 := fun i x =>
    ∑ j : Fin 4, (L.symm (d j)).ofLp i • lower0 j (coord x)
  let zeroH : V → W0 →L[ℝ] W0 := zero0 ∘ coord
  let lower : Fin 4 → V → A →L[ℝ] A := fun i x => conjugateCLM R (lowerH i x)
  let zero : V → A →L[ℝ] A := fun x => conjugateCLM R (zeroH x)
  let Pcover := primal gram lower zero
  have hGram0 : gram 0 = 1 := by
    exact hG0.trans (by ext i j; exact (Matrix.one_apply (i := i) (j := j)).symm)
  have hGramS : ContDiffOn ℝ ∞ gram Uhat :=
    hGS.mono (fun _ hx => (hInside' (subset_closure hx)).1)
  have hGramP (x : V) (hx : x ∈ Uhat) : (gram x).PosDef := hGP x (hUhatU hx)
  have hLow (i : Fin 4) : ContDiffOn ℝ ∞ (lower i) Uhat :=
    (conjugateCLM R).contDiff.comp_contDiffOn
      ((hbS i).mono (fun _ hx => (hInside' (subset_closure hx)).1))
  have hZero : ContDiffOn ℝ ∞ zero Uhat :=
    (conjugateCLM R).contDiff.comp_contDiffOn
      (hcS.mono (fun _ hx => (hInside' (subset_closure hx)).1))
  have hOp (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T) (x : V) (hx : x ∈ Uhat) :
      Pcover (fun y => R (read0 T (coord y))) x =
        phat x • R (read0 (Δ (fun p => (φ p)⁻¹ • T p)) (coord x)) := by
    have hReadS : ContDiffOn ℝ ∞ (read0 T) U :=
      AdjointTensorChartReadout.localReadout_smooth E J g a bF T hT
    have hxU := hUhatU hx
    have hConj := primal_conjugates R gram lowerH zeroH (read0 T ∘ coord) hOpen
      (hReadS.comp hCoordS.contDiffOn hUhatU) hx
    change Pcover (fun y => R (read0 T (coord y))) x = _ at hConj
    obtain ⟨F, hF, hGerm⟩ := smoothGerm hU hReadS hxU
    have hGermCoord : F ∘ coord =ᶠ[𝓝 x] read0 T ∘ coord :=
      hGerm.comp_tendsto hCoordS.continuous.continuousAt.tendsto
    have hGo : primal gram lowerH zeroH (read0 T ∘ coord) x =
        primal gram0 lower0 zero0 (read0 T) (coord x) := calc
      _ = primal gram lowerH zeroH (F ∘ coord) x := primalGerm gram lowerH zeroH hGermCoord.symm
      _ = primal gram0 lower0 zero0 F (coord x) := hAffine F hF x hxU
      _ = _ := primalGerm gram0 lower0 zero0 hGerm
    have hLoc := hActualCoords (read0 T) hReadS (coord x) hxU
    rw [hInv (coord x) hxU] at hLoc
    rw [hConj, hGo, ← (show _ = primal gram0 lower0 zero0 (read0 T) (coord x) from hLoc)]
    rw [hActual T hT (coord x) hxU, map_smul]
    change ((φ (q x))⁻¹)⁻¹ • R (read0 (Δ (fun p => (φ p)⁻¹ • T p)) (coord x)) = _
    rw [inv_inv]
  have hΩ : IsOpen Ps := isOpen_extChartAt_preimage' a hImageOpen
  refine ⟨L,R,Uhat,hOpen,h0,hCompact,hInside',hRhoS,hRhoP,hPhatS,hPhatP,hMap,
    gram,lower,zero,hGramS,hGramP,hGram0,hLow,hZero,hOp,hΩ,?_⟩
  intro uval fval hu hf hGreen
  have hReadL2 (uval : Tensor) (hu : MemLp (coef uval) 2 μ) :
      ∃ uG : Lp A 2 phys,
        (fun x : V => uG x) =ᵐ[phys] (fun x => R (read0 uval (coord x))) ∧
        eLpNorm (fun x : V => uG x) 2 phys = eLpNorm (coef uval) 2 (μ.restrict Ps) := by
    let preferred (p : P) : AAdj p ≃L[ℝ] ad := CovariantSobolev.fiberCoordinates ad p
    let modelIso := originalModelCFCCoefficientEquiv ASDDomains.coefficientDimension basis
    let pref : P → ad := fun p => modelIso.symm (rankZeroCoordinate.symm (coef uval p))
    have hCoef (p : P) :
        coef uval p = rankZeroCoordinate
          (CFCMetricReadout.originalFiberIsometry (V := AAdj) ad p basis (uval p 0)) := by
      apply PiLp.ext
      intro i
      change CovariantSobolev.metricFiberCoefficient ad basis p
          (uval p (fun j => CovariantSobolev.metricFrame g p (i.1 j))) i.2 =
        CovariantSobolev.metricFiberCoefficient ad basis p (uval p 0) i.2
      rw [show (fun j => CovariantSobolev.metricFrame g p (i.1 j)) = 0 from Subsingleton.elim _ _]
    run_tac liftM (recordBoundary "RANK_ZERO_NATIVE_COEFFICIENT_REINDEXED")
    have hPref (p : P) : pref p = preferred p (uval p 0) := by
      dsimp only [pref]
      rw [hCoef p, rankZeroCoordinate.symm_apply_apply,
        original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J
          ASDDomains.coefficientDimension basis p (uval p 0)]
      exact modelIso.symm_apply_apply _
    have hPrefSM : AEStronglyMeasurable pref μ :=
      modelIso.symm.continuous.comp_aestronglyMeasurable
        (rankZeroCoordinate.symm.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    run_tac liftM (recordBoundary "RANK_ZERO_PREFERRED_VALUE_MEASURABLE")
    letI : MeasurableSpace AdjMap := borel AdjMap
    letI : BorelSpace AdjMap := ⟨rfl⟩
    let ea := trivializationAt ad AAdj a
    let trn (p : P) : AdjMap :=
      ((trivializationAt ad AAdj p).continuousLinearMapAt ℝ p).comp (ea.symmL ℝ p)
    have hTrn : Measurable trn := hAdj a
    run_tac liftM (recordBoundary "RANK_ZERO_FIXED_TO_PREFERRED_TRANSITION")
    let colors := fun i : I0 => bF i.2
    let rough (p : P) : W0 := readPairedFrame colors (pref p, trn p)
    have hRoughSM : AEStronglyMeasurable rough μ :=
      (readPairedFrame_continuous colors).comp_aestronglyMeasurable
        (hPrefSM.prodMk hTrn.aestronglyMeasurable)
    have hRoughMap : AEStronglyMeasurable rough (Measure.map q phys) :=
      hMap.symm ▸ hRoughSM.mono_measure Measure.restrict_le_self
    run_tac liftM (recordBoundary "RANK_ZERO_FIXED_COLOR_MEASURABLE")
    have hReadAE : (fun x => read0 uval (coord x)) =ᵐ[phys] (fun x => rough (q x)) := by
      filter_upwards [hAEU] with x hx
      have hZ := hUhatU hx
      have hA : q x ∈ ea.baseSet := hZ.2
      let ep := trivializationAt ad AAdj (q x)
      have hP : q x ∈ ep.baseSet := mem_baseSet_trivializationAt ad AAdj (q x)
      apply PiLp.ext
      intro i
      have hEval := ea.continuousLinearMapAt_symmL (R := ℝ) hA (bF i.2)
      let b := ea.symmL ℝ (q x) (bF i.2)
      let native := uval (q x) 0
      have ha := AdjointUnitaryFrame.trivialization_inner E J a (q x) hA native b
      have he := AdjointUnitaryFrame.trivialization_inner E J (q x) (q x) hP native b
      have hL : read0 uval (coord x) i =
          inner ℝ (ea.continuousLinearMapAt ℝ (q x) native) (bF i.2) := by
        have hView := AdjointTensorChartReadout.localReadout_full_value E J (p := 0) g a bF
        have hEq := congrArg (fun f : Tensor → V → W0 => f uval (coord x) i) hView
        have hArg : (fun j : Fin 0 => ChartSmoothMetricFrame.nativeFrame g a (coord x) (i.1 j)) =
            0 := Subsingleton.elim _ _
        change read0 uval (coord x) i = inner ℝ (ea.continuousLinearMapAt ℝ (q x)
          (uval (q x) (fun j : Fin 0 => ChartSmoothMetricFrame.nativeFrame g a (coord x) (i.1 j))))
            (bF i.2) at hEq
        rw [hArg] at hEq
        exact hEq
      have hD : pref (q x) = ep.continuousLinearEquivAt ℝ (q x) hP native :=
        hPref (q x)
      have hE : trn (q x) (bF i.2) = ep.continuousLinearEquivAt ℝ (q x) hP b :=
        (congrFun (Bundle.Trivialization.coe_continuousLinearEquivAt_eq ep hP) b).symm
      have hE0 : ea.continuousLinearMapAt ℝ (q x) native =
          ea.continuousLinearEquivAt ℝ (q x) hA native :=
        (congrFun (Bundle.Trivialization.coe_continuousLinearEquivAt_eq ea hA) native).symm
      have hE1 : ea.continuousLinearEquivAt ℝ (q x) hA b = bF i.2 :=
        (congrFun (Bundle.Trivialization.coe_continuousLinearEquivAt_eq ea hA) b).trans hEval
      change read0 uval (coord x) i =
        inner ℝ (pref (q x)) (trn (q x) (bF i.2))
      exact hL.trans ((congrArg₂ (inner ℝ) hE0 hE1.symm).trans
        (ha.trans (he.symm.trans (congrArg₂ (inner ℝ) hD.symm hE.symm))))
    run_tac liftM (recordBoundary "RANK_ZERO_EXACT_UNITARY_TRANSITION")
    let uRead := fun x : V => R (read0 uval (coord x))
    have hMeasured : AEStronglyMeasurable uRead phys :=
      R.continuous.comp_aestronglyMeasurable
        ((hRoughMap.comp_aemeasurable hqAM).congr hReadAE.symm)
    have hMemMap : MemLp (coef uval) 2 (Measure.map q phys) :=
      hMap.symm ▸ hu.restrict Ps
    have hPull := hMemMap.comp_of_map hqAM
    have hNormAE : ∀ᵐ x ∂phys, ‖uRead x‖ = ‖(coef uval ∘ q) x‖ := by
      filter_upwards [hAEU] with x hx
      change ‖R (read0 uval (coord x))‖ = ‖coef uval (q x)‖
      rw [R.norm_map, AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF basis uval
        (coord x) (hUhatU hx)]
    have hMem : MemLp uRead 2 phys :=
      hPull.of_le hMeasured (hNormAE.mono (fun _ h => h.le))
    let uG := hMem.toLp uRead
    have huG : (fun x : V => uG x) =ᵐ[phys] uRead := hMem.coeFn_toLp
    refine ⟨uG, huG, ?_⟩
    calc
      _ = eLpNorm uRead 2 phys := eLpNorm_congr_ae huG
      _ = eLpNorm (coef uval ∘ q) 2 phys :=
        eLpNorm_congr_norm_ae hMeasured hPull.aestronglyMeasurable hNormAE
      _ = eLpNorm (coef uval) 2 (Measure.map q phys) :=
        (eLpNorm_map_measure (p := 2) hMemMap.aestronglyMeasurable hqAM).symm
      _ = _ := by rw [hMap]
  obtain ⟨uG, huG, huNorm⟩ := hReadL2 uval hu
  obtain ⟨fG, hfG, hfNorm⟩ := hReadL2 fval hf
  have hPair (T H : Tensor) {x : V} (hx : x ∈ Uhat) :
      inner ℝ (R (read0 T (coord x))) (R (read0 H (coord x))) =
        inner ℝ (coef T (q x)) (coef H (q x)) := by
    have hNorm (Z : Tensor) : ‖R (read0 Z (coord x))‖ = ‖coef Z (q x)‖ := by
      rw [R.norm_map, AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF basis Z
        (coord x) (hUhatU hx)]
    have hAdd : R (read0 (T + H) (coord x)) =
        R (read0 T (coord x)) + R (read0 H (coord x)) := by
      rw [map_add, Pi.add_apply, map_add]
    have hAddCoef : coef (T + H) (q x) = coef T (q x) + coef H (q x) := by
      change CFCMetricReadout.originalTensorReadout (V := AAdj) (p := 0)
        ad g (q x) basis ((T + H) (q x)) = _
      rw [Pi.add_apply, map_add] <;> rfl
    have hPlus := hNorm (T + H)
    rw [hAdd, hAddCoef] at hPlus
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      hPlus, hNorm T, hNorm H]
  have hScaleRead (H : Tensor) (k : P → ℝ) (z : V) :
      read0 (fun p => k p • H p) z = k (c.symm z) • read0 H z := by
    apply PiLp.ext
    intro i
    let Q := (trivializationAt ad AAdj a).continuousLinearMapAt ℝ (c.symm z)
    let w := fun j : Fin 0 => ChartSmoothMetricFrame.nativeFrame g a z (i.1 j)
    have hView := AdjointTensorChartReadout.localReadout_full_value E J (p := 0) g a bF
    have hLeft := congrArg (fun f : Tensor → V → W0 => f (fun p => k p • H p) z i) hView
    have hRight := congrArg (fun f : Tensor → V → W0 => f H z i) hView
    change read0 (fun p => k p • H p) z i =
      inner ℝ (Q ((k (c.symm z) • H (c.symm z)) w)) (bF i.2) at hLeft
    change read0 H z i = inner ℝ (Q (H (c.symm z) w)) (bF i.2) at hRight
    change read0 (fun p => k p • H p) z i = k (c.symm z) * read0 H z i
    have hSmul : (k (c.symm z) • H (c.symm z)) w = k (c.symm z) • H (c.symm z) w := rfl
    rw [hLeft, hRight, hSmul, map_smul, real_inner_smul_left]
  run_tac liftM (recordBoundary "SAME_SOLUTION_AND_SOURCE_READ_WITH_EXACT_NORMS")
  refine ⟨uG, fG, huG, hfG, huNorm, hfNorm, ?_⟩
  intro v hv _ hSupp
  let test := fun z : V => R.symm (v (back z))
  have hTest : ContDiff ℝ ∞ test :=
    R.symm.toContinuousLinearMap.contDiff.comp (hv.comp hBackS)
  have hTestSupport : tsupport test ⊆ coord '' tsupport v := by
    apply closure_minimal
    · intro z hz
      have hF : back z ∈ Function.support v := by
        intro hfz
        apply hz
        change R.symm (v (back z)) = 0
        rw [hfz, map_zero]
      exact ⟨back z, subset_closure hF, hCoord z⟩
    · exact coordH.isClosedMap _ (isClosed_tsupport v)
  have hTesC : tsupport test ⊆ C := hTestSupport.trans (Set.image_mono hSupp)
  obtain ⟨T,_,hTS,hRead,hKCompact,hTSupport,hCore⟩ :=
    OriginalASDRegularLocalFunctionRestoresItsActualCompactCores.the_same_regular_local_function_zero_extends_to_the_actual_two_native_cores
        S hGeom a Q hQC hQU test hTest (hTesC.trans hCQ)
  have hTestEq : EqOn (fun x : V => R (read0 T (coord x))) v Uhat := by
    intro x hx
    have hReadHere : read0 T (coord x) = test (coord x) := hRead (hUhatU hx)
    change R (read0 T (coord x)) = v x
    rw [hReadHere]
    change R (R.symm (v (back (coord x)))) = v x
    rw [hBack, R.apply_symm_apply]
  have hPtest (x : V) (hx : x ∈ Uhat) :
      Pcover v x = R (read0 (adjTest T) (coord x)) := by
    have he : (fun y => R (read0 T (coord y))) =ᶠ[𝓝 x] v :=
      Filter.mem_of_superset (hOpen.mem_nhds hx) (fun _ hy => hTestEq hy)
    change primal gram lower zero v x = _
    rw [← primalGerm gram lower zero he]
    change Pcover (fun y => R (read0 T (coord y))) x = _
    rw [hOp T hTS x hx]
    change phat x • R (read0 (Δ (fun p => (φ p)⁻¹ • T p)) (coord x)) =
      R (read0 (fun p => φ p • Δ (fun q => (φ q)⁻¹ • T q) p) (coord x))
    rw [hScaleRead, map_smul] <;> rfl
  let Kc := c.symm '' tsupport test
  have hKc : Kc ⊆ Ps := by
    rintro _ ⟨z,hz,rfl⟩
    have hZ := hCt (hTesC hz)
    exact ⟨c.map_target hZ, by simpa only [Set.mem_preimage, c.right_inv hZ] using hTesC hz⟩
  have hTzero (p : P) (hp : p ∉ Kc) : T p = 0 := by
    apply ContinuousMultilinearMap.ext
    intro w
    by_contra h
    exact hp (hTSupport (subset_closure ⟨w,h⟩))
  obtain ⟨hTestL2, hAdjTestL2, hEq⟩ := hGreen T ⟨hTS, Kc, hKCompact, hKc, hTzero⟩
  let lhs := fun p : P => inner ℝ (coef uval p) (coef (adjTest T) p)
  let rhs := fun p : P => inner ℝ (coef fval p) (coef T p)
  have hLInt : Integrable lhs (μ.restrict Ps) :=
    integrableL2Pair (hu.restrict Ps) (hAdjTestL2.restrict Ps)
  have hRInt : Integrable rhs (μ.restrict Ps) :=
    integrableL2Pair (hf.restrict Ps) (hTestL2.restrict Ps)
  have hLMap : Integrable lhs (Measure.map q phys) := hMap.symm ▸ hLInt
  have hRMap : Integrable rhs (Measure.map q phys) := hMap.symm ▸ hRInt
  have hLPair : (fun x => inner ℝ (uG x) (Pcover v x)) =ᵐ[phys] (lhs ∘ q) := by
    filter_upwards [hAEU, huG] with x hx hux
    change inner ℝ (uG x) (Pcover v x) = lhs (q x)
    rw [hux, hPtest x hx]
    exact hPair uval (adjTest T) hx
  have hRPair : (fun x => inner ℝ (fG x) (v x)) =ᵐ[phys] (rhs ∘ q) := by
    filter_upwards [hAEU, hfG] with x hx hfx
    change inner ℝ (fG x) (v x) = rhs (q x)
    rw [hfx, ← hTestEq hx]
    exact hPair fval T hx
  run_tac liftM (recordBoundary "ACTUAL_TEST_AND_BOTH_PHYSICAL_PAIRINGS")
  refine ⟨(hLMap.comp_aemeasurable hqAM).congr hLPair.symm,
    (hRMap.comp_aemeasurable hqAM).congr hRPair.symm, ?_⟩
  calc
    (∫ x, inner ℝ (uG x) (Pcover v x) ∂phys) = ∫ x, (lhs ∘ q) x ∂phys :=
      integral_congr_ae hLPair
    _ = ∫ p, lhs p ∂Measure.map q phys := (integral_map hqAM hLMap.aestronglyMeasurable).symm
    _ = ∫ p, lhs p ∂μ.restrict Ps := by rw [hMap]
    _ = ∫ p, rhs p ∂μ.restrict Ps := hEq
    _ = ∫ p, rhs p ∂Measure.map q phys := by rw [hMap]
    _ = ∫ x, (rhs ∘ q) x ∂phys := integral_map hqAM hRMap.aestronglyMeasurable
    _ = ∫ x, inner ℝ (fG x) (v x) ∂phys := integral_congr_ae hRPair.symm

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualInhomogeneousWeakEquationEntersItsNormalizedRegularChart
