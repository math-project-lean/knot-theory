import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences
import KnotHolonomy.ProofExecution20261113.ScalarChartReadsRetainTheirActualWeakLimitsAndCompactness
import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularChartCoordinatesHaveTheirActualL2Bounds

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarRegularGraphCutoffsHaveTheirActualCompactReadouts

universe u

open OriginalScalarHodgeHasItsActualCompactRestriction

set_option linter.unusedVariables false in
def ExpectedWholeB2331 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  S.GeometryConditions →
  ∀ p : P,
    let chart := extChartAt (𝓡 4) p;
    let x₀ := chart p;
    let e₀ := fun (i : Fin 4) (q : P) => LocalMetricFrame.frameField g p i q;
    let sign := if 0 < ASDGeometry.orientationForm G p (fun i => e₀ i p)
      then (1 : ℝ) else -1;
    let e' := fun (i : Fin 4) (q : P) => (if i = 0 then sign else (1 : ℝ)) • e₀ i q;
    let ρ := AdjointCoordinateDensity.density G g p;
    let E := Model 4;
    let Z := fun (x : X) => (WithLp.ofLp x.val).1;
    ∃ (A₀ : E ≃L[ℝ] E) (U : Set E) (O : Set M) (ρaff : E → ℝ),
      let z := fun y : E => A₀ y + x₀;
      let W := z ⁻¹' U;
      let point := fun y : E => chart.symm (z y);
      let μc := chartMeasure W ρaff;
      IsOpen U ∧ x₀ ∈ U ∧ IsCompact (closure U) ∧ closure U ⊆ chart.target ∧
      IsOpen W ∧ IsOpen O ∧ p.val ∈ O ∧ O = (fun y : E => (point y).val) '' W ∧
      Measurable ρaff ∧ ContinuousOn ρaff W ∧
      (∀ y ∈ W, ρaff y = |LinearMap.det (A₀ : E →ₗ[ℝ] E)| * ρ (z y) ∧ 0 < ρaff y) ∧
      ∀ Q : Set M, IsCompact Q → Q ⊆ O →
        let L := W ∩ (fun y : E => (point y).val) ⁻¹' Q;
        IsCompact L ∧ L ⊆ W ∧
        ∀ (χ : M → ℝ) (Cut : X →L[ℝ] X),
          (∀ q : M, q ∉ Q → χ q = 0) →
          (∀ (β : Core) (x : X), x.val = graph β →
            ∃ γ : Core, (∀ q : P, γ.val q = χ q.val • β.val q) ∧
              (Cut x).val = graph γ) →
          ∃ J : Fin 6 → X →L[ℝ] Lp ℝ 2 μc,
            (∀ i : Fin 6, (∀ split : AxisSplit, IsScalarChartRead X split W L ρaff (J i)) ∧
              IsCompactOperator (J i : X → Lp ℝ 2 μc)) ∧
            (∀ (β : Core) (x : X), x.val = graph β →
                ∀ i : Fin 6, ∀ᵐ y ∂μc, y ∈ W →
                  J i x y = χ (point y).val *
                    β.val (point y) ![e' (ASDGeometry.pairFirst i) (point y),
                      e' (ASDGeometry.pairSecond i) (point y)]) ∧
            ∀ x : X, ‖Z (Cut x)‖ ^ 2 = ∑ i : Fin 6, ‖J i x‖ ^ 2

open private tensorJet_add tensorJet_smul toLp_eq_of_eq from
  KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences
private abbrev ChartE := Model 4

/-- Pointwise linear reads retain their original a.e. realization. -/
private def lpLinear {A P E : Type*} [AddCommGroup A] [Module ℝ A]
    [MeasurableSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure P} (f : A →ₗ[ℝ] (P → E)) (hf : ∀ a, MemLp (f a) 2 μ) :
    A →ₗ[ℝ] Lp E 2 μ where
  toFun := fun a => (hf a).toLp (f a)
  map_add' a b :=
    (toLp_eq_of_eq (hf (a + b)) ((hf a).add (hf b)) (map_add f a b)).trans
      (MemLp.toLp_add (hf a) (hf b))
  map_smul' c a :=
    (toLp_eq_of_eq (hf (c • a)) ((hf a).const_smul c) (map_smul f c a)).trans
      (MemLp.toLp_const_smul c (hf a))

private theorem eq_of_controlled_graph {A P Q : Type*}
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (p : A →ₗ[ℝ] P) (q : A →ₗ[ℝ] Q) {C : ℝ} (hBound : ∀ a, ‖q a‖ ≤ C * ‖p a‖)
    {a b : A} (h : p a = p b) : q a = q b := by
  have hZero : ‖q (a - b)‖ ≤ 0 := by
    simpa only [map_sub p, h, sub_self, norm_zero, mul_zero] using hBound (a - b)
  exact sub_eq_zero.mp (by simpa only [map_sub q] using norm_le_zero_iff.mp hZero)

private def sectionRead {A B P Q : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (p : A →ₗ[ℝ] P) (q : A →ₗ[ℝ] Q) {C : ℝ} (hBound : ∀ a, ‖q a‖ ≤ C * ‖p a‖)
    (r : B →ₗ[ℝ] P) (s : B → A) (hs : ∀ b, p (s b) = r b) : B →ₗ[ℝ] Q where
  toFun := fun b => q (s b)
  map_add' a b := by
    rw [← map_add q]
    exact eq_of_controlled_graph p q hBound (by rw [hs, map_add p, hs, hs, map_add r])
  map_smul' c a := by
    change q (s (c • a)) = c • q (s a)
    rw [← map_smul q]
    exact eq_of_controlled_graph p q hBound (by rw [hs, map_smul p, hs, map_smul r])

private theorem eq_of_supported_eqOn {L U : Set ChartE} (hLU : L ⊆ U)
    {f g : ChartE → ℝ} (hf : Function.support f ⊆ L) (hg : Function.support g ⊆ L)
    (h : EqOn f g U) : f = g := by
  funext z
  by_cases hz : z ∈ U
  · exact h hz
  · rw [Function.notMem_support.mp (fun hfz => hz (hLU (hf hfz))),
      Function.notMem_support.mp (fun hgz => hz (hLU (hg hgz)))]

private theorem compact_scalar_ibp {f φ : ChartE → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfK : HasCompactSupport f)
    (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ) (v : ChartE) :
    (∫ z, φ z * fderiv ℝ f z v ∂(volume : Measure ChartE)) =
      -(∫ z, fderiv ℝ φ z v * f z ∂(volume : Measure ChartE)) := by
  have hdφ : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf : Continuous (fun z => fderiv ℝ f z v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hdφ.mul hf.continuous).integrable_of_hasCompactSupport hfK.mul_left)
    ((hφ.continuous.mul hdf).integrable_of_hasCompactSupport hφK.mul_right)
    ((hφ.continuous.mul hf.continuous).integrable_of_hasCompactSupport hφK.mul_right)
    (fun z _ => hφ.differentiable (by simp) z) (fun z _ => hf.differentiable (by simp) z)

private def standardAxisSplit : AxisSplit := by
  let H := WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)
  let e := WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2) × ℂ)
  letI : FiniteDimensional ℝ H := e.symm.finiteDimensional
  have hDim : Module.finrank ℝ ChartE = Module.finrank ℝ H := by
    rw [e.finrank_eq]
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  let i := finCongr hDim
  exact (stdOrthonormalBasis ℝ ChartE).repr.trans
    ((stdOrthonormalBasis ℝ H).reindex i.symm).repr.symm

open private hodgeAt_add from
  KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences
open private cutoff_hodgeAt from
  KnotHolonomy.ProofExecution20261113.OriginalScalarBodyCutoffsPreserveTheirActualSelfDualJets

/-- The actual regular graph cutoff has compact weighted readouts extending its
smooth core coordinates with the exact six-coordinate norm identity. -/
theorem the_same_original_scalar_regular_graph_cutoffs_have_their_actual_compact_readouts :
    ExpectedWholeB2331.{u} := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge
    readZero readOne Core graph X hGeom p chart x₀ e₀ sign e' ρ E Z
  let AmbientGraph := WithLp 2 (H₂ × H₃)
  let V := (volume : Measure ChartE)
  obtain ⟨Y₀, hRange, hClosure, hSeq⟩ :=
    OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences.the_same_original_scalar_native_graph_uses_its_actual_smooth_core_sequences S
  have hClosureEq : Y₀.topologicalClosure = X := hClosure
  have hYX : Y₀ ≤ X := by
    rw [← hClosureEq]
    exact Y₀.le_topologicalClosure
  let incl : Y₀ →ₗ[ℝ] X := Submodule.inclusion hYX
  have graph_mem (β : Core) : graph β ∈ Y₀ := by
    change graph β ∈ (Y₀ : Set AmbientGraph)
    rw [hRange]
    exact ⟨β, rfl⟩
  have hCoreSeq (x : X) :
      ∃ y : ℕ → Y₀, Tendsto (fun n => incl (y n)) atTop (𝓝 x) := by
    obtain ⟨β, xₙ, hβ, hLim, _, _⟩ := hSeq x
    let y (n : ℕ) : Y₀ := ⟨graph (β n), graph_mem (β n)⟩
    exact ⟨y, hLim.congr fun n => Subtype.ext (hβ n)⟩
  have hDense : DenseRange incl := by
    intro x
    obtain ⟨y, hy⟩ := hCoreSeq x
    exact mem_closure_of_tendsto hy (Filter.Eventually.of_forall fun n => ⟨y n, rfl⟩)
  obtain ⟨A₀, U, O, ρaff, hU, hCenter, hCompact, hTarget, hW, hO, hpO, hImage,
    hMeas, hCont, hDensity, hLocal⟩ :=
    OriginalScalarRegularChartCoordinatesHaveTheirActualL2Bounds.the_same_original_scalar_regular_chart_coordinates_have_their_actual_l2_bounds S hGeom p
  let z (y : E) := A₀ y + x₀
  let W := z ⁻¹' U
  let point (y : E) := chart.symm (z y)
  let μc := chartMeasure W ρaff
  refine ⟨A₀, U, O, ρaff, hU, hCenter, hCompact, hTarget, hW, hO, hpO, hImage,
    hMeas, hCont, hDensity, ?_⟩
  intro Q hQ hQO L
  obtain ⟨hL, hLW, c, hc, hLocalRows⟩ := hLocal Q hQ hQO
  refine ⟨hL, hLW, ?_⟩
  intro χ Cut hχZero hCutCore
  let Smooth := TrivialTensorChartSmoothness.smoothNativeTensor (n := 4) (M := P) (p := 2) ℝ
  have hZeroSmooth : CovariantSobolev.SmoothTensor ℝ (tensor (0 : F)) := Smooth.zero_mem
  have hTensorAdd (β γ : F) : tensor (β + γ) = tensor β + tensor γ := rfl
  have hTensorSmul (t : ℝ) (β : F) : tensor (t • β) = t • tensor β := rfl
  have hRead0Zero : readZero (0 : F) = 0 := rfl
  have hRead0Add (β γ : F) : readZero (β + γ) = readZero β + readZero γ := rfl
  have hRead0Smul (t : ℝ) (β : F) : readZero (t • β) = t • readZero β := rfl
  have hRead1Zero : readOne (0 : F) = 0 := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    change CovariantSobolev.jetAt ℝ g Dref
      (0 : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ) 2) 1 q
      ![e q i.1,e q i.2.1,e q i.2.2] = 0
    simpa only [zero_smul, zero_mul] using
      tensorJet_smul g (tensor (0 : F)) hZeroSmooth 0 q ![e q i.1,e q i.2.1,e q i.2.2]
  have hRead1Add (β γ : F) (hβ : CovariantSobolev.SmoothTensor ℝ (tensor β))
      (hγ : CovariantSobolev.SmoothTensor ℝ (tensor γ)) :
      readOne (β + γ) = readOne β + readOne γ := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    let v := ![e q i.1,e q i.2.1,e q i.2.2]
    change CovariantSobolev.jetAt ℝ g Dref (tensor (β + γ)) 1 q v =
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q v + CovariantSobolev.jetAt ℝ g Dref (tensor γ) 1 q v
    rw [hTensorAdd]
    exact tensorJet_add g (tensor β) (tensor γ) hβ hγ q v
  have hRead1Smul (t : ℝ) (β : F) (hβ : CovariantSobolev.SmoothTensor ℝ (tensor β)) :
      readOne (t • β) = t • readOne β := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    let v := ![e q i.1,e q i.2.1,e q i.2.2]
    change CovariantSobolev.jetAt ℝ g Dref (tensor (t • β)) 1 q v =
      t * CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q v
    rw [hTensorSmul]
    exact tensorJet_smul g (tensor β) hβ t q v
  let admissible (α : F) : Prop :=
    (∀ q, hodge α q = α q) ∧ CovariantSobolev.SmoothTensor ℝ (tensor α) ∧
    (∀ q : P, q.val ∉ Q → α q = 0) ∧ MemLp (readZero α) 2 μ ∧ MemLp (readOne α) 2 μ
  let A : Submodule ℝ F :=
    { carrier := {α | admissible α}
      zero_mem' := by
        change admissible (0 : F)
        refine ⟨?_, hZeroSmooth, fun _ _ => rfl, ?_, ?_⟩
        · intro q
          change ASDGeometry.hodgeAt G g q (0 : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) = 0
          simpa only [zero_smul] using
            cutoff_hodgeAt G g q 0 (0 : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
        · rw [hRead0Zero]
          exact MemLp.zero
        · rw [hRead1Zero]
          exact MemLp.zero
      add_mem' := by
        intro α β hα hβ
        change admissible α at hα
        change admissible β at hβ
        change admissible (α + β)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro q
          change ASDGeometry.hodgeAt G g q (α q + β q) = α q + β q
          rw [hodgeAt_add G g q]
          exact congrArg₂ (· + ·) (hα.1 q) (hβ.1 q)
        · rw [hTensorAdd]
          exact Smooth.add_mem hα.2.1 hβ.2.1
        · intro q hq
          change α q + β q = 0
          rw [hα.2.2.1 q hq, hβ.2.2.1 q hq, add_zero]
        · rw [hRead0Add]
          exact hα.2.2.2.1.add hβ.2.2.2.1
        · rw [hRead1Add _ _ hα.2.1 hβ.2.1]
          exact hα.2.2.2.2.add hβ.2.2.2.2
      smul_mem' := by
        intro t α hα
        change admissible α at hα
        change admissible (t • α)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro q
          change ASDGeometry.hodgeAt G g q (t • α q) = t • α q
          rw [cutoff_hodgeAt G g q]
          exact congrArg (fun u => t • u) (hα.1 q)
        · rw [hTensorSmul]
          exact Smooth.smul_mem t hα.2.1
        · intro q hq
          change t • α q = 0
          rw [hα.2.2.1 q hq, smul_zero]
        · rw [hRead0Smul]
          exact hα.2.2.2.1.const_smul t
        · rw [hRead1Smul _ _ hα.2.1]
          exact hα.2.2.2.2.const_smul t }
  have hA (α : A) : admissible α.val := α.property
  let r₀ : A →ₗ[ℝ] (P → V₂) :=
    { toFun := fun α => readZero α.val
      map_add' α β := hRead0Add α.val β.val
      map_smul' t α := hRead0Smul t α.val }
  let r₁ : A →ₗ[ℝ] (P → V₃) :=
    { toFun := fun α => readOne α.val
      map_add' α β := hRead1Add α.val β.val (hA α).2.1 (hA β).2.1
      map_smul' t α := hRead1Smul t α.val (hA α).2.1 }
  let p₀ := lpLinear r₀ (fun α => (hA α).2.2.2.1)
  let p₁ := lpLinear r₁ (fun α => (hA α).2.2.2.2)
  let graphLinear : A →ₗ[ℝ] AmbientGraph :=
    (WithLp.linearEquiv 2 ℝ (H₂ × H₃)).symm.toLinearMap.comp (p₀.prod p₁)
  have hCoreData (β : Core) (x : X) (hx : x.val = graph β) :
      ∃ α : A, (∀ q : P, α.val q = χ q.val • β.val q) ∧ graphLinear α = (Cut x).val := by
    obtain ⟨γ, hγ, hγGraph⟩ := hCutCore β x hx
    have hγSupp (q : P) (hq : q.val ∉ Q) : γ.val q = 0 := by
      rw [hγ, hχZero q.val hq, zero_smul]
    let α : A := ⟨γ.val, γ.property.1, γ.property.2.1, hγSupp,
      γ.property.2.2.2.2.1, γ.property.2.2.2.2.2⟩
    refine ⟨α, hγ, ?_⟩
    change graph γ = (Cut x).val
    exact hγGraph.symm
  have hSource (y : Y₀) : ∃ α : A, graphLinear α = (Cut (incl y)).val := by
    have hy : y.val ∈ range graph := hRange ▸ y.property
    obtain ⟨β, hβ⟩ := hy
    obtain ⟨α, _, hα⟩ := hCoreData β (incl y) hβ.symm
    exact ⟨α, hα⟩
  choose source hSourceEq using hSource
  let r : Y₀ →ₗ[ℝ] AmbientGraph := X.subtype.comp (Cut.toLinearMap.comp incl)
  have hr (y : Y₀) : graphLinear (source y) = r y := hSourceEq y

  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let coeff (α : A) (i : Fin 6) (y : ChartE) : ℝ :=
    α.val (point y) ![e' (ASDGeometry.pairFirst i) (point y), e' (ASDGeometry.pairSecond i) (point y)]
  let diff (f : ChartE → ℝ) (k : Fin 4) (y : ChartE) : ℝ := fderiv ℝ f y (b k)
  have hOutput (α : A) :
      ∃ f : Fin 6 → ChartE → ℝ,
        (∀ i, ContDiff ℝ ∞ (f i) ∧ tsupport (f i) ⊆ L ∧ ∀ y ∈ W, f i y = coeff α i y) ∧
        (∀ i k, tsupport (diff (f i) k) ⊆ L) ∧
        ∃ (hf : ∀ i, MemLp (f i) 2 V) (hd : ∀ i k, MemLp (diff (f i) k) 2 V)
          (hw : ∀ i, MemLp (f i) 2 μc),
          (∀ i, ‖(hf i).toLp (f i)‖ + (∑ k : Fin 4, ‖(hd i k).toLp (diff (f i) k)‖) +
              ‖(hw i).toLp (f i)‖ ≤ c * (‖p₀ α‖ + ‖p₁ α‖)) ∧
          ‖p₀ α‖ ^ 2 = ∑ i : Fin 6, ‖(hw i).toLp (f i)‖ ^ 2 :=
    hLocalRows α.val (hA α).2.1 (hA α).1 (hA α).2.2.1 (hA α).2.2.2.1 (hA α).2.2.2.2
  choose f hf hds hfv hdv hfw hBound hEnergy using hOutput
  have hSmooth (α : A) (i : Fin 6) : ContDiff ℝ ∞ (f α i) := (hf α i).1
  have hSupp (α : A) (i : Fin 6) : Function.support (f α i) ⊆ L :=
    subset_closure.trans (hf α i).2.1
  have hValue (α : A) (i : Fin 6) (y : ChartE) (hy : y ∈ W) : f α i y = coeff α i y :=
    (hf α i).2.2 y hy
  have hOutside (α : A) (i : Fin 6) (y : ChartE) (hy : y ∉ L) : f α i y = 0 :=
    Function.notMem_support.mp fun h => hy (hSupp α i h)
  let fLin (i : Fin 6) : A →ₗ[ℝ] (ChartE → ℝ) :=
    { toFun := fun α => f α i
      map_add' α β := by
        change f (α + β) i = f α i + f β i
        apply eq_of_supported_eqOn hLW (hSupp (α + β) i)
        · intro y hy
          by_contra hn
          exact hy (by simp [hOutside α i y hn, hOutside β i y hn])
        · intro y hy
          rw [Pi.add_apply, hValue (α + β) i y hy, hValue α i y hy, hValue β i y hy]
          rfl
      map_smul' t α := by
        change f (t • α) i = t • f α i
        apply eq_of_supported_eqOn hLW (hSupp (t • α) i)
        · intro y hy
          by_contra hn
          exact hy (by simp [hOutside α i y hn])
        · intro y hy
          rw [Pi.smul_apply, hValue (t • α) i y hy, hValue α i y hy]
          rfl }
  let diffLin (i : Fin 6) (k : Fin 4) : A →ₗ[ℝ] (ChartE → ℝ) :=
    { toFun := fun α => diff (f α i) k
      map_add' α β := by
        funext y
        change fderiv ℝ (fLin i (α + β)) y (b k) =
          fderiv ℝ (fLin i α) y (b k) + fderiv ℝ (fLin i β) y (b k)
        rw [map_add]
        change fderiv ℝ (f α i + f β i) y (b k) =
          fderiv ℝ (f α i) y (b k) + fderiv ℝ (f β i) y (b k)
        rw [fderiv_add ((hSmooth α i).differentiable (by simp) y)
          ((hSmooth β i).differentiable (by simp) y), add_apply]
      map_smul' t α := by
        funext y
        change fderiv ℝ (fLin i (t • α)) y (b k) = t • fderiv ℝ (fLin i α) y (b k)
        rw [map_smul]
        change fderiv ℝ (t • f α i) y (b k) = t • fderiv ℝ (f α i) y (b k)
        rw [fderiv_const_smul ((hSmooth α i).differentiable (by simp) y), smul_apply] }
  let fv (i : Fin 6) := lpLinear (fLin i) (fun α => hfv α i)
  let dv (i : Fin 6) (k : Fin 4) := lpLinear (diffLin i k) (fun α => hdv α i k)
  let fw (i : Fin 6) := lpLinear (fLin i) (fun α => hfw α i)
  have hTotal (α : A) (i : Fin 6) :
      ‖fv i α‖ + (∑ k : Fin 4, ‖dv i k α‖) + ‖fw i α‖ ≤ (2 * c) * ‖graphLinear α‖ := by
    have hp₀ : ‖p₀ α‖ ≤ ‖graphLinear α‖ := WithLp.norm_fst_le H₂ (graphLinear α)
    have hp₁ : ‖p₁ α‖ ≤ ‖graphLinear α‖ := WithLp.norm_snd_le H₂ (graphLinear α)
    calc
      _ ≤ c * (‖p₀ α‖ + ‖p₁ α‖) := hBound α i
      _ ≤ c * (‖graphLinear α‖ + ‖graphLinear α‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hp₀ hp₁) hc.le
      _ = (2 * c) * ‖graphLinear α‖ := by ring
  have hFV (i : Fin 6) (α : A) : ‖fv i α‖ ≤ (2 * c) * ‖graphLinear α‖ := by
    have hSum : 0 ≤ ∑ k : Fin 4, ‖dv i k α‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [hTotal α i, hSum, norm_nonneg (fw i α)]
  have hDV (i : Fin 6) (k : Fin 4) (α : A) : ‖dv i k α‖ ≤ (2 * c) * ‖graphLinear α‖ := by
    have hSummand : ‖dv i k α‖ ≤ ∑ j : Fin 4, ‖dv i j α‖ :=
      Finset.single_le_sum (f := fun j => ‖dv i j α‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
    linarith only [hTotal α i, hSummand, norm_nonneg (fv i α), norm_nonneg (fw i α)]
  have hFW (i : Fin 6) (α : A) : ‖fw i α‖ ≤ (2 * c) * ‖graphLinear α‖ := by
    have hSum : 0 ≤ ∑ k : Fin 4, ‖dv i k α‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [hTotal α i, hSum, norm_nonneg (fv i α)]
  let fy (i : Fin 6) := sectionRead graphLinear (fv i) (hFV i) r source hr
  let dy (i : Fin 6) (k : Fin 4) := sectionRead graphLinear (dv i k) (hDV i k) r source hr
  let wy (i : Fin 6) := sectionRead graphLinear (fw i) (hFW i) r source hr
  have hExtendBound {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
      (q : A →ₗ[ℝ] H) (hq : ∀ α, ‖q α‖ ≤ (2 * c) * ‖graphLinear α‖) :
      ∃ C : ℝ, ∀ y : Y₀, ‖sectionRead graphLinear q hq r source hr y‖ ≤ C * ‖incl y‖ := by
    refine ⟨(2 * c) * ‖Cut‖, fun y => ?_⟩
    change ‖q (source y)‖ ≤ ((2 * c) * ‖Cut‖) * ‖incl y‖
    calc
      _ ≤ (2 * c) * ‖graphLinear (source y)‖ := hq _
      _ ≤ (2 * c) * (‖Cut‖ * ‖incl y‖) := by
        rw [hSourceEq]
        exact mul_le_mul_of_nonneg_left (Cut.le_opNorm _) (mul_nonneg (by norm_num) hc.le)
      _ = _ := by ring
  let E0 (i : Fin 6) := (fy i).extendOfNorm incl
  let E1 (i : Fin 6) (k : Fin 4) := (dy i k).extendOfNorm incl
  let J (i : Fin 6) := (wy i).extendOfNorm incl
  have hE0 (i : Fin 6) (y : Y₀) : E0 i (incl y) = fv i (source y) := by
    change (fy i).extendOfNorm incl (incl y) = (fy i) y
    exact LinearMap.extendOfNorm_eq (f := fy i) hDense (hExtendBound (fv i) (hFV i)) y
  have hE1 (i : Fin 6) (k : Fin 4) (y : Y₀) : E1 i k (incl y) = dv i k (source y) := by
    change (dy i k).extendOfNorm incl (incl y) = (dy i k) y
    exact LinearMap.extendOfNorm_eq (f := dy i k) hDense (hExtendBound (dv i k) (hDV i k)) y
  have hJ (i : Fin 6) (y : Y₀) : J i (incl y) = fw i (source y) := by
    change (wy i).extendOfNorm incl (incl y) = (wy i) y
    exact LinearMap.extendOfNorm_eq (f := wy i) hDense (hExtendBound (fw i) (hFW i)) y

  have hb (k : Fin 4) : b k = EuclideanSpace.single k (1 : ℝ) := by
    ext j
    simp [b, EuclideanSpace.basisFun_apply]
  have hChart (i : Fin 6) (split : AxisSplit) :
      IsScalarChartRead X split W L ρaff (J i) ∧ IsCompactOperator (J i : X → Lp ℝ 2 μc) := by
    apply ScalarChartReadsRetainTheirActualWeakLimitsAndCompactness.scalar_chart_reads_retain_their_actual_weak_limits_and_compactness
      (↥X) split W L ρaff (E0 i) (E1 i) (J i) hW hL hLW hMeas hCont
      (fun y hy => (hDensity y hy).2)
    intro x
    obtain ⟨y, hy⟩ := hCoreSeq x
    refine ⟨fun n => incl (y n), hy, fun n => ?_⟩
    let α := source (y n)
    refine ⟨f α i, diff (f α i), hSupp α i, fun k => subset_closure.trans (hds α i k),
      hfv α i, hdv α i, hfw α i, hE0 i (y n), fun k => hE1 i k (y n), hJ i (y n), ?_⟩
    intro k ψ hψ hψK _
    have hfK : HasCompactSupport (f α i) := hL.of_isClosed_subset isClosed_closure (hf α i).2.1
    rw [← hb k]
    exact compact_scalar_ibp (hSmooth α i) hfK hψ hψK (b k)

  have hOriginal (β : Core) (x : X) (hx : x.val = graph β) (i : Fin 6) :
      ∀ᵐ y ∂μc, y ∈ W → J i x y = χ (point y).val *
        β.val (point y) ![e' (ASDGeometry.pairFirst i) (point y), e' (ASDGeometry.pairSecond i) (point y)] := by
    let y : Y₀ := ⟨graph β, graph_mem β⟩
    have hy : incl y = x := Subtype.ext hx.symm
    obtain ⟨α, hForm, hα⟩ := hCoreData β x hx
    have hGraphEq : graphLinear (source y) = graphLinear α :=
      (hSourceEq y).trans ((congrArg (fun u : X => (Cut u).val) hy).trans hα.symm)
    have hReadEq : J i x = fw i α := by
      calc
        _ = J i (incl y) := congrArg (J i) hy.symm
        _ = fw i (source y) := hJ i y
        _ = _ := eq_of_controlled_graph graphLinear (fw i) (hFW i) (a := source y) (b := α) hGraphEq
    rw [hReadEq]
    filter_upwards [(hfw α i).coeFn_toLp] with w hw hwW
    calc
      (fw i α) w = f α i w := hw
      _ = coeff α i w := hValue α i w hwW
      _ = _ := by
        dsimp only [coeff]
        rw [hForm (point w), ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hEnergyDense (y : Y₀) :
      ‖Z (Cut (incl y))‖ ^ 2 = ∑ i : Fin 6, ‖J i (incl y)‖ ^ 2 := by
    have hFst : p₀ (source y) = Z (Cut (incl y)) :=
      congrArg (fun w : AmbientGraph => (WithLp.ofLp w).1) (hSourceEq y)
    rw [← hFst]
    simp only [hJ]
    exact hEnergy (source y)
  have hLeft : Continuous (fun x : X => ‖Z (Cut x)‖ ^ 2) :=
    ((WithLp.continuous_fst 2 H₂ H₃).comp (continuous_subtype_val.comp Cut.continuous)).norm.pow 2
  have hRight : Continuous (fun x : X => ∑ i : Fin 6, ‖J i x‖ ^ 2) :=
    continuous_finsetSum _ fun i _ => (J i).continuous.norm.pow 2
  have hEnergyAll (x : X) : ‖Z (Cut x)‖ ^ 2 = ∑ i : Fin 6, ‖J i x‖ ^ 2 := by
    have hSubset : range incl ⊆ {x : X | ‖Z (Cut x)‖ ^ 2 = ∑ i : Fin 6, ‖J i x‖ ^ 2} := by
      rintro _ ⟨y, rfl⟩
      exact hEnergyDense y
    exact closure_minimal hSubset (isClosed_eq hLeft hRight) (hDense x)
  exact ⟨J, fun i => ⟨fun split => (hChart i split).1, (hChart i standardAxisSplit).2⟩,
    hOriginal, hEnergyAll⟩

end KnotHolonomy.ProofExecution20261113.OriginalScalarRegularGraphCutoffsHaveTheirActualCompactReadouts
