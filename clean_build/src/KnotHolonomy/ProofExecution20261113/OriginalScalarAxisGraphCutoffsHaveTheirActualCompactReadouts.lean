import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences
import KnotHolonomy.ProofExecution20261113.ScalarChartReadsRetainTheirActualWeakLimitsAndCompactness
import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCutoffCoordinatesHaveTheirActualL2Bounds
import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCoordinateNormsControlTheirActualPhysicalRestriction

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

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarAxisGraphCutoffsHaveTheirActualCompactReadouts

universe u

open OriginalScalarHodgeHasItsActualCompactRestriction

set_option linter.unusedVariables false in
def ExpectedWholeB2329 : Prop :=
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
  ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart;
    let U := ASDGeometry.uniformizingSource G ν C;
    let D := ASDAdjoint.OffAxisSource (G := G) ν C;
    let φ := ASDAdjoint.coverPoint ν C;
    let j := ASDAdjoint.coverTangent ν C;
    let coverMap := ASDGeometry.uniformizingMap G ν C;
    let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s);
    let μc := chartMeasure U ρ;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let Z := fun (x : X) => (WithLp.ofLp x.val).1;
    ∃ O : Set M, IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧ O ⊆ C.chart.target ∧
      ∀ (Q : Set M), IsCompact Q → Q ⊆ O →
      let L := U ∩ coverMap ⁻¹' Q;
      IsCompact L ∧ L ⊆ U ∧
      ∀ (χ : M → ℝ) (Cut : X →L[ℝ] X),
        (∀ q : M, q ∉ Q → χ q = 0) →
        ContDiffOn ℝ ∞ (χ ∘ coverMap) U →
        (∀ x : X, ∀ᵐ q ∂μ, q.val ∉ Q → Z (Cut x) q = 0) →
        (∀ (β : Core) (x : X), x.val = graph β →
          ∃ γ : Core, (∀ q : P, γ.val q = χ q.val • β.val q) ∧
            (Cut x).val = graph γ) →
        ∃ (J : Fin 6 → X →L[ℝ] Lp ℝ 2 μc) (c : ℝ),
          0 < c ∧
          (∀ i : Fin 6, (∀ split : AxisSplit, IsScalarChartRead X split U L ρ (J i)) ∧
            IsCompactOperator (J i : X → Lp ℝ 2 μc)) ∧
          (∀ (β : Core) (x : X), x.val = graph β →
            ∀ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
              ContDiffOn ℝ ∞ lift U →
              (∀ z : D, ∀ v : Fin 2 → Model 4,
                lift z.val v = β.val (φ z) (fun i => j z (v i))) →
              (∀ (k : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
                lift (ASDAdjoint.deckCoordinates ν k z)
                  (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v i)) = lift z v) →
              ∀ i : Fin 6, (fun z : Model 4 => J i x z) =ᵐ[μc]
                fun z => χ (coverMap z) * lift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) ∧
          ∀ x : X, ‖Z (Cut x)‖ ≤ c * ∑ i : Fin 6, ‖J i x‖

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

private theorem norm_eq_restrict_of_ae_supported {P E : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] {μ : Measure P} {V : Set P} (hV : MeasurableSet V)
    {f : P → E} (hf : MemLp f 2 μ) (h : ∀ᵐ z ∂μ, z ∉ V → f z = 0) :
    ‖hf.toLp f‖ = (eLpNorm f 2 (μ.restrict V)).toReal := by
  rw [Lp.norm_toLp, ← eLpNorm_indicator_eq_eLpNorm_restrict hV]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [h] with z hz
  by_cases hzV : z ∈ V
  · rw [indicator_of_mem hzV]
  · rw [indicator_of_notMem hzV, hz hzV]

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

/-- The original axis cutoff reads extend along the actual smooth graph closure and
retain the compactness and physical reverse bound of the same chart. -/
theorem the_same_original_scalar_axis_graph_cutoffs_have_their_actual_compact_readouts :
    ExpectedWholeB2329.{u} := by
  classical
  intro K disk ν omega S G M P g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge
    readZero readOne Core graph X hG s C U D φ j coverMap ρ μc b Z
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let V := (volume : Measure ChartE)
  let W := WithLp 2 (H₂ × H₃)
  obtain ⟨Y₀, hRange, hClosure, hSeq⟩ :=
    OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences.the_same_original_scalar_native_graph_uses_its_actual_smooth_core_sequences S
  have hClosureEq : Y₀.topologicalClosure = X := hClosure
  have hYX : Y₀ ≤ X := by
    rw [← hClosureEq]
    exact Y₀.le_topologicalClosure
  let incl : Y₀ →ₗ[ℝ] X := Submodule.inclusion hYX
  have graph_mem (β : Core) : graph β ∈ Y₀ := by
    change graph β ∈ (Y₀ : Set W)
    rw [hRange]
    exact ⟨β, rfl⟩
  have hCoreSeq (x : X) :
      ∃ (β : ℕ → Core) (y : ℕ → Y₀), (∀ n, (y n).val = graph (β n)) ∧
        Tendsto (fun n => incl (y n)) atTop (𝓝 x) := by
    obtain ⟨β, xₙ, hβ, hLim, _, _⟩ := hSeq x
    let y (n : ℕ) : Y₀ := ⟨graph (β n), graph_mem (β n)⟩
    refine ⟨β, y, fun _ => rfl, hLim.congr fun n => ?_⟩
    exact Subtype.ext (hβ n)
  have hDense : DenseRange incl := by
    intro x
    obtain ⟨β, y, _, hy⟩ := hCoreSeq x
    exact mem_closure_of_tendsto hy (Filter.Eventually.of_forall fun n => ⟨y n, rfl⟩)
  obtain ⟨hρSmooth, hρMeas, hρPos⟩ := actual_raw_positive_smooth_physical_cover_density S hG s
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
  obtain ⟨O, hO, hsO, hOTarget, hForward⟩ :=
    OriginalScalarAxisCutoffCoordinatesHaveTheirActualL2Bounds.the_same_original_scalar_axis_cutoff_coordinates_have_their_actual_l2_bounds S hG s
  refine ⟨O, hO, hsO, hOTarget, ?_⟩
  intro Q hQ hQO L
  obtain ⟨hL, hLU, cF, hcF, hRows⟩ := hForward Q hQ hQO
  obtain ⟨cR, hcR, hReverse⟩ :=
    OriginalScalarAxisCoordinateNormsControlTheirActualPhysicalRestriction.the_same_original_scalar_axis_coordinate_norms_control_their_actual_physical_restriction
      S hG s L hL hLU
  refine ⟨hL, hLU, ?_⟩
  intro χ Cut hχzero hχSmooth hCutSupport hCutCore

  let Lift := ChartE → (ChartE [⋀^Fin 2]→L[ℝ] ℝ)
  let cutForm (β : F) : F := fun q => χ q.val • β q
  let reads (β : F) (f : Lift) : Prop :=
    ∀ z : D, ∀ v : Fin 2 → ChartE, f z.val v = β (φ z) (fun i => j z (v i))
  let deck (f : Lift) : Prop :=
    ∀ (k : ℤ) (z : ChartE), z ∈ U → ∀ v : Fin 2 → ChartE,
      f (ASDAdjoint.deckCoordinates ν k z)
        (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v i)) = f z v
  let Smooth := TrivialTensorChartSmoothness.smoothNativeTensor (n := 4) (M := P) (p := 2) ℝ
  have hCutZero : cutForm (0 : F) = 0 := funext fun q => smul_zero (χ q.val)
  have hCutAdd (β γ : F) : cutForm (β + γ) = cutForm β + cutForm γ :=
    funext fun q => smul_add (χ q.val) (β q) (γ q)
  have hCutSmul (c : ℝ) (β : F) : cutForm (c • β) = c • cutForm β :=
    funext fun q => smul_comm (χ q.val) c (β q)
  have hZeroSmooth : CovariantSobolev.SmoothTensor ℝ (tensor (0 : F)) := Smooth.zero_mem
  have hTensorAdd (β γ : F) : tensor (β + γ) = tensor β + tensor γ := rfl
  have hTensorSmul (c : ℝ) (β : F) : tensor (c • β) = c • tensor β := rfl
  have hZeroRead0 : readZero (0 : F) = 0 := rfl
  have hRead0Add (β γ : F) : readZero (β + γ) = readZero β + readZero γ := rfl
  have hRead0Smul (c : ℝ) (β : F) : readZero (c • β) = c • readZero β := rfl
  have hZeroRead1 : readOne (0 : F) = 0 := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    change CovariantSobolev.jetAt ℝ g Dref
      (0 : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ) 2) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2] = 0
    simpa only [zero_smul, zero_mul] using
      tensorJet_smul g (tensor (0 : F)) hZeroSmooth 0 q ![e q i.1,e q i.2.1,e q i.2.2]
  have hRead1Add (β γ : F) (hb : CovariantSobolev.SmoothTensor ℝ (tensor β))
      (hg : CovariantSobolev.SmoothTensor ℝ (tensor γ)) :
      readOne (β + γ) = readOne β + readOne γ := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    let v := ![e q i.1,e q i.2.1,e q i.2.2]
    change CovariantSobolev.jetAt ℝ g Dref (tensor (β + γ)) 1 q v =
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q v + CovariantSobolev.jetAt ℝ g Dref (tensor γ) 1 q v
    rw [hTensorAdd]
    exact tensorJet_add g (tensor β) (tensor γ) hb hg q v
  have hRead1Smul (c : ℝ) (β : F) (hb : CovariantSobolev.SmoothTensor ℝ (tensor β)) :
      readOne (c • β) = c • readOne β := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    let v := ![e q i.1,e q i.2.1,e q i.2.2]
    change CovariantSobolev.jetAt ℝ g Dref (tensor (c • β)) 1 q v =
      c * CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q v
    rw [hTensorSmul]
    exact tensorJet_smul g (tensor β) hb c q v

  let admissible (a : F × Lift) : Prop :=
    ContDiffOn ℝ ∞ a.2 U ∧ reads a.1 a.2 ∧ deck a.2 ∧
    CovariantSobolev.SmoothTensor ℝ (tensor (cutForm a.1)) ∧
    MemLp (readZero (cutForm a.1)) 2 μ ∧ MemLp (readOne (cutForm a.1)) 2 μ
  let A : Submodule ℝ (F × Lift) :=
    { carrier := {a | admissible a}
      zero_mem' := by
        change admissible (0, 0)
        refine ⟨contDiffOn_const, fun _ _ => rfl, fun _ _ _ _ => rfl, ?_, ?_, ?_⟩
        · rw [hCutZero]; exact hZeroSmooth
        · rw [hCutZero, hZeroRead0]; exact MemLp.zero
        · rw [hCutZero, hZeroRead1]; exact MemLp.zero
      add_mem' := by
        intro a a' ha ha'
        change admissible a at ha
        change admissible a' at ha'
        change admissible (a.1 + a'.1, a.2 + a'.2)
        refine ⟨ha.1.add ha'.1, ?_, ?_, ?_, ?_, ?_⟩
        · intro z v; exact congrArg₂ (· + ·) (ha.2.1 z v) (ha'.2.1 z v)
        · intro k z hz v; exact congrArg₂ (· + ·) (ha.2.2.1 k z hz v) (ha'.2.2.1 k z hz v)
        · rw [hCutAdd, hTensorAdd]
          exact Smooth.add_mem ha.2.2.2.1 ha'.2.2.2.1
        · rw [hCutAdd, hRead0Add]
          exact ha.2.2.2.2.1.add ha'.2.2.2.2.1
        · rw [hCutAdd, hRead1Add _ _ ha.2.2.2.1 ha'.2.2.2.1]
          exact ha.2.2.2.2.2.add ha'.2.2.2.2.2
      smul_mem' := by
        intro c a ha
        change admissible a at ha
        change admissible (c • a.1, c • a.2)
        refine ⟨ha.1.const_smul c, ?_, ?_, ?_, ?_, ?_⟩
        · intro z v; exact congrArg (fun t : ℝ => c • t) (ha.2.1 z v)
        · intro k z hz v; exact congrArg (fun t : ℝ => c • t) (ha.2.2.1 k z hz v)
        · rw [hCutSmul, hTensorSmul]
          exact Smooth.smul_mem c ha.2.2.2.1
        · rw [hCutSmul, hRead0Smul]
          exact ha.2.2.2.2.1.const_smul c
        · rw [hCutSmul, hRead1Smul _ _ ha.2.2.2.1]
          exact ha.2.2.2.2.2.const_smul c }
  have hA (a : A) : admissible a.val := a.property
  let r0 : A →ₗ[ℝ] (P → V₂) :=
    { toFun := fun a => readZero (cutForm a.val.1)
      map_add' a a' := by
        change readZero (cutForm (a.val.1 + a'.val.1)) =
          readZero (cutForm a.val.1) + readZero (cutForm a'.val.1)
        rw [hCutAdd, hRead0Add]
      map_smul' c a := by
        change readZero (cutForm (c • a.val.1)) = c • readZero (cutForm a.val.1)
        rw [hCutSmul, hRead0Smul] }
  let r1 : A →ₗ[ℝ] (P → V₃) :=
    { toFun := fun a => readOne (cutForm a.val.1)
      map_add' a a' := by
        change readOne (cutForm (a.val.1 + a'.val.1)) =
          readOne (cutForm a.val.1) + readOne (cutForm a'.val.1)
        rw [hCutAdd, hRead1Add _ _ (hA a).2.2.2.1 (hA a').2.2.2.1]
      map_smul' c a := by
        change readOne (cutForm (c • a.val.1)) = c • readOne (cutForm a.val.1)
        rw [hCutSmul, hRead1Smul _ _ (hA a).2.2.2.1] }
  let p0 := lpLinear r0 (fun a => (hA a).2.2.2.2.1)
  let p1 := lpLinear r1 (fun a => (hA a).2.2.2.2.2)
  let p : A →ₗ[ℝ] W := (WithLp.linearEquiv 2 ℝ (H₂ × H₃)).symm.toLinearMap.comp (p0.prod p1)

  have hCoreData (β : Core) (x : X) (hx : x.val = graph β)
      (ℓ : Lift) (hℓ : ContDiffOn ℝ ∞ ℓ U) (hRead : reads β.val ℓ) (hDeck : deck ℓ) :
      ∃ a : A, a.val.2 = ℓ ∧ p a = (Cut x).val := by
    obtain ⟨γ, hγ, hCutGraph⟩ := hCutCore β x hx
    have hForm : cutForm β.val = γ.val := funext fun q => (hγ q).symm
    let a : A := ⟨(β.val, ℓ), hℓ, hRead, hDeck,
      hForm.symm ▸ γ.property.2.1, hForm.symm ▸ γ.property.2.2.2.2.1,
      hForm.symm ▸ γ.property.2.2.2.2.2⟩
    refine ⟨a, rfl, hCutGraph.symm ▸ ?_⟩
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact toLp_eq_of_eq (hA a).2.2.2.2.1 γ.property.2.2.2.2.1 (congrArg readZero hForm)
    · exact toLp_eq_of_eq (hA a).2.2.2.2.2 γ.property.2.2.2.2.2 (congrArg readOne hForm)
  have hSource (y : Y₀) : ∃ a : A, p a = (Cut (incl y)).val := by
    have hy : y.val ∈ range graph := by rw [← hRange]; exact y.property
    obtain ⟨β, hβ⟩ := hy
    obtain ⟨ℓ, hℓ, hRead, hDeck⟩ := β.property.2.2.2.1 s
    obtain ⟨a, _, ha⟩ := hCoreData β (incl y) hβ.symm ℓ hℓ hRead hDeck
    exact ⟨a, ha⟩
  choose source hSourceEq using hSource
  let r : Y₀ →ₗ[ℝ] W := X.subtype.comp (Cut.toLinearMap.comp incl)
  have hr (y : Y₀) : p (source y) = r y := hSourceEq y

  let coeff (a : A) (i : Fin 6) (z : ChartE) : ℝ :=
    χ (coverMap z) * a.val.2 z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]
  let diff (f : ChartE → ℝ) (k : Fin 4) (z : ChartE) : ℝ := fderiv ℝ f z (b k)
  have hOutput (a : A) (i : Fin 6) :
      ∃ f : ChartE → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ L ∧
        (∀ z ∈ U, f z = coeff a i z) ∧ (∀ k, tsupport (diff f k) ⊆ L) ∧
        ∃ (hf : MemLp f 2 V) (hd : ∀ k, MemLp (diff f k) 2 V) (hw : MemLp f 2 μc),
          ‖hf.toLp f‖ + (∑ k : Fin 4, ‖(hd k).toLp (diff f k)‖) + ‖hw.toLp f‖ ≤
            cF * (‖p0 a‖ + ‖p1 a‖) :=
    hRows a.val.1 χ a.val.2 hχzero hχSmooth (hA a).1 (hA a).2.1 (hA a).2.2.1
      (hA a).2.2.2.1 (hA a).2.2.2.2.1 (hA a).2.2.2.2.2 i
  choose f hf hfs hfU hds hfv hdv hfw hBound using hOutput
  have hSupp (a : A) (i : Fin 6) : Function.support (f a i) ⊆ L :=
    subset_closure.trans (hfs a i)
  have hOutside (a : A) (i : Fin 6) (z : ChartE) (hz : z ∉ L) : f a i z = 0 :=
    Function.notMem_support.mp fun h => hz (hSupp a i h)
  let fLin (i : Fin 6) : A →ₗ[ℝ] (ChartE → ℝ) :=
    { toFun := fun a => f a i
      map_add' a a' := by
        change f (a + a') i = f a i + f a' i
        apply eq_of_supported_eqOn hLU (hSupp (a + a') i)
        · intro z hz
          by_contra hn
          exact hz (by simp [hOutside a i z hn, hOutside a' i z hn])
        · intro z hz
          rw [Pi.add_apply, hfU (a + a') i z hz, hfU a i z hz, hfU a' i z hz]
          change χ (coverMap z) * (a.val.2 z _ + a'.val.2 z _) = _
          exact mul_add _ _ _
      map_smul' c a := by
        change f (c • a) i = c • f a i
        apply eq_of_supported_eqOn hLU (hSupp (c • a) i)
        · intro z hz
          by_contra hn
          exact hz (by simp [hOutside a i z hn])
        · intro z hz
          rw [Pi.smul_apply, hfU (c • a) i z hz, hfU a i z hz]
          change χ (coverMap z) * (c * a.val.2 z _) = c * (χ (coverMap z) * a.val.2 z _)
          ring }
  let diffLin (i : Fin 6) (k : Fin 4) : A →ₗ[ℝ] (ChartE → ℝ) :=
    { toFun := fun a => diff (f a i) k
      map_add' a a' := by
        funext z
        change fderiv ℝ (fLin i (a + a')) z (b k) =
          fderiv ℝ (fLin i a) z (b k) + fderiv ℝ (fLin i a') z (b k)
        rw [map_add]
        change fderiv ℝ (f a i + f a' i) z (b k) =
          fderiv ℝ (f a i) z (b k) + fderiv ℝ (f a' i) z (b k)
        rw [fderiv_add ((hf a i).differentiable (by simp) z)
          ((hf a' i).differentiable (by simp) z), add_apply]
      map_smul' c a := by
        funext z
        change fderiv ℝ (fLin i (c • a)) z (b k) = c • fderiv ℝ (fLin i a) z (b k)
        rw [map_smul]
        change fderiv ℝ (c • f a i) z (b k) = c • fderiv ℝ (f a i) z (b k)
        rw [fderiv_const_smul ((hf a i).differentiable (by simp) z), smul_apply] }
  let fv (i : Fin 6) := lpLinear (fLin i) (fun a => hfv a i)
  let dv (i : Fin 6) (k : Fin 4) := lpLinear (diffLin i k) (fun a => hdv a i k)
  let fw (i : Fin 6) := lpLinear (fLin i) (fun a => hfw a i)
  have hTotal (a : A) (i : Fin 6) :
      ‖fv i a‖ + (∑ k : Fin 4, ‖dv i k a‖) + ‖fw i a‖ ≤ (2 * cF) * ‖p a‖ := by
    have hp0 : ‖p0 a‖ ≤ ‖p a‖ := WithLp.norm_fst_le H₂ (p a)
    have hp1 : ‖p1 a‖ ≤ ‖p a‖ := WithLp.norm_snd_le H₂ (p a)
    calc
      _ ≤ cF * (‖p0 a‖ + ‖p1 a‖) := hBound a i
      _ ≤ cF * (‖p a‖ + ‖p a‖) := mul_le_mul_of_nonneg_left (add_le_add hp0 hp1) hcF.le
      _ = (2 * cF) * ‖p a‖ := by ring
  have hFV (i : Fin 6) (a : A) : ‖fv i a‖ ≤ (2 * cF) * ‖p a‖ := by
    have hSum : 0 ≤ ∑ k : Fin 4, ‖dv i k a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [hTotal a i, hSum, norm_nonneg (fw i a)]
  have hDV (i : Fin 6) (k : Fin 4) (a : A) : ‖dv i k a‖ ≤ (2 * cF) * ‖p a‖ := by
    have hSummand : ‖dv i k a‖ ≤ ∑ j : Fin 4, ‖dv i j a‖ :=
      Finset.single_le_sum (f := fun j => ‖dv i j a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
    linarith only [hTotal a i, hSummand, norm_nonneg (fv i a), norm_nonneg (fw i a)]
  have hFW (i : Fin 6) (a : A) : ‖fw i a‖ ≤ (2 * cF) * ‖p a‖ := by
    have hSum : 0 ≤ ∑ k : Fin 4, ‖dv i k a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [hTotal a i, hSum, norm_nonneg (fv i a)]

  let fy (i : Fin 6) := sectionRead p (fv i) (hFV i) r source hr
  let dy (i : Fin 6) (k : Fin 4) := sectionRead p (dv i k) (hDV i k) r source hr
  let wy (i : Fin 6) := sectionRead p (fw i) (hFW i) r source hr
  have hExtendBound {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
      (q : A →ₗ[ℝ] H) (hq : ∀ a, ‖q a‖ ≤ (2 * cF) * ‖p a‖) :
      ∃ C : ℝ, ∀ y : Y₀, ‖sectionRead p q hq r source hr y‖ ≤ C * ‖incl y‖ := by
    refine ⟨(2 * cF) * ‖Cut‖, fun y => ?_⟩
    change ‖q (source y)‖ ≤ ((2 * cF) * ‖Cut‖) * ‖incl y‖
    calc
      _ ≤ (2 * cF) * ‖p (source y)‖ := hq _
      _ ≤ (2 * cF) * (‖Cut‖ * ‖incl y‖) := by
        rw [hSourceEq]
        exact mul_le_mul_of_nonneg_left (Cut.le_opNorm _) (mul_nonneg (by norm_num) hcF.le)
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
      IsScalarChartRead X split U L ρ (J i) ∧ IsCompactOperator (J i : X → Lp ℝ 2 μc) := by
    apply ScalarChartReadsRetainTheirActualWeakLimitsAndCompactness.scalar_chart_reads_retain_their_actual_weak_limits_and_compactness
      (↥X) split U L ρ (E0 i) (E1 i) (J i) hU hL hLU hρMeas hρSmooth.continuous.continuousOn
        (fun z _ => hρPos z)
    intro x
    obtain ⟨_, y, _, hy⟩ := hCoreSeq x
    refine ⟨fun n => incl (y n), hy, fun n => ?_⟩
    let a := source (y n)
    refine ⟨f a i, diff (f a i), hSupp a i, fun k => subset_closure.trans (hds a i k),
      hfv a i, hdv a i, hfw a i, hE0 i (y n), fun k => hE1 i k (y n), hJ i (y n), ?_⟩
    intro k ψ hψ hψK _
    have hfK : HasCompactSupport (f a i) := hL.of_isClosed_subset isClosed_closure (hfs a i)
    rw [← hb k]
    exact compact_scalar_ibp (hf a i) hfK hψ hψK (b k)

  have hMuU : ∀ᵐ z ∂μc, z ∈ U := by
    change ∀ᵐ z ∂((V.withDensity fun w => ENNReal.ofReal (ρ w)).restrict U), z ∈ U
    exact ae_restrict_mem hU.measurableSet
  have hOriginal (β : Core) (x : X) (hx : x.val = graph β)
      (ℓ : Lift) (hℓ : ContDiffOn ℝ ∞ ℓ U) (hRead : reads β.val ℓ) (hDeck : deck ℓ)
      (i : Fin 6) :
      (fun z : ChartE => J i x z) =ᵐ[μc]
        fun z => χ (coverMap z) * ℓ z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)] := by
    let y : Y₀ := ⟨graph β, graph_mem β⟩
    have hy : incl y = x := Subtype.ext hx.symm
    obtain ⟨a, haLift, ha⟩ := hCoreData β x hx ℓ hℓ hRead hDeck
    have hpSame : p (source y) = p a := (hSourceEq y).trans (congrArg (fun z : X => (Cut z).val) hy |>.trans ha.symm)
    have hReadEq : J i x = fw i a := by
      calc
        J i x = J i (incl y) := congrArg (J i) hy.symm
        _ = fw i (source y) := hJ i y
        _ = fw i a := eq_of_controlled_graph p (fw i) (hFW i) (a := source y) (b := a) hpSame
    rw [hReadEq]
    exact (hfw a i).coeFn_toLp.trans
      (hMuU.mono fun z hz => by simpa only [coeff, haLift] using hfU a i z hz)

  let Vp := {q : P | q.val ∈ C.chart.target}
  have hVp : MeasurableSet Vp := by
    change MeasurableSet[borel P] Vp
    exact MeasurableSpace.measurableSet_generateFrom (s := {v : Set P | IsOpen v})
      (C.chart.open_target.preimage (continuous_subtype_val : Continuous (Subtype.val : P → M)))
  have hReverseDense (y : Y₀) : ‖Z (Cut (incl y))‖ ≤ cR * ∑ i : Fin 6, ‖J i (incl y)‖ := by
    let a := source y
    let cutLift (z : ChartE) := χ (coverMap z) • a.val.2 z
    have hCutLiftRead : reads (cutForm a.val.1) cutLift := by
      intro z v
      change χ (coverMap z.val) • a.val.2 z.val v =
        χ (φ z).val • a.val.1 (φ z) (fun i => j z (v i))
      rw [(hA a).2.1 z v]
      rfl
    have hCutLiftZero (z : ChartE) (hz : z ∈ U) (hzL : z ∉ L) : cutLift z = 0 := by
      have hNotQ : coverMap z ∉ Q := fun h => hzL ⟨hz, h⟩
      change χ (coverMap z) • a.val.2 z = 0
      rw [hχzero _ hNotQ, zero_smul]
    have hFrow (i : Fin 6) : (fun z : ChartE => fw i a z) =ᵐ[μc] fun z =>
        cutLift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)] :=
      (hfw a i).coeFn_toLp.trans (hMuU.mono fun z hz => hfU a i z hz)
    have hBack := (hReverse (cutForm a.val.1) cutLift hCutLiftRead hCutLiftZero).2
      (hA a).2.2.2.2.1 (fun i => fw i a) hFrow
    have hGraphCut : p0 a = Z (Cut (incl y)) :=
      congrArg (fun w : W => (WithLp.ofLp w).1) (hSourceEq y)
    have hSuppAe : ∀ᵐ q ∂μ, q ∉ Vp → readZero (cutForm a.val.1) q = 0 := by
      filter_upwards [(hA a).2.2.2.2.1.coeFn_toLp, hCutSupport (incl y)] with q hRep hZero hq
      exact hRep.symm.trans (by
        change p0 a q = 0
        rw [hGraphCut]
        exact hZero (fun hqQ => hq (hOTarget (hQO hqQ))))
    have hNorm := norm_eq_restrict_of_ae_supported hVp (hA a).2.2.2.2.1 hSuppAe
    change ‖p0 a‖ = (eLpNorm (readZero (cutForm a.val.1)) 2 (μ.restrict Vp)).toReal at hNorm
    rw [hGraphCut] at hNorm
    simpa only [hNorm, hJ] using hBack

  have hLeft : Continuous (fun x : X => ‖Z (Cut x)‖) :=
    ((WithLp.continuous_fst 2 H₂ H₃).comp (continuous_subtype_val.comp Cut.continuous)).norm
  have hRight : Continuous (fun x : X => cR * ∑ i : Fin 6, ‖J i x‖) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => (J i).continuous.norm)
  have hAll (x : X) : ‖Z (Cut x)‖ ≤ cR * ∑ i : Fin 6, ‖J i x‖ := by
    have hSubset : range incl ⊆ {x : X | ‖Z (Cut x)‖ ≤ cR * ∑ i : Fin 6, ‖J i x‖} := by
      rintro _ ⟨y, rfl⟩
      exact hReverseDense y
    exact closure_minimal hSubset (isClosed_le hLeft hRight) (hDense x)
  refine ⟨J, cR, hcR, fun i => ⟨fun split => (hChart i split).1,
    (hChart i standardAxisSplit).2⟩, ?_, hAll⟩
  exact hOriginal

end KnotHolonomy.ProofExecution20261113.OriginalScalarAxisGraphCutoffsHaveTheirActualCompactReadouts

end
