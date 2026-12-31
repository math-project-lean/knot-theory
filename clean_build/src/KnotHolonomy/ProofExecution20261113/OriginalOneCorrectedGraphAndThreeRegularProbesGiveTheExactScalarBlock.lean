import KnotHolonomy.ProofExecution20261113.OriginalASelectedPhysicalProbeHasItsTwoFrozenIntegralEquations
import KnotHolonomy.ProofExecution20261113.OriginalTheChosenCorrectionHasItsOwnEuclideanDivergenceWithoutFrameMeasurability

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Classical _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCorrectedGraphAndThreeRegularProbesGiveTheExactScalarBlock

universe u

private theorem supportedIntegral {K U : Set (Model 4)} (hKU : K ⊆ U)
    {ψ : Model 4 → ℝ} (hs : tsupport ψ ⊆ K)
    (g : Model 4 → ℝ) (hg : ∀ w, w ∉ tsupport ψ → g w = 0) :
    (∫ w in K, g w) = ∫ w in U, g w := by
  have hK : ∀ w, w ∉ K → g w = 0 :=
    fun w hw => hg w fun h => hw (hs h)
  have hU : ∀ w, w ∉ U → g w = 0 :=
    fun w hw => hg w fun h => hw (hKU (hs h))
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hK).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero hU).symm

-- The coefficients need no regularity here. Both moments vanish outside
-- the test support because the first differential vanishes there as well.
private theorem restrictMoments {K U : Set (Model 4)} (hKU : K ⊆ U)
    (V : Fin 4 → Model 4) (s : ℝ) (Z : Model 4 → Fin 4 → ℝ)
    (H : Model 4 → Fin 4 → Fin 4 → ℝ)
    (Q : Model 4 → Fin 3 → Fin 4 → Fin 4 → ℝ)
    (L : Model 4 → Fin 3 → Fin 4 → ℝ) (h : Model 4 → Fin 3 → ℝ)
    (ψ : Model 4 → ℝ) (hs : tsupport ψ ⊆ K) :
    let J := fun w => ∑ i, Z w i * (∑ j, H w i j * fderiv ℝ ψ w (V j));
    let T := fun (t : Fin 3) w =>
      s * (∑ i, Z w i * (ψ w * L w t i + ∑ j, fderiv ℝ ψ w (V j) * Q w t i j));
    let ν := volume.restrict U;
    let μ := volume.restrict K;
    (Integrable J ν ∧ (∫ w, J w ∂ν) = 0 ∧
      ∀ t, Integrable (T t) ν ∧ Integrable (fun w => ψ w * h w t) ν ∧
        (∫ w, T t w ∂ν) = ∫ w, ψ w * h w t ∂ν) →
    Integrable J μ ∧ (∫ w, J w ∂μ) = 0 ∧
      ∀ t, Integrable (T t) μ ∧ Integrable (fun w => ψ w * h w t) μ ∧
        (∫ w, T t w ∂μ) = ∫ w, ψ w * h w t ∂μ := by
  intro J T ν μ heq
  obtain ⟨hiJ, hzJ, ht⟩ := heq
  have hle : μ ≤ ν := Measure.restrict_mono hKU le_rfl
  have hJ (w : Model 4) (hw : w ∉ tsupport ψ) : J w = 0 := by
    have hd := fderiv_of_notMem_tsupport ℝ hw
    simp [J, hd]
  refine ⟨hiJ.mono_measure hle, (supportedIntegral hKU hs J hJ).trans hzJ, ?_⟩
  intro t
  obtain ⟨hiT, hiR, he⟩ := ht t
  have hT (w : Model 4) (hw : w ∉ tsupport ψ) : T t w = 0 := by
    have hd := fderiv_of_notMem_tsupport ℝ hw
    have hz := image_eq_zero_of_notMem_tsupport hw
    simp [T, hd, hz]
  have hR (w : Model 4) (hw : w ∉ tsupport ψ) : ψ w * h w t = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
  exact ⟨hiT.mono_measure hle, hiR.mono_measure hle,
    (supportedIntegral hKU hs (T t) hT).trans
      (he.trans (supportedIntegral hKU hs (fun w => ψ w * h w t) hR).symm)⟩

-- Keep the two orientation factors and the frozen determinant together
-- while moving the scalar test out of the real inner product.
private theorem signedSource (μ : Measure (Model 4)) (c : ℝ)
    (ρ ψ : Model 4 → ℝ) (f b : Model 4 → EuclideanSpace ℝ (Fin 6))
    (T : Model 4 → ℝ) :
    let m := fun w => ρ w * ⟪f w, ψ w • b w⟫_ℝ;
    let h := fun w => c * (ρ w * ⟪f w, b w⟫_ℝ);
    Integrable m μ →
    (∫ w, T w ∂μ) = c * (∫ w, m w ∂μ) →
    Integrable (fun w => ψ w * h w) μ ∧
      (∫ w, T w ∂μ) = ∫ w, ψ w * h w ∂μ := by
  intro m h hi he
  have hmul : (fun w => ψ w * h w) = (fun w => c * m w) := by
    funext w
    dsimp only [h, m]
    rw [inner_smul_right]
    ring
  rw [hmul]
  exact ⟨hi.const_mul c, he.trans (integral_const_mul c m).symm⟩

private theorem frozenCoordinates (μ : Measure (Model 4))
    (D : Matrix (Fin 4) (Fin 4) ℝ) (Y : Model 4 → Fin 4 → ℝ)
    (hY : ∀ i, MemLp (fun w => Y w i) 2 μ) (i : Fin 4) :
    MemLp (fun w => ∑ k : Fin 4, D k i * Y w k) 2 μ :=
  memLp_finsetSum Finset.univ (f := fun k w => D k i * Y w k)
    fun k _ => (hY k).const_mul (D k i)

theorem one_corrected_graph_and_three_regular_probes_give_the_exact_scalar_block :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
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
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : Forms //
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
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let _Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∃ δ : X →L[ℝ] H₁,
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i))) ∧
    ∀ p : P,
      let c := extChartAt (𝓡 4) p;
      let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
        fun q => mfderiv (𝓡 4) (𝓡 4) c q;
      let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
      let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
        fun V i k => (V k).ofLp i;
      let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z;
      ∀ x ∈ c.target, ∃ r : ℝ, 0 < r ∧
        let K := Metric.closedBall x r;
        K ⊆ c.target ∧ ∃ s₁ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧
          ∀ (β : Fin 3 → Core) (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
            let s₀ := ε (c.symm x);
            let D := mat (F x);
            let f' := fun w : Model 4 => f (c.symm w);
            let y' := fun w : Model 4 => y (c.symm w);
            let Gm := ASDGeometry.chartMetricGram G g p;
            let ν := volume.restrict K;
            let Y := fun (w : Model 4) (i : Fin 4) =>
              ∑ k : Fin 4, (mat (F w))⁻¹ k i * y' w k;
            let Z := fun (w : Model 4) (i : Fin 4) => ∑ k : Fin 4, D k i * Y w k;
            let H := fun (w : Model 4) (i j : Fin 4) =>
              |D.det| * ρ w * (D⁻¹ * (Gm w)⁻¹ * (D⁻¹)ᵀ) j i;
            let B : Fin 3 → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
              fun t w => ((β t).val (c.symm w)).compContinuousLinearMap (E w);
            let a : Fin 4 → Fin 4 := ![1,0,0,0];
            let d : Fin 4 → Fin 4 := ![2,3,1,2];
            let u : Fin 4 → Fin 4 := ![3,2,3,1];
            let Q := fun (w : Model 4) (t : Fin 3) (i j : Fin 4) =>
              (if j = a i then B t w ![F x (d i),F x (u i)] else 0) -
              (if j = d i then B t w ![F x (a i),F x (u i)] else 0) +
              (if j = u i then B t w ![F x (a i),F x (d i)] else 0);
            let L := fun (w : Model 4) (t : Fin 3) (i : Fin 4) =>
              extDeriv (B t) w ![F x (a i),F x (d i),F x (u i)];
            let h := fun (w : Model 4) (t : Fin 3) =>
              -(s₀ * s₁ * D.det) * (ρ w * ⟪f' w, readZero (β t).val (c.symm w)⟫_ℝ);
            let Jtest := fun (φ : Model 4 → ℝ) (w : Model 4) =>
              ∑ i, Z w i * (∑ j, H w i j * fderiv ℝ φ w (F x j));
            let T := fun (t : Fin 3) (φ : Model 4 → ℝ) (w : Model 4) =>
              s₀ * (∑ i, Z w i * (φ w * L w t i + ∑ j, fderiv ℝ φ w (F x j) * Q w t i j));
            MemLp f' 2 ν ∧ MemLp y' 2 ν ∧
            (∀ i, MemLp (fun w => Y w i) 2 ν) ∧ (∀ i, MemLp (fun w => Z w i) 2 ν) ∧
            (∀ t, ContDiffOn ℝ ∞ (B t) c.target) ∧
            (∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
              Integrable (Jtest ψ) ν ∧ (∫ w, Jtest ψ w ∂ν) = 0 ∧
              ∀ t, Integrable (T t ψ) ν ∧ Integrable (fun w => ψ w * h w t) ν ∧
                (∫ w, T t ψ w ∂ν) = ∫ w, ψ w * h w t ∂ν) := by
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ Forms ε e Dref tensor hodge readZero readOne
    Core graph X A _Z hFrames traceRead Tests
  obtain ⟨δ, hδ, hprobe⟩ :=
    OriginalASelectedPhysicalProbeHasItsTwoFrozenIntegralEquations.a_selected_physical_probe_has_its_two_frozen_integral_equations
      S hS hFrames
  obtain ⟨δ', hδ', hcoord⟩ :=
    OriginalTheChosenCorrectionHasItsOwnEuclideanDivergenceWithoutFrameMeasurability.divergence
      S hS hFrames
  -- The two existential witnesses are determined by the same pointwise
  -- contraction of A. Their ranges can therefore be used interchangeably.
  have hsame : δ' = δ := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [hδ' v, hδ v] with q h₁ h₂
    exact PiLp.ext fun i => (h₁ i).trans (h₂ i).symm
  refine ⟨δ, hδ, ?_⟩
  intro p c j F mat ρ E x hx
  obtain ⟨R, hR, hU, s₁, hs₁, hmoment⟩ := hprobe p x hx
  obtain ⟨r, hr, _, _, _, _, _, _, hYwindow⟩ := hcoord p x hx
  refine ⟨min R r, lt_min hR hr, ?_⟩
  intro K
  let U := Metric.closedBall x R
  have hKU : K ⊆ U := Metric.closedBall_subset_closedBall (min_le_left R r)
  have hKr : K ⊆ Metric.closedBall x r :=
    Metric.closedBall_subset_closedBall (min_le_right R r)
  refine ⟨hKU.trans hU, s₁, hs₁, ?_⟩
  intro β f y hy htest s₀ D f' y' Gm νK Y Z H B a d u Q L h Jtest T
  have hyδ : y ∈ range δ' := by
    rw [hsame]
    exact hy
  have hY (i : Fin 4) : MemLp (fun w => Y w i) 2 νK :=
    ((hYwindow f y hyδ htest).1 i).1.mono_measure (Measure.restrict_mono hKr le_rfl)
  have hZ (i : Fin 4) : MemLp (fun w => Z w i) 2 νK :=
    frozenCoordinates νK D Y hY i
  -- The zero test has empty support and supplies the regularity data
  -- before the test function in the conclusion has been chosen.
  have hzero : tsupport (fun _ : Model 4 => (0 : ℝ)) ⊆ U := by
    change tsupport (0 : Model 4 → ℝ) ⊆ _
    rw [tsupport_zero]
    exact empty_subset _
  have hbase := hmoment (fun _ => (0 : ℝ)) contDiff_const HasCompactSupport.zero hzero
  have hB (t : Fin 3) : ContDiffOn ℝ ∞ (B t) c.target :=
    (hbase (β t) f y hy htest).2.2.1
  obtain ⟨hf, hy', _⟩ := hbase (β 0) f y hy htest
  have hle : νK ≤ volume.restrict U := Measure.restrict_mono hKU le_rfl
  refine ⟨hf.mono_measure hle, hy'.mono_measure hle, hY, hZ, hB, ?_⟩
  intro ψ hd hc hs
  have hrow := hmoment ψ hd hc (hs.trans hKU)
  refine restrictMoments hKU (F x) s₀ Z H Q L h ψ hs ?_
  obtain ⟨_, _, _, _, hiJ, hzJ, _⟩ := hrow (β 0) f y hy htest
  refine ⟨hiJ, hzJ, ?_⟩
  intro t
  obtain ⟨_, _, _, him, _, _, hiT, heT⟩ := hrow (β t) f y hy htest
  exact ⟨hiT, signedSource (volume.restrict U) (-(s₀ * s₁ * D.det))
    ρ ψ f' (fun w => readZero (β t).val (c.symm w)) (T t ψ) him heT⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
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
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : Forms //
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
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let _Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∃ δ : X →L[ℝ] H₁,
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i))) ∧
    ∀ p : P,
      let c := extChartAt (𝓡 4) p;
      let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
        fun q => mfderiv (𝓡 4) (𝓡 4) c q;
      let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
      let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
        fun V i k => (V k).ofLp i;
      let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z;
      ∀ x ∈ c.target, ∃ r : ℝ, 0 < r ∧
        let K := Metric.closedBall x r;
        K ⊆ c.target ∧ ∃ s₁ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧
          ∀ (β : Fin 3 → Core) (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
            let s₀ := ε (c.symm x);
            let D := mat (F x);
            let f' := fun w : Model 4 => f (c.symm w);
            let y' := fun w : Model 4 => y (c.symm w);
            let Gm := ASDGeometry.chartMetricGram G g p;
            let ν := volume.restrict K;
            let Y := fun (w : Model 4) (i : Fin 4) =>
              ∑ k : Fin 4, (mat (F w))⁻¹ k i * y' w k;
            let Z := fun (w : Model 4) (i : Fin 4) => ∑ k : Fin 4, D k i * Y w k;
            let H := fun (w : Model 4) (i j : Fin 4) =>
              |D.det| * ρ w * (D⁻¹ * (Gm w)⁻¹ * (D⁻¹)ᵀ) j i;
            let B : Fin 3 → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
              fun t w => ((β t).val (c.symm w)).compContinuousLinearMap (E w);
            let a : Fin 4 → Fin 4 := ![1,0,0,0];
            let d : Fin 4 → Fin 4 := ![2,3,1,2];
            let u : Fin 4 → Fin 4 := ![3,2,3,1];
            let Q := fun (w : Model 4) (t : Fin 3) (i j : Fin 4) =>
              (if j = a i then B t w ![F x (d i),F x (u i)] else 0) -
              (if j = d i then B t w ![F x (a i),F x (u i)] else 0) +
              (if j = u i then B t w ![F x (a i),F x (d i)] else 0);
            let L := fun (w : Model 4) (t : Fin 3) (i : Fin 4) =>
              extDeriv (B t) w ![F x (a i),F x (d i),F x (u i)];
            let h := fun (w : Model 4) (t : Fin 3) =>
              -(s₀ * s₁ * D.det) * (ρ w * ⟪f' w, readZero (β t).val (c.symm w)⟫_ℝ);
            let Jtest := fun (φ : Model 4 → ℝ) (w : Model 4) =>
              ∑ i, Z w i * (∑ j, H w i j * fderiv ℝ φ w (F x j));
            let T := fun (t : Fin 3) (φ : Model 4 → ℝ) (w : Model 4) =>
              s₀ * (∑ i, Z w i * (φ w * L w t i + ∑ j, fderiv ℝ φ w (F x j) * Q w t i j));
            MemLp f' 2 ν ∧ MemLp y' 2 ν ∧
            (∀ i, MemLp (fun w => Y w i) 2 ν) ∧ (∀ i, MemLp (fun w => Z w i) 2 ν) ∧
            (∀ t, ContDiffOn ℝ ∞ (B t) c.target) ∧
            (∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
              Integrable (Jtest ψ) ν ∧ (∫ w, Jtest ψ w ∂ν) = 0 ∧
              ∀ t, Integrable (T t ψ) ν ∧ Integrable (fun w => ψ w * h w t) ν ∧
                (∫ w, T t ψ w ∂ν) = ∫ w, ψ w * h w t ∂ν) := one_corrected_graph_and_three_regular_probes_give_the_exact_scalar_block.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCorrectedGraphAndThreeRegularProbesGiveTheExactScalarBlock
