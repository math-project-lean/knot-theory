import KnotHolonomy.ProofExecution20261113.OriginalFourCompactScalarProbesRecoverTheActualSquareIntegrableCovector
import KnotHolonomy.ProofExecution20261113.OriginalTheSameCorrectedPhysicalRowsAreWeakEquationsOnOneEuclideanWindow
import KnotHolonomy.ProofExecution20261113.OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow
import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences
import KnotHolonomy.ProofExecution20261113.AdjointCoordinateDensity

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1000000

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open ASDSectors KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
set_option synthInstance.maxSize 8100

namespace KnotHolonomy.ProofExecution20261113.OriginalTheChosenCorrectionHasItsOwnEuclideanDivergenceWithoutFrameMeasurability

universe u

private def scalarGradient (F : Model 4 → Fin 4 → Model 4)
    (ψ : Model 4 → ℝ) (w : Model 4) : Model 4 :=
  WithLp.toLp 2 (fun k => fderiv ℝ ψ w (F w k))

private def scalarPairing (F : Model 4 → Fin 4 → Model 4)
    (ρ : Model 4 → ℝ) (y : Model 4 → Model 4)
    (ψ : Model 4 → ℝ) (w : Model 4) : ℝ :=
  ρ w * ⟪y w, scalarGradient F ψ w⟫_ℝ

/- Vanishing of the test differential is enough to shrink the integral.
   No extension or differentiation of a measurable representative occurs. -/
private theorem off_support (F : Model 4 → Fin 4 → Model 4)
    (ρ : Model 4 → ℝ) (y : Model 4 → Model 4)
    (ψ : Model 4 → ℝ) (w : Model 4) (hw : w ∉ tsupport ψ) :
    scalarPairing F ρ y ψ w = 0 := by
  have hder : fderiv ℝ ψ w = 0 := fderiv_of_notMem_tsupport ℝ hw
  have hgrad : scalarGradient F ψ w = 0 := by
    apply PiLp.ext
    intro k
    change fderiv ℝ ψ w (F w k) = 0
    rw [hder, _root_.zero_apply]
  unfold scalarPairing
  rw [hgrad, inner_zero_right, mul_zero]

private theorem localize_equation
    {K L : Set (Model 4)} (hK : MeasurableSet K) (hKL : K ⊆ L)
    (F : Model 4 → Fin 4 → Model 4) (ρ : Model 4 → ℝ)
    (y : Model 4 → Model 4) (ψ : Model 4 → ℝ) (hs : tsupport ψ ⊆ K)
    (hi : Integrable (scalarPairing F ρ y ψ) (volume.restrict L))
    (hz : (∫ w in L, scalarPairing F ρ y ψ w) = 0)
    (J : Model 4 → ℝ) (hJ : ∀ w ∈ K, scalarPairing F ρ y ψ w = J w) :
    Integrable J (volume.restrict K) ∧ (∫ w in K, J w) = 0 := by
  let U := scalarPairing F ρ y ψ
  have hEq : U =ᵐ[volume.restrict K] J := by
    filter_upwards [ae_restrict_mem (μ := volume) hK] with w hw
    exact hJ w hw
  have hzero (w : Model 4) (hw : w ∉ K) : U w = 0 :=
    off_support F ρ y ψ w (fun ht => hw (hs ht))
  have hzeroL (w : Model 4) (hw : w ∉ L) : U w = 0 :=
    hzero w (fun hk => hw (hKL hk))
  have hU : Integrable U (volume.restrict K) :=
    hi.mono_measure (Measure.restrict_mono hKL le_rfl)
  refine ⟨hU.congr hEq, ?_⟩
  calc
    (∫ w in K, J w) = ∫ w in K, U w := integral_congr_ae hEq.symm
    _ = ∫ w, U w := setIntegral_eq_integral_of_forall_compl_eq_zero hzero
    _ = ∫ w in L, U w := (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroL).symm
    _ = 0 := hz

/-- For the same selected correction, the actual inverse-transpose
    coordinates are locally square integrable. Their density-weighted
    metric contraction annihilates every compactly supported scalar test
    on the very same closed ball. -/
theorem divergence :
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
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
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
      let F := fun (w : Model 4) (i : Fin 4) => j (c.symm w) (e (c.symm w) i);
      let ρ := fun w => Real.sqrt (ASDGeometry.chartMetricGram G g p w).det;
      let D : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun w i k => (F w k).ofLp i;
      let A := ASDGeometry.chartMetricGram G g p;
      let E := EuclideanSpace.basisFun (Fin 4) ℝ;
      ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
        let K := Metric.closedBall z r;
        K ⊆ c.target ∧
        ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ (∀ w ∈ K, b ≤ ρ w ∧ ρ w ≤ B) ∧
          ∀ (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
            let y' := fun w : Model 4 => y (c.symm w);
            let Y := fun (w : Model 4) (i : Fin 4) => ∑ k : Fin 4, (D w)⁻¹ k i * y' w k;
            (∀ i, MemLp (fun w => Y w i) 2 (volume.restrict K) ∧
              ∀ w ∈ K, (Y w i) ^ 2 ≤ A w i i * ‖y' w‖ ^ 2) ∧
            ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
              let J := fun w => ρ w * (∑ i : Fin 4, ∑ j : Fin 4,
                (A w)⁻¹ i j * Y w j * fderiv ℝ ψ w (E i));
              Integrable J (volume.restrict K) ∧ (∫ w in K, J w) = 0 := by
  classical
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ Forms ε e Dref tensor hodge readZero readOne
    Core graph X derivative Z hFrames traceRead Tests
  obtain ⟨δ, hδ, hlocal⟩ :=
    OriginalTheSameCorrectedPhysicalRowsAreWeakEquationsOnOneEuclideanWindow.the_same_corrected_physical_rows_are_weak_equations_on_one_euclidean_window
      S hS hFrames
  -- The scalar part of the paired tests is independent of the two-form.
  -- The original smooth graph contains zero, hence supplies a valid test.
  obtain ⟨W, hW, _, _⟩ :=
    OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences.the_same_original_scalar_native_graph_uses_its_actual_smooth_core_sequences
      S
  have hRange : (W : Set (WithLp 2 (H₂ × H₃))) = range graph := hW
  have hzero : (0 : WithLp 2 (H₂ × H₃)) ∈ range graph := by
    rw [← hRange]
    exact W.zero_mem
  obtain ⟨β, _⟩ := hzero
  refine ⟨δ, hδ, ?_⟩
  intro p c j F ρ D A E z hz
  obtain ⟨r₀, hr₀, hsource, _, _, _, b, B, hb, hB, hbounds, htests⟩ :=
    hlocal p z hz
  obtain ⟨r₁, hr₁, _, _, _, hpoint⟩ :=
    OriginalOneMetricChartReadsTheSelectedCovectorAndEveryCyclicRow.one_metric_chart_reads_the_selected_covector_and_every_cyclic_row
      S hS hFrames p z hz
  let R := min r₀ r₁
  have hR : 0 < R := lt_min hr₀ hr₁
  let L := Metric.closedBall z R
  let L₀ := Metric.closedBall z r₀
  have hL₀ : L ⊆ L₀ := Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hL₁ : L ⊆ Metric.closedBall z r₁ :=
    Metric.closedBall_subset_closedBall (min_le_right _ _)
  have ht : L ⊆ c.target := hL₀.trans hsource
  have hA (i k : Fin 4) : ContinuousOn (fun w => A w i k) L := by
    have hs : ContinuousOn (fun w => A w i k) c.target :=
      (g.coefficients_smooth p i k).continuousOn
    exact hs.mono ht
  have hρ : ContinuousOn ρ L :=
    (AdjointCoordinateDensity.density_contDiffOn (G := G) g p).continuousOn.mono ht
  have hgram (w : Model 4) (hw : w ∈ L) :
      0 < ρ w ∧ (D w)ᵀ * A w * D w = 1 := by
    obtain ⟨hpos, _, horth, _⟩ := hpoint w (hL₁ hw)
    exact ⟨hpos, horth⟩
  obtain ⟨φ, hφ, hrecover⟩ :=
    OriginalFourCompactScalarProbesRecoverTheActualSquareIntegrableCovector.recoverCovector z R hR
  refine ⟨R / 2, half_pos hR, ?_⟩
  intro K
  have hKL : K ⊆ L := Metric.closedBall_subset_closedBall (half_lt_self hR).le
  have hK₀ : K ⊆ L₀ := hKL.trans hL₀
  refine ⟨hKL.trans ht, b, B, hb, hB, fun w hw => hbounds w (hK₀ hw), ?_⟩
  intro f y hy htest y' Y
  -- Keep the original larger ball for the zero moment, since only the
  -- support of each test justifies the subsequent integral restriction.
  have hrow (ψ : Model 4 → ℝ) (hd : ContDiff ℝ ∞ ψ)
      (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ L) :
      MemLp y' 2 (volume.restrict L) ∧
      Integrable (scalarPairing F ρ y' ψ) (volume.restrict L₀) ∧
      (∫ w in L₀, scalarPairing F ρ y' ψ w) = 0 := by
    obtain ⟨_, hIy, hI, _, _, hvanish, _⟩ :=
      htests ψ hd hc (hs.trans hL₀) β f y hy htest
    exact ⟨hIy.mono_measure (Measure.restrict_mono hL₀ le_rfl), hI, hvanish⟩
  have hprobe (i : Fin 4) :
      MemLp y' 2 (volume.restrict L) ∧
      Integrable (scalarPairing F ρ y' (φ i)) (volume.restrict L) := by
    obtain ⟨hd, hc, hs, _⟩ := hφ i
    obtain ⟨hIy, hI, _⟩ := hrow (φ i) hd hc hs
    exact ⟨hIy, hI.mono_measure (Measure.restrict_mono hL₀ le_rfl)⟩
  constructor
  · exact hrecover F A ρ hA hρ hgram y' (hprobe 0).1 (fun i => (hprobe i).2)
  · intro ψ hd hc hs J
    obtain ⟨_, hI, hvanish⟩ := hrow ψ hd hc (hs.trans hKL)
    have hK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
    refine localize_equation hK hK₀ F ρ y' ψ hs hI hvanish J ?_
    intro w hw
    obtain ⟨_, _, _, hpairing⟩ := hpoint w (hL₁ (hKL hw))
    obtain ⟨_, _, _, _, hpair, _⟩ := hpairing (y' w)
    exact congrArg (fun t : ℝ => ρ w * t) (hpair (fderiv ℝ ψ w))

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
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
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
      let F := fun (w : Model 4) (i : Fin 4) => j (c.symm w) (e (c.symm w) i);
      let ρ := fun w => Real.sqrt (ASDGeometry.chartMetricGram G g p w).det;
      let D : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun w i k => (F w k).ofLp i;
      let A := ASDGeometry.chartMetricGram G g p;
      let E := EuclideanSpace.basisFun (Fin 4) ℝ;
      ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
        let K := Metric.closedBall z r;
        K ⊆ c.target ∧
        ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ (∀ w ∈ K, b ≤ ρ w ∧ ρ w ≤ B) ∧
          ∀ (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
            let y' := fun w : Model 4 => y (c.symm w);
            let Y := fun (w : Model 4) (i : Fin 4) => ∑ k : Fin 4, (D w)⁻¹ k i * y' w k;
            (∀ i, MemLp (fun w => Y w i) 2 (volume.restrict K) ∧
              ∀ w ∈ K, (Y w i) ^ 2 ≤ A w i i * ‖y' w‖ ^ 2) ∧
            ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
              let J := fun w => ρ w * (∑ i : Fin 4, ∑ j : Fin 4,
                (A w)⁻¹ i j * Y w j * fderiv ℝ ψ w (E i));
              Integrable J (volume.restrict K) ∧ (∫ w in K, J w) = 0 := divergence.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheChosenCorrectionHasItsOwnEuclideanDivergenceWithoutFrameMeasurability
