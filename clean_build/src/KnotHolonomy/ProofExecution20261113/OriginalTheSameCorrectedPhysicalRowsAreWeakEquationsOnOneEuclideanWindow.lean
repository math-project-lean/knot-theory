import KnotHolonomy.ProofExecution20261113.OriginalTheSameRegularDensityReturnsBothIntegrablePhysicalMoments
import KnotHolonomy.ProofExecution20261113.OriginalOneWeakPhysicalProbeSeesTheSameSelectedCorrectionInBothRows

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Classical _root_.Topology ContDiff Manifold BigOperators NNReal InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameCorrectedPhysicalRowsAreWeakEquationsOnOneEuclideanWindow

universe u

/- For all three pairings only the test factor is localized.  In
   particular no support or pointwise regularity of the represented
   Hilbert space element is needed to remove the exterior integral. -/
private theorem return_pairing
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (c : PartialEquiv P (Model 4)) (ρ : Model 4 → ℝ)
    {L : Set (Model 4)} (hL : MeasurableSet L)
    (hreturn : ∀ Y : P → ℝ, Integrable Y μ →
      Integrable (fun w => ρ w * Y (c.symm w)) (volume.restrict L) ∧
      (∫ q in c.symm '' L, Y q ∂μ) = ∫ w in L, ρ w * Y (c.symm w))
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y T : P → E) (U : Model 4 → E)
    (hint : Integrable (fun q => ⟪y q, T q⟫_ℝ) μ)
    (hzero : ∀ q, q ∉ c.symm '' L → T q = 0)
    (hon : ∀ w ∈ L, T (c.symm w) = U w) :
    Integrable (fun w => ρ w * ⟪y (c.symm w), U w⟫_ℝ) (volume.restrict L) ∧
      (∫ w in L, ρ w * ⟪y (c.symm w), U w⟫_ℝ) = ∫ q, ⟪y q, T q⟫_ℝ ∂μ := by
  let Y := fun q => ⟪y q, T q⟫_ℝ
  have hout : ∀ q, q ∉ c.symm '' L → Y q = 0 := by
    intro q hq
    unfold Y
    rw [hzero q hq, inner_zero_right]
  obtain ⟨hi, he⟩ := hreturn Y hint
  have ha : (fun w => ρ w * Y (c.symm w)) =ᵐ[volume.restrict L]
      (fun w => ρ w * ⟪y (c.symm w), U w⟫_ℝ) := by
    filter_upwards [ae_restrict_mem (μ := volume) hL] with w hw
    change ρ w * ⟪y (c.symm w), T (c.symm w)⟫_ℝ = _
    rw [hon w hw]
  refine ⟨hi.congr ha, ?_⟩
  calc
    (∫ w in L, ρ w * ⟪y (c.symm w), U w⟫_ℝ) =
        ∫ w in L, ρ w * Y (c.symm w) := integral_congr_ae ha.symm
    _ = ∫ q in c.symm '' L, Y q ∂μ := he.symm
    _ = ∫ q, Y q ∂μ := setIntegral_eq_integral_of_forall_compl_eq_zero hout

/- The scalar and its derivative have the same closed localization.
   Frame values are passed in as vectors at each point, never
   differentiated. -/
private theorem localize_probe
    {P : Type*} (c : PartialEquiv P (Model 4))
    (frame : P → Fin 4 → Model 4) (ψ : Model 4 → ℝ)
    {L : Set (Model 4)} (hLt : L ⊆ c.target) (hs : tsupport ψ ⊆ L) :
    let V := EuclideanSpace ℝ (Fin 4);
    let χ := fun q : P => if q ∈ c.source then ψ (c q) else 0;
    let D := fun q : P => if q ∈ c.source then
      (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ (c q) (frame q i)) : V) else 0;
    let d := fun w : Model 4 =>
      (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ w (frame (c.symm w) i)) : V);
    (∀ q, q ∉ c.symm '' L → χ q = 0 ∧ D q = 0) ∧
      ∀ w ∈ L, χ (c.symm w) = ψ w ∧ D (c.symm w) = d w := by
  intro V χ D d
  constructor
  · intro q hq
    by_cases h : q ∈ c.source
    · have hout : c q ∉ tsupport ψ :=
        fun ht => hq ⟨c q, hs ht, c.left_inv h⟩
      have hval : ψ (c q) = 0 := by
        by_contra hn
        exact hout (subset_tsupport ψ hn)
      have hder : fderiv ℝ ψ (c q) = 0 := fderiv_of_notMem_tsupport ℝ hout
      constructor
      · unfold χ
        rw [ite_eq_left h, hval]
      · unfold D
        rw [ite_eq_left h]
        apply PiLp.ext
        intro i
        change fderiv ℝ ψ (c q) (frame q i) = 0
        rw [hder, _root_.zero_apply]
    · exact ⟨ite_eq_right h, ite_eq_right h⟩
  · intro w hw
    have ht := hLt hw
    have hm := c.map_target ht
    constructor
    · unfold χ
      rw [ite_eq_left hm, c.right_inv ht]
    · unfold D d
      rw [ite_eq_left hm, c.right_inv ht]

/- Expand the corrected test with the two localized factors. The
   off-diagonal slot order (k,i) is kept throughout the contraction. -/
private theorem localize_trace
    {P : Type*} (c : PartialEquiv P (Model 4)) {L : Set (Model 4)}
    (χ : P → ℝ) (D : P → EuclideanSpace ℝ (Fin 4))
    (ψ : Model 4 → ℝ) (d : Model 4 → EuclideanSpace ℝ (Fin 4))
    (T : P → EuclideanSpace ℝ (Fin 4)) (a : P → Fin 4 → Fin 4 → ℝ)
    (hout : ∀ q, q ∉ c.symm '' L → χ q = 0 ∧ D q = 0)
    (hon : ∀ w ∈ L, χ (c.symm w) = ψ w ∧ D (c.symm w) = d w) :
    let V := EuclideanSpace ℝ (Fin 4);
    let R := fun q : P => (WithLp.toLp 2 (fun i : Fin 4 =>
      χ q * T q i - ∑ k : Fin 4, D q k * a q k i) : V);
    let U := fun w : Model 4 => (WithLp.toLp 2 (fun i : Fin 4 =>
      ψ w * T (c.symm w) i - ∑ k : Fin 4, d w k * a (c.symm w) k i) : V);
    (∀ q, q ∉ c.symm '' L → R q = 0) ∧
      ∀ w ∈ L, R (c.symm w) = U w := by
  intro V R U
  constructor
  · intro q hq
    obtain ⟨hχ, hD⟩ := hout q hq
    apply PiLp.ext
    intro i
    change χ q * T q i - ∑ k : Fin 4, D q k * a q k i = 0
    have hDk (k : Fin 4) : D q k = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v k) hD
    simp only [hχ, hDk, zero_mul, Finset.sum_const_zero, sub_zero]
  · intro w hw
    obtain ⟨hχ, hD⟩ := hon w hw
    unfold R U
    rw [hχ, hD]

theorem the_same_corrected_physical_rows_are_weak_equations_on_one_euclidean_window :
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
        ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) lift U ∧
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
      ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
        let L := Metric.closedBall z r;
        let C := c.symm '' L;
        L ⊆ c.target ∧ IsCompact C ∧ C ⊆ c.source ∧ μ C < (⊤ : ENNReal) ∧
        ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ (∀ w ∈ L, b ≤ ρ w ∧ ρ w ≤ B) ∧
          ∀ ψ : Model 4 → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) ψ → HasCompactSupport ψ → tsupport ψ ⊆ L →
            let dψ := fun w : Model 4 =>
              (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ w (F w i)) : V₁);
            ∀ β : Core,
              let Lψ := fun w : Model 4 => (WithLp.toLp 2 (fun i : Fin 4 =>
                ψ w * traceRead β (c.symm w) i - ∑ k : Fin 4,
                  dψ w k * β.val (c.symm w) ![e (c.symm w) k, e (c.symm w) i]) : V₁);
              ∀ (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
                let f' := fun w : Model 4 => f (c.symm w);
                let y' := fun w : Model 4 => y (c.symm w);
                MemLp f' 2 (volume.restrict L) ∧ MemLp y' 2 (volume.restrict L) ∧
                Integrable (fun w => ρ w * ⟪y' w, dψ w⟫_ℝ) (volume.restrict L) ∧
                Integrable (fun w => ρ w * ⟪y' w, Lψ w⟫_ℝ) (volume.restrict L) ∧
                Integrable (fun w => ρ w * ⟪f' w, ψ w • readZero β.val (c.symm w)⟫_ℝ)
                  (volume.restrict L) ∧
                (∫ w in L, ρ w * ⟪y' w, dψ w⟫_ℝ) = 0 ∧
                (∫ w in L, ρ w * ⟪y' w, Lψ w⟫_ℝ) =
                  -(∫ w in L, ρ w * ⟪f' w, ψ w • readZero β.val (c.symm w)⟫_ℝ) := by
  classical
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ Forms ε e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames traceRead Tests
  obtain ⟨δ, hδ, hlocal⟩ :=
    OriginalOneWeakPhysicalProbeSeesTheSameSelectedCorrectionInBothRows.one_weak_physical_probe_sees_the_same_selected_correction_in_both_rows
      S hS hFrames
  refine ⟨δ, hδ, ?_⟩
  intro p c j F ρ z hz
  obtain ⟨r₀, hr₀, _, _, _, _, htests⟩ := hlocal p z hz
  obtain ⟨r₁, hr₁, hKt, _, hCs, hμ, b, B, hb, hB, hbounds, hreturn, hmem⟩ :=
    OriginalTheSameRegularDensityReturnsBothIntegrablePhysicalMoments.the_same_regular_density_returns_both_integrable_physical_moments
      S hS hFrames p z hz
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro L C
  have hL₀ : L ⊆ Metric.closedBall z r₀ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hL₁ : L ⊆ Metric.closedBall z r₁ :=
    Metric.closedBall_subset_closedBall (min_le_right _ _)
  have hLt : L ⊆ c.target := hL₁.trans hKt
  have hLc : IsCompact L := isCompact_closedBall z _
  have hC : IsCompact C :=
    hLc.image_of_continuousOn ((continuousOn_extChartAt_symm (I := 𝓡 4) p).mono hLt)
  have hsub : C ⊆ c.symm '' Metric.closedBall z r₁ := image_mono hL₁
  refine ⟨hLt, hC, hsub.trans hCs, lt_of_le_of_lt (measure_mono hsub) hμ,
    b, B, hb, hB, fun w hw => hbounds w (hL₁ hw), ?_⟩
  intro ψ hd hc hs dψ β Lψ f y hy htest f' y'
  let χ := fun q : P => if q ∈ c.source then ψ (c q) else 0
  let D := fun q : P => if q ∈ c.source then
    (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ (c q) (j q (e q i))) : V₁) else 0
  let R := fun q : P => (WithLp.toLp 2 (fun i : Fin 4 =>
    χ q * traceRead β q i - ∑ k : Fin 4, D q k * β.val q ![e q k, e q i]) : V₁)
  obtain ⟨hiD, heD, hiR, hiZ, heR⟩ := htests ψ hd hc (hs.trans hL₀) β f y hy htest
  have hL := hLc.measurableSet
  have hret := hreturn L hL₁ hL
  obtain ⟨hout, hon⟩ := localize_probe c (fun q i => j q (e q i)) ψ hLt hs
  obtain ⟨houtR, honR⟩ := localize_trace c (L := L) χ D ψ dψ (traceRead β)
    (fun q k i => β.val q ![e q k, e q i]) hout hon
  obtain ⟨hintD, hvalD⟩ := return_pairing μ c ρ hL hret y D dψ hiD
    (fun q hq => (hout q hq).2) (fun w hw => (hon w hw).2)
  obtain ⟨hintR, hvalR⟩ := return_pairing μ c ρ hL hret y R Lψ hiR houtR honR
  obtain ⟨hintZ, hvalZ⟩ := return_pairing μ c ρ hL hret f
    (fun q => χ q • readZero β.val q) (fun w => ψ w • readZero β.val (c.symm w)) hiZ
    (by
      intro q hq
      change χ q • readZero β.val q = 0
      have hχ : χ q = 0 := (hout q hq).1
      rw [hχ, zero_smul])
    (by
      intro w hw
      change χ (c.symm w) • readZero β.val (c.symm w) = _
      have hχ : χ (c.symm w) = ψ w := (hon w hw).1
      rw [hχ])
  have hvol : (volume : Measure (Model 4)).restrict L ≤ volume.restrict (Metric.closedBall z r₁) :=
    Measure.restrict_mono_set volume hL₁
  have hf' : MemLp f' 2 (volume.restrict L) :=
    (hmem V₂ f (Lp.memLp f)).mono_measure hvol
  have hy' : MemLp y' 2 (volume.restrict L) :=
    (hmem V₁ y (Lp.memLp y)).mono_measure hvol
  exact ⟨hf', hy', hintD, hintR, hintZ, hvalD.trans heD,
    hvalR.trans (heR.trans (congrArg Neg.neg hvalZ.symm))⟩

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
        ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) lift U ∧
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
      ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
        let L := Metric.closedBall z r;
        let C := c.symm '' L;
        L ⊆ c.target ∧ IsCompact C ∧ C ⊆ c.source ∧ μ C < (⊤ : ENNReal) ∧
        ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ (∀ w ∈ L, b ≤ ρ w ∧ ρ w ≤ B) ∧
          ∀ ψ : Model 4 → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) ψ → HasCompactSupport ψ → tsupport ψ ⊆ L →
            let dψ := fun w : Model 4 =>
              (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ w (F w i)) : V₁);
            ∀ β : Core,
              let Lψ := fun w : Model 4 => (WithLp.toLp 2 (fun i : Fin 4 =>
                ψ w * traceRead β (c.symm w) i - ∑ k : Fin 4,
                  dψ w k * β.val (c.symm w) ![e (c.symm w) k, e (c.symm w) i]) : V₁);
              ∀ (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
                let f' := fun w : Model 4 => f (c.symm w);
                let y' := fun w : Model 4 => y (c.symm w);
                MemLp f' 2 (volume.restrict L) ∧ MemLp y' 2 (volume.restrict L) ∧
                Integrable (fun w => ρ w * ⟪y' w, dψ w⟫_ℝ) (volume.restrict L) ∧
                Integrable (fun w => ρ w * ⟪y' w, Lψ w⟫_ℝ) (volume.restrict L) ∧
                Integrable (fun w => ρ w * ⟪f' w, ψ w • readZero β.val (c.symm w)⟫_ℝ)
                  (volume.restrict L) ∧
                (∫ w in L, ρ w * ⟪y' w, dψ w⟫_ℝ) = 0 ∧
                (∫ w in L, ρ w * ⟪y' w, Lψ w⟫_ℝ) =
                  -(∫ w in L, ρ w * ⟪f' w, ψ w • readZero β.val (c.symm w)⟫_ℝ) := the_same_corrected_physical_rows_are_weak_equations_on_one_euclidean_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameCorrectedPhysicalRowsAreWeakEquationsOnOneEuclideanWindow
