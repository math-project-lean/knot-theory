import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarActualCoverHodgeSurvivesItsWeakGraphLimit

universe u


/-- The signed row of the original cover Hodge operator in the six retained slots. -/
def actualCoverStar (σ : Model 4 → ℝ)
    (gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (a : Fin 6 → Model 4 → ℝ) (i : Fin 6) (z : Model 4) : ℝ :=
  σ z * ∑ j : Fin 6,
    FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (gram z) i j * a j z

private theorem six_lp_reads_share_an_ae_subsequence
    {V : Measure (Model 4)}
    (g : ℕ → Fin 6 → Lp ℝ 2 V) (a : Fin 6 → Lp ℝ 2 V)
    (h : ∀ i, Tendsto (fun n => g n i) atTop (𝓝 (a i))) :
    ∃ t : ℕ → ℕ, StrictMono t ∧
      ∀ᵐ z ∂V, ∀ i : Fin 6, Tendsto (fun n => g (t n) i z) atTop (𝓝 (a i z)) := by
  classical
  have hex (s : Finset (Fin 6)) :
      ∃ t : ℕ → ℕ, StrictMono t ∧
        ∀ᵐ z ∂V, ∀ i ∈ s, Tendsto (fun n => g (t n) i z) atTop (𝓝 (a i z)) := by
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨id, strictMono_id, ae_of_all _ (fun _ _ hi => (Finset.notMem_empty _ hi).elim)⟩
    | @insert i s _hi hs =>
        obtain ⟨t, ht, hOld⟩ := hs
        obtain ⟨v, hv, hNew⟩ :=
          (tendstoInMeasure_of_tendsto_Lp ((h i).comp ht.tendsto_atTop)).exists_seq_tendsto_ae
        refine ⟨t ∘ v, ht.comp hv, ?_⟩
        filter_upwards [hOld, hNew] with z hO hN
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hN
        · exact (hO k hk).comp hv.tendsto_atTop
  obtain ⟨t, ht, ha⟩ := hex Finset.univ
  refine ⟨t, ht, ?_⟩
  filter_upwards [ha] with z hz
  exact fun i => hz i (Finset.mem_univ i)

private theorem supported_reads_are_fixed_in_the_same_lp_limit
    {V : Measure (Model 4)} {L : Set (Model 4)}
    (σ : Model 4 → ℝ) (gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (g : ℕ → Fin 6 → Lp ℝ 2 V) (a : Fin 6 → Lp ℝ 2 V)
    (f : ℕ → Fin 6 → Model 4 → ℝ)
    (ha : ∀ i, Tendsto (fun n => g n i) atTop (𝓝 (a i)))
    (hf : ∀ n i, tsupport (f n i) ⊆ L)
    (hread : ∀ n i, (fun z => g n i z) =ᵐ[V] f n i)
    (hstar : ∀ n z i, f n i z = actualCoverStar σ gram (f n) i z) :
    (∀ᵐ z ∂V, ∀ i : Fin 6, z ∉ L → a i z = 0) ∧
      (∀ᵐ z ∂V, ∀ i : Fin 6,
        a i z = actualCoverStar σ gram (fun j w => a j w) i z) := by
  obtain ⟨t, _, ht⟩ := six_lp_reads_share_an_ae_subsequence g a ha
  have hReadAll : ∀ᵐ z ∂V, ∀ (n : ℕ) (i : Fin 6), g n i z = f n i z :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr (hread n)
  have hPoint : ∀ᵐ z ∂V,
      (∀ i : Fin 6, z ∉ L → a i z = 0) ∧
      (∀ i : Fin 6, a i z = actualCoverStar σ gram (fun j w => a j w) i z) := by
    filter_upwards [ht, hReadAll] with z hz hr
    have hl (i : Fin 6) : Tendsto (fun n => f (t n) i z) atTop (𝓝 (a i z)) :=
      (hz i).congr (fun n => hr (t n) i)
    refine ⟨?_, ?_⟩
    · intro i hL
      have hZero (n : ℕ) : f (t n) i z = 0 :=
        Function.notMem_support.mp (fun hx => hL (hf (t n) i (subset_closure hx)))
      exact tendsto_nhds_unique (hl i)
        (tendsto_const_nhds.congr (fun n => (hZero n).symm))
    · intro i
      have hSum : Tendsto
          (fun n => ∑ j : Fin 6,
            FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (gram z) i j * f (t n) j z)
          atTop (𝓝 (∑ j : Fin 6,
            FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (gram z) i j * a j z)) := by
        exact tendsto_finsetSum _ (fun j _ => (hl j).const_mul _)
      exact tendsto_nhds_unique (hl i)
        ((hSum.const_mul (σ z)).congr (fun n => (hstar (t n) z i).symm))
  exact ⟨hPoint.mono (fun _ h => h.1), hPoint.mono (fun _ h => h.2)⟩

def ExpectedWholeB4435M : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let g := S.metricData.metric;
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let V := (volume : Measure (Model 4));
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart;
    let U := ASDGeometry.uniformizingSource G ν C;
    let D := ASDAdjoint.OffAxisSource (G := G) ν C;
    let φ := ASDAdjoint.coverPoint ν C;
    let j := ASDAdjoint.coverTangent ν C;
    let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
    let gram := CovariantSobolev.metricGram gc;
    ∃ σ : Model 4 → ℝ,
      ContDiffOn ℝ ∞ σ U ∧
      (∀ z ∈ U, σ z = 1 ∨ σ z = -1) ∧
      (∀ z : D, σ z.val =
        if 0 < ASDGeometry.orientationForm G (φ z) (fun i => j z (b i))
          then (1 : ℝ) else -1) ∧
      (∀ z : Model 4, (gram z).PosDef) ∧
      ∀ (L : Set (Model 4)), L ⊆ U →
        ∀ (β : ℕ → F) (aₙ : ℕ → Fin 6 → Lp ℝ 2 V) (a : Fin 6 → Lp ℝ 2 V)
          (f : ℕ → Fin 6 → Model 4 → ℝ),
          (∀ n q, ASDGeometry.hodgeAt G g q (β n q) = β n q) →
          (∀ n, ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
            ContDiffOn ℝ ∞ lift U ∧
            (∀ z : D, ∀ v : Fin 2 → Model 4,
              lift z.val v = β n (φ z) (fun i => j z (v i))) ∧
            ∀ i : Fin 6, EqOn (f n i)
              (fun z => lift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) U) →
          (∀ n i, tsupport (f n i) ⊆ L) →
          (∀ n i, (fun z => aₙ n i z) =ᵐ[V] f n i) →
          (∀ i, Tendsto (fun n => aₙ n i) atTop (𝓝 (a i))) →
          (∀ (n : ℕ) (z : Model 4) (i : Fin 6),
            f n i z = σ z * ∑ k : Fin 6,
              FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (gram z) i k * f n k z) ∧
          (∀ᵐ z ∂V, ∀ i : Fin 6, z ∉ L → a i z = 0) ∧
          ∀ᵐ z ∂V, ∀ i : Fin 6,
            a i z = σ z * ∑ k : Fin 6,
              FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (gram z) i k * a k z

/-- The actual smooth chart Hodge equation closes in the original six scalar L² inputs. -/
theorem the_same_original_scalar_cover_hodge_survives_its_weak_graph_limit :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let g := S.metricData.metric;
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let V := (volume : Measure (Model 4));
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart;
    let U := ASDGeometry.uniformizingSource G ν C;
    let D := ASDAdjoint.OffAxisSource (G := G) ν C;
    let φ := ASDAdjoint.coverPoint ν C;
    let j := ASDAdjoint.coverTangent ν C;
    let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s);
    let gram := CovariantSobolev.metricGram gc;
    ∃ σ : Model 4 → ℝ,
      ContDiffOn ℝ ∞ σ U ∧
      (∀ z ∈ U, σ z = 1 ∨ σ z = -1) ∧
      (∀ z : D, σ z.val =
        if 0 < ASDGeometry.orientationForm G (φ z) (fun i => j z (b i))
          then (1 : ℝ) else -1) ∧
      (∀ z : Model 4, (gram z).PosDef) ∧
      ∀ (L : Set (Model 4)), L ⊆ U →
        ∀ (β : ℕ → F) (aₙ : ℕ → Fin 6 → Lp ℝ 2 V) (a : Fin 6 → Lp ℝ 2 V)
          (f : ℕ → Fin 6 → Model 4 → ℝ),
          (∀ n q, ASDGeometry.hodgeAt G g q (β n q) = β n q) →
          (∀ n, ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
            ContDiffOn ℝ ∞ lift U ∧
            (∀ z : D, ∀ v : Fin 2 → Model 4,
              lift z.val v = β n (φ z) (fun i => j z (v i))) ∧
            ∀ i : Fin 6, EqOn (f n i)
              (fun z => lift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) U) →
          (∀ n i, tsupport (f n i) ⊆ L) →
          (∀ n i, (fun z => aₙ n i z) =ᵐ[V] f n i) →
          (∀ i, Tendsto (fun n => aₙ n i) atTop (𝓝 (a i))) →
          (∀ (n : ℕ) (z : Model 4) (i : Fin 6),
            f n i z = σ z * ∑ k : Fin 6,
              FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (gram z) i k * f n k z) ∧
          (∀ᵐ z ∂V, ∀ i : Fin 6, z ∉ L → a i z = 0) ∧
          ∀ᵐ z ∂V, ∀ i : Fin 6,
            a i z = σ z * ∑ k : Fin 6,
              FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (gram z) i k * a k z := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g b V F hG s C U D φ j gc gram
  obtain ⟨_, _, _, _, _, _, σ, hσ, hSign, hOrient, hStar⟩ :=
    OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality.the_original_scalar_axis_tests_keep_their_actual_cover_self_duality
      S hG s
  refine ⟨σ, hσ, hSign, hOrient, fun z => CFCMetricReadout.metricGram_posDef gc z, ?_⟩
  intro L hLU β aₙ a f hSelf hLifts hSupport hRead hLimit
  have hFixed (n : ℕ) (z : Model 4) (i : Fin 6) :
      f n i z = actualCoverStar σ gram (f n) i z := by
    by_cases hz : z ∈ U
    · obtain ⟨lift, hSmooth, hLift, hCoord⟩ := hLifts n
      have hNative := hStar (β n) lift hSmooth hLift (hSelf n) z hz i
      have hRep (k : Fin 6) :
          f n k z = lift z ![b (ASDGeometry.pairFirst k), b (ASDGeometry.pairSecond k)] :=
        hCoord k hz
      calc
        f n i z = lift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)] := hRep i
        _ = σ z * ∑ k : Fin 6,
            FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (gram z) i k *
              lift z ![b (ASDGeometry.pairFirst k), b (ASDGeometry.pairSecond k)] := by
          simpa only [b, gram, gc] using hNative
        _ = actualCoverStar σ gram (f n) i z := by
          unfold actualCoverStar
          apply congrArg (fun t : ℝ => σ z * t)
          apply Finset.sum_congr rfl
          intro k _
          exact congrArg
            (fun t : ℝ =>
              FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (gram z) i k * t)
            (hRep k).symm
    · have hZero (k : Fin 6) : f n k z = 0 :=
        Function.notMem_support.mp
          (fun h => hz (hLU (hSupport n k (subset_closure h))))
      simp only [actualCoverStar, hZero, mul_zero, Finset.sum_const_zero]
  exact ⟨hFixed, supported_reads_are_fixed_in_the_same_lp_limit σ gram aₙ a f
    hLimit hSupport hRead hFixed⟩

end KnotHolonomy.ProofExecution20261113.OriginalScalarActualCoverHodgeSurvivesItsWeakGraphLimit
