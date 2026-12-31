import KnotHolonomy.ProofExecution20261113.OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
import KnotHolonomy.ProofExecution20261113.OriginalCompactCoreRestrictionsYieldOneOrderedCocycleOnEveryEdge

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
private abbrev relativeOperatorSpace : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] relativeOperatorSpace
open OriginalCountablePhysicalChangesHaveOneActualUnitaryAndOrderedLimit
open OriginalSimultaneousGaugeWindowsRetainTheTripleProductOnEveryCommonOpenPart
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1300000
set_option maxHeartbeats 38000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open scoped Classical
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore OriginalCompactCoreRestrictionsYieldOneOrderedCocycleOnEveryEdge

namespace KnotHolonomy.ProofExecution20261113.OriginalActualChartLiftsHaveOneLimitAndAllTransportedTripleProducts

universe u v w

theorem the_actual_physical_charts_force_the_simultaneous_cocycle_on_every_countable_family_of_buffered_edges :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let readFrame := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    S.GeometryConditions →
    ∀ {I₁ : Type v} [Countable I₁] {J₀ : Type w} (ζ : J₀ → I)
      (x : ℕ → S.Configuration) (R₀ : J₀ → ℝ) (A : J₀ → ℕ → Fin 4 → E4 → V)
      (M : J₀ → E4 ≃L[ℝ] E4) (t : J₀ → ℝ) (α : J₀ → E4 ≃ₜ E4),
      let base := fun i => ctr (ζ i)
      let Ω := fun i => Metric.ball (base i) (R₀ i)
      let B₂ := Metric.ball (0 : E4) (1 / 8 : ℝ)
      let obs := fun i (γ : ASDAdjoint.Section E) z => readFrame (ζ i) γ (α i z)
      let A₁ := fun i (n : ℕ) (j : Fin 4) z =>
        t i • ∑ k : Fin 4, (M i (S4StereographicMetric.basis j)).ofLp k • A i n k (α i z)
      (∀ i, SameOriginalChartRows S x (ζ i) (R₀ i) (A i) ∧ 0 < t i ∧
        (∀ z, α i z = M i ((M i).symm (base i) + t i • z)) ∧ α i '' ClosedBall ⊆ Ω i) →
      ∀ (src dst : I₁ → J₀)
    (F : I₁ → OpenPartialHomeomorph E4 E4) (O K : I₁ → Set E4)
    (τ : I₁ → E4 → V ≃ₗᵢ[ℝ] V) (b₀ : I₁ → Fin 4 → E4 → V)
    (a₁ : J₀ → ℕ → Fin 4 → E4 → V) (U₁ : J₀ → ℕ → E4 → SU2) (G₁ : J₀ → ℕ → GaugeSecondJet)
    (φ : ℕ → ℕ),
    let B₁ := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
    let U := fun i => U₁ (src i) ∘ φ
    let U' := fun i => U₁ (dst i) ∘ φ
    let a := fun i => a₁ (src i) ∘ φ
    let b := fun i => a₁ (dst i) ∘ φ
    let J := fun i => closure (O i)
    let D := fun i => F i '' J i
    let ν := fun i => (volume : Measure E4).restrict (O i)
    let P := fun i (k j : Fin 4) (x : E4) =>
      (fderiv ℝ (fun z => F i z) x (S4StereographicMetric.basis k)).ofLp j
    let y := fun i (n : ℕ) (k : Fin 4) (x : E4) =>
      τ i x (∑ j : Fin 4, P i k j x • b i n j (F i x)) + b₀ i k x
    let L₀ := fun i x => (τ i x).toContinuousLinearEquiv.toContinuousLinearMap
    let e := S4StereographicMetric.basis
    let gauge := fun (g : GaugeSecondJet) (z : E4 → SU2) (f w : Fin 4 → E4 → V) =>
      weakMatrixSecond g ∧ ((fun x => g.1 x) =ᵐ[μ] fun x => (z x : Matrix2)) ∧
        ∀ᵐ x ∂μ, ∀ j, g.2.1 j x =
          (z x : Matrix2) * matrixRead (f j x) - matrixRead (w j x) * (z x : Matrix2)
    (∀ i x, x ∈ O i → ∀ γ, obs (src i) γ x = τ i x (obs (dst i) γ (F i x))) →
    StrictMono φ →
    (∀ i, ContDiffOn ℝ ∞ (F i) (F i).source ∧
      ContDiffOn ℝ ∞ (F i).symm (F i).target ∧ IsOpen (O i) ∧
      J i ⊆ B₂ ∩ (F i).source ∧ D i ⊆ B₂ ∧ ContDiffOn ℝ ∞ (L₀ i) (F i).source ∧
      (∀ k, ContDiffOn ℝ ∞ (b₀ i k) (F i).source) ∧ IsCompact (K i)) →
    (∀ i, ∀ᵐ x ∂ν i, ∃ M : Matrix2, star M * M = 1 ∧ M * star M = 1 ∧
      ∀ v : V, matrixRead (τ i x v) = M * matrixRead v * star M) →
    (∀ i, ∀ᵐ x ∂ν i, ∀ k v, (fderiv ℝ (L₀ i) x (e k)) v = bracket (τ i x v) (b₀ i k x)) →
    (∀ i n, ∀ᵐ x ∂ν i, ∀ k, A₁ (src i) n k x =
      τ i x (∑ j : Fin 4, P i k j x • A₁ (dst i) n j (F i x)) + b₀ i k x) →
    (∀ l n, gauge (G₁ l n) (U₁ l n) (A₁ l n) (a₁ l n)) →
    (∀ (l : J₀) (Z : Set E4), Z ⊆ B₁ →
      ∃ (f : ℕ → Fin 4 → (↥Z →ᵇ V)) (g : Fin 4 → (↥Z →ᵇ V)),
        (∀ n j, ∀ᵐ x ∂(volume : Measure E4).restrict Z,
          ∀ hx : x ∈ Z, f n j ⟨x,hx⟩ = a₁ l (φ n) j x) ∧
        ∀ j, Tendsto (fun n => f n j) atTop (𝓝 (g j))) →
    ∀ (hKO : ∀ i, K i ⊆ O i),
      ∃ (u : ∀ i, ℕ → Fin 4 → (↥(J i) →ᵇ V)) (v : ∀ i, ℕ → Fin 4 → (↥(D i) →ᵇ V))
      (p : ∀ i, Fin 4 → (↥(J i) →ᵇ V)) (q : ∀ i, Fin 4 → (↥(D i) →ᵇ V)),
      let X := fun i (x : ↥(K i)) => (⟨x.1, subset_closure (hKO i x.property)⟩ : ↥(J i))
      let Z := fun i (x : ↥(K i)) =>
        (⟨F i x, Set.mem_image_of_mem (F i) (X i x).property⟩ : ↥(D i))
      (∀ i n k, ∀ᵐ x ∂(volume : Measure E4).restrict (J i),
        ∀ hx : x ∈ J i, u i n k ⟨x,hx⟩ = a i n k x) ∧
      (∀ i n j, ∀ᵐ x ∂(volume : Measure E4).restrict (D i),
        ∀ hx : x ∈ D i, v i n j ⟨x,hx⟩ = b i n j x) ∧
      (∀ i k, Tendsto (fun n => u i n k) atTop (𝓝 (p i k))) ∧
      (∀ i j, Tendsto (fun n => v i n j) atTop (𝓝 (q i j))) ∧
      ∃ (T : I₁ → E4 → Matrix2 →L[ℝ] Matrix2) (Ψ : I₁ → E4 → SU2 → SU2),
        let h := fun i n => overlapGaugeValue (U i n) (fun x => Ψ i x (U' i n (F i x)))
        let R := fun i n => overlapRelativeRow (h i n) (a i n) (y i n)
        (∀ i, ContDiffOn ℝ ∞ (T i) (F i).source ∧
          (∀ x v, T i x (matrixRead v) = matrixRead (τ i x v)) ∧
          ∀ x ∈ O i, (∀ w : SU2, T i x (w : Matrix2) = (Ψ i x w : Matrix2)) ∧
            ∀ M N : Matrix2, T i x (M * N) = T i x M * T i x N) ∧
        (∀ i n, MemLp (h i n) ⊤ (ν i) ∧
          ∀ k, MemLp (R i n k) ⊤ (ν i) ∧ overlapWeakDerivative (O i) (h i n) (R i n k) k) ∧
        ∀ s : ℕ → ℕ, StrictMono s →
          ∃ (r : ℕ → ℕ) (L : ∀ i, OverlapWindowLimit (K i)), StrictMono r ∧ StrictMono (φ ∘ s ∘ r) ∧
            (∀ i, OverlapWindowLimitOf (h i ∘ s ∘ r) (R i ∘ s ∘ r) (L i) ∧
              (∀ x ∈ interior (K i), onAmbient (L i).value x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
              (∀ n k x, (L i).firstRep n k x =
                (L i).rep n x * matrixRead (τ i x (∑ j : Fin 4, P i k j x • v i (s (r n)) j (Z i x)) + b₀ i k x) -
                  matrixRead (u i (s (r n)) k (X i x)) * (L i).rep n x) ∧
              ∀ k x, (L i).firstValue k x =
                (L i).value x * matrixRead (τ i x (∑ j : Fin 4, P i k j x • q i j (Z i x)) + b₀ i k x) -
                  matrixRead (p i k (X i x)) * (L i).value x) ∧
            ∀ (i j k : I₁) (W : Set E4),
              src i = src k → dst i = src j → dst j = dst k →
              IsOpen W → W ⊆ K i → F i '' W ⊆ K j → W ⊆ K k →
              (∀ x ∈ W, F j (F i x) = F k x) →
              (∀ n x, x ∈ W → onAmbient ((L i).rep n) x * T i x (onAmbient ((L j).rep n) (F i x)) =
                onAmbient ((L k).rep n) x) ∧
              ∀ x ∈ W, onAmbient (L i).value x * T i x (onAmbient (L j).value (F i x)) =
                onAmbient (L k).value x := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj readFrame hG
  intro I₁ hcount J₀ ζ x R₀ A M t α base Ω B₂ obs A₁ hcharts
  intro src dst F O K τ b₀ a₁ U₁ G₁ φ B₁ U U' a b J₁ D ν₁ P₁ y L₀ e gauge
  intro hread hφ hgeom hunitary hderiv hrows hgauge hcompact hKO
  have hsurj (i : I₁) :
      ∀ᵐ z ∂ν₁ i, Function.Surjective (fun γ => obs (src i) γ z) := by
    obtain ⟨hphysical, ht, hα, himage⟩ := hcharts (src i)
    have hbuf : J₁ i ⊆ B₂ ∩ (F i).source := (hgeom i).2.2.2.1
    have hO : O i ⊆ B₂ := by
      intro z hz
      exact (hbuf (subset_closure hz)).1
    have htransport :=
      (the_actual_section_evaluation_reads_every_adjoint_value_on_the_normalized_regular_and_axis_cores
        S hG x (ζ (src i)) (R₀ (src i)) (A (src i)) hphysical
        (M (src i)) (t (src i)) (α (src i)) ht hα himage).2.2.2.2
        (O i) hO
    filter_upwards [htransport] with z hz
    exact hz.2
  have hclosed : B₂ ⊆ B₁ := Metric.ball_subset_closedBall
  refine the_actual_compact_representatives_on_both_sides_feed_one_subsequence_with_the_same_triple_products
    src dst obs F O K τ b₀ A₁ a₁ U₁ G₁ φ hsurj hread hφ ?_
    hunitary hderiv hrows hgauge hcompact hKO
  intro i
  obtain ⟨hf, hi, ho, hJ, hD, hL, hb, hK⟩ := hgeom i
  refine ⟨hf, hi, ho, ?_, hD.trans hclosed, hL, hb, hK⟩
  intro z hz
  exact ⟨hclosed (hJ hz).1, (hJ hz).2⟩

end KnotHolonomy.ProofExecution20261113.OriginalActualChartLiftsHaveOneLimitAndAllTransportedTripleProducts
