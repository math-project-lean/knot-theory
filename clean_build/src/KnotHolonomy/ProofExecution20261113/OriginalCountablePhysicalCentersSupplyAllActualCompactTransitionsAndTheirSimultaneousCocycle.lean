import KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalFramePairsFitOneCountableAtlasOfBufferedTransitions
import KnotHolonomy.ProofExecution20261113.OriginalActualChartLiftsHaveOneLimitAndAllTransportedTripleProducts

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
open OriginalAllPhysicalFramePairsFitOneCountableAtlasOfBufferedTransitions OriginalActualChartLiftsHaveOneLimitAndAllTransportedTripleProducts

namespace KnotHolonomy.ProofExecution20261113.OriginalCountablePhysicalCentersSupplyAllActualCompactTransitionsAndTheirSimultaneousCocycle

universe u v

theorem all_actual_gauge_centers_with_compact_representatives_determine_countably_many_lift_changes_with_one_triple_product :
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
    ∀ {J₀ : Type v} [Countable J₀] (ζ : J₀ → I)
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
      ∀ (a₁ : J₀ → ℕ → Fin 4 → E4 → V) (U₁ : J₀ → ℕ → E4 → SU2) (G₁ : J₀ → ℕ → GaugeSecondJet)
      (φ : ℕ → ℕ),
      let B₁ := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
      let gauge := fun (g : GaugeSecondJet) (z : E4 → SU2) (f w : Fin 4 → E4 → V) =>
        weakMatrixSecond g ∧ ((fun x => g.1 x) =ᵐ[μ] fun x => (z x : Matrix2)) ∧
          ∀ᵐ x ∂μ, ∀ j, g.2.1 j x =
            (z x : Matrix2) * matrixRead (f j x) - matrixRead (w j x) * (z x : Matrix2)
      StrictMono φ →
      (∀ l n, gauge (G₁ l n) (U₁ l n) (A₁ l n) (a₁ l n)) →
      (∀ (l : J₀) (Z : Set E4), Z ⊆ B₁ →
        ∃ (f : ℕ → Fin 4 → (↥Z →ᵇ V)) (g : Fin 4 → (↥Z →ᵇ V)),
          (∀ n j, ∀ᵐ x ∂(volume : Measure E4).restrict Z,
            ∀ hx : x ∈ Z, f n j ⟨x,hx⟩ = a₁ l (φ n) j x) ∧
          ∀ j, Tendsto (fun n => f n j) atTop (𝓝 (g j))) →
      let orient := fun i j => ∀ a : P, ζ i = .inl a → ∃ b : P, ζ j = .inl b
      let q₀ := fun i => proj (ζ i) ∘ α i
      let Label := (OpenPartialHomeomorph E4 E4) × (E4 → V ≃ₗᵢ[ℝ] V) × (Fin 4 → E4 → V)
      let Edge := (J₀ × J₀) × Label × E4 × ℝ
      ∃ Λ : Set Edge,
      let I₁ := ↥Λ
      let src := fun i : I₁ => i.val.1.1
      let dst := fun i : I₁ => i.val.1.2
      let F := fun i : I₁ => i.val.2.1.1
      let τ := fun i : I₁ => i.val.2.1.2.1
      let b₀ := fun i : I₁ => i.val.2.1.2.2
      let O := fun i : I₁ => Metric.ball i.val.2.2.1 (2 * i.val.2.2.2)
      let K := fun i : I₁ => Metric.closedBall i.val.2.2.1 i.val.2.2.2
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
      Λ.Countable ∧
      (∀ i : I₁, orient (src i) (dst i) ∧ 0 < i.val.2.2.2 ∧
        ∀ z ∈ (F i).source, q₀ (src i) z = q₀ (dst i) (F i z)) ∧
      (∀ i j, orient i j → ∀ z ∈ B₂, ∀ y ∈ B₂, q₀ i z = q₀ j y →
        ∃ e : I₁, src e = i ∧ dst e = j ∧ z ∈ interior (K e) ∧ F e z = y) ∧
      (∀ i j, orient i j → ∀ Z : Set E4, IsCompact Z → Z ⊆ B₂ →
        (∀ z ∈ Z, ∃ y ∈ B₂, q₀ i z = q₀ j y) →
        ∃ D₀ : Finset I₁, (∀ e ∈ D₀, src e = i ∧ dst e = j) ∧
          ∀ z ∈ Z, ∃ e ∈ D₀, z ∈ interior (K e)) ∧
      (∀ i x, x ∈ O i → ∀ γ, obs (src i) γ x = τ i x (obs (dst i) γ (F i x))) ∧
      (∀ i, ContDiffOn ℝ ∞ (F i) (F i).source ∧
        ContDiffOn ℝ ∞ (F i).symm (F i).target ∧ IsOpen (O i) ∧
        J i ⊆ B₂ ∩ (F i).source ∧ D i ⊆ B₂ ∧ ContDiffOn ℝ ∞ (L₀ i) (F i).source ∧
        (∀ k, ContDiffOn ℝ ∞ (b₀ i k) (F i).source) ∧ IsCompact (K i)) ∧
      (∀ i, ∀ᵐ x ∂ν i, ∃ M : Matrix2, star M * M = 1 ∧ M * star M = 1 ∧
        ∀ v : V, matrixRead (τ i x v) = M * matrixRead v * star M) ∧
      (∀ i, ∀ᵐ x ∂ν i, ∀ k v, (fderiv ℝ (L₀ i) x (e k)) v = bracket (τ i x v) (b₀ i k x)) ∧
      (∀ i n, ∀ᵐ x ∂ν i, ∀ k, A₁ (src i) n k x =
        τ i x (∑ j : Fin 4, P i k j x • A₁ (dst i) n j (F i x)) + b₀ i k x) ∧
      ∃ hKO : ∀ i, K i ⊆ O i,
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
  intro I C χ T ctr proj readFrame hG J₀ inst ζ x R₀ A M t α
  intro base Ω B₂ obs A₁ hcharts a₁ U₁ G₁ φ B₁ gauge hφ hgauge hcompact
  intro orient q₀ Label Edge
  obtain ⟨Λ, hΛ⟩ :=
    a_single_countable_edge_set_sees_all_actual_matched_lifts_and_every_compact_family_of_sources
      S hG ζ x R₀ A M t α hcharts
  refine ⟨Λ, ?_⟩
  intro I₁ src dst F τ b₀ O K U U' a b J₁ D ν₁ P₁ y L₀ e
  obtain ⟨hcount, horient, hmatch, hcover, hread, hgeom,
    hunitary, hderiv, hrows, hKO⟩ := hΛ
  letI : Countable ↥Λ := hcount.to_subtype
  refine ⟨hcount, horient, hmatch, hcover, hread, hgeom,
    hunitary, hderiv, hrows, hKO, ?_⟩
  exact the_actual_physical_charts_force_the_simultaneous_cocycle_on_every_countable_family_of_buffered_edges
    (I₁ := ↥Λ) S hG ζ x R₀ A M t α hcharts src dst F O K τ b₀ a₁ U₁ G₁ φ
    hread hφ hgeom hunitary hderiv hrows hgauge hcompact hKO

end KnotHolonomy.ProofExecution20261113.OriginalCountablePhysicalCentersSupplyAllActualCompactTransitionsAndTheirSimultaneousCocycle
