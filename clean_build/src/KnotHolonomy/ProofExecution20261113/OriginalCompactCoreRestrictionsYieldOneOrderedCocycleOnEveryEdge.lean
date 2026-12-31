import KnotHolonomy.ProofExecution20261113.OriginalSimultaneousAffineLimitsReadTheTripleProductFromActualSectionValues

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
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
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
open OriginalSimultaneousAffineLimitsReadTheTripleProductFromActualSectionValues

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactCoreRestrictionsYieldOneOrderedCocycleOnEveryEdge

universe u v w

private theorem representatives_along_chart_indices
    {I : Type u} {J₀ : Type v}
    (B₁ : Set E4) (a₁ : J₀ → ℕ → Fin 4 → E4 → V) (φ : ℕ → ℕ)
    (supply : ∀ (l : J₀) (Z : Set E4), Z ⊆ B₁ →
      ∃ (f : ℕ → Fin 4 → (↥Z →ᵇ V)) (g : Fin 4 → (↥Z →ᵇ V)),
        (∀ n j, ∀ᵐ x ∂(volume : Measure E4).restrict Z,
          ∀ hx : x ∈ Z, f n j ⟨x,hx⟩ = a₁ l (φ n) j x) ∧
        ∀ j, Tendsto (fun n => f n j) atTop (𝓝 (g j)))
    (chart : I → J₀) (domain : I → Set E4) (inside : ∀ i, domain i ⊆ B₁) :
    ∃ (u : ∀ i, ℕ → Fin 4 → (↥(domain i) →ᵇ V))
      (p : ∀ i, Fin 4 → (↥(domain i) →ᵇ V)),
      (∀ i n j, ∀ᵐ x ∂(volume : Measure E4).restrict (domain i),
        ∀ hx : x ∈ domain i, u i n j ⟨x,hx⟩ = a₁ (chart i) (φ n) j x) ∧
      ∀ i j, Tendsto (fun n => u i n j) atTop (𝓝 (p i j)) := by
  classical
  have one (i : I) := supply (chart i) (domain i) (inside i)
  choose u p hp using one
  exact ⟨u, p, fun i => (hp i).1, fun i => (hp i).2⟩

private theorem geometry_from_compact_core
    (F : OpenPartialHomeomorph E4 E4) (O K : Set E4)
    (L₀ : E4 → V →L[ℝ] V) (b₀ : Fin 4 → E4 → V) :
    let J := closure O
    let D := F '' J
    let B₁ := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
    (ContDiffOn ℝ ∞ F F.source ∧
      ContDiffOn ℝ ∞ F.symm F.target ∧ IsOpen O ∧
      J ⊆ B₁ ∩ F.source ∧ D ⊆ B₁ ∧ ContDiffOn ℝ ∞ L₀ F.source ∧
      (∀ k, ContDiffOn ℝ ∞ (b₀ k) F.source) ∧ IsCompact K) →
    ContDiffOn ℝ ∞ F F.source ∧
      ContDiffOn ℝ ∞ F.symm F.target ∧ IsOpen O ∧ O ⊆ Ball ∧
      J ⊆ F.source ∧ D ⊆ Ball ∧ ContDiffOn ℝ ∞ L₀ F.source ∧
      (∀ k, ContinuousOn (b₀ k) J) ∧ IsCompact K := by
  intro J D B₁ h
  obtain ⟨hf, hinv, hopen, hJ, hD, hL, hb, hK⟩ := h
  have small : B₁ ⊆ Ball := by
    intro x hx
    have bound : dist x (0 : E4) ≤ (1 / 8 : ℝ) := Metric.mem_closedBall.mp hx
    exact Metric.mem_ball.mpr (lt_of_le_of_lt bound (by norm_num))
  have source : J ⊆ F.source := fun _ hx => (hJ hx).2
  have room : O ⊆ Ball := by
    intro x hx
    have hxJ : x ∈ J := subset_closure hx
    exact small (hJ hxJ).1
  have regular (k : Fin 4) : ContinuousOn (b₀ k) J :=
    (hb k).continuousOn.mono source
  exact ⟨hf, hinv, hopen, room, source, hD.trans small, hL, regular, hK⟩

private theorem sampled_physical_identity
    {I : Type u} {J₀ : Type v}
    (src dst : I → J₀) (A₁ : J₀ → ℕ → Fin 4 → E4 → V)
    (F : I → OpenPartialHomeomorph E4 E4)
    (ν : I → Measure E4)
    (τ : I → E4 → V ≃ₗᵢ[ℝ] V)
    (P : I → Fin 4 → Fin 4 → E4 → ℝ)
    (b₀ : I → Fin 4 → E4 → V)
    (φ : ℕ → ℕ)
    (h : ∀ i n, ∀ᵐ x ∂ν i, ∀ k, A₁ (src i) n k x =
      τ i x (∑ j : Fin 4, P i k j x • A₁ (dst i) n j (F i x)) + b₀ i k x) :
    let A := fun i => A₁ (src i) ∘ φ
    let B := fun i => A₁ (dst i) ∘ φ
    ∀ i n, ∀ᵐ x ∂ν i, ∀ k, A i n k x =
      τ i x (∑ j : Fin 4, P i k j x • B i n j (F i x)) + b₀ i k x := by
  intro A B i n
  exact h i (φ n)

private theorem sampled_chart_gauges
    {I : Type u} {J₀ : Type v}
    (chart : I → J₀)
    (A₁ a₁ : J₀ → ℕ → Fin 4 → E4 → V)
    (G₁ : J₀ → ℕ → GaugeSecondJet)
    (U₁ : J₀ → ℕ → E4 → SU2)
    (φ : ℕ → ℕ)
    (gauge : GaugeSecondJet → (E4 → SU2) →
      (Fin 4 → E4 → V) → (Fin 4 → E4 → V) → Prop)
    (h : ∀ l n, gauge (G₁ l n) (U₁ l n) (A₁ l n) (a₁ l n)) :
    let G := fun i => G₁ (chart i) ∘ φ
    let U := fun i => U₁ (chart i) ∘ φ
    let A := fun i => A₁ (chart i) ∘ φ
    let a := fun i => a₁ (chart i) ∘ φ
    ∀ i n, gauge (G i n) (U i n) (A i n) (a i n) := by
  intro G U A a i n
  exact h (chart i) (φ n)


theorem the_actual_compact_representatives_on_both_sides_feed_one_subsequence_with_the_same_triple_products :
  ∀ {I : Type u} [Countable I] {J₀ : Type v} {Γ : Type w}
    (src dst : I → J₀) (obs : J₀ → Γ → E4 → V)
    (F : I → OpenPartialHomeomorph E4 E4) (O K : I → Set E4)
    (τ : I → E4 → V ≃ₗᵢ[ℝ] V) (b₀ : I → Fin 4 → E4 → V)
    (A₁ a₁ : J₀ → ℕ → Fin 4 → E4 → V) (U₁ : J₀ → ℕ → E4 → SU2) (G₁ : J₀ → ℕ → GaugeSecondJet)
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
    (∀ i, ∀ᵐ x ∂ν i, Function.Surjective (fun γ => obs (src i) γ x)) →
    (∀ i x, x ∈ O i → ∀ γ, obs (src i) γ x = τ i x (obs (dst i) γ (F i x))) →
    StrictMono φ →
    (∀ i, ContDiffOn ℝ ∞ (F i) (F i).source ∧
      ContDiffOn ℝ ∞ (F i).symm (F i).target ∧ IsOpen (O i) ∧
      J i ⊆ B₁ ∩ (F i).source ∧ D i ⊆ B₁ ∧ ContDiffOn ℝ ∞ (L₀ i) (F i).source ∧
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
      ∃ (T : I → E4 → Matrix2 →L[ℝ] Matrix2) (Ψ : I → E4 → SU2 → SU2),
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
            ∀ (i j k : I) (W : Set E4),
              src i = src k → dst i = src j → dst j = dst k →
              IsOpen W → W ⊆ K i → F i '' W ⊆ K j → W ⊆ K k →
              (∀ x ∈ W, F j (F i x) = F k x) →
              (∀ n x, x ∈ W → onAmbient ((L i).rep n) x * T i x (onAmbient ((L j).rep n) (F i x)) =
                onAmbient ((L k).rep n) x) ∧
              ∀ x ∈ W, onAmbient (L i).value x * T i x (onAmbient (L j).value (F i x)) =
                onAmbient (L k).value x := by
  classical
  intro I _ J₀ Γ src dst obs F O K τ b₀ A₁ a₁ U₁ G₁ φ
    B₁ U U' a b J D ν P y L₀ e gauge
    hfull hobs hφ hgeom hinner hdiff hphysical hgauge supply hKO
  have source_inside (i : I) : J i ⊆ B₁ := by
    obtain ⟨_, _, _, hJ, _⟩ := hgeom i
    exact fun _ hx => (hJ hx).1
  have image_inside (i : I) : D i ⊆ B₁ := by
    obtain ⟨_, _, _, _, hD, _⟩ := hgeom i
    exact hD
  obtain ⟨u, p, hu, hp⟩ :=
    representatives_along_chart_indices B₁ a₁ φ supply src J source_inside
  obtain ⟨v, q, hv, hq⟩ :=
    representatives_along_chart_indices B₁ a₁ φ supply dst D image_inside
  refine ⟨u, v, p, q, ?_⟩
  intro X Z
  refine ⟨hu, hv, hp, hq, ?_⟩
  let A := fun i => A₁ (src i) ∘ φ
  let B := fun i => A₁ (dst i) ∘ φ
  let G := fun i => G₁ (src i) ∘ φ
  let G' := fun i => G₁ (dst i) ∘ φ
  let U₀ := fun l => U₁ l ∘ φ
  have geometry (i : I) :=
    geometry_from_compact_core (F i) (O i) (K i) (L₀ i) (b₀ i) (hgeom i)
  have hAB : ∀ i n, ∀ᵐ x ∂ν i, ∀ k, A i n k x =
      τ i x (∑ j : Fin 4, P i k j x • B i n j (F i x)) + b₀ i k x :=
    sampled_physical_identity src dst A₁ F ν τ P b₀ φ hphysical
  have hG : ∀ i n, gauge (G i n) (U i n) (A i n) (a i n) :=
    sampled_chart_gauges src A₁ a₁ G₁ U₁ φ gauge hgauge
  have hG' : ∀ i n, gauge (G' i n) (U' i n) (B i n) (b i n) :=
    sampled_chart_gauges dst A₁ a₁ G₁ U₁ φ gauge hgauge
  have simultaneous :=
    a_single_ordered_limit_on_all_edges_recovers_every_triple_from_the_same_surjective_section_values
      src dst obs F O K τ b₀ A B a b U₀ G G'
      hfull hobs geometry hinner hdiff hAB hG hG'
      hKO u v p q hu hv hp hq
  obtain ⟨T, Ψ, transport⟩ := simultaneous
  refine ⟨T, Ψ, ?_⟩
  intro h R
  refine ⟨transport.1, transport.2.1, ?_⟩
  intro s hs
  obtain ⟨r, L, hr, limits, triples⟩ := transport.2.2 s hs
  have ordered : StrictMono (φ ∘ s ∘ r) := hφ.comp (hs.comp hr)
  exact ⟨r, L, hr, ordered, limits, triples⟩

end KnotHolonomy.ProofExecution20261113.OriginalCompactCoreRestrictionsYieldOneOrderedCocycleOnEveryEdge
