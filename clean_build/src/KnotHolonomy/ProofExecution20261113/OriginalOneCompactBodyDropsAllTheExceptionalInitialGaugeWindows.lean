import KnotHolonomy.ProofExecution20261113.OriginalOneReadingOnEachIndividualWindowGivesTheSameContinuousGauge
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 195000
set_option maxHeartbeats 1950000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Filter MeasureTheory Function Bundle Manifold
open scoped _root_.Topology EuclideanSpace Manifold BigOperators ContDiff InnerProductSpace Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SingularAnalysis ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open scoped Bundle ENNReal NNReal
open private reindexRead from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCompactBodyDropsAllTheExceptionalInitialGaugeWindows

universe u

private theorem uniform_start_on_compact {T : Type u} [TopologicalSpace T]
    (K : Set T) (hK : IsCompact K) (W : ℕ → T → Prop)
    (hout : ∀ j, ∀ p ∉ K, W j p)
    (hin : ∀ p : T, ∃ (U : Set T) (N : ℕ),
      p ∈ U ∧ IsOpen U ∧ ∀ q ∈ U, ∀ j ≥ N, W j q) :
    ∃ d : ℕ, ∀ j p, W (d + j) p := by
  choose U N hmem hopen htail using hin
  have hcover : K ⊆ ⋃ p, U p := by
    intro p _
    exact mem_iUnion.mpr ⟨p, hmem p⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hopen hcover
  refine ⟨s.sup N, ?_⟩
  intro j q
  by_cases hq : q ∈ K
  · obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp (hs hq)
    exact htail p q hqp _ ((show N p ≤ s.sup N from Finset.le_sup hp).trans (Nat.le_add_right _ _))
  · exact hout _ q hq

theorem one_compact_body_drops_all_the_exceptional_initial_gauge_windows :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    letI : MeasurableSpace P := borel _
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
      (Φ : ℕ → ℕ) (K₀ : Set M), IsCompact K₀ →
    let Awindow := fun (j : ℕ) (p₀ : M) =>
      ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V)
          (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (Z : Set M) (O : Set X) (Y : X → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
        (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∀ s, op (Y z) (F s) = F (g j p s)
    let basis₄ := S4StereographicMetric.basis
    let Lifts := fun (Φ : ℕ → ℕ) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (u : Prop) =>
      ∀ p₀ : M, ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (Uloc : Set M) (O : Set X) (Nloc : ℕ),
        let b₀ := ctr i
        let W := Metric.ball b₀ R
        let seq := fun n : ℕ => Nloc + n
        p₀ ∈ Uloc ∧ IsOpen Uloc ∧ IsCompact (closure Uloc) ∧ SameOriginalChartRows S x i R Aloc ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ Uloc →
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
        ∃ (Y : ℕ → X → Matrix2) (c : Fin 4 → ℕ → X → Matrix2) (f : ℕ → Fin 4 → X → V),
          (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
            f n j z = t • ∑ l : Fin 4, (L₀ (basis₄ j)).ofLp l • Aloc (Φ (seq n)) l (α z)) ∧
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) ∧
          (u → ∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
          (∀ z ∈ O, ∀ j, StrongReadAt 3 z (c j)) ∧
          (∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (Y n) z (basis₄ j) + c j n z * Y n z =
            Y n z * matrixRead (f n j z)) ∧
          (∀ᵐ z ∂(volume : Measure X).restrict O,
            ∃ p : P, proj i (α z) = p.val ∧ ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) ∧
          (∀ n, ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
            ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
              ∀ s, op (Y n z) (F s) = F (g (seq n) p s))
    (∀ j, ∀ p₀ ∉ K₀, Awindow j p₀) → Lifts Φ g True →
    ∃ d : ℕ, (∀ j p₀, Awindow (d + j) p₀) ∧
      Lifts (fun j => Φ (d + j)) (fun j => g (d + j)) False ∧
      ∃ γ : ℕ → ASDWeightedGauge.ContinuousGauge E, ∀ j p, (γ j).map p = g (d + j) p := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P X V I C χ op Tr obs Frame
  let _ : MeasurableSpace P := borel _
  intro ctr M proj valid₀ hg x g Φ K₀ hK Awindow basis₄ Lifts hout hlifts
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Model 4) M
  have hin : ∀ p₀ : M, ∃ (U : Set M) (N : ℕ),
      p₀ ∈ U ∧ IsOpen U ∧ ∀ q ∈ U, ∀ j ≥ N, Awindow j q := by
    intro p₀
    obtain ⟨i, R, A, L₀, t, α, U, O, N, hp, hU, _, hrows, hcompact,
      hO, hball, ht, hα, hclosed, Y, c, f, _, hstrong, hsu, _, _, _, hmap⟩ := hlifts p₀
    refine ⟨U, N, hp, hU, ?_⟩
    intro q hq j hj
    obtain ⟨Z, hZ, hqZ, hZU⟩ := exists_compact_subset hU hq
    obtain ⟨hpre, himage, hsub⟩ := hcompact Z hZ hZU
    refine ⟨i, R, A, L₀, t, α, Z, O, Y (j - N), hqZ, hpre, himage, hsub,
      hrows, hO, hball, ht, hα, hclosed, hstrong (j - N), hsu trivial (j - N), ?_⟩
    intro z hz p hpz F hF s
    have heq := hmap (j - N) z hz p hpz F hF s
    exact heq.trans (congrArg (fun k => F (g k p s)) (Nat.add_sub_of_le hj))
  obtain ⟨d, hw⟩ := uniform_start_on_compact K₀ hK Awindow hout hin
  refine ⟨d, hw, ?_, ?_⟩
  · intro p₀
    obtain ⟨i, R, A, L₀, t, α, U, O, N, hp, hU, hcl, hrows, hcompact,
      hO, hball, ht, hα, hclosed, Y, c, f, hf, hstrong, _, hc, heq, hae, hmap⟩ := hlifts p₀
    let shift := fun n : ℕ => d + n
    have hmono : StrictMono shift := fun _ _ h => Nat.add_lt_add_left h d
    have hswap (n : ℕ) : N + shift n = d + (N + n) := Nat.add_left_comm N d n
    refine ⟨i, R, A, L₀, t, α, U, O, N, hp, hU, hcl, hrows, hcompact,
      hO, hball, ht, hα, hclosed, Y ∘ shift, (fun j => c j ∘ shift), f ∘ shift, ?_,
      (fun n => hstrong (shift n)), (fun h => h.elim), ?_, (fun n => heq (shift n)), hae, ?_⟩
    · intro n
      filter_upwards [hf (shift n)] with z hz
      intro j
      exact (hz j).trans (congrArg
        (fun k => t • ∑ l : Fin 4, (L₀ (basis₄ j)).ofLp l • A (Φ k) l (α z)) (hswap n))
    · intro z hz j
      exact reindexRead (hc z hz j) shift (Or.inr hmono.tendsto_atTop)
    · intro n z hz p hpz F hF s
      exact (hmap (shift n) z hz p hpz F hF s).trans
        (congrArg (fun k => F (g k p s)) (hswap n))
  · have each (j : ℕ) : ∃ γ : ASDWeightedGauge.ContinuousGauge E,
        ∀ p, γ.map p = g (d + j) p := by
      obtain ⟨γ, hγ, _⟩ :=
        OriginalOneReadingOnEachIndividualWindowGivesTheSameContinuousGauge.one_reading_on_each_individual_window_gives_the_same_continuous_gauge
          S hg x (g (d + j)) (hw j)
      exact ⟨γ, hγ⟩
    choose γ hγ using each
    exact ⟨γ, hγ⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    letI : MeasurableSpace P := borel _
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
      (Φ : ℕ → ℕ) (K₀ : Set M), IsCompact K₀ →
    let Awindow := fun (j : ℕ) (p₀ : M) =>
      ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V)
          (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (Z : Set M) (O : Set X) (Y : X → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
        (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∀ s, op (Y z) (F s) = F (g j p s)
    let basis₄ := S4StereographicMetric.basis
    let Lifts := fun (Φ : ℕ → ℕ) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (u : Prop) =>
      ∀ p₀ : M, ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (Uloc : Set M) (O : Set X) (Nloc : ℕ),
        let b₀ := ctr i
        let W := Metric.ball b₀ R
        let seq := fun n : ℕ => Nloc + n
        p₀ ∈ Uloc ∧ IsOpen Uloc ∧ IsCompact (closure Uloc) ∧ SameOriginalChartRows S x i R Aloc ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ Uloc →
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
        ∃ (Y : ℕ → X → Matrix2) (c : Fin 4 → ℕ → X → Matrix2) (f : ℕ → Fin 4 → X → V),
          (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
            f n j z = t • ∑ l : Fin 4, (L₀ (basis₄ j)).ofLp l • Aloc (Φ (seq n)) l (α z)) ∧
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) ∧
          (u → ∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
          (∀ z ∈ O, ∀ j, StrongReadAt 3 z (c j)) ∧
          (∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (Y n) z (basis₄ j) + c j n z * Y n z =
            Y n z * matrixRead (f n j z)) ∧
          (∀ᵐ z ∂(volume : Measure X).restrict O,
            ∃ p : P, proj i (α z) = p.val ∧ ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) ∧
          (∀ n, ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
            ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
              ∀ s, op (Y n z) (F s) = F (g (seq n) p s))
    (∀ j, ∀ p₀ ∉ K₀, Awindow j p₀) → Lifts Φ g True →
    ∃ d : ℕ, (∀ j p₀, Awindow (d + j) p₀) ∧
      Lifts (fun j => Φ (d + j)) (fun j => g (d + j)) False ∧
      ∃ γ : ℕ → ASDWeightedGauge.ContinuousGauge E, ∀ j p, (γ j).map p = g (d + j) p := one_compact_body_drops_all_the_exceptional_initial_gauge_windows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCompactBodyDropsAllTheExceptionalInitialGaugeWindows
