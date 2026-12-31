import KnotHolonomy.ProofExecution20261113.OriginalThreePhysicalPairTypesHaveTheirActualCountableNormalizedLimitsInput

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 21000
set_option maxHeartbeats 37000000
set_option synthInstance.maxHeartbeats 1500000
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues OriginalNormalizedAffineChangesGiveEveryActualPairACountableBufferedFamily
open OriginalThreePhysicalPairTypesHaveTheirActualCountableNormalizedLimitsInput

namespace KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalFramePairsFitOneCountableAtlasOfBufferedTransitions

universe u v

private theorem choose_countable_fibers
    {P : Type v} {A : Type} (admissible : P → Prop)
    (spec : P → Set A → Prop)
    (supply : ∀ p, admissible p → ∃ U : Set A, U.Countable ∧ spec p U) :
    ∃ W : P → Set A,
      (∀ p, (W p).Countable) ∧
      (∀ p, admissible p → spec p (W p)) ∧
      (∀ p, ∀ a ∈ W p, admissible p) := by
  classical
  have h : ∀ p, ∃ U : Set A,
      U.Countable ∧ (admissible p → spec p U) ∧ (∀ a ∈ U, admissible p) := by
    intro p
    by_cases hp : admissible p
    · obtain ⟨U, hc, hs⟩ := supply p hp
      exact ⟨U, hc, fun _ => hs, fun _ _ => hp⟩
    · refine ⟨∅, Set.countable_empty, fun h' => (hp h').elim, ?_⟩
      intro a ha
      exact (Set.notMem_empty a ha).elim
  choose W hW using h
  exact ⟨W, fun p => (hW p).1, fun p => (hW p).2.1, fun p => (hW p).2.2⟩

private theorem countable_tagged_union
    {P : Type v} [Countable P] {A : Type} (W : P → Set A)
    (hc : ∀ p, (W p).Countable) :
    let Λ : Set (P × A) := ⋃ p, (fun a => (p, a)) '' W p
    Λ.Countable ∧ (∀ p a, (p, a) ∈ Λ ↔ a ∈ W p) := by
  intro Λ
  constructor
  · exact Set.countable_iUnion (fun p => (hc p).image (fun a => (p, a)))
  intro p a
  constructor
  · intro h
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp h
    obtain ⟨b, hb, heq⟩ := hq
    have hpair : (q, b) = (p, a) := heq
    cases hpair
    exact hb
  · intro ha
    exact Set.mem_iUnion.mpr ⟨p, a, ha, rfl⟩

private theorem read_tagged_fiber
    {P : Type v} {A : Type}
    (admissible : P → Prop) (property : P → A → Prop)
    (W : P → Set A) (Λ : Set (P × A))
    (hmem : ∀ p a, (p, a) ∈ Λ ↔ a ∈ W p)
    (hor : ∀ p, ∀ a ∈ W p, admissible p)
    (hprop : ∀ p, admissible p → ∀ a ∈ W p, property p a) :
    ∀ i : ↥Λ, admissible i.val.1 ∧ property i.val.1 i.val.2 := by
  intro i
  have ha : i.val.2 ∈ W i.val.1 :=
    (hmem i.val.1 i.val.2).mp i.property
  have hp := hor i.val.1 i.val.2 ha
  exact ⟨hp, hprop i.val.1 hp i.val.2 ha⟩

private theorem tag_finite_source_cover
    {P : Type v} {A : Type}
    (Λ : Set (P × A)) (p : P) (U : Set A)
    (htag : ∀ a ∈ U, (p, a) ∈ Λ)
    (K : A → Set E4) (Z : Set E4)
    (s : Finset A) (hs : (↑s : Set A) ⊆ U)
    (hcover : ∀ z ∈ Z, ∃ a ∈ s, z ∈ interior (K a)) :
    ∃ D : Finset ↥Λ, (∀ i ∈ D, i.val.1 = p) ∧
      ∀ z ∈ Z, ∃ i ∈ D, z ∈ interior (K i.val.2) := by
  classical
  let tag : ↥s → ↥Λ := fun a =>
    ⟨(p, a.val), htag a.val (hs a.property)⟩
  refine ⟨s.attach.image tag, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    rfl
  · intro z hz
    obtain ⟨a, ha, hz'⟩ := hcover z hz
    let b : ↥s := ⟨a, ha⟩
    have hb : b ∈ s.attach := Finset.mem_attach s b
    exact ⟨tag b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, hz'⟩

theorem a_single_countable_edge_set_sees_all_actual_matched_lifts_and_every_compact_family_of_sources :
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
      let J := fun i => closure (O i)
      let D := fun i => F i '' J i
      let ν := fun i => (volume : Measure E4).restrict (O i)
      let P := fun i (k j : Fin 4) (x : E4) =>
        (fderiv ℝ (fun z => F i z) x (S4StereographicMetric.basis k)).ofLp j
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
      ∀ i, K i ⊆ O i := by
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
  intro base Ω B₂ obs A₁ hrows orient q₀ Label Edge
  have hsmall : B₂ ⊆ ClosedBall := by
    intro z hz
    have hz' : dist z (0 : E4) < (1 / 8 : ℝ) := Metric.mem_ball.mp hz
    exact Metric.mem_closedBall.mpr (hz'.le.trans (by norm_num))
  have hinside (i : J₀) : α i '' B₂ ⊆ Ω i :=
    (Set.image_mono hsmall).trans (hrows i).2.2.2
  let Window := Label × E4 × ℝ
  let outer := fun w : Window => Metric.ball w.2.1 (2 * w.2.2)
  let innerBall := fun w : Window => Metric.closedBall w.2.1 w.2.2
  let allowed := fun p : J₀ × J₀ => orient p.1 p.2
  let basis := S4StereographicMetric.basis
  let good := fun (p : J₀ × J₀) (l : Label) =>
    let H := l.1
    let σ := l.2.1
    let R := l.2.2
    let linear := fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap
    let jac := fun (i j : Fin 4) z =>
      (fderiv ℝ (fun y => H y) z (basis i)).ofLp j
    ContDiffOn ℝ ∞ H H.source ∧ ContDiffOn ℝ ∞ H.symm H.target ∧
    ContDiffOn ℝ ∞ linear H.source ∧
    (∀ i, ContDiffOn ℝ ∞ (R i) H.source) ∧
    (∀ z ∈ H.source, ∀ γ, obs p.1 γ z = σ z (obs p.2 γ (H z))) ∧
    ∀ O : Set E4, IsOpen O → closure O ⊆ B₂ ∩ H.source → H '' closure O ⊆ B₂ →
      let η := (volume : Measure E4).restrict O
      (∀ᵐ z ∂η, ∃ N : Matrix2, star N * N = 1 ∧ N * star N = 1 ∧
        ∀ v : V, matrixRead (σ z v) = N * matrixRead v * star N) ∧
      (∀ᵐ z ∂η, ∀ i v, (fderiv ℝ linear z (basis i)) v = bracket (σ z v) (R i z)) ∧
      ∀ n, ∀ᵐ z ∂η, ∀ i, A₁ p.1 n i z =
        σ z (∑ j, jac i j z • A₁ p.2 n j (H z)) + R i z
  let valid := fun (p : J₀ × J₀) (w : Window) =>
    good p w.1 ∧ 0 < w.2.2 ∧ IsOpen (outer w) ∧ IsCompact (innerBall w) ∧
    innerBall w ⊆ outer w ∧
    closure (outer w) ⊆ B₂ ∩ w.1.1.source ∧ w.1.1 '' closure (outer w) ⊆ B₂ ∧
    ∀ z ∈ w.1.1.source, q₀ p.1 z = q₀ p.2 (w.1.1 z)
  let spec := fun (p : J₀ × J₀) (U : Set Window) =>
    (∀ w ∈ U, valid p w) ∧
    (∀ z ∈ B₂, ∀ y ∈ B₂, q₀ p.1 z = q₀ p.2 y →
      ∃ w ∈ U, z ∈ interior (innerBall w) ∧ w.1.1 z = y) ∧
    ∀ Z : Set E4, IsCompact Z → Z ⊆ B₂ →
      (∀ z ∈ Z, ∃ y ∈ B₂, q₀ p.1 z = q₀ p.2 y) →
      ∃ s : Finset Window, (↑s : Set Window) ⊆ U ∧
        ∀ z ∈ Z, ∃ w ∈ s, z ∈ interior (innerBall w)
  have supply : ∀ p, allowed p → ∃ U : Set Window, U.Countable ∧ spec p U := by
    rintro ⟨i, j⟩ hij
    obtain ⟨hi, hti, hai, _⟩ := hrows i
    obtain ⟨hj, htj, haj, _⟩ := hrows j
    exact every_three_way_physical_pair_has_a_countable_normalized_family_with_all_section_values_and_affine_rows
      S hG x (ζ i) (ζ j) (R₀ i) (R₀ j) (A i) (A j) hi hj hij
      (M i) (M j) (t i) (t j) (α i) (α j) hti htj hai haj
      (hinside i) (hinside j)
  obtain ⟨W, hc, hs, hor⟩ := choose_countable_fibers allowed spec supply
  let Λ : Set Edge := ⋃ p, (fun a => (p, a)) '' W p
  have htag : Λ.Countable ∧ (∀ p a, (p, a) ∈ Λ ↔ a ∈ W p) :=
    countable_tagged_union W hc
  have hvalid : ∀ i : ↥Λ, allowed i.val.1 ∧ valid i.val.1 i.val.2 :=
    read_tagged_fiber allowed valid W Λ htag.2 hor (fun p hp => (hs p hp).1)
  refine ⟨Λ, ?_⟩
  intro I₁ src dst F τ b₀ O K J' D μ jac L₀ e
  have hmeasure (i : I₁) :
      (∀ᵐ z ∂μ i, ∃ N : Matrix2, star N * N = 1 ∧ N * star N = 1 ∧
        ∀ v : V, matrixRead (τ i z v) = N * matrixRead v * star N) ∧
      (∀ᵐ z ∂μ i, ∀ k v, (fderiv ℝ (L₀ i) z (e k)) v =
        bracket (τ i z v) (b₀ i k z)) ∧
      ∀ n, ∀ᵐ z ∂μ i, ∀ k, A₁ (src i) n k z =
        τ i z (∑ j : Fin 4, jac i k j z • A₁ (dst i) n j (F i z)) + b₀ i k z := by
    obtain ⟨hg, _, hopen, _, _, hsource, htarget, _⟩ := (hvalid i).2
    exact hg.2.2.2.2.2 (O i) hopen hsource htarget
  refine ⟨htag.1, ?_, ?_, ?_, ?_, ?_, fun i => (hmeasure i).1,
    fun i => (hmeasure i).2.1, fun i => (hmeasure i).2.2, ?_⟩
  · intro i
    obtain ⟨hp, _, hpos, _, _, _, _, _, heq⟩ := hvalid i
    exact ⟨hp, hpos, heq⟩
  · intro i j hij z hz y hy heq
    obtain ⟨w, hw, hinner, hvalue⟩ := (hs (i, j) hij).2.1 z hz y hy heq
    have hmem := (htag.2 (i, j) w).mpr hw
    exact ⟨⟨((i, j), w), hmem⟩, rfl, rfl, hinner, hvalue⟩
  · intro i j hij Z hcompact hsub hmatched
    obtain ⟨s, hsubset, hcover⟩ := (hs (i, j) hij).2.2 Z hcompact hsub hmatched
    obtain ⟨D₀, hp, hd⟩ := tag_finite_source_cover Λ (i, j) (W (i, j))
      (fun w hw => (htag.2 (i, j) w).mpr hw) innerBall Z s hsubset hcover
    refine ⟨D₀, ?_, hd⟩
    intro a ha
    exact ⟨congrArg Prod.fst (hp a ha), congrArg Prod.snd (hp a ha)⟩
  · intro i z hz γ
    obtain ⟨hg, _, _, _, _, hsource, _, _⟩ := (hvalid i).2
    have hz' : z ∈ (F i).source := (hsource (subset_closure hz)).2
    exact hg.2.2.2.2.1 z hz' γ
  · intro i
    obtain ⟨hg, _, hopen, hcompact, _, hsource, htarget, _⟩ := (hvalid i).2
    obtain ⟨hf, hinv, hlinear, hrow, _, _⟩ := hg
    exact ⟨hf, hinv, hopen, hsource, htarget, hlinear, hrow, hcompact⟩
  · intro i
    exact (hvalid i).2.2.2.2.2.1

end KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalFramePairsFitOneCountableAtlasOfBufferedTransitions
