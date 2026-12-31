import KnotHolonomy.ProofExecution20261113.OriginalOneSmallPhysicalWindowRetainsAllNormalizedLiftsAfterEveryFurtherRestriction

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
open OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure
open KnotHolonomy.Dots.Development.SingularAnalysis
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 700000
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 8100
open OriginalOneSmallPhysicalWindowRetainsAllNormalizedLiftsAfterEveryFurtherRestriction

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryLiftOfOneMovingRegularPointConvergesToTheSameCenter

universe u

-- Every point of the interior can be tested by its own compact singleton.
-- The image identity supplies one lift. The containment applies to all of
-- them, including lifts different from the one given by surjectivity.
private theorem singleton_windows
    {M : Type} [TopologicalSpace M] (b : M)
    (A : Set (Model 4)) (proj₀ : Model 4 → M)
    (hcuts : ∀ O : Set (Model 4), IsOpen O → 0 ∈ O →
      O ⊆ Metric.ball (0 : Model 4) (1 / 8) →
      ∃ Z : Set M, b ∈ interior Z ∧
        ∀ K : Set M, IsCompact K → K ⊆ Z →
          proj₀ '' (A ∩ proj₀ ⁻¹' K) = K ∧ A ∩ proj₀ ⁻¹' K ⊆ O) :
    ∀ ρ : ℝ, 0 < ρ →
      ∃ W : Set M, IsOpen W ∧ b ∈ W ∧
        ∀ p ∈ W, {z | z ∈ A ∧ proj₀ z = p}.Nonempty ∧
          {z | z ∈ A ∧ proj₀ z = p} ⊆ Metric.ball (0 : Model 4) ρ := by
  intro ρ hρ
  let O := Metric.ball (0 : Model 4) ρ ∩ Metric.ball (0 : Model 4) (1 / 8)
  have hO : IsOpen O := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hzero : (0 : Model 4) ∈ O :=
    ⟨Metric.mem_ball_self hρ, Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨Z, hbZ, hK⟩ := hcuts O hO hzero (fun _ hx => hx.2)
  refine ⟨interior Z, isOpen_interior, hbZ, ?_⟩
  intro p hp
  have hsub : ({p} : Set M) ⊆ Z := Set.singleton_subset_iff.mpr (interior_subset hp)
  obtain ⟨heq, hin⟩ := hK {p} isCompact_singleton hsub
  have hmem : p ∈ proj₀ '' (A ∩ proj₀ ⁻¹' ({p} : Set M)) := by
    rw [heq]
    exact Set.mem_singleton p
  obtain ⟨z, hz, hproj₀⟩ := hmem
  refine ⟨⟨z, hz.1, hproj₀⟩, ?_⟩
  intro w hw
  have hwK : w ∈ A ∩ proj₀ ⁻¹' ({p} : Set M) :=
    ⟨hw.1, Set.mem_singleton_iff.mpr hw.2⟩
  exact (hin hwK).1

-- Specialize the uniform estimate before choosing any sequence of lifts.
private theorem eventual_fibers
    {M : Type} [TopologicalSpace M] (b : M)
    (lifts : M → Set (Model 4))
    (hsmall : ∀ ρ : ℝ, 0 < ρ →
      ∃ W : Set M, IsOpen W ∧ b ∈ W ∧
        ∀ p ∈ W, (lifts p).Nonempty ∧ lifts p ⊆ Metric.ball 0 ρ)
    (p : ℕ → M) (hp : Tendsto p atTop (𝓝 b)) :
    (∀ᶠ n in atTop, (lifts (p n)).Nonempty) ∧
    ∀ z : ℕ → Model 4, (∀ᶠ n in atTop, z n ∈ lifts (p n)) →
      Tendsto z atTop (𝓝 0) := by
  have htail : ∀ ρ : ℝ, 0 < ρ →
      ∀ᶠ n in atTop, (lifts (p n)).Nonempty ∧
        lifts (p n) ⊆ Metric.ball 0 ρ := by
    intro ρ hρ
    obtain ⟨W, hW, hbW, hbound⟩ := hsmall ρ hρ
    have he : ∀ᶠ n in atTop, p n ∈ W := hp (hW.mem_nhds hbW)
    exact he.mono (fun n hn => hbound (p n) hn)
  refine ⟨(htail 1 one_pos).mono (fun _ hn => hn.1), ?_⟩
  intro z hz
  apply Metric.tendsto_nhds.mpr
  intro ρ hρ
  filter_upwards [hz, htail ρ hρ] with n hn hsub
  exact Metric.mem_ball.mp (hsub.2 hn)

-- The initial terms need not lie over the points of the sequence. Assign
-- zero there so the construction does not require a global section.
private theorem select_on_tail
    (F : ℕ → Set (Model 4))
    (hne : ∀ᶠ n in atTop, (F n).Nonempty) :
    ∃ z : ℕ → Model 4, ∀ᶠ n in atTop, z n ∈ F n := by
  classical
  let z : ℕ → Model 4 := fun n =>
    if h : (F n).Nonempty then Classical.choose h else 0
  refine ⟨z, ?_⟩
  filter_upwards [hne] with n hn
  dsimp only [z]
  rw [dite_eq_left hn]
  exact Classical.choose_spec hn

-- The regular domain is the full inverse image of the ambient complement
-- inside the valid domain. On the ordinary chart the inverse already has
-- values in that subtype, without any restriction on the normal coordinate.
private theorem regular_domain_and_read
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let C := fun s => (S.atlas.charts s).chart
    ∀ i : P ⊕ Completion.Surface disk,
      let D := Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
        (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s)) i
      let valid := Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
        (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
      let proj := Sum.elim (fun (a : P) (z : Model 4) =>
        ((extChartAt (𝓡 4) a).symm z).val)
        (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
      ∀ q₀ : Model 4 → P,
        (Sum.elim (fun a : P => q₀ = (extChartAt (𝓡 4) a).symm)
          (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s),
            q₀ z.val = ASDAdjoint.coverPoint ν (C s) z) i) →
        (∀ y, y ∈ D ↔ y ∈ valid ∧ proj y ∉ range (Completion.surfaceMap disk)) ∧
        ∀ y ∈ D, (q₀ y).val = proj y := by
  intro G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P C i
  cases i with
  | inl a =>
    intro D valid proj q₀ hq₀
    change q₀ = (extChartAt (𝓡 4) a).symm at hq₀
    constructor
    · intro y
      exact ⟨fun hy => ⟨hy, ((extChartAt (𝓡 4) a).symm y).property⟩,
        fun hy => hy.1⟩
    · intro y _hy
      exact congrArg (fun p : P => p.val) (congrFun hq₀ y)
  | inr s =>
    intro D valid proj q₀ hq₀
    change ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s),
      q₀ z.val = ASDAdjoint.coverPoint ν (C s) z at hq₀
    refine ⟨fun _ => Iff.rfl, ?_⟩
    intro y hy
    exact congrArg (fun p : P => p.val) (hq₀ ⟨y, hy⟩)

theorem every_lift_of_one_moving_regular_point_converges_to_the_same_center :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (C s).chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
    let M := Completion.Ambient disk
    let X := Model 4
    S.GeometryConditions → 0 < ν →
    ∀ (i : I) (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X),
      (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
      Metric.closedBall (ctr i) R ⊆ valid i →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
      let D := Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
        (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s)) i
      let proj₀ := proj i ∘ α
      let lifts := fun p : M => {z : X | α z ∈ valid i ∧ proj₀ z = p}
      ∀ q₀ q : X → P,
        (Sum.elim (fun a : P => q₀ = (extChartAt (𝓡 4) a).symm)
          (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s),
            q₀ z.val = ASDAdjoint.coverPoint ν (C s) z) i) →
        Set.EqOn q q₀ D →
        IsOpen (α ⁻¹' D) ∧
        (∀ z, α z ∈ D → (q (α z)).val = proj₀ z) ∧
        (∀ p : P, ∀ z ∈ lifts p.val, α z ∈ D ∧ q (α z) = p) ∧
        (∀ ρ : ℝ, 0 < ρ →
          ∃ W : Set M, IsOpen W ∧ base i ∈ W ∧
            ∀ p ∈ W, (lifts p).Nonempty ∧ lifts p ⊆ Metric.ball 0 ρ) ∧
        ∀ p : ℕ → P, Tendsto (fun n => (p n).val) atTop (𝓝 (base i)) →
          (∀ᶠ n in atTop, (lifts (p n).val).Nonempty) ∧
          (∀ z : ℕ → X, (∀ᶠ n in atTop, z n ∈ lifts (p n).val) →
            Tendsto z atTop (𝓝 0) ∧
            ∀ᶠ n in atTop, α (z n) ∈ D ∧ q (α (z n)) = p n) ∧
          ∃ z : ℕ → X, Tendsto z atTop (𝓝 0) ∧
            ∀ᶠ n in atTop, z n ∈ lifts (p n).val ∧
              α (z n) ∈ D ∧ q (α (z n)) = p n := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I C base ctr valid proj M X hG hν i L t R α haxis hvalid ht hα hball
    D proj₀ lifts q₀ q hq₀ hq
  obtain ⟨hdom, hproj⟩ := regular_domain_and_read S i q₀ hq₀
  let A := α ⁻¹' valid i
  let U := (range (Completion.surfaceMap disk))ᶜ
  have hpre : α ⁻¹' D = A ∩ proj₀ ⁻¹' U := by
    ext z
    exact hdom (α z)
  have hval : ∀ z, α z ∈ D → (q (α z)).val = proj₀ z := by
    intro z hz
    rw [hq hz]
    exact hproj (α z) hz
  have hread : ∀ p : P, ∀ z ∈ lifts p.val, α z ∈ D ∧ q (α z) = p := by
    intro p z hz
    have hproj₀ : proj₀ z = p.val := hz.2
    have hu : proj₀ z ∈ U := by
      rw [hproj₀]
      exact p.property
    have hzD : z ∈ α ⁻¹' D := by
      rw [hpre]
      exact ⟨hz.1, hu⟩
    exact ⟨hzD, Subtype.ext ((hval z hzD).trans hproj₀)⟩

  -- Use the same family of compact windows both for the open inverse
  -- image and for all subsequent singleton restrictions.
  have hwindows := fun O : Set X =>
    one_small_physical_window_retains_all_normalized_lifts_after_every_further_restriction
      S hG hν i L t R α O haxis hvalid ht hα hball
  have hopen : IsOpen (α ⁻¹' D) := by
    rw [hpre]
    obtain ⟨_, _, _, htop, _⟩ := hwindows (Metric.ball 0 (1 / 8))
      Metric.isOpen_ball (Metric.mem_ball_self (by norm_num)) (Set.Subset.refl _)
    exact htop U G.surfaceClosed.isOpen_compl
  have hsmall : ∀ ρ : ℝ, 0 < ρ →
      ∃ W : Set M, IsOpen W ∧ base i ∈ W ∧
        ∀ p ∈ W, (lifts p).Nonempty ∧ lifts p ⊆ Metric.ball 0 ρ := by
    apply singleton_windows (base i) A proj₀
    intro O hO hzero hOsub
    obtain ⟨Z, hbZ, _, _, hcuts, _⟩ := hwindows O hO hzero hOsub
    refine ⟨Z, hbZ, ?_⟩
    intro K hK hKZ
    exact (hcuts K hK hKZ).2

  refine ⟨hopen, hval, hread, hsmall, ?_⟩
  intro p hp
  obtain ⟨hne, hlim⟩ :=
    eventual_fibers (base i) lifts hsmall (fun n => (p n).val) hp
  have htail : ∀ z : ℕ → X, (∀ᶠ n in atTop, z n ∈ lifts (p n).val) →
      Tendsto z atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, α (z n) ∈ D ∧ q (α (z n)) = p n := by
    intro z hz
    refine ⟨hlim z hz, ?_⟩
    filter_upwards [hz] with n hn
    exact hread (p n) (z n) hn
  refine ⟨hne, htail, ?_⟩
  obtain ⟨z, hz⟩ := select_on_tail (fun n => lifts (p n).val) hne
  obtain ⟨htend, hreg⟩ := htail z hz
  exact ⟨z, htend, hz.and hreg⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (C s).chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
    let M := Completion.Ambient disk
    let X := Model 4
    S.GeometryConditions → 0 < ν →
    ∀ (i : I) (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X),
      (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
      Metric.closedBall (ctr i) R ⊆ valid i →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
      let D := Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
        (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s)) i
      let proj₀ := proj i ∘ α
      let lifts := fun p : M => {z : X | α z ∈ valid i ∧ proj₀ z = p}
      ∀ q₀ q : X → P,
        (Sum.elim (fun a : P => q₀ = (extChartAt (𝓡 4) a).symm)
          (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s),
            q₀ z.val = ASDAdjoint.coverPoint ν (C s) z) i) →
        Set.EqOn q q₀ D →
        IsOpen (α ⁻¹' D) ∧
        (∀ z, α z ∈ D → (q (α z)).val = proj₀ z) ∧
        (∀ p : P, ∀ z ∈ lifts p.val, α z ∈ D ∧ q (α z) = p) ∧
        (∀ ρ : ℝ, 0 < ρ →
          ∃ W : Set M, IsOpen W ∧ base i ∈ W ∧
            ∀ p ∈ W, (lifts p).Nonempty ∧ lifts p ⊆ Metric.ball 0 ρ) ∧
        ∀ p : ℕ → P, Tendsto (fun n => (p n).val) atTop (𝓝 (base i)) →
          (∀ᶠ n in atTop, (lifts (p n).val).Nonempty) ∧
          (∀ z : ℕ → X, (∀ᶠ n in atTop, z n ∈ lifts (p n).val) →
            Tendsto z atTop (𝓝 0) ∧
            ∀ᶠ n in atTop, α (z n) ∈ D ∧ q (α (z n)) = p n) ∧
          ∃ z : ℕ → X, Tendsto z atTop (𝓝 0) ∧
            ∀ᶠ n in atTop, z n ∈ lifts (p n).val ∧
              α (z n) ∈ D ∧ q (α (z n)) = p n := every_lift_of_one_moving_regular_point_converges_to_the_same_center.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryLiftOfOneMovingRegularPointConvergesToTheSameCenter
