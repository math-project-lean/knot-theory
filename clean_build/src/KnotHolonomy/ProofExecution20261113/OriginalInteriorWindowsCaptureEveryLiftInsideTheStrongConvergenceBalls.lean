import KnotHolonomy.ProofExecution20261113.OriginalInteriorCompactCoversRetainAllNormalizedOverlapFibers

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure
open KnotHolonomy.Dots.Development.SingularAnalysis
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalInteriorCompactCoversRetainAllNormalizedOverlapFibers

namespace KnotHolonomy.ProofExecution20261113.OriginalInteriorWindowsCaptureEveryLiftInsideTheStrongConvergenceBalls

universe u

/-- Choose a physical radius after the normalized radius has been fixed.
No metric compatibility of the homeomorphism is required. -/
private theorem choose_physical_radius
    (a : Model 4 ≃ₜ Model 4) (c : Model 4) (r : ℝ)
    (ha : a 0 = c) (hr : 0 < r ∧ r < 1 / 8) :
    let B := Metric.ball (0 : Model 4) (r / 4)
    ∃ d : ℝ, 0 < d ∧ Metric.closedBall c d ⊆ a '' B ∧
      B ⊆ Metric.ball 0 (1 / 8 : ℝ) := by
  intro B
  have hopen : IsOpen (a '' B) := a.isOpenMap B Metric.isOpen_ball
  have hzero : (0 : Model 4) ∈ B :=
    Metric.mem_ball_self (div_pos hr.1 (by norm_num))
  have hmem : c ∈ a '' B := ⟨0, hzero, ha⟩
  obtain ⟨d, hd, hsub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hmem)
  have hle : r / 4 ≤ 1 / 8 := by linarith [hr.2]
  exact ⟨d, hd, hsub, Metric.ball_subset_ball hle⟩

/-- The carrier is the inverse image in the original coordinates of a
physical closed ball. It works for every compact restriction of the window. -/
private theorem carrier_in_original_coordinates
    (a : Model 4 ≃ₜ Model 4) (c : Model 4) (d : ℝ)
    (B U : Set (Model 4))
    (hball : Metric.closedBall c d ⊆ a '' B)
    (hvalid : a '' B ⊆ U) :
    let T := a.symm '' Metric.closedBall c d
    IsCompact T ∧ T ⊆ B ∧ B ⊆ a ⁻¹' U := by
  intro T
  have hcompact : IsCompact T :=
    (isCompact_closedBall c d).image a.symm.continuous
  have hinside : T ⊆ B := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, heq⟩ := hball hz
    have hzx : a.symm z = x :=
      (congrArg a.symm heq.symm).trans (a.symm_apply_apply x)
    rw [hzx]
    exact hx
  have hdomain : B ⊆ a ⁻¹' U := by
    intro x hx
    exact hvalid ⟨x, hx, rfl⟩
  exact ⟨hcompact, hinside, hdomain⟩

/-- Relate a cut by the carrier to the *full* fiber in the valid domain.
In particular no extra inverse branch is introduced by the cut. -/
private theorem full_fiber_on_carrier
    {X : Type*} (a : Model 4 ≃ₜ Model 4)
    (c : Model 4) (d : ℝ) (U : Set (Model 4))
    (p : Model 4 → X) (W L : Set X)
    (hvalid : a.symm '' Metric.closedBall c d ⊆ a ⁻¹' U)
    (hall : ∀ z ∈ U, p z ∈ W → z ∈ Metric.closedBall c d)
    (hL : L ⊆ W) :
    let q := p ∘ a
    let A := (a ⁻¹' U) ∩ q ⁻¹' L
    let T := a.symm '' Metric.closedBall c d
    A ⊆ T ∧ A = T ∩ q ⁻¹' L ∧ a '' A = U ∩ p ⁻¹' L := by
  intro q A T
  have hAT : A ⊆ T := by
    intro x hx
    have hxU : a x ∈ U := hx.1
    have hxL : p (a x) ∈ L := hx.2
    have hz := hall (a x) hxU (hL hxL)
    exact ⟨a x, hz, a.symm_apply_apply x⟩
  have heq : A = T ∩ q ⁻¹' L := by
    apply Set.Subset.antisymm
    · intro x hx
      exact ⟨hAT hx, hx.2⟩
    · intro x hx
      exact ⟨hvalid hx.1, hx.2⟩
  refine ⟨hAT, heq, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx.1, hx.2⟩
  · intro z hz
    have hzU : a (a.symm z) ∈ U := by
      rw [a.apply_symm_apply]
      exact hz.1
    have hzL : p (a (a.symm z)) ∈ L := by
      rw [a.apply_symm_apply]
      exact hz.2
    exact ⟨a.symm z, ⟨hzU, hzL⟩, a.apply_symm_apply z⟩

/-- Pass from the countable ambient index set to the actual subtype.
The finite sets are selected in that same subtype, including for an empty K. -/
private theorem subtype_cover
    {X A : Type*} [TopologicalSpace X]
    (base : A → X) (Ω : Set X) (O : A → Set X) (D : Set A)
    (hDΩ : D ⊆ {i | base i ∈ Ω}) (hD : D.Countable)
    (hcover : ∀ x ∈ Ω, ∃ i ∈ D, x ∈ O i)
    (hopen : ∀ i, base i ∈ Ω → IsOpen (O i)) :
    let I := {i : A // base i ∈ Ω}
    let W := fun i : I => O i.val
    let E := (Subtype.val : I → A) ⁻¹' D
    E.Countable ∧ (∀ x ∈ Ω, ∃ i ∈ E, x ∈ W i) ∧
      ∀ K : Set X, IsCompact K → K ⊆ Ω →
        ∃ J : Finset I, (↑J : Set I) ⊆ E ∧ ∀ x ∈ K, ∃ i ∈ J, x ∈ W i := by
  classical
  intro I W E
  have hcount : E.Countable := hD.preimage Subtype.val_injective
  have hsub : ∀ x ∈ Ω, ∃ i ∈ E, x ∈ W i := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := hcover x hx
    let i : I := ⟨a, hDΩ ha⟩
    exact ⟨i, ha, hxa⟩
  refine ⟨hcount, hsub, ?_⟩
  intro K hK hKΩ
  have hKW : K ⊆ ⋃ i ∈ E, W i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := hsub x (hKΩ hx)
    exact mem_iUnion₂.mpr ⟨i, hi, hxi⟩
  have hW : ∀ i ∈ E, IsOpen (W i) :=
    fun i _ => hopen i.val i.property
  obtain ⟨F, hFE, hF, hKF⟩ := hK.elim_finite_subcover_image hW hKW
  refine ⟨hF.toFinset, ?_, ?_⟩
  · intro i hi
    exact hFE (hF.mem_toFinset.mp hi)
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hKF hx)
    exact ⟨i, hF.mem_toFinset.mpr hi, hxi⟩

theorem interior_windows_capture_every_lift_inside_the_strong_convergence_balls :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I₀ := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I₀ => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I₀ => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (C s).chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I₀ => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let proj := fun i : I₀ => Sum.elim (fun (a : P) (z : Model 4) => ((extChartAt (𝓡 4) a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s)) i
    ∀ (_ : S.GeometryConditions) (_ : 0 < ν),
    ∀ (Ω : Set (Completion.Ambient disk)), IsOpen Ω →
    let I := {i : I₀ // base i ∈ Ω}
    ∀ (α : I → Model 4 ≃ₜ Model 4) (r : I → ℝ),
      (∀ s, base (.inr s) ∈ Ω → ASDGeometry.normalProjection (ctr (.inr s)) = 0) →
      (∀ i, α i 0 = ctr i.val) →
      (∀ i, α i '' Metric.ball 0 (1 / 8 : ℝ) ⊆ valid i.val) →
      (∀ i, 0 < r i ∧ r i < 1 / 8) →
      let B := fun i => Metric.ball (0 : Model 4) (r i / 4)
      let V := fun i => α i ⁻¹' valid i.val
      let q := fun i => proj i.val ∘ α i
      let lifts := fun i (L : Set (Completion.Ambient disk)) => V i ∩ q i ⁻¹' L
      let T := fun (i : I) (d : ℝ) => (α i).symm '' Metric.closedBall (ctr i.val) d
      ∃ (ρ : I → ℝ) (O : I → Set (Completion.Ambient disk)) (D : Set I),
        (∀ i, 0 < ρ i ∧ Metric.closedBall (ctr i.val) (ρ i) ⊆ α i '' B i ∧
          IsCompact (T i (ρ i)) ∧ T i (ρ i) ⊆ B i ∧ B i ⊆ V i ∧
          IsOpen (V i) ∧ ContinuousOn (q i) (V i)) ∧
        (∀ i, IsOpen (O i) ∧ base i.val ∈ O i ∧ IsCompact (closure (O i)) ∧
          closure (O i) ⊆ Ω ∧
          closure (O i) ⊆ proj i.val '' Metric.closedBall (ctr i.val) (ρ i) ∧
          ∀ z ∈ valid i.val, proj i.val z ∈ closure (O i) →
            z ∈ Metric.closedBall (ctr i.val) (ρ i)) ∧
        D.Countable ∧ (∀ x ∈ Ω, ∃ i ∈ D, x ∈ O i) ∧
        (∀ i, IsCompact (lifts i (closure (O i))) ∧
          lifts i (closure (O i)) ⊆ B i ∧
          q i '' lifts i (closure (O i)) = closure (O i) ∧
          ∀ L : Set (Completion.Ambient disk), L ⊆ closure (O i) →
            lifts i L ⊆ lifts i (closure (O i)) ∧ q i '' lifts i L = L) ∧
        (∀ i, ∀ L : Set (Completion.Ambient disk), IsCompact L → L ⊆ closure (O i) →
          IsCompact (lifts i L) ∧ lifts i L ⊆ B i ∧ q i '' lifts i L = L ∧
          lifts i L = T i (ρ i) ∩ q i ⁻¹' L ∧
          α i '' lifts i L = valid i.val ∩ proj i.val ⁻¹' L ∧
          ∀ j, L ⊆ closure (O j) → ∀ x ∈ lifts i L,
            ∃ y ∈ lifts j L, y ∈ B j ∧ q i x = q j y) ∧
        ∀ K : Set (Completion.Ambient disk), IsCompact K → K ⊆ Ω →
          ∃ J : Finset I, (↑J : Set I) ⊆ D ∧ ∀ x ∈ K, ∃ i ∈ J, x ∈ O i := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I₀ C base ctr valid proj hG hν Ω hΩ I α r haxis hcenter hvalid hr B V q lifts T
  let B₀ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
  have hchoose (i : I) :
      ∃ d : ℝ, 0 < d ∧ Metric.closedBall (ctr i.val) d ⊆ α i '' B i ∧
        B i ⊆ B₀ :=
    choose_physical_radius (α i) (ctr i.val) (r i) (hcenter i) (hr i)
  choose ρ hρ hball hsmall using hchoose
  -- Extend only to instantiate the ambient-index theorem. The two
  -- extension equalities below are used before reading any fiber data.
  let α₀ : I₀ → Model 4 ≃ₜ Model 4 := fun a =>
    if h : base a ∈ Ω then α ⟨a, h⟩ else Homeomorph.refl _
  let ρ₀ : I₀ → ℝ := fun a =>
    if h : base a ∈ Ω then ρ ⟨a, h⟩ else 0
  have haeq (i : I) : α₀ i.val = α i := by
    dsimp only [α₀]
    rw [dite_eq_left i.property]
  have hdeq (i : I) : ρ₀ i.val = ρ i := by
    dsimp only [ρ₀]
    rw [dite_eq_left i.property]
  have hcore (a : I₀) (ha : base a ∈ Ω) :
      0 < ρ₀ a ∧ Metric.closedBall (ctr a) (ρ₀ a) ⊆ α₀ a '' B₀ ∧
        α₀ a '' B₀ ⊆ valid a := by
    let i : I := ⟨a, ha⟩
    change 0 < ρ₀ i.val ∧ Metric.closedBall (ctr i.val) (ρ₀ i.val) ⊆
      α₀ i.val '' B₀ ∧ α₀ i.val '' B₀ ⊆ valid i.val
    rw [haeq i, hdeq i]
    have hmap : α i '' B i ⊆ α i '' B₀ :=
      Set.image_mono (hsmall i)
    exact ⟨hρ i, (hball i).trans hmap, hvalid i⟩
  obtain ⟨W, E, hW, hEΩ, hE, hcover, hcoord, _, _⟩ :=
    interior_compact_covers_retain_all_normalized_overlap_fibers.{u}
      S hG hν Ω hΩ α₀ ρ₀ haxis hcore
  let O := fun i : I => W i.val
  let D := (Subtype.val : I → I₀) ⁻¹' E
  obtain ⟨hcount, hsub, hfin⟩ :=
    subtype_cover base Ω W E hEΩ hE hcover (fun a ha => (hW a ha).1)
  have hwindow (i : I) :
      IsOpen (O i) ∧ base i.val ∈ O i ∧ IsCompact (closure (O i)) ∧
        closure (O i) ⊆ Ω ∧
        closure (O i) ⊆ proj i.val '' Metric.closedBall (ctr i.val) (ρ i) ∧
        ∀ z ∈ valid i.val, proj i.val z ∈ closure (O i) →
          z ∈ Metric.closedBall (ctr i.val) (ρ i) := by
    rw [← hdeq i]
    exact hW i.val i.property
  have hdata (i : I) :
      0 < ρ i ∧ Metric.closedBall (ctr i.val) (ρ i) ⊆ α i '' B i ∧
        IsCompact (T i (ρ i)) ∧ T i (ρ i) ⊆ B i ∧ B i ⊆ V i ∧
        IsOpen (V i) ∧ ContinuousOn (q i) (V i) := by
    have hsmallvalid : α i '' B i ⊆ valid i.val :=
      (Set.image_mono (hsmall i)).trans (hvalid i)
    obtain ⟨hc, ht, hb⟩ :=
      carrier_in_original_coordinates (α i) (ctr i.val) (ρ i)
        (B i) (valid i.val) (hball i) hsmallvalid
    refine ⟨hρ i, hball i, hc, ht, hb, ?_⟩
    change IsOpen (α i ⁻¹' valid i.val) ∧
      ContinuousOn (proj i.val ∘ α i) (α i ⁻¹' valid i.val)
    rw [← haeq i]
    obtain ⟨_, ho, hq, _⟩ := hcoord i.val i.property
    exact ⟨ho, hq⟩
  have hfull (i : I) (L : Set (Completion.Ambient disk))
      (hL : IsCompact L) (hi : L ⊆ closure (O i)) :
      IsCompact (lifts i L) ∧ lifts i L ⊆ B i ∧ q i '' lifts i L = L ∧
        lifts i L = T i (ρ i) ∩ q i ⁻¹' L ∧
        α i '' lifts i L = valid i.val ∩ proj i.val ⁻¹' L := by
    have hparent :
        IsCompact (lifts i L) ∧ q i '' lifts i L = L := by
      change IsCompact ((α i ⁻¹' valid i.val) ∩ (proj i.val ∘ α i) ⁻¹' L) ∧
        (proj i.val ∘ α i) '' ((α i ⁻¹' valid i.val) ∩
          (proj i.val ∘ α i) ⁻¹' L) = L
      rw [← haeq i]
      obtain ⟨hc, _, him, _⟩ := (hcoord i.val i.property).2.2.2 L hL hi
      exact ⟨hc, him⟩
    obtain ⟨_, _, _, ht, hb, _, _⟩ := hdata i
    obtain ⟨_, _, _, _, _, hall⟩ := hwindow i
    obtain ⟨hAT, heq, hphysical⟩ :=
      full_fiber_on_carrier (α i) (ctr i.val) (ρ i) (valid i.val)
        (proj i.val) (closure (O i)) L (ht.trans hb) hall hi
    exact ⟨hparent.1, hAT.trans ht, hparent.2, heq, hphysical⟩
  -- The closed window gives a single compact set on which a uniform
  -- margin may be chosen before either K or a pair of indices is fixed.
  have hmaster (i : I) :
      IsCompact (lifts i (closure (O i))) ∧
        lifts i (closure (O i)) ⊆ B i ∧
        q i '' lifts i (closure (O i)) = closure (O i) ∧
        ∀ L : Set (Completion.Ambient disk), L ⊆ closure (O i) →
          lifts i L ⊆ lifts i (closure (O i)) ∧ q i '' lifts i L = L := by
    have hclosed : IsCompact (closure (O i)) := (hwindow i).2.2.1
    obtain ⟨hc, hb, him, _, _⟩ :=
      hfull i (closure (O i)) hclosed (Set.Subset.refl _)
    refine ⟨hc, hb, him, ?_⟩
    intro L hL
    have hmono : lifts i L ⊆ lifts i (closure (O i)) := by
      intro x hx
      exact ⟨hx.1, hL hx.2⟩
    refine ⟨hmono, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    · intro p hp
      have hmem : p ∈ q i '' lifts i (closure (O i)) := by
        rw [him]
        exact hL hp
      obtain ⟨x, hx, hxp⟩ := hmem
      have hxL : q i x ∈ L := by
        rw [hxp]
        exact hp
      exact ⟨x, ⟨hx.1, hxL⟩, hxp⟩
  refine ⟨ρ, O, D, hdata, hwindow, hcount, hsub, hmaster, ?_, hfin⟩
  intro i L hL hi
  obtain ⟨hc, hB, him, hcut, hphys⟩ := hfull i L hL hi
  refine ⟨hc, hB, him, hcut, hphys, ?_⟩
  intro j hj x hx
  obtain ⟨_, hBj, himj, _, _⟩ := hfull j L hL hj
  have hmem : q i x ∈ q j '' lifts j L := by
    rw [himj]
    exact hx.2
  obtain ⟨y, hy, hyx⟩ := hmem
  exact ⟨y, hy, hBj hy, hyx.symm⟩

end KnotHolonomy.ProofExecution20261113.OriginalInteriorWindowsCaptureEveryLiftInsideTheStrongConvergenceBalls
