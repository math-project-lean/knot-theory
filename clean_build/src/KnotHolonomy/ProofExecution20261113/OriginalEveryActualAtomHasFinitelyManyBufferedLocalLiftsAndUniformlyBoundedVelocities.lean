import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open scoped Classical
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryActualAtomHasFinitelyManyBufferedLocalLiftsAndUniformlyBoundedVelocities

universe u

/-- A discrete slot can be frozen even if the other coordinates vary. -/
private theorem slot_fixed_near
    {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (a : Y → Fin n) (ha : Continuous a) (y : Y) :
    ∀ᶠ z in 𝓝 y, a z = a y := by
  have h : IsOpen ({a y} : Set (Fin n)) := isOpen_discrete _
  exact ha.continuousAt.eventually_mem (h.mem_nhds (mem_singleton _))

/-- Joint smoothness gives the full two-sided velocity, and continuity of
that velocity at the centre gives a local bound for the same derivative. -/
private theorem joint_time_estimate
    (F : Model 4 × ℝ → Model 4) (p : Model 4 × ℝ)
    (hp : ContDiffAt ℝ ∞ F p) :
    ∃ d : ℝ, 0 ≤ d ∧
      ∀ᶠ r in 𝓝 p, ContDiffAt ℝ ∞ F r →
        ∃ w : Model 4, HasDerivAt (fun s => F (r.1, s)) w r.2 ∧ ‖w‖ ≤ d := by
  let a : Model 4 × ℝ := (0, 1)
  let V := fun r => fderiv ℝ F r a
  have hV : ContinuousAt V p :=
    (hp.continuousAt_fderiv (by simp)).clm_apply
      (continuousAt_const (y := a))
  let d := ‖V p‖ + 1
  have hd : ‖V p‖ < d := lt_add_one _
  refine ⟨d, (norm_nonneg _).trans hd.le, ?_⟩
  have hsmall : ∀ᶠ r in 𝓝 p, ‖V r‖ < d :=
    hV.norm.eventually_lt (continuousAt_const (y := d)) hd
  filter_upwards [hsmall] with r hr
  intro hF
  refine ⟨V r, ?_, hr.le⟩
  let L : ℝ → Model 4 × ℝ := fun s => (r.1, s)
  have hL : HasDerivAt L a r.2 :=
    (hasDerivAt_const r.2 r.1).prodMk (hasDerivAt_id' r.2)
  have hD : HasFDerivAt F (fderiv ℝ F r) (L r.2) :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  exact hD.comp_hasDerivAt r.2 hL

/-- Retain the label and bound attached to the centre on a whole compact
neighbourhood. The interiors still cover, so the finite choice may be
made among centres, without assuming that the space has a point. -/
private theorem finite_buffered_choice
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {J : Type*} (R : J → ℝ → Y → Prop)
    (h : ∀ y : Y, ∃ j d, 0 ≤ d ∧ ∀ᶠ z in 𝓝 y, R j d z) :
    ∃ (I : Finset Y) (e : ↥I → J) (K : ↥I → Set Y) (σ : Y → ↥I)
      (d : ↥I → ℝ),
      (∀ i, IsCompact (K i)) ∧
      (∀ y, y ∈ K (σ y)) ∧
      (∀ i, 0 ≤ d i) ∧
      (∀ i, ∀ z ∈ K i, R (e i) (d i) z) := by
  choose j b hb hR using h
  have hclosed : ∀ y : Y, ∃ C : Set Y,
      C ∈ 𝓝 y ∧ IsClosed C ∧ C ⊆ {z | R (j y) (b y) z} := by
    intro y
    exact exists_mem_nhds_isClosed_subset (hR y)
  choose C hC hc hs using hclosed
  let W := fun y => interior (C y)
  have hcov : (univ : Set Y) ⊆ ⋃ y, W y := by
    intro y _
    exact mem_iUnion.mpr ⟨y, mem_interior_iff_mem_nhds.mpr (hC y)⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover W
    (fun _ => isOpen_interior) hcov
  have hsel : ∀ y : Y, ∃ i : ↥I, y ∈ C i.val := by
    intro y
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hI (mem_univ y))
    obtain ⟨hzI, hy⟩ := mem_iUnion.mp hz
    exact ⟨⟨z, hzI⟩, interior_subset hy⟩
  choose σ hσ using hsel
  exact ⟨I, fun i => j i.val, fun i => C i.val, σ, fun i => b i.val,
    fun i => (hc i.val).isCompact, hσ, fun i => hb i.val,
    fun i _ hz => hs i.val hz⟩

/-- Take the velocity in the chosen reading, point by point. Summing
nonnegative bounds also works for an empty family. -/
private theorem selected_velocities
    {Y : Type*} {I : Type*} [Fintype I]
    (σ : Y → I) (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (f : Y → ℝ → Model 4) (τ : Y → ℝ)
    (h : ∀ y, ∃ w, HasDerivAt (f y) w (τ y) ∧ ‖w‖ ≤ d (σ y)) :
    ∃ v : Y → Model 4, (∀ y, HasDerivAt (f y) (v y) (τ y)) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ y j, ‖v y j‖ ≤ D := by
  choose v hv hb using h
  refine ⟨v, hv, ∑ i, d i, Finset.sum_nonneg (fun i _ => hd i), ?_⟩
  intro y j
  have hle : d (σ y) ≤ ∑ i, d i :=
    Finset.single_le_sum (f := d) (fun i _ => hd i) (Finset.mem_univ _)
  exact (PiLp.norm_apply_le (v y) j).trans ((hb y).trans hle)

theorem one_finite_choice_of_compact_loop_patches_controls_the_same_velocity_in_every_selected_local_reading :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (J : Type u) (U : J → Set (P S)) (H : J → P S → Model 4),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let I₀ := Icc (0 : ℝ) 1
    let Y := ↥(tsupport X.ζ) × Fin X.arity × ↥I₀
    let τ := fun y : Y => y.2.2.val
    let c := extChartAt (𝓡 4) X.baseChart
    let γ := fun (y : Y) s => X.Q y.2.1 (c y.1.val, s)
    let q := fun y => γ y (τ y)
    (∀ j, IsOpen (U j)) →
    (∀ j, ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ (H j) (U j)) →
    (∀ p ∈ originalWholeLoopImage S X, ∃ j, p ∈ U j) →
    Continuous q ∧
    ∃ (I : Finset Y) (e : ↥I → J) (K : ↥I → Set Y) (σ : Y → ↥I) (v : Y → Model 4),
      (∀ i, IsCompact (K i) ∧ MapsTo q (K i) (U (e i))) ∧
      (∀ y, y ∈ K (σ y)) ∧
      (∀ y, ∀ᶠ s in 𝓝 (τ y), γ y s ∈ U (e (σ y))) ∧
      (∀ y, HasDerivAt (fun s => H (e (σ y)) (γ y s)) (v y) (τ y)) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ y j, ‖v y j‖ ≤ D := by
  intro Knot disk ν omega S X J U H
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro I₀ Y τ c γ q hU hH hcover
  let : CompactSpace ↥(tsupport X.ζ) :=
    isCompact_iff_compactSpace.mp X.compactζ.isCompact
  let : CompactSpace ↥I₀ :=
    isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact I₀)
  let a : Y → Fin X.arity := fun y => y.2.1
  let x : Y → Model 4 := fun y => c y.1.val
  let p : Y → Model 4 × ℝ := fun y => (x y, τ y)
  have ha : Continuous a := continuous_fst.comp continuous_snd
  have ht : Continuous τ :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hc : ContinuousOn c (tsupport X.ζ) :=
    (continuousOn_extChartAt _).mono (fun z hz => (X.support_reads z hz).1)
  have hx : Continuous x :=
    (continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_fst
  have hp : Continuous p := hx.prodMk ht
  have hcore : ∀ y, p y ∈ X.parameterTimeOpen := by
    intro y
    exact X.time_covers_core
      ⟨(X.support_reads y.1.val y.1.property).2, y.2.2.property⟩
  have hQ : ∀ i y, ContMDiffAt 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞
      (X.Q i) (p y) := by
    intro i y
    exact (X.smoothQ i).contMDiffAt (X.time_isOpen.mem_nhds (hcore y))
  have hq : Continuous q := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hfixed : ContinuousAt (X.Q (a y) ∘ p) y :=
      (hQ (a y) y).continuousAt.comp hp.continuousAt
    apply hfixed.congr
    filter_upwards [slot_fixed_near a ha y] with z hz
    change X.Q (a y) (p z) = X.Q (a z) (p z)
    rw [hz]
  refine ⟨hq, ?_⟩
  have hwhole : ∀ y, q y ∈ originalWholeLoopImage S X := by
    intro y
    apply mem_iUnion.mpr
    refine ⟨a y, ?_⟩
    exact ⟨(y.1.val, τ y), ⟨y.1.property, y.2.2.property⟩, rfl⟩
  let F := fun j i => H j ∘ X.Q i
  have hjoint : ∀ j y, q y ∈ U j →
      ContDiffAt ℝ ∞ (F j (a y)) (p y) := by
    intro j y hy
    have houter : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ (H j)
        (X.Q (a y) (p y)) :=
      (hH j).contMDiffAt ((hU j).mem_nhds hy)
    exact contMDiffAt_iff_contDiffAt.mp (houter.comp (p y) (hQ (a y) y))
  -- Every member of the patch has its own derivative, taken in the
  -- reading assigned to the centre, with a common bound for this patch.
  let R := fun (j : J) (b : ℝ) (z : Y) =>
    q z ∈ U j ∧ ∃ w : Model 4,
      HasDerivAt (fun s => H j (γ z s)) w (τ z) ∧ ‖w‖ ≤ b
  have hlocal : ∀ y : Y, ∃ j b, 0 ≤ b ∧ ∀ᶠ z in 𝓝 y, R j b z := by
    intro y
    obtain ⟨j, hy⟩ := hcover _ (hwhole y)
    obtain ⟨b, hb, hnear⟩ :=
      joint_time_estimate (F j (a y)) (p y) (hjoint j y hy)
    refine ⟨j, b, hb, ?_⟩
    have hu : ∀ᶠ z in 𝓝 y, q z ∈ U j :=
      hq.continuousAt.eventually_mem ((hU j).mem_nhds hy)
    have htend : Tendsto p (𝓝 y) (𝓝 (p y)) := hp.continuousAt
    filter_upwards [hu, slot_fixed_near a ha y, htend.eventually hnear]
      with z hz heq hbound
    refine ⟨hz, ?_⟩
    rw [← heq] at hbound
    exact hbound (hjoint j z hz)
  obtain ⟨I, e, K, σ, d, hK, hσ, hd, hR⟩ :=
    finite_buffered_choice R hlocal
  have hmaps : ∀ i, MapsTo q (K i) (U (e i)) := by
    intro i z hz
    exact (hR i z hz).1
  have hstay : ∀ y, ∀ᶠ s in 𝓝 (τ y), γ y s ∈ U (e (σ y)) := by
    intro y
    have hγ : Continuous (γ y) := (X.smoothSlices (a y) (x y)).continuous
    have hmem : γ y (τ y) ∈ U (e (σ y)) :=
      hmaps (σ y) (hσ y)
    exact hγ.continuousAt.eventually_mem ((hU _).mem_nhds hmem)
  let f : Y → ℝ → Model 4 := fun y s => H (e (σ y)) (γ y s)
  have hchosen : ∀ y, ∃ w, HasDerivAt (f y) w (τ y) ∧ ‖w‖ ≤ d (σ y) :=
    fun y => (hR (σ y) y (hσ y)).2
  obtain ⟨v, hv, hD⟩ := selected_velocities σ d hd f τ hchosen
  exact ⟨I, e, K, σ, v, fun i => ⟨hK i, hmaps i⟩, hσ, hstay, hv, hD⟩

end KnotHolonomy.ProofExecution20261113.OriginalEveryActualAtomHasFinitelyManyBufferedLocalLiftsAndUniformlyBoundedVelocities
