import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature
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
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput EndRestrictionRelation)

open KnotHolonomy.FullContracts20261013.FloerPerturbations
open private endSlice end_slice_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
set_option synthInstance.maxHeartbeats 1200000
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalEachActualEndTorusHasSimultaneousUniformVelocitiesInTheLiftAndTheOrdinaryChart

universe u

/-- The slot can be held fixed while varying both disk and time. -/
private theorem fixed_slot
    {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (a : Y → Fin n) (ha : Continuous a) (y : Y) :
    ∀ᶠ z in 𝓝 y, a z = a y := by
  have h : IsOpen ({a y} : Set (Fin n)) := isOpen_discrete _
  exact ha.continuousAt.eventually_mem (h.mem_nhds (mem_singleton _))

/-- At a disk boundary point we have a germ, with no uniform open domain
of smoothness prescribed. Recover the derivative at nearby points only
when their own germs have been supplied. -/
private theorem time_germ
    (F : ℝ × ℂ → Model 4) (p : ℝ × ℂ)
    (hp : ContDiffAt ℝ ∞ F p) :
    ∃ d : ℝ, 0 ≤ d ∧
      ∀ᶠ r in 𝓝 p, ContDiffAt ℝ ∞ F r →
        ∃ w : Model 4, HasDerivAt (fun s => F (s, r.2)) w r.1 ∧ ‖w‖ ≤ d := by
  let a : ℝ × ℂ := (1, 0)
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
  let line : ℝ → ℝ × ℂ := fun s => (s, r.2)
  have hline : HasDerivAt line a r.1 :=
    (hasDerivAt_id' r.1).prodMk (hasDerivAt_const r.1 r.2)
  have hD : HasFDerivAt F (fderiv ℝ F r) (line r.1) :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  exact hD.comp_hasDerivAt r.1 hline

/-- Combine the two local estimates before making any finite choice.
The constant accompanying the second reading can be signed. -/
private theorem paired_germs
    (F G : ℝ × ℂ → Model 4) (p : ℝ × ℂ) (c : ℝ)
    (hp : ContDiffAt ℝ ∞ F p) (hq : ContDiffAt ℝ ∞ G p) :
    ∃ d : ℝ, 0 ≤ d ∧
      ∀ᶠ r in 𝓝 p, ContDiffAt ℝ ∞ F r → ContDiffAt ℝ ∞ G r →
        ∃ v w : Model 4,
          HasDerivAt (fun s => F (s, r.2)) v r.1 ∧
          HasDerivAt (fun s => G (s, r.2)) w r.1 ∧
          (∀ k, ‖v k‖ ≤ d) ∧ c * (∑ k : Fin 4, ‖w k‖) ≤ d := by
  obtain ⟨b, hb, hF⟩ := time_germ F p hp
  obtain ⟨e, he, hG⟩ := time_germ G p hq
  let E := ∑ _k : Fin 4, e
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => he)
  have hc : 0 ≤ |c| * E := mul_nonneg (abs_nonneg _) hE
  refine ⟨b + |c| * E, add_nonneg hb hc, ?_⟩
  filter_upwards [hF, hG] with r hr hs
  intro hFr hGr
  obtain ⟨v, hv, hvb⟩ := hr hFr
  obtain ⟨w, hw, hwe⟩ := hs hGr
  refine ⟨v, w, hv, hw, ?_, ?_⟩
  · intro k
    exact ((PiLp.norm_apply_le v k).trans hvb).trans (le_add_of_nonneg_right hc)
  · have hwE : (∑ k : Fin 4, ‖w k‖) ≤ E :=
      Finset.sum_le_sum (fun k _ => (PiLp.norm_apply_le w k).trans hwe)
    have hw0 : 0 ≤ ∑ k : Fin 4, ‖w k‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    calc
      c * (∑ k : Fin 4, ‖w k‖) ≤ |c| * E :=
        mul_le_mul (le_abs_self _) hwE hw0 (abs_nonneg _)
      _ ≤ b + |c| * E := le_add_of_nonneg_left hb

/-- A centre contributes one label and one nonnegative cost. Select an
interior containing the parameter and retain both data from that centre. -/
private theorem finite_choice
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {J : Type*} (R : J → ℝ → Y → Prop)
    (h : ∀ y : Y, ∃ j d, 0 ≤ d ∧ ∀ᶠ z in 𝓝 y, R j d z) :
    ∃ (σ : Y → J) (d : Y → ℝ) (D : ℝ),
      0 ≤ D ∧ (∀ y, d y ≤ D) ∧ ∀ y, R (σ y) (d y) y := by
  choose j b hb hR using h
  let V := fun y => {z | R (j y) (b y) z}
  let W := fun y => interior (V y)
  have hcov : (univ : Set Y) ⊆ ⋃ y, W y := by
    intro y _
    exact mem_iUnion.mpr ⟨y, mem_interior_iff_mem_nhds.mpr (hR y)⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover W
    (fun _ => isOpen_interior) hcov
  have hsel : ∀ y : Y, ∃ i : Y, i ∈ I ∧ y ∈ V i := by
    intro y
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hI (mem_univ y))
    obtain ⟨hzI, hy⟩ := mem_iUnion.mp hz
    exact ⟨z, hzI, interior_subset hy⟩
  choose i hi hmem using hsel
  refine ⟨fun y => j (i y), fun y => b (i y), ∑ z ∈ I, b z,
    Finset.sum_nonneg (fun z _ => hb z), ?_, hmem⟩
  intro y
  exact Finset.single_le_sum (f := b) (fun z _ => hb z) (hi y)


theorem the_same_compact_family_of_end_curves_has_one_choice_of_patches_and_two_uniformly_bounded_velocities :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (side : Bool) (r : Completion.PositiveTime)
    (g : IntrinsicGenerator (ASDGeometry.endKnot (K := Knot) side)),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
    let q := endSlice S.completion side r
    let I₀ := Icc (0 : ℝ) 1
    let Δ := {z : ℂ | ‖z‖ ≤ 1}
    let Y := ULift.{u} (Fin g.arity × ↥Δ × ↥I₀)
    let τ := fun y : Y => y.down.2.2.val
    let β := fun y : Y => g.tori.curve y.down.1 y.down.2.1.val
    let γ := fun y : Y => q ∘ β y
    let p := fun y : Y => γ y (τ y)
    (∀ y, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (β y)) ∧
    (∀ y, ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ (γ y)) ∧
    IsCompact (range (fun y => (p y).val)) ∧
    ∀ (J : Type u) (U : J → Set (P S)) (H L : J → P S → Model 4) (C : J → ℝ),
      (∀ j, IsOpen (U j)) →
      (∀ j, ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ (H j) (U j)) →
      (∀ j, ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ (L j) (U j)) →
      (∀ y, ∃ j, p y ∈ U j) →
      ∃ (σ : Y → J) (v w : Y → Model 4) (D : ℝ),
        0 ≤ D ∧ (∀ y, p y ∈ U (σ y)) ∧
        (∀ y, HasDerivAt (fun s => H (σ y) (γ y s)) (v y) (τ y)) ∧
        (∀ y, HasDerivAt (fun s => L (σ y) (γ y s)) (w y) (τ y)) ∧
        (∀ y j, ‖v y j‖ ≤ D) ∧
        (∀ y, C (σ y) * (∑ j : Fin 4, ‖w y j‖) ≤ D) := by
  intro Knot disk ν omega S side r g
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro Z q I₀ Δ Y τ β γ p
  have hβ : ∀ y, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (β y) := by
    intro y
    exact g.tori.curve_smooth y.down.1 y.down.2.1.val y.down.2.1.property
  have hq : ContMDiff (𝓡 3) (𝓡 4) ∞ q :=
    end_slice_smooth S.completion side r
  have hγ : ∀ y, ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ (γ y) :=
    fun y => hq.comp (hβ y)
  have he : Δ = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp [Δ, Metric.mem_closedBall, dist_zero_right]
  have hc : IsCompact Δ := by
    rw [he]
    exact isCompact_closedBall _ _
  let _ : CompactSpace ↥Δ := isCompact_iff_compactSpace.mp hc
  let _ : CompactSpace ↥I₀ :=
    isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact I₀)
  let a : Y → Fin g.arity := fun y => y.down.1
  let x : Y → ℂ := fun y => y.down.2.1.val
  let t : Y → ℝ × ℂ := fun y => (τ y, x y)
  have hd : Continuous (fun y : Y => y.down) := continuous_uliftDown
  have ha : Continuous a := continuous_fst.comp hd
  have hx : Continuous x :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp hd))
  have hτ : Continuous τ :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp hd))
  have ht : Continuous t := hτ.prodMk hx
  -- At every point of the closed disk the original two-variable map
  -- supplies a germ, including at both endpoints of the time interval.
  let Q := fun i => (q : Z → P S) ∘ g.tori.q i
  have hQ : ∀ i y, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ (Q i) (t y) := by
    intro i y
    have hg : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (g.tori.q i) (t y) :=
      g.tori.smooth_at i (τ y) (x y) y.down.2.1.property
    exact (hq (g.tori.q i (t y))).comp (t y) hg
  have hp : Continuous p := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hfixed : ContinuousAt (Q (a y) ∘ t) y :=
      (hQ (a y) y).continuousAt.comp ht.continuousAt
    apply hfixed.congr
    filter_upwards [fixed_slot a ha y] with z hz
    change Q (a y) (t z) = Q (a z) (t z)
    rw [hz]
  have himage : IsCompact (range (fun y => (p y).val)) :=
    isCompact_range (continuous_subtype_val.comp hp)
  refine ⟨hβ, hγ, himage, ?_⟩
  intro J U H L C hU hH hL hcover
  -- Apply the two readings to precisely the same end-slice germ.
  have hjoint : ∀ (A : J → P S → Model 4),
      (∀ j, ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ (A j) (U j)) →
      ∀ j y, p y ∈ U j →
      ContDiffAt ℝ ∞ (A j ∘ Q (a y)) (t y) := by
    intro A hA j y hy
    have houter : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ (A j)
        (Q (a y) (t y)) :=
      (hA j).contMDiffAt ((hU j).mem_nhds hy)
    exact contMDiffAt_iff_contDiffAt.mp (houter.comp (t y) (hQ (a y) y))
  let R := fun (j : J) (b : ℝ) (z : Y) =>
    p z ∈ U j ∧ ∃ v w : Model 4,
      HasDerivAt (fun s => H j (γ z s)) v (τ z) ∧
      HasDerivAt (fun s => L j (γ z s)) w (τ z) ∧
      (∀ k, ‖v k‖ ≤ b) ∧ C j * (∑ k : Fin 4, ‖w k‖) ≤ b
  have hlocal : ∀ y : Y, ∃ j b, 0 ≤ b ∧ ∀ᶠ z in 𝓝 y, R j b z := by
    intro y
    obtain ⟨j, hy⟩ := hcover y
    obtain ⟨b, hb, hnear⟩ := paired_germs
      (H j ∘ Q (a y)) (L j ∘ Q (a y)) (t y) (C j)
      (hjoint H hH j y hy) (hjoint L hL j y hy)
    refine ⟨j, b, hb, ?_⟩
    have hu : ∀ᶠ z in 𝓝 y, p z ∈ U j :=
      hp.continuousAt.eventually_mem ((hU j).mem_nhds hy)
    have htend : Tendsto t (𝓝 y) (𝓝 (t y)) := ht.continuousAt
    filter_upwards [hu, fixed_slot a ha y, htend.eventually hnear]
      with z hz heq hbound
    refine ⟨hz, ?_⟩
    rw [← heq] at hbound
    exact hbound (hjoint H hH j z hz) (hjoint L hL j z hz)
  obtain ⟨σ, d, D, hD, hdD, hchosen⟩ := finite_choice R hlocal
  have hmem : ∀ y, p y ∈ U (σ y) :=
    fun y => (hchosen y).1
  have hpair : ∀ y, ∃ v w : Model 4,
      HasDerivAt (fun s => H (σ y) (γ y s)) v (τ y) ∧
      HasDerivAt (fun s => L (σ y) (γ y s)) w (τ y) ∧
      (∀ k, ‖v k‖ ≤ d y) ∧ C (σ y) * (∑ k : Fin 4, ‖w k‖) ≤ d y :=
    fun y => (hchosen y).2
  choose v w hv hw hvd hwd using hpair
  refine ⟨σ, v, w, D, hD, hmem, hv, hw, ?_, ?_⟩
  · intro y k
    exact (hvd y k).trans (hdD y)
  · intro y
    exact (hwd y).trans (hdD y)


end KnotHolonomy.ProofExecution20261113.OriginalEachActualEndTorusHasSimultaneousUniformVelocitiesInTheLiftAndTheOrdinaryChart
