import KnotHolonomy.ProofExecution20261113.OriginalEndGraphCoreIsApproximatedByCompactCoresInBothPhysicalRows
import KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveRecoversItsPhysicalCurl
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualLinearCore
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000
open Set Filter Function MeasureTheory Manifold
open scoped ENNReal Topology ContDiff Manifold
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveRecoversItsPhysicalCurl
open KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualLinearCore

open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.ProofExecution20261113.OriginalEndGraphCoreIsApproximatedByCompactCoresInBothPhysicalRows

namespace KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveHasSpatiallyCompactSmoothFiniteCellLimits

-- Restricting a dense family is legitimate if every original point is
-- approached by members of the restricted family in the same topology.
private theorem dense_restriction {D X : Type} [TopologicalSpace X]
    (g : D → X) (P : D → Prop) (hd : DenseRange g)
    (hseq : ∀ c : D, ∃ b : ℕ → D, (∀ k, P (b k)) ∧
      Tendsto (fun k => g (b k)) atTop (𝓝 (g c))) :
    DenseRange (fun c : Subtype P => g c.val) := by
  let f := fun c : Subtype P => g c.val
  have hs : range g ⊆ closure (range f) := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨b, hb, hlim⟩ := hseq c
    have hclosed : IsClosed (closure (range f)) := isClosed_closure
    apply hclosed.mem_of_tendsto hlim
    refine Eventually.of_forall fun k => subset_closure ?_
    exact ⟨⟨b k, hb k⟩, rfl⟩
  intro x
  exact closure_minimal hs isClosed_closure (hd x)

-- The cutoff convergence is stated in the ambient graph product. The
-- submodule has its induced topology, so no change of norm is necessary.
private theorem compact_core_sequence (K : Representative) (n : ℕ) (hnpos : 0 < n)
    (hn : (n : ℝ) ≠ 0) :
    let X := ↥(closedGraph K n hn)
    let C := Core K n hn
    let inGraph := fun c : C => (⟨graphRead K n hn c,
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨c, rfl⟩)⟩ : X)
    let P := fun c : C => IsCompact (closure {q : Complement K | c.val q ≠ 0})
    ∀ c : C, ∃ b : ℕ → C, (∀ k, P (b k)) ∧
      Tendsto (fun k => inGraph (b k)) atTop (𝓝 (inGraph c)) := by
  intro X C inGraph P c
  obtain ⟨b, _, hb, _, _, _, _, hlim⟩ :=
    (end_graph_core_is_approximated_by_compact_cores_in_both_physical_rows K n hnpos hn).1 c
  refine ⟨b, hb, ?_⟩
  apply tendsto_subtype_rng.mpr
  exact hlim

-- The closure of the compact-core image contains the entire original
-- core image, which is dense by linearity of the actual smooth core.
private theorem compact_core_dense (K : Representative) (n : ℕ) (hnpos : 0 < n)
    (hn : (n : ℝ) ≠ 0) :
    let X := ↥(closedGraph K n hn)
    let C := Core K n hn
    let inGraph := fun c : C => (⟨graphRead K n hn c,
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨c, rfl⟩)⟩ : X)
    let P := fun c : C => IsCompact (closure {q : Complement K | c.val q ≠ 0})
    DenseRange (fun c : Subtype P => inGraph c.val) := by
  intro X C inGraph P
  have hd : DenseRange inGraph :=
    (the_original_end_scalar_one_form_graph_has_its_actual_linear_core K n hnpos hn).2.2.2.2.1
  exact dense_restriction inGraph P hd (compact_core_sequence K n hnpos hn)

-- An endpoint of the cell need only have a relative neighborhood of
-- approximation. Outside the cell the ambient open set imposes no bound.
private theorem local_approximation {X : Type} [NormedAddCommGroup X]
    (β : ℝ → X) (l r : ℝ) (hc : ContinuousOn β (Icc l r))
    (t : ℝ) (ht : t ∈ Icc l r) (x : X) (ε : ℝ) (hx : dist (β t) x < ε) :
    t ∈ interior {s : ℝ | s ∈ Icc l r → dist (β s) x < ε} := by
  apply mem_interior_iff_mem_nhds.mpr
  have hball : Metric.ball x ε ∈ 𝓝 (β t) :=
    Metric.isOpen_ball.mem_nhds (show β t ∈ Metric.ball x ε from hx)
  obtain ⟨v, hv, hv'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((hc t ht).preimage_mem_nhdsWithin hball)
  exact mem_of_superset hv fun s hs hs' => hv' ⟨hs, hs'⟩

-- Retain the actual indices when extracting a finite subcover. This
-- works even when distinct cores represent the same graph element.
private theorem finite_cell_cover {C : Type} (l r : ℝ)
    (U : C → Set ℝ) (ho : ∀ c, IsOpen (U c))
    (hcover : Icc l r ⊆ ⋃ c, U c) :
    ∃ (m : ℕ) (b : Fin m → C), Icc l r ⊆ ⋃ i, U (b i) := by
  classical
  obtain ⟨d, hd⟩ := isCompact_Icc.elim_finite_subcover U ho hcover
  let b : Fin d.card → C := fun i => (d.equivFin.symm i).val
  refine ⟨d.card, b, ?_⟩
  intro t ht
  obtain ⟨c, h⟩ := mem_iUnion.mp (hd ht)
  obtain ⟨hc, htc⟩ := mem_iUnion.mp h
  refine mem_iUnion.mpr ⟨d.equivFin ⟨c, hc⟩, ?_⟩
  simpa only [b, Equiv.symm_apply_apply] using htc

private theorem approximation_cover {C X : Type} [NormedAddCommGroup X]
    (g : C → X) (hd : DenseRange g)
    (β : ℝ → X) (l r : ℝ) (hl : 1 < l) (hc : ContinuousOn β (Icc l r))
    (ε : ℝ) (he : 0 < ε) :
    ∃ (m : ℕ) (b : Fin m → C) (U : Fin m → Set ℝ),
      (∀ i, IsOpen (U i)) ∧
      (Icc l r ⊆ ⋃ i, U i) ∧
      (∀ i, U i ⊆ Ioo 1 (r + 1)) ∧
      ∀ i, ∀ t ∈ U i, t ∈ Icc l r → dist (β t) (g (b i)) < ε := by
  let U := fun c : C => Ioo 1 (r + 1) ∩
    interior {s : ℝ | s ∈ Icc l r → dist (β s) (g c) < ε}
  have ho : ∀ c, IsOpen (U c) := fun _ => isOpen_Ioo.inter isOpen_interior
  have hcover : Icc l r ⊆ ⋃ c, U c := by
    intro t ht
    obtain ⟨c, hct⟩ := hd.exists_dist_lt (β t) he
    have ht' : t ∈ Ioo 1 (r + 1) :=
      ⟨hl.trans_le ht.1, ht.2.trans_lt (lt_add_one r)⟩
    exact mem_iUnion.mpr ⟨c, ht', local_approximation β l r hc t ht (g c) ε hct⟩
  obtain ⟨m, b, hb⟩ := finite_cell_cover l r U ho hcover
  refine ⟨m, b, fun i => U (b i), fun i => ho (b i), hb, ?_, ?_⟩
  · intro i t ht
    exact ht.1
  · intro i t ht ht'
    exact interior_subset ht.2 ht'

-- The smooth weights are constructed on the whole time axis. Retain
-- subordination to control every nonzero summand on the closed cell.
private theorem cell_partition {m : ℕ} (l r : ℝ) (U : Fin m → Set ℝ)
    (ho : ∀ i, IsOpen (U i)) (hcover : Icc l r ⊆ ⋃ i, U i)
    (hbound : ∀ i, U i ⊆ Ioo 1 (r + 1)) :
    ∃ w : Fin m → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (w i) ∧ HasCompactSupport (w i) ∧ tsupport (w i) ⊆ Ioi 1) ∧
      (∀ i, tsupport (w i) ⊆ U i) ∧
      (∀ i t, 0 ≤ w i t) ∧
      ∀ t ∈ Icc l r, ∑ᶠ i, w i t = 1 := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℝ)
    isClosed_Icc U ho hcover
  refine ⟨fun i => ρ i, ?_, fun i => hρ i, fun i t => ρ.nonneg i t,
    fun _ ht => ρ.sum_eq_one ht⟩
  intro i
  have hsub : tsupport (ρ i) ⊆ Ioo 1 (r + 1) :=
    fun _ ht => hbound i (hρ i ht)
  refine ⟨contMDiff_iff_contDiff.mp (ρ i).contMDiff, ?_, fun _ ht => (hsub ht).1⟩
  exact (isCompact_Icc (a := (1 : ℝ)) (b := r + 1)).of_isClosed_subset
    (isClosed_tsupport _) (fun _ ht => Ioo_subset_Icc_self (hsub ht))

private theorem weighted_error {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} (x : Fin m → X) (w : Fin m → ℝ) (y : X) (ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ᶠ i, w i = 1)
    (he : ∀ i, w i ≠ 0 → dist y (x i) < ε) :
    ‖(∑ i, w i • x i) - y‖ < ε := by
  have h := (convex_ball y ε).finsum_mem (z := x) hw hs (by
    intro i hi
    exact Metric.mem_ball.mpr ((dist_comm _ _).trans_lt (he i hi)))
  simpa only [finsum_eq_sum_of_fintype, Metric.mem_ball, dist_eq_norm] using h

private theorem finite_weights :
    ∀ (C X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (inGraph : C → X),
    DenseRange inGraph →
    ∀ (β : ℝ → X) (l r : ℝ), 1 < l → l ≤ r → ContinuousOn β (Icc l r) →
    ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (b : Fin m → C) (w : Fin m → ℝ → ℝ),
        (∀ i, ContDiff ℝ ∞ (w i) ∧ HasCompactSupport (w i) ∧ tsupport (w i) ⊆ Ioi 1) ∧
        ∀ t ∈ Icc l r, ‖(∑ i, w i t • inGraph (b i)) - β t‖ < ε := by
  classical
  intro C X _ _ g hd β l r hl _ hc ε he
  obtain ⟨m, b, U, ho, hcover, hbound, heval⟩ :=
    approximation_cover g hd β l r hl hc ε he
  obtain ⟨w, hw, hsub, hnonneg, hsum⟩ := cell_partition l r U ho hcover hbound
  refine ⟨m, b, w, hw, ?_⟩
  intro t ht
  refine weighted_error (fun i => g (b i)) (fun i => w i t) (β t) ε
    (fun i => hnonneg i t) (hsum t ht) ?_
  intro i hi
  exact heval i t (hsub i (subset_tsupport _ hi)) ht

-- Choose the indices in the subtype before passing to a time sequence.
-- Forgetting that subtype preserves the actual core, including its jets.
private theorem restricted_weights {D X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : D → X) (P : D → Prop)
    (hd : DenseRange (fun c : Subtype P => g c.val))
    (β : ℝ → X) (l r : ℝ) (hl : 1 < l) (hr : l ≤ r)
    (hc : ContinuousOn β (Icc l r)) (ε : ℝ) (he : 0 < ε) :
    ∃ (m : ℕ) (b : Fin m → D) (w : Fin m → ℝ → ℝ),
      (∀ i, ContDiff ℝ ∞ (w i) ∧ HasCompactSupport (w i) ∧ tsupport (w i) ⊆ Ioi 1) ∧
      (∀ i, P (b i)) ∧
      ∀ t ∈ Icc l r, ‖(∑ i, w i t • g (b i)) - β t‖ < ε := by
  obtain ⟨m, b, w, hw, herr⟩ :=
    finite_weights (Subtype P) X (fun c => g c.val) hd β l r hl hr hc ε he
  exact ⟨m, fun i => (b i).val, w, hw, fun i => (b i).property, herr⟩

private theorem primitive_continuous {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (β a : ℝ → X) (σ : ℝ)
    (ha : MemLp a 2 (volume.restrict (Ioi (1 : ℝ))))
    (hβ : ∀ t, β t - β 1 = σ • ∫ s in Ioc 1 t, a s ∂(volume.restrict (Ioi (1 : ℝ))))
    (l r : ℝ) (hl : 1 < l) (hr : l ≤ r) : ContinuousOn β (Icc l r) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 1)
  have h1 : 1 ≤ r := hl.le.trans hr
  have hi : IntegrableOn a (uIcc 1 r) μ := by
    rw [uIcc_of_le h1]
    have : IsFiniteMeasure (μ.restrict (Icc 1 r)) :=
      isFiniteMeasure_restrict.mpr (isCompact_Icc.measure_lt_top (μ := μ)).ne
    exact (ha.restrict (Icc 1 r)).integrable (by norm_num)
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le h1] at hc
  refine (((hc.mono (Icc_subset_Icc_left hl.le)).const_smul σ).add
    (continuousOn_const (c := β 1))).congr ?_
  intro t ht
  change β t = σ • (∫ s in (1 : ℝ)..t, a s ∂μ) + β 1
  rw [intervalIntegral.integral_of_le (hl.le.trans ht.1)]
  exact sub_eq_iff_eq_add.mp (hβ t)

private theorem mem_on_cell {X : Type} [NormedAddCommGroup X]
    {l r : ℝ} {f : ℝ → X} (hf : ContinuousOn f (Icc l r)) :
    MemLp f 2 ((volume.restrict (Ioi (1 : ℝ))).restrict (Icc l r)) := by
  have : IsFiniteMeasure ((volume.restrict (Ioi (1 : ℝ))).restrict (Icc l r)) :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.measure_lt_top (μ := volume.restrict (Ioi (1 : ℝ)))).ne
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_mem measurableSet_Icc).mono hC)

private theorem tendsto_cell_error {X : Type} [NormedAddCommGroup X]
    {l r : ℝ} (f : ℕ → ℝ → X) (hf : ∀ j, ContinuousOn (f j) (Icc l r))
    (herr : ∀ j, ∀ t ∈ Icc l r, ‖f j t‖ < 1 / ((j : ℝ) + 1)) :
    Tendsto (fun j => eLpNorm (f j) 2
      ((volume.restrict (Ioi (1 : ℝ))).restrict (Icc l r))) atTop (𝓝 0) := by
  let μ := (volume.restrict (Ioi (1 : ℝ))).restrict (Icc l r)
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.measure_lt_top (μ := volume.restrict (Ioi (1 : ℝ)))).ne
  have hlim : Tendsto (fun j : ℕ => μ univ ^ (2 : ℝ≥0∞).toReal⁻¹ *
      ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := μ univ ^ (2 : ℝ≥0∞).toReal⁻¹)
      (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_lt_top μ univ).ne))
    simpa only [ENNReal.ofReal_zero, mul_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
  intro j
  exact eLpNorm_le_of_ae_bound (mem_on_cell (hf j)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => (herr j t ht).le)

-- This estimate uses only the time weights. It applies unchanged if the
-- number of spatial cores, or their compact supports, vary with j.
private theorem sum_cell_limit {D X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : D → X) (β : ℝ → X) (l r : ℝ) (hc : ContinuousOn β (Icc l r))
    (m : ℕ → ℕ) (b : (j : ℕ) → Fin (m j) → D)
    (w : (j : ℕ) → Fin (m j) → ℝ → ℝ)
    (hw : ∀ j i, ContDiff ℝ ∞ (w j i)) :
    let μ := (volume.restrict (Ioi (1 : ℝ))).restrict (Icc l r)
    let F := fun (j : ℕ) (t : ℝ) => ∑ i, w j i t • g (b j i)
    (∀ j, ∀ t ∈ Icc l r, ‖F j t - β t‖ < 1 / ((j : ℝ) + 1)) →
    (∀ j, MemLp (F j) 2 μ ∧ MemLp (F j - β) 2 μ) ∧
    Tendsto (fun j => eLpNorm (F j - β) 2 μ) atTop (𝓝 0) := by
  intro μ F herr
  have hF : ∀ j, ContinuousOn (F j) (Icc l r) := by
    intro j
    exact (continuous_finsetSum _ fun i _ =>
      (hw j i).continuous.smul continuous_const).continuousOn
  have hβ₂ := mem_on_cell hc
  exact ⟨fun j => ⟨mem_on_cell (hF j), (mem_on_cell (hF j)).sub hβ₂⟩,
    tendsto_cell_error (l := l) (r := r) (fun j => F j - β)
      (fun j => (hF j).sub hc) herr⟩

private theorem restricted_cell_sequence {D X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : D → X) (P : D → Prop)
    (hd : DenseRange (fun c : Subtype P => g c.val))
    (β : ℝ → X) (l r : ℝ) (hl : 1 < l) (hr : l ≤ r)
    (hc : ContinuousOn β (Icc l r)) :
    let μ := (volume.restrict (Ioi (1 : ℝ))).restrict (Icc l r)
    ∃ (m : ℕ → ℕ) (b : (j : ℕ) → Fin (m j) → D)
        (w : (j : ℕ) → Fin (m j) → ℝ → ℝ),
      (∀ j i, ContDiff ℝ ∞ (w j i) ∧ HasCompactSupport (w j i) ∧ tsupport (w j i) ⊆ Ioi 1) ∧
      (∀ j i, P (b j i)) ∧
      let F := fun (j : ℕ) (t : ℝ) => ∑ i, w j i t • g (b j i)
      (∀ j, ∀ t ∈ Icc l r, ‖F j t - β t‖ < 1 / ((j : ℝ) + 1)) ∧
      (∀ j, MemLp (F j) 2 μ ∧ MemLp (F j - β) 2 μ) ∧
      Tendsto (fun j => eLpNorm (F j - β) 2 μ) atTop (𝓝 0) := by
  intro μ
  have hex := fun j : ℕ =>
    restricted_weights g P hd β l r hl hr hc (1 / ((j : ℝ) + 1)) (by positivity)
  choose m b w hw hb herr using hex
  refine ⟨m, b, w, hw, hb, ?_⟩
  intro F
  exact ⟨herr, sum_cell_limit g β l r hc m b w (fun j i => (hw j i).1) herr⟩

theorem end_graph_primitive_has_spatially_compact_smooth_finite_cell_limits :
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let X := ↥(closedGraph K n hn)
    let C := Core K n hn
    let inGraph := fun c : C => (⟨graphRead K n hn c,
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨c, rfl⟩)⟩ : X)
    let timeVol := (volume : Measure ℝ).restrict (Ioi 1)
    ∀ (β a : ℝ → X) (σ : ℝ), MemLp a 2 timeVol →
    (∀ t, β t - β 1 = σ • ∫ s in Ioc 1 t, a s ∂timeVol) →
    ∀ l r : ℝ, 1 < l → l ≤ r →
      let μ := timeVol.restrict (Icc l r)
      ContinuousOn β (Icc l r) ∧ MemLp β 2 μ ∧
      ∃ (m : ℕ → ℕ) (b : (j : ℕ) → Fin (m j) → C)
          (w : (j : ℕ) → Fin (m j) → ℝ → ℝ),
        (∀ j i, ContDiff ℝ ∞ (w j i) ∧ HasCompactSupport (w j i) ∧ tsupport (w j i) ⊆ Ioi 1) ∧
        (∀ j i, IsCompact (closure {q : Complement K | (b j i).val q ≠ 0})) ∧
        let F := fun (j : ℕ) (t : ℝ) => ∑ i, w j i t • inGraph (b j i)
        (∀ j, ∀ t ∈ Icc l r, ‖F j t - β t‖ < 1 / ((j : ℝ) + 1)) ∧
        (∀ j, MemLp (F j) 2 μ ∧ MemLp (F j - β) 2 μ) ∧
        Tendsto (fun j => eLpNorm (F j - β) 2 μ) atTop (𝓝 0) := by
  intro K n hnpos hn X C inGraph timeVol β a σ ha hβ l r hl hr μ
  have hc := primitive_continuous β a σ ha hβ l r hl hr
  let P := fun c : C => IsCompact (closure {q : Complement K | c.val q ≠ 0})
  have hd : DenseRange (fun c : Subtype P => inGraph c.val) :=
    compact_core_dense K n hnpos hn
  exact ⟨hc, mem_on_cell hc, restricted_cell_sequence inGraph P hd β l r hl hr hc⟩

private theorem checkedExpected :
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let X := ↥(closedGraph K n hn)
    let C := Core K n hn
    let inGraph := fun c : C => (⟨graphRead K n hn c,
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨c, rfl⟩)⟩ : X)
    let timeVol := (volume : Measure ℝ).restrict (Ioi 1)
    ∀ (β a : ℝ → X) (σ : ℝ), MemLp a 2 timeVol →
    (∀ t, β t - β 1 = σ • ∫ s in Ioc 1 t, a s ∂timeVol) →
    ∀ l r : ℝ, 1 < l → l ≤ r →
      let μ := timeVol.restrict (Icc l r)
      ContinuousOn β (Icc l r) ∧ MemLp β 2 μ ∧
      ∃ (m : ℕ → ℕ) (b : (j : ℕ) → Fin (m j) → C)
          (w : (j : ℕ) → Fin (m j) → ℝ → ℝ),
        (∀ j i, ContDiff ℝ ∞ (w j i) ∧ HasCompactSupport (w j i) ∧ tsupport (w j i) ⊆ Ioi 1) ∧
        (∀ j i, IsCompact (closure {q : Complement K | (b j i).val q ≠ 0})) ∧
        let F := fun (j : ℕ) (t : ℝ) => ∑ i, w j i t • inGraph (b j i)
        (∀ j, ∀ t ∈ Icc l r, ‖F j t - β t‖ < 1 / ((j : ℝ) + 1)) ∧
        (∀ j, MemLp (F j) 2 μ ∧ MemLp (F j - β) 2 μ) ∧
        Tendsto (fun j => eLpNorm (F j - β) 2 μ) atTop (𝓝 0) := end_graph_primitive_has_spatially_compact_smooth_finite_cell_limits

end KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveHasSpatiallyCompactSmoothFiniteCellLimits
