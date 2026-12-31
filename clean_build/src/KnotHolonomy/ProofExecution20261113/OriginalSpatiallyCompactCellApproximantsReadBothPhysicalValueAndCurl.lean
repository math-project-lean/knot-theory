import KnotHolonomy.ProofExecution20261113.OriginalJointReadingsConvergeOnOneAxialCell
import KnotHolonomy.ProofExecution20261113.OriginalClosedEndGraphHasSymmetricPhysicalCurl
import KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveHasSpatiallyCompactSmoothFiniteCellLimits
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.ContDiff.Operations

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
open scoped ENNReal Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveRecoversItsPhysicalCurl
open KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells (Axial)
open KnotHolonomy.ProofExecution20261113.OriginalJointReadingsConvergeOnOneAxialCell
open KnotHolonomy.ProofExecution20261113.OriginalClosedEndGraphHasSymmetricPhysicalCurl
open KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveHasSpatiallyCompactSmoothFiniteCellLimits

namespace KnotHolonomy.ProofExecution20261113.OriginalSpatiallyCompactCellApproximantsReadBothPhysicalValueAndCurl

-- The curve itself is the global smooth sum. Only the joint readings used
-- in the two product integrals are patched at the endpoints.
private theorem smooth_graph_sum {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} (x : Fin m → X) (w : Fin m → ℝ → ℝ)
    (hw : ∀ i, ContDiff ℝ ∞ (w i) ∧ HasCompactSupport (w i) ∧ tsupport (w i) ⊆ Ioi 1) :
    let F := fun t => ∑ i, w i t • x i
    ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ Ioi 1 := by
  intro F
  have hcompact : IsCompact (⋃ i, tsupport (w i)) :=
    isCompact_iUnion fun i => (hw i).2.1
  have hsub : tsupport F ⊆ ⋃ i, tsupport (w i) := by
    apply closure_minimal _ hcompact.isClosed
    intro t ht
    by_contra hn
    apply ht
    apply Finset.sum_eq_zero
    intro i _
    have hn' : t ∉ tsupport (w i) := fun h => hn (mem_iUnion.mpr ⟨i, h⟩)
    have hz : w i t = 0 := by
      by_contra h
      exact hn' (subset_closure (show t ∈ Function.support (w i) from h))
    rw [hz, zero_smul]
  refine ⟨?_, hcompact.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans (iUnion_subset fun i => (hw i).2.2)⟩
  exact ContDiff.sum fun i _ => (hw i).1.smul contDiff_const

private theorem read_finite_sum {X Y E : Type} [MeasurableSpace Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Y} (L : X →L[ℝ] Lp E 2 μ)
    {m : ℕ} (x : Fin m → X) (w : Fin m → ℝ) (v : Fin m → Y → E)
    (hv : ∀ i, ∀ᵐ q ∂μ, L (x i) q = v i q) :
    ∀ᵐ q ∂μ, L (∑ i, w i • x i) q = ∑ i, w i • v i q := by
  have hterm (i : Fin m) : ∀ᵐ q ∂μ, L (w i • x i) q = w i • v i q := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (w i) (L (x i)), hv i] with q hq he
    rw [hq, Pi.smul_apply, he]
  rw [map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => L (w i • x i)),
    ae_all_iff.mpr hterm] with q hq he
  exact hq.trans (Finset.sum_congr rfl fun i _ => he i)

private theorem finite_sum_limit {X Y E D : Type} [MeasurableSpace Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    {μ : Measure Y} [SFinite μ] [IsSeparable μ]
    (L : X →L[ℝ] Lp E 2 μ) (β : ℝ → X) (l r : ℝ)
    (m : ℕ → ℕ) (b : (j : ℕ) → Fin (m j) → D)
    (w : (j : ℕ) → Fin (m j) → ℝ → ℝ)
    (x : D → X) (v : D → Y → E)
    (hv : ∀ c, ∀ᵐ q ∂μ, L (x c) q = v c q)
    (B : ℝ × Y → E) (hB : MemLp B 2 (Axial.prod μ))
    (hr : ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, B (t,q) = L (β t) q)
    (hβ : MemLp β 2 Axial) :
    let F := fun (j : ℕ) (t : ℝ) => ∑ i, w j i t • x (b j i)
    (∀ j, MemLp (F j) 2 (Axial.restrict (Icc l r))) →
    Tendsto (fun j => eLpNorm (F j - β) 2 (Axial.restrict (Icc l r))) atTop (𝓝 0) →
    ∃ Bj : ℕ → ℝ × Y → E,
      (∀ j, StronglyMeasurable (Bj j) ∧ MemLp (Bj j) 2 (Axial.prod μ)) ∧
      (∀ j, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
        (t ∈ Icc l r → Bj j (t,q) = ∑ i, w j i t • v (b j i) q) ∧
        (t ∉ Icc l r → Bj j (t,q) = B (t,q))) ∧
      Tendsto (fun j => ∫ z, ‖Bj j z - B z‖ ^ 2 ∂(Axial.prod μ)) atTop (𝓝 0) := by
  intro F hF hlim
  obtain ⟨Bj, hm, _, hp, _, _, hconv⟩ :=
    joint_readings_converge_on_one_axial_cell L β F l r B hβ hF hlim hB hr
  refine ⟨Bj, hm, ?_, hconv⟩
  intro j
  filter_upwards [hp j] with t ht
  have hsum : ∀ᵐ q ∂μ, L (F j t) q = ∑ i, w j i t • v (b j i) q :=
    read_finite_sum L (fun i => x (b j i)) (fun i => w j i t)
      (fun i => v (b j i)) (fun i => hv (b j i))
  filter_upwards [ht, hsum] with q hq hs
  exact ⟨fun h => (hq.1 h).trans hs, hq.2⟩

private def rotation (J : JetRow) : ValueRow :=
  WithLp.toLp 2 ![J (1,2) - J (2,1), J (2,0) - J (0,2), J (0,1) - J (1,0)]

private theorem physical_readings (K : Representative) (n : ℕ) (hnpos : 0 < n)
    (hn : (n : ℝ) ≠ 0) (l r : ℝ) (hl : 1 < l) (hr : l ≤ r) :
    let X := ↥(closedGraph K n hn)
    let H := Lp ValueRow 2 (patchedConeMeasure K (n : ℝ))
    ∃ R C : X →L[ℝ] H,
      (∀ x : X, R x = (WithLp.ofLp x.val).1) ∧
      (∀ x : X, ∀ᵐ q ∂(patchedConeMeasure K (n : ℝ)),
        C x q = rotation ((WithLp.ofLp x.val).2 q)) := by
  intro X H
  have hlt : l < r + 1 := lt_of_le_of_lt hr (lt_add_one r)
  obtain ⟨_, _, _, _, _, _, _, _, hop⟩ :=
    closed_end_graph_has_symmetric_physical_curl l (r + 1) hl hlt
  obtain ⟨R, C, hR, hC, _⟩ := hop K n hnpos hn
  refine ⟨R, C, hR, ?_⟩
  intro x
  filter_upwards [hC x] with q hq
  apply PiLp.ext
  intro i
  exact hq i

private theorem core_readings (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) :
    let X := ↥(closedGraph K n hn)
    let μ := patchedConeMeasure K (n : ℝ)
    let H := Lp ValueRow 2 μ
    let inGraph := fun c : Core K n hn => (⟨graphRead K n hn c,
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨c, rfl⟩)⟩ : X)
    ∀ R C : X →L[ℝ] H,
    (∀ x : X, R x = (WithLp.ofLp x.val).1) →
    (∀ x : X, ∀ᵐ q ∂μ, C x q = rotation ((WithLp.ofLp x.val).2 q)) →
    (∀ c, ∀ᵐ q ∂μ, R (inGraph c) q = valueRead K n c.val q) ∧
    (∀ c, ∀ᵐ q ∂μ, C (inGraph c) q = rotation (jetRead K n hn c.val q)) := by
  intro X μ H inGraph R C hR hC
  constructor
  · intro c
    rw [hR]
    exact c.property.2.2.1.coeFn_toLp
  · intro c
    have hj : ∀ᵐ q ∂μ, (WithLp.ofLp (inGraph c).val).2 q = jetRead K n hn c.val q :=
      c.property.2.2.2.coeFn_toLp
    filter_upwards [hC (inGraph c), hj] with q hq he
    exact hq.trans (congrArg rotation he)

private theorem read_limit_curl (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) :
    let X := ↥(closedGraph K n hn)
    let μ := patchedConeMeasure K (n : ℝ)
    ∀ (C : X →L[ℝ] Lp ValueRow 2 μ) (β : ℝ → X) (A : ℝ × Complement K → ValueRow),
    (∀ x : X, ∀ᵐ q ∂μ, C x q = rotation ((WithLp.ofLp x.val).2 q)) →
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
      let J := (WithLp.ofLp (β t).val).2 q
      J (1,2) - J (2,1) = A (t,q) 0 ∧
      J (2,0) - J (0,2) = A (t,q) 1 ∧
      J (0,1) - J (1,0) = A (t,q) 2) →
    ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, A (t,q) = C (β t) q := by
  intro X μ C β A hC hrows
  filter_upwards [hrows] with t ht
  filter_upwards [ht, hC (β t)] with q hq hc
  rw [hc]
  symm
  apply PiLp.ext
  intro i
  fin_cases i
  · exact hq.1
  · exact hq.2.1
  · exact hq.2.2

-- Combine the two almost-everywhere descriptions before specializing to
-- graph coordinates. The common event uses the same cell on both sides.
private theorem simultaneous_readings {Y E : Type} [MeasurableSpace Y]
    {μ : Measure Y} {l r : ℝ} (B C : ℕ → ℝ × Y → E)
    (v u : ℕ → ℝ → Y → E) (B₀ A : ℝ × Y → E)
    (hv : ∀ j, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
      (t ∈ Icc l r → B j (t,q) = v j t q) ∧
      (t ∉ Icc l r → B j (t,q) = B₀ (t,q)))
    (hu : ∀ j, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
      (t ∈ Icc l r → C j (t,q) = u j t q) ∧
      (t ∉ Icc l r → C j (t,q) = A (t,q))) :
    ∀ j, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
      (t ∈ Icc l r → B j (t,q) = v j t q ∧ C j (t,q) = u j t q) ∧
      (t ∉ Icc l r → B j (t,q) = B₀ (t,q) ∧ C j (t,q) = A (t,q)) := by
  intro j
  filter_upwards [hv j, hu j] with t ht ht'
  filter_upwards [ht, ht'] with q hq hq'
  exact ⟨fun h => ⟨hq.1 h, hq'.1 h⟩, fun h => ⟨hq.2 h, hq'.2 h⟩⟩

-- Push one sequence through both linear readings. No independent choices
-- of the approximating vectors or of the weights occur in this step.
private theorem paired_limits {X Y E D : Type} [MeasurableSpace Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    {μ : Measure Y} [SFinite μ] [IsSeparable μ]
    (R C : X →L[ℝ] Lp E 2 μ) (β : ℝ → X) (l r : ℝ)
    (m : ℕ → ℕ) (b : (j : ℕ) → Fin (m j) → D)
    (w : (j : ℕ) → Fin (m j) → ℝ → ℝ)
    (x : D → X) (v u : D → Y → E)
    (hv : ∀ c, ∀ᵐ q ∂μ, R (x c) q = v c q)
    (hu : ∀ c, ∀ᵐ q ∂μ, C (x c) q = u c q)
    (B₀ A : ℝ × Y → E)
    (hB : MemLp B₀ 2 (Axial.prod μ)) (hA : MemLp A 2 (Axial.prod μ))
    (hval : ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, B₀ (t,q) = R (β t) q)
    (hcurl : ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, A (t,q) = C (β t) q)
    (hβ : MemLp β 2 Axial) :
    let F := fun (j : ℕ) (t : ℝ) => ∑ i, w j i t • x (b j i)
    (∀ j, MemLp (F j) 2 (Axial.restrict (Icc l r))) →
    Tendsto (fun j => eLpNorm (F j - β) 2 (Axial.restrict (Icc l r))) atTop (𝓝 0) →
    ∃ Bn Cn : ℕ → ℝ × Y → E,
      (∀ j, StronglyMeasurable (Bn j) ∧ MemLp (Bn j) 2 (Axial.prod μ) ∧
        StronglyMeasurable (Cn j) ∧ MemLp (Cn j) 2 (Axial.prod μ)) ∧
      (∀ j, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
        (t ∈ Icc l r →
          Bn j (t,q) = ∑ i, w j i t • v (b j i) q ∧
          Cn j (t,q) = ∑ i, w j i t • u (b j i) q) ∧
        (t ∉ Icc l r → Bn j (t,q) = B₀ (t,q) ∧ Cn j (t,q) = A (t,q))) ∧
      Tendsto (fun j => ∫ z, ‖Bn j z - B₀ z‖ ^ 2 ∂(Axial.prod μ)) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ z, ‖Cn j z - A z‖ ^ 2 ∂(Axial.prod μ)) atTop (𝓝 0) := by
  intro F hF hlim
  obtain ⟨Bn, hBn, hBnRead, hBnLim⟩ :=
    finite_sum_limit R β l r m b w x v hv B₀ hB hval hβ hF hlim
  obtain ⟨Cn, hCn, hCnRead, hCnLim⟩ :=
    finite_sum_limit C β l r m b w x u hu A hA hcurl hβ hF hlim
  refine ⟨Bn, Cn, ?_, ?_, hBnLim, hCnLim⟩
  · intro j
    exact ⟨(hBn j).1, (hBn j).2, hCn j⟩
  · exact simultaneous_readings (μ := μ) (l := l) (r := r) Bn Cn
      (fun j t q => ∑ i, w j i t • v (b j i) q)
      (fun j t q => ∑ i, w j i t • u (b j i) q) B₀ A hBnRead hCnRead

/-- The very same smooth core sums approximate the value and its physical
curl on the prescribed cell. Off the cell both joint readings stay fixed. -/
theorem spatially_compact_cell_approximants_read_both_physical_value_and_curl :
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let X := ↥(closedGraph K n hn)
    let V := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    ∀ (a β : ℝ → X) (σ : ℝ),
    MemLp a 2 Axial → MemLp β 2 Axial →
    (∀ t, β t - β 1 = σ • ∫ s in Ioc 1 t, a s ∂Axial) →
    ∀ A B₀ : ℝ × Complement K → V,
    MemLp A 2 (Axial.prod μ) → MemLp B₀ 2 (Axial.prod μ) →
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
      A (t,q) = (WithLp.ofLp (a t).val).1 q ∧
      B₀ (t,q) = (WithLp.ofLp (β t).val).1 q) →
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
      let J := (WithLp.ofLp (β t).val).2 q
      J (1,2) - J (2,1) = A (t,q) 0 ∧
      J (2,0) - J (0,2) = A (t,q) 1 ∧
      J (0,1) - J (1,0) = A (t,q) 2) →
    ∀ l r : ℝ, 1 < l → l ≤ r →
      let ρ := Axial.restrict (Icc l r)
      let D := Core K n hn
      let inGraph := fun c : D => (⟨graphRead K n hn c,
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨c, rfl⟩)⟩ : X)
      ContinuousOn β (Icc l r) ∧ MemLp β 2 ρ ∧
      ∃ (m : ℕ → ℕ) (b : (j : ℕ) → Fin (m j) → D)
          (w : (j : ℕ) → Fin (m j) → ℝ → ℝ),
        (∀ j i, ContDiff ℝ ∞ (w j i) ∧ HasCompactSupport (w j i) ∧ tsupport (w j i) ⊆ Ioi 1) ∧
        (∀ j i, IsCompact (closure {q : Complement K | (b j i).val q ≠ 0})) ∧
        let F := fun (j : ℕ) (t : ℝ) => ∑ i, w j i t • inGraph (b j i)
        (∀ j, ∀ t ∈ Icc l r, ‖F j t - β t‖ < 1 / ((j : ℝ) + 1)) ∧
        (∀ j, MemLp (F j) 2 ρ ∧ MemLp (F j - β) 2 ρ) ∧
        Tendsto (fun j => eLpNorm (F j - β) 2 ρ) atTop (𝓝 0) ∧
        (∀ j, ContDiff ℝ ∞ (F j) ∧ HasCompactSupport (F j) ∧ tsupport (F j) ⊆ Ioi 1) ∧
        ∃ Bn Cn : ℕ → ℝ × Complement K → V,
          (∀ j, StronglyMeasurable (Bn j) ∧ MemLp (Bn j) 2 (Axial.prod μ) ∧
            StronglyMeasurable (Cn j) ∧ MemLp (Cn j) 2 (Axial.prod μ)) ∧
          (∀ j, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
            (t ∈ Icc l r →
              Bn j (t,q) = ∑ i, w j i t • valueRead K n (b j i).val q ∧
              Cn j (t,q) = ∑ i, w j i t •
                (let J := jetRead K n hn (b j i).val q
                 (WithLp.toLp 2 ![J (1,2) - J (2,1), J (2,0) - J (0,2),
                   J (0,1) - J (1,0)] : V))) ∧
            (t ∉ Icc l r → Bn j (t,q) = B₀ (t,q) ∧ Cn j (t,q) = A (t,q))) ∧
          Tendsto (fun j => ∫ z, ‖Bn j z - B₀ z‖ ^ 2 ∂(Axial.prod μ)) atTop (𝓝 0) ∧
          Tendsto (fun j => ∫ z, ‖Cn j z - A z‖ ^ 2 ∂(Axial.prod μ)) atTop (𝓝 0) := by
  intro K n hnpos hn X V μ a β σ ha hβ hstep A B₀ hA hB hread hrows l r hl hr ρ D inGraph
  obtain ⟨hc, hβρ, m, b, w, hw, hb, herr, hm, hlim⟩ :=
    end_graph_primitive_has_spatially_compact_smooth_finite_cell_limits K n hnpos hn β a σ ha hstep l r hl hr
  refine ⟨hc, hβρ, m, b, w, hw, hb, ?_⟩
  intro F
  have hsmooth (j : ℕ) : ContDiff ℝ ∞ (F j) ∧
      HasCompactSupport (F j) ∧ tsupport (F j) ⊆ Ioi 1 :=
    smooth_graph_sum (fun i => inGraph (b j i)) (w j) (hw j)
  refine ⟨herr, hm, hlim, hsmooth, ?_⟩
  obtain ⟨R, C, hR, hC⟩ := physical_readings K n hnpos hn l r hl hr
  obtain ⟨hv, hj⟩ := core_readings K n hn R C hR hC
  have hval : ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, B₀ (t,q) = R (β t) q := by
    filter_upwards [hread] with t ht
    filter_upwards [ht] with q hq
    rw [hR]
    exact hq.2
  have hcurl : ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ, A (t,q) = C (β t) q :=
    read_limit_curl K n hn C β A hC hrows
  have hF : ∀ j, MemLp (F j) 2 ρ := fun j => (hm j).1
  exact paired_limits R C β l r m b w inGraph
    (fun c => valueRead K n c.val) (fun c q => rotation (jetRead K n hn c.val q))
    hv hj B₀ A hB hA hval hcurl hβ hF hlim

private theorem checkedExpected :
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let X := ↥(closedGraph K n hn)
    let V := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    ∀ (a β : ℝ → X) (σ : ℝ),
    MemLp a 2 Axial → MemLp β 2 Axial →
    (∀ t, β t - β 1 = σ • ∫ s in Ioc 1 t, a s ∂Axial) →
    ∀ A B₀ : ℝ × Complement K → V,
    MemLp A 2 (Axial.prod μ) → MemLp B₀ 2 (Axial.prod μ) →
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
      A (t,q) = (WithLp.ofLp (a t).val).1 q ∧
      B₀ (t,q) = (WithLp.ofLp (β t).val).1 q) →
    (∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
      let J := (WithLp.ofLp (β t).val).2 q
      J (1,2) - J (2,1) = A (t,q) 0 ∧
      J (2,0) - J (0,2) = A (t,q) 1 ∧
      J (0,1) - J (1,0) = A (t,q) 2) →
    ∀ l r : ℝ, 1 < l → l ≤ r →
      let ρ := Axial.restrict (Icc l r)
      let D := Core K n hn
      let inGraph := fun c : D => (⟨graphRead K n hn c,
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨c, rfl⟩)⟩ : X)
      ContinuousOn β (Icc l r) ∧ MemLp β 2 ρ ∧
      ∃ (m : ℕ → ℕ) (b : (j : ℕ) → Fin (m j) → D)
          (w : (j : ℕ) → Fin (m j) → ℝ → ℝ),
        (∀ j i, ContDiff ℝ ∞ (w j i) ∧ HasCompactSupport (w j i) ∧ tsupport (w j i) ⊆ Ioi 1) ∧
        (∀ j i, IsCompact (closure {q : Complement K | (b j i).val q ≠ 0})) ∧
        let F := fun (j : ℕ) (t : ℝ) => ∑ i, w j i t • inGraph (b j i)
        (∀ j, ∀ t ∈ Icc l r, ‖F j t - β t‖ < 1 / ((j : ℝ) + 1)) ∧
        (∀ j, MemLp (F j) 2 ρ ∧ MemLp (F j - β) 2 ρ) ∧
        Tendsto (fun j => eLpNorm (F j - β) 2 ρ) atTop (𝓝 0) ∧
        (∀ j, ContDiff ℝ ∞ (F j) ∧ HasCompactSupport (F j) ∧ tsupport (F j) ⊆ Ioi 1) ∧
        ∃ Bn Cn : ℕ → ℝ × Complement K → V,
          (∀ j, StronglyMeasurable (Bn j) ∧ MemLp (Bn j) 2 (Axial.prod μ) ∧
            StronglyMeasurable (Cn j) ∧ MemLp (Cn j) 2 (Axial.prod μ)) ∧
          (∀ j, ∀ᵐ t ∂Axial, ∀ᵐ q ∂μ,
            (t ∈ Icc l r →
              Bn j (t,q) = ∑ i, w j i t • valueRead K n (b j i).val q ∧
              Cn j (t,q) = ∑ i, w j i t •
                (let J := jetRead K n hn (b j i).val q
                 (WithLp.toLp 2 ![J (1,2) - J (2,1), J (2,0) - J (0,2),
                   J (0,1) - J (1,0)] : V))) ∧
            (t ∉ Icc l r → Bn j (t,q) = B₀ (t,q) ∧ Cn j (t,q) = A (t,q))) ∧
          Tendsto (fun j => ∫ z, ‖Bn j z - B₀ z‖ ^ 2 ∂(Axial.prod μ)) atTop (𝓝 0) ∧
          Tendsto (fun j => ∫ z, ‖Cn j z - A z‖ ^ 2 ∂(Axial.prod μ)) atTop (𝓝 0) := spatially_compact_cell_approximants_read_both_physical_value_and_curl

end KnotHolonomy.ProofExecution20261113.OriginalSpatiallyCompactCellApproximantsReadBothPhysicalValueAndCurl
