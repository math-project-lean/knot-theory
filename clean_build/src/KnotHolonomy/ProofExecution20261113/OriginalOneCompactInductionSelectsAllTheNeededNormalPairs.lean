import KnotHolonomy.ProofExecution20261113.OriginalTheSameLowPreimageNeedsOnlyDominatedErrorsOnTheTwoEnds
import KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Compactness.SigmaCompact

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalTheSameLowPreimageNeedsOnlyDominatedErrorsOnTheTwoEnds
open private dominatedErrors from KnotHolonomy.ProofExecution20261113.OriginalTheSameLowPreimageNeedsOnlyDominatedErrorsOnTheTwoEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCompactInductionSelectsAllTheNeededNormalPairs

universe u

section Cutoffs

variable {P : Type} [TopologicalSpace P] [ChartedSpace (Model 4) P]

private def admissible (m : P → ℝ) : Prop :=
  ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1

private theorem constantOne : admissible (fun _ : P => (1 : ℝ)) :=
  ⟨contMDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩

private theorem squareCut {m : P → ℝ} (hm : admissible m) :
    admissible (fun q => m q ^ 2) := by
  refine ⟨?_, fun q => ⟨sq_nonneg _, ?_⟩⟩
  · simpa only [sq] using (show ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun q => m q * m q) from hm.1.mul hm.1)
  · obtain ⟨h0, h1⟩ := hm.2 q
    change m q ^ 2 ≤ 1
    rw [sq]
    exact (mul_le_of_le_one_right h0 h1).trans h1

private theorem residualTest {m ξ : P → ℝ} (hm : admissible m) (hξ : admissible ξ) :
    admissible (fun q => (1 - m q) * ξ q) := by
  have hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => 1 - m q) :=
    (constantOne (P := P)).1.sub hm.1
  refine ⟨hc.mul hξ.1, ?_⟩
  intro q
  obtain ⟨hm0, hm1⟩ := hm.2 q
  obtain ⟨hξ0, hξ1⟩ := hξ.2 q
  have h0 := sub_nonneg.mpr hm1
  exact ⟨mul_nonneg h0 hξ0,
    (mul_le_of_le_one_right h0 hξ1).trans (sub_le_self _ hm0)⟩

private theorem combinedCut {m₁ m₂ : P → ℝ} (h₁ : admissible m₁) (h₂ : admissible m₂) :
    admissible (fun q => m₁ q + (1 - m₁ q) * m₂ q) := by
  have hr := residualTest h₁ h₂
  refine ⟨h₁.1.add hr.1, ?_⟩
  intro q
  obtain ⟨h0, h1⟩ := h₁.2 q
  refine ⟨add_nonneg h0 (hr.2 q).1, ?_⟩
  calc
    m₁ q + (1 - m₁ q) * m₂ q ≤ m₁ q + (1 - m₁ q) :=
      add_le_add le_rfl (mul_le_of_le_one_right (sub_nonneg.mpr h1) (h₂.2 q).2)
    _ = 1 := by ring

variable [MeasurableSpace P] {μ : Measure P}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Keep the freedom to retest a cutoff after covering part of the space.
The witness is a genuine element of L² for each new test. -/
private def testedOn (b : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
    (π : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ →L[ℝ] W)
    (N : Submodule ℝ W) (s : Set P) : Prop :=
  ∃ m : P → ℝ, admissible m ∧ (∀ q ∈ s, m q = 1) ∧
    ∀ ξ : P → ℝ, admissible ξ →
      ∃ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ,
        (∀ᵐ q ∂μ, f q = (m q * ξ q) • b q) ∧ π f ∈ N

variable {b : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ}
  {π : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ →L[ℝ] W}
  {N : Submodule ℝ W}

private theorem testedEmpty : testedOn b π N ∅ := by
  refine ⟨fun _ => 0, ⟨contMDiff_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩,
    fun _ h => (Set.notMem_empty _ h).elim, ?_⟩
  intro ξ _hξ
  refine ⟨0, ?_, by rw [map_zero]; exact N.zero_mem⟩
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 12)) 2 μ] with q hq
  rw [zero_mul, zero_smul]
  exact hq

/-- Only the representatives are multiplied by varying coefficients.
The two compressed images are added in the fixed linear subspace. -/
private theorem testedUnion {s t : Set P} (hs : testedOn b π N s)
    (ht : testedOn b π N t) : testedOn b π N (s ∪ t) := by
  obtain ⟨m₁, h₁, hs₁, htest₁⟩ := hs
  obtain ⟨m₂, h₂, ht₂, htest₂⟩ := ht
  refine ⟨_, combinedCut h₁ h₂, ?_, ?_⟩
  · intro q hq
    rcases hq with hq | hq
    · rw [hs₁ q hq, sub_self, zero_mul, add_zero]
    · rw [ht₂ q hq, mul_one]
      ring
  · intro ξ hξ
    obtain ⟨f₁, hf₁, hN₁⟩ := htest₁ ξ hξ
    obtain ⟨f₂, hf₂, hN₂⟩ := htest₂ _ (residualTest h₁ hξ)
    refine ⟨f₁ + f₂, ?_, by rw [map_add]; exact N.add_mem hN₁ hN₂⟩
    filter_upwards [Lp.coeFn_add f₁ f₂, hf₁, hf₂] with q hsum hq₁ hq₂
    change (f₁ + f₂) q = f₁ q + f₂ q at hsum
    rw [hsum, hq₁, hq₂, ← add_smul]
    have he : m₁ q * ξ q + m₂ q * ((1 - m₁ q) * ξ q) =
        (m₁ q + (1 - m₁ q) * m₂ q) * ξ q := by ring
    rw [he]

private theorem localSquare {x : P} {η : P → ℝ}
    (hη : admissible η) (hnear : ∀ᶠ q in 𝓝 x, η q = 1)
    (htest : ∀ ξ : P → ℝ, admissible ξ →
      ∃ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ,
        (∀ᵐ q ∂μ, f q = (η q ^ 2 * ξ q) • b q) ∧ π f ∈ N) :
    ∃ s ∈ 𝓝 x, testedOn b π N s := by
  refine ⟨{q | η q = 1}, hnear, _, squareCut hη, ?_, htest⟩
  intro q hq
  change η q = 1 at hq
  rw [hq, one_pow]

private theorem testedCompact
    (hloc : ∀ x : P, ∃ η : P → ℝ, admissible η ∧ (∀ᶠ q in 𝓝 x, η q = 1) ∧
      ∀ ξ : P → ℝ, admissible ξ →
        ∃ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ,
          (∀ᵐ q ∂μ, f q = (η q ^ 2 * ξ q) • b q) ∧ π f ∈ N)
    {K : Set P} (hK : IsCompact K) : testedOn b π N K := by
  refine hK.induction_on (p := testedOn b π N) testedEmpty ?_ ?_ ?_
  · intro s t hst ht
    obtain ⟨m, hm, ht₁, htest⟩ := ht
    exact ⟨m, hm, fun q hq => ht₁ q (hst hq), htest⟩
  · intro s t hs ht
    exact testedUnion hs ht
  · intro x _hx
    obtain ⟨η, hη, hnear, htest⟩ := hloc x
    obtain ⟨s, hs, ht⟩ := localSquare hη hnear htest
    exact ⟨s, mem_nhdsWithin_of_mem_nhds hs, ht⟩

/-- The constant test gives the approximating sequence. On the compact
set its error vanishes, and elsewhere the original norm dominates it. -/
private theorem compactRepresentative {K : Set P} (ht : testedOn b π N K) :
    ∃ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ, π f ∈ N ∧
      ∀ᵐ q ∂μ, (q ∈ K → f q = b q) ∧ ‖f q - b q‖ ≤ ‖b q‖ := by
  obtain ⟨m, hm, hK, htest⟩ := ht
  obtain ⟨f, hf, hN⟩ := htest _ constantOne
  refine ⟨f, hN, ?_⟩
  filter_upwards [hf] with q hq
  rw [hq, mul_one]
  constructor
  · intro hmem
    rw [hK q hmem, one_smul]
  · obtain ⟨h0, h1⟩ := hm.2 q
    have he : m q • b q - b q = (m q - 1) • b q := by
      rw [sub_smul, one_smul]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ h0)

variable [SigmaCompactSpace P]

omit [ChartedSpace (Model 4) P] in
/-- A choice of a covering index need not be measurable. The shifted
real threshold makes the strict comparison equivalent to j(q) ≤ n. -/
private theorem exhaustionLimit
    (a : ℕ → Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
    (ha : ∀ n, ∀ᵐ q ∂μ, (q ∈ compactCovering P n → a n q = b q) ∧
      ‖a n q - b q‖ ≤ ‖b q‖) :
    Tendsto a atTop (𝓝 b) := by
  choose j hj using (fun q : P => exists_mem_compactCovering q)
  apply dominatedErrors (fun q => (j q : ℝ) + 1) a b (fun q => ‖b q‖) (Lp.memLp b).norm
  intro n
  filter_upwards [ha n] with q hq
  refine ⟨?_, hq.2⟩
  intro hlt
  have hreal : (j q : ℝ) < (n : ℝ) + 1 := by linarith
  have hnat : j q < n + 1 := by exact_mod_cast hreal
  exact hq.1 (compactCovering_subset P (Nat.le_of_lt_succ hnat) (hj q))

/-- Closedness is used only in the finite dimensional compressed space.
There is no topology or norm assumption on a space of higher cutoffs. -/
private theorem compressedLimit [FiniteDimensional ℝ W]
    (ht : ∀ K : Set P, IsCompact K → testedOn b π N K) : π b ∈ N := by
  have hex (n : ℕ) :
      ∃ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ, π f ∈ N ∧
        ∀ᵐ q ∂μ, (q ∈ compactCovering P n → f q = b q) ∧
          ‖f q - b q‖ ≤ ‖b q‖ := by
    have hK := isCompact_compactCovering P n
    exact compactRepresentative (ht _ hK)
  choose a ha herr using hex
  have hlim : Tendsto a atTop (𝓝 b) := exhaustionLimit a herr
  have hπ : Tendsto (fun n => π (a n)) atTop (𝓝 (π b)) :=
    (π.continuous.tendsto b).comp hlim
  exact N.closed_of_finiteDimensional.mem_of_tendsto hπ (Eventually.of_forall ha)

end Cutoffs

section Selection

variable {V Y : Type u}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private theorem denseCompression (B : Y →L[ℝ] W) (N : Submodule ℝ W)
    (S : Set Y) (hS : Dense S) (h : ∀ y ∈ S, B y ∈ N) :
    ∀ y, B y ∈ N := by
  have hc : IsClosed (B ⁻¹' (N : Set W)) :=
    N.closed_of_finiteDimensional.preimage B.continuous
  have hsub : S ⊆ B ⁻¹' (N : Set W) := fun y hy => h y hy
  have hclosed : closure S ⊆ B ⁻¹' (N : Set W) :=
    closure_minimal hsub hc
  intro y
  exact hclosed (hS y)

omit [FiniteDimensional ℝ W] in
/-- Lift only elements of the chosen finite set. Indexing by its subtype
also gives the empty list when there are no generators to lift. -/
private theorem liftGenerators (B : Y →L[ℝ] W) (T : Set (Y × Y))
    (t : Finset W) (ht : (t : Set W) ⊆ (fun p : Y × Y => B p.1) '' T) :
    ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ T) ∧
      (t : Set W) ⊆ B.toLinearMap '' {y : Y | ∃ p ∈ pairs, y = p.1} := by
  have hex : ∀ w : ↥t, ∃ p ∈ T, B p.1 = w.val := fun w => ht w.property
  choose pick hpick hval using hex
  let pairs := t.attach.toList.map pick
  refine ⟨pairs, ?_, ?_⟩
  · intro p hp
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hp
    exact hpick w
  · intro w hw
    let i : ↥t := ⟨w, hw⟩
    have hi : i ∈ t.attach.toList := Finset.mem_toList.mpr (Finset.mem_attach t i)
    have hp : pick i ∈ pairs := List.mem_map.mpr ⟨i, hi, rfl⟩
    exact ⟨(pick i).1, ⟨pick i, hp, rfl⟩, hval i⟩

/-- Choose independent compressed vectors before lifting to the target.
This avoids any finite dimensionality assumption on the target itself. -/
private theorem finiteSelection (B : Y →L[ℝ] W) (T : Set (Y × Y)) :
    ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ T) ∧
      Submodule.span ℝ ((fun p : Y × Y => B p.1) '' T) ≤
        (Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1}).map B.toLinearMap := by
  let U := (fun p : Y × Y => B p.1) '' T
  obtain ⟨t, ht, _, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ U
  obtain ⟨pairs, hpairs, hsub⟩ := liftGenerators B T t ht
  refine ⟨pairs, hpairs, ?_⟩
  rw [Submodule.map_span]
  change Submodule.span ℝ U ≤ _
  rw [← hspan]
  exact Submodule.span_mono hsub

omit [FiniteDimensional ℝ W] in
/-- The selected first components reproduce the compressed value of
each target. Subtract a lift to land in the range of the original map. -/
private theorem fillFromCompression (D : V →L[ℝ] Y) (B : Y →L[ℝ] W)
    (F : Submodule ℝ Y) (hker : ∀ y, B y = 0 → y ∈ D.range)
    (himage : ∀ y, B y ∈ F.map B.toLinearMap) : D.range ⊔ F = ⊤ := by
  apply top_unique
  intro y _hy
  obtain ⟨z, hz, he⟩ := Submodule.mem_map.mp (himage y)
  change B z = B y at he
  have hdiff : y - z ∈ D.range := by
    apply hker
    rw [map_sub, he, sub_self]
  have hsum : y - z + z ∈ D.range ⊔ F :=
    (D.range ⊔ F).add_mem (Submodule.mem_sup_left hdiff) (Submodule.mem_sup_right hz)
  rw [sub_add_cancel] at hsum
  exact hsum

end Selection

/-- From local tests for a dense set of targets, select actual ordered
pairs whose first components fill the entire cokernel of D. -/
theorem one_compact_induction_selects_all_the_needed_normal_pairs :
    ∀ (P : Type) [TopologicalSpace P] [ChartedSpace (Model 4) P]
      [SigmaCompactSpace P] [MeasurableSpace P] (μ : Measure P),
      let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      let Good := fun m : P → ℝ =>
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
      ∀ (V Y : Type u)
        [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
        (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
        (D : V →L[ℝ] Y) (A : Y →L[ℝ] H) (π : H →L[ℝ] W)
        (T : Set (Y × Y)) (S : Set Y),
      Dense S → (∀ y : Y, π (A y) = 0 → y ∈ D.range) →
      let N := Submodule.span ℝ ((fun p : Y × Y => π (A p.1)) '' T)
      (∀ y ∈ S, ∀ x : P, ∃ η : P → ℝ, Good η ∧ (∀ᶠ q in 𝓝 x, η q = 1) ∧
        ∀ ξ : P → ℝ, Good ξ → ∃ f : H,
          (∀ᵐ q ∂μ, f q = (η q ^ 2 * ξ q) • ((A y) q)) ∧ π f ∈ N) →
      ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ T) ∧
        D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ := by
  intro P _ _ _ _ μ H Good V Y _ _ _ _ W _ _ _ D A π T S hS hRange N hloc
  let B := π.comp A
  have hcore : ∀ y ∈ S, B y ∈ N := by
    intro y hy
    change π (A y) ∈ N
    apply compressedLimit
    intro K hK
    exact testedCompact (hloc y hy) hK
  have hall : ∀ y, B y ∈ N := denseCompression B N S hS hcore
  obtain ⟨pairs, hpairs, hspan⟩ := finiteSelection B T
  let F := Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1}
  have hcompressed : N ≤ F.map B.toLinearMap := hspan
  have himage : ∀ y : Y, B y ∈ F.map B.toLinearMap := by
    intro y
    exact hcompressed (hall y)
  have hfill : D.range ⊔ F = ⊤ :=
    fillFromCompression D B F hRange himage
  exact ⟨pairs, hpairs, hfill⟩

private theorem checkedExpected :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace (Model 4) P]
      [SigmaCompactSpace P] [MeasurableSpace P] (μ : Measure P),
      let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      let Good := fun m : P → ℝ =>
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ m ∧ ∀ q, m q ∈ Icc (0 : ℝ) 1
      ∀ (V Y : Type u)
        [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
        (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
        (D : V →L[ℝ] Y) (A : Y →L[ℝ] H) (π : H →L[ℝ] W)
        (T : Set (Y × Y)) (S : Set Y),
      Dense S → (∀ y : Y, π (A y) = 0 → y ∈ D.range) →
      let N := Submodule.span ℝ ((fun p : Y × Y => π (A p.1)) '' T)
      (∀ y ∈ S, ∀ x : P, ∃ η : P → ℝ, Good η ∧ (∀ᶠ q in 𝓝 x, η q = 1) ∧
        ∀ ξ : P → ℝ, Good ξ → ∃ f : H,
          (∀ᵐ q ∂μ, f q = (η q ^ 2 * ξ q) • ((A y) q)) ∧ π f ∈ N) →
      ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ T) ∧
        D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ := one_compact_induction_selects_all_the_needed_normal_pairs.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCompactInductionSelectsAllTheNeededNormalPairs
