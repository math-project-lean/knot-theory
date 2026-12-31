import KnotHolonomy.ProofExecution20261113.OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar

noncomputable section

open Set Filter
open scoped _root_.Topology

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRankedCompactificationHasItsExactBoundary

universe u w z

open OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar
  (ranked forwardProfiles recovery interiorLengthBound)
open OriginalASDLongNeckGivesItsActualCollar
  (originalExtractionOpen originalCollarSource originalCollarCoordinate)

def orbitSequenceExtraction {M : Type w} {P : Type z} [TopologicalSpace M]
    (windows : P → ℕ → Set M) : Prop :=
  ∀ x : ℕ → M, ∃ f : ℕ → ℕ, StrictMono f ∧
    ((∃ m : M, Tendsto (x ∘ f) atTop (nhds m)) ∨
      ∃ p : P, ∀ n, x (f n) ∈ windows p n)

def actualRankedBasis {M : Type w} {P : Type z} [TopologicalSpace M]
    [TopologicalSpace (M ⊕ P)] (windows : P → ℕ → Set M) : Prop :=
  (∀ V : Set (M ⊕ P), IsOpen V ↔ originalExtractionOpen windows V) ∧
  (∀ p n, IsOpen (windows p n)) ∧ ∀ p, Antitone (windows p)

def exactCollars {M : Type w} {P : Type z} [TopologicalSpace (M ⊕ P)]
    (T₀ : P → ℝ) (γ : P → ℝ → M) (c : ℝ)
    (e : P → OpenPartialHomeomorph (M ⊕ P) NNReal) : Prop :=
  ∀ p : P, (e p).source = originalCollarSource (γ p) p (T₀ p) ∧
    (e p).target = Iio (originalCollarCoordinate c (T₀ p)) ∧ (e p) (Sum.inr p) = 0 ∧
    ∀ T > T₀ p, (e p) (Sum.inl (γ p T)) = originalCollarCoordinate c T

def distinguishedBoundary {M : Type w} {P : Type z} (z₀ : M) : Set (M ⊕ P) :=
  {Sum.inl z₀} ∪ Set.range Sum.inr

def exactAtlas {M : Type w} {P : Type z} [TopologicalSpace (M ⊕ P)]
    (z₀ : M) (e : P → OpenPartialHomeomorph (M ⊕ P) NNReal)
    (reducer : OpenPartialHomeomorph (M ⊕ P) NNReal)
    (ordinary : {m : M // m ≠ z₀} → OpenPartialHomeomorph (M ⊕ P) NNReal) : Prop :=
  Sum.inl z₀ ∈ reducer.source ∧ reducer (Sum.inl z₀) = 0 ∧
  (∀ m : {m : M // m ≠ z₀}, Sum.inl m.val ∈ (ordinary m).source) ∧
  (∀ p : P, Sum.inr p ∈ (e p).source) ∧
  (∀ x ∈ reducer.source, reducer x = 0 ↔ x ∈ distinguishedBoundary (P := P) z₀) ∧
  (∀ m : {m : M // m ≠ z₀}, ∀ x ∈ (ordinary m).source,
    ordinary m x = 0 ↔ x ∈ distinguishedBoundary (P := P) z₀) ∧
  ∀ p : P, ∀ x ∈ (e p).source, e p x = 0 ↔ x ∈ distinguishedBoundary (P := P) z₀

private theorem isOpen_forall_lt_upper
    {X : Type u} [TopologicalSpace X]
    (f : ℕ → X → ℝ) (ε : ℝ) (hCont : ∀ i, Continuous (f i)) (n : ℕ) :
    IsOpen {x : X | ∀ i < n, f i x < ε} := by
  induction n with
  | zero =>
    have hUniv : {x : X | ∀ i < 0, f i x < ε} = Set.univ := by
      ext x
      simp
    rw [hUniv]
    exact isOpen_univ
  | succ k ih =>
    have hInter :
        {x : X | ∀ i < k + 1, f i x < ε} =
          {x : X | ∀ i < k, f i x < ε} ∩ {x : X | f k x < ε} := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff]
      constructor
      · intro h
        exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩
      · rintro ⟨hk, hlast⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hk i hlt
        · exact hlast
    rw [hInter]
    exact ih.inter (isOpen_Iio.preimage (hCont k))

theorem the_actual_ranked_tests_give_the_same_nested_open_basis :
∀ (X : Type u) (M : Type w) (P : Type z) [TopologicalSpace X] [TopologicalSpace M]
    [TopologicalSpace (M ⊕ P)] (q : X → M) (label : P → X → ℕ → Prop)
    (middle : P → X → ℝ) (high : P → ℕ → X → ℝ) (length : P → X → ℝ),
    IsOpenMap q →
    (∀ p n, IsOpen {x | label p x n}) →
    (∀ p x i j, i ≤ j → label p x j → label p x i) →
    (∀ p, Continuous (middle p)) → (∀ p i, Continuous (high p i)) →
    (∀ p, Continuous (length p)) →
    (∀ V : Set (M ⊕ P), IsOpen V ↔ OriginalASDLongNeckGivesItsActualCollar.originalExtractionOpen (OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar.ranked q label middle high length) V) →
    actualRankedBasis (OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar.ranked q label middle high length) := by
  intro X M P _ _ _ q label middle high length
    hqOpen hLabelOpen hLabelMono hMiddle hHigh hLength hOpen
  refine ⟨hOpen, ?_, ?_⟩
  · intro p n
    have hSetEq :
        {x : X | label p x n ∧ middle p x < OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar.radius n ∧
          (∀ i < n, high p i x < OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar.radius n) ∧
          (n : ℝ) < length p x} =
          {x : X | label p x n} ∩
            ({x : X | middle p x < OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar.radius n} ∩
              ({x : X | ∀ i < n, high p i x < OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar.radius n} ∩
                {x : X | (n : ℝ) < length p x})) := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff]
    have hPreOpen :
        IsOpen {x : X | label p x n ∧ middle p x < OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar.radius n ∧
          (∀ i < n, high p i x < OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar.radius n) ∧
          (n : ℝ) < length p x} := by
      rw [hSetEq]
      exact (hLabelOpen p n).inter
        ((isOpen_Iio.preimage (hMiddle p)).inter
          ((isOpen_forall_lt_upper (high p) _ (hHigh p) n).inter
            (isOpen_Ioi.preimage (hLength p))))
    exact hqOpen _ hPreOpen
  · intro p m n hmn
    have hRadLe :
        OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar.radius n ≤
          OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar.radius m :=
      OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar.the_actual_rank_radii_are_positive_antitone_and_tend_to_zero.2.1 hmn
    have hCastLe : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    rintro y ⟨x, ⟨hLab, hMid, hHighX, hLen⟩, rfl⟩
    refine ⟨x, ⟨hLabelMono p x m n hmn hLab, lt_of_lt_of_le hMid hRadLe, ?_, lt_of_le_of_lt hCastLe hLen⟩, rfl⟩
    intro i hi
    exact lt_of_lt_of_le (hHighX i (lt_of_lt_of_le hi hmn)) hRadLe

theorem the_same_original_extraction_topology_is_second_countable :
∀ (M : Type w) (P : Type z) [TopologicalSpace M] [SecondCountableTopology M] [Finite P]
    [TopologicalSpace (M ⊕ P)] (windows : P → ℕ → Set M),
    actualRankedBasis windows → Topology.IsOpenEmbedding (Sum.inl : M → M ⊕ P) →
    SecondCountableTopology (M ⊕ P) := by
  intro M P _ _ _ _ windows hBasis hInlEmb
  obtain ⟨hOpen, hWinOpen, _⟩ := hBasis
  have : Countable P := Finite.to_countable
  let B : Set (Set M) := TopologicalSpace.countableBasis M
  have hBCount : B.Countable := TopologicalSpace.countable_countableBasis M
  have hBBasis : TopologicalSpace.IsTopologicalBasis B := TopologicalSpace.isBasis_countableBasis M
  let W : P → ℕ → Set (M ⊕ P) := fun p n => {Sum.inr p} ∪ Sum.inl '' (windows p n)
  have hWPre : ∀ p n, Sum.inl ⁻¹' (W p n) = windows p n := by
    intro p n
    ext m
    simp [W]
  have hWOpen : ∀ p n, IsOpen (W p n) := by
    intro p n
    refine (hOpen (W p n)).mpr ⟨?_, ?_⟩
    · rw [hWPre p n]
      exact hWinOpen p n
    · intro q hq
      have hqp : q = p := by
        rcases hq with hEq | ⟨m, _, hContr⟩
        · exact Sum.inr.inj hEq
        · cases hContr
      subst hqp
      refine ⟨n, ?_⟩
      rw [hWPre q n]
  let B' : Set (Set (M ⊕ P)) :=
    ((fun U : Set M => Sum.inl '' U) '' B) ∪ Set.range (fun pn : P × ℕ => W pn.1 pn.2)
  have hB'Count : B'.Countable :=
    (hBCount.image _).union (Set.countable_range _)
  have hB'Basis : TopologicalSpace.IsTopologicalBasis B' := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro S (⟨U, hU, rfl⟩ | ⟨⟨p, n⟩, rfl⟩)
      · exact hInlEmb.isOpenMap U (hBBasis.isOpen hU)
      · exact hWOpen p n
    · intro a U haU hUOpen
      cases a with
      | inl m =>
        have hPreOpen : IsOpen (Sum.inl ⁻¹' U) := ((hOpen U).mp hUOpen).1
        obtain ⟨V, hVB, hmV, hVSub⟩ := hBBasis.exists_subset_of_mem_open haU hPreOpen
        refine ⟨Sum.inl '' V, Or.inl ⟨V, hVB, rfl⟩, ⟨m, hmV, rfl⟩, ?_⟩
        rintro _ ⟨x, hxV, rfl⟩
        exact hVSub hxV
      | inr p =>
        obtain ⟨n, hnSub⟩ := ((hOpen U).mp hUOpen).2 p haU
        refine ⟨W p n, Or.inr ⟨(p, n), rfl⟩, Or.inl rfl, ?_⟩
        rintro x (hxEq | ⟨m, hmWin, rfl⟩)
        · rw [mem_singleton_iff] at hxEq
          rw [hxEq]
          exact haU
        · exact hnSub hmWin
  exact ⟨⟨B', hB'Count, hB'Basis.eq_generateFrom⟩⟩

private theorem exists_strictMono_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k, f k ∈ S := by
  have hNonempty : S.Nonempty := hS.nonempty
  have hNext : ∀ m : ℕ, ∃ n : ℕ, n ∈ S ∧ m < n := fun m => hS.exists_gt m
  let f : ℕ → ℕ :=
    Nat.rec (Classical.choose hNonempty) (fun _ prev => Classical.choose (hNext prev))
  have hfMem : ∀ k, f k ∈ S := by
    intro k
    cases k with
    | zero => exact Classical.choose_spec hNonempty
    | succ k => exact (Classical.choose_spec (hNext (f k))).1
  have hfStep : ∀ k, f k < f (k + 1) := fun k => (Classical.choose_spec (hNext (f k))).2
  exact ⟨f, strictMono_nat_of_lt_succ hfStep, hfMem⟩

theorem the_same_original_space_has_its_extracted_subsequences :
∀ (M : Type w) (P : Type z) [TopologicalSpace M] [Finite P]
    [TopologicalSpace (M ⊕ P)] (windows : P → ℕ → Set M),
    actualRankedBasis windows → Topology.IsOpenEmbedding (Sum.inl : M → M ⊕ P) →
    orbitSequenceExtraction windows →
    ∀ x : ℕ → M ⊕ P, ∃ f : ℕ → ℕ, StrictMono f ∧
      ∃ y : M ⊕ P, Tendsto (x ∘ f) atTop (nhds y) := by
  intro M P _ _ _ windows hBasis hInlEmb hExt x
  obtain ⟨hOpen, _, hAnti⟩ := hBasis
  by_cases hInf : {n : ℕ | ∃ p : P, x n = Sum.inr p}.Infinite
  · have hExP : ∃ p : P, {n : ℕ | x n = Sum.inr p}.Infinite := by
      by_contra hAllFin
      have hFinUnion : (⋃ p : P, {n : ℕ | x n = Sum.inr p}).Finite :=
        Set.finite_iUnion fun p => Set.not_infinite.mp fun hp => hAllFin ⟨p, hp⟩
      have hEq : {n : ℕ | ∃ p : P, x n = Sum.inr p} = ⋃ p : P, {n : ℕ | x n = Sum.inr p} := by
        ext n
        simp
      exact hInf (hEq ▸ hFinUnion)
    obtain ⟨p, hpInf⟩ := hExP
    obtain ⟨f, hfMono, hfMem⟩ := exists_strictMono_of_infinite hpInf
    refine ⟨f, hfMono, Sum.inr p, ?_⟩
    have hConst : x ∘ f = fun _ => Sum.inr p := by
      funext k
      exact hfMem k
    rw [hConst]
    exact tendsto_const_nhds
  · have hFin : {n : ℕ | ∃ p : P, x n = Sum.inr p}.Finite := Set.not_infinite.mp hInf
    obtain ⟨B, hB⟩ := hFin.bddAbove
    let N : ℕ := B + 1
    have hInlTail : ∀ k : ℕ, ∃ m : M, x (N + k) = Sum.inl m := by
      intro k
      cases hx : x (N + k) with
      | inl m => exact ⟨m, rfl⟩
      | inr p =>
        have hLe : N + k ≤ B := hB ⟨p, hx⟩
        omega
    let u : ℕ → M := fun k => Classical.choose (hInlTail k)
    have huEq : ∀ k : ℕ, x (N + k) = Sum.inl (u k) := fun k => Classical.choose_spec (hInlTail k)
    obtain ⟨g, hgMono, hAlt⟩ := hExt u
    let f : ℕ → ℕ := fun k => N + g k
    have hfMono : StrictMono f := fun a b hab => Nat.add_lt_add_left (hgMono hab) N
    rcases hAlt with ⟨m, hmTend⟩ | ⟨p, hpWin⟩
    · refine ⟨f, hfMono, Sum.inl m, ?_⟩
      have hComp : x ∘ f = Sum.inl ∘ (u ∘ g) := by
        funext k
        exact huEq (g k)
      rw [hComp]
      exact (hInlEmb.continuous.tendsto m).comp hmTend
    · refine ⟨f, hfMono, Sum.inr p, ?_⟩
      rw [tendsto_nhds]
      intro U hUOpen hpU
      obtain ⟨K, hKSub⟩ := ((hOpen U).mp hUOpen).2 p hpU
      refine Filter.eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
      have hMemK : u (g k) ∈ windows p K := hAnti p hk (hpWin k)
      change x (N + g k) ∈ U
      rw [huEq (g k)]
      exact hKSub hMemK

theorem the_actual_extracted_subsequences_make_the_same_space_compact :
∀ (M : Type w) (P : Type z) [TopologicalSpace (M ⊕ P)] [SecondCountableTopology (M ⊕ P)],
    (∀ x : ℕ → M ⊕ P, ∃ f : ℕ → ℕ, StrictMono f ∧
      ∃ y : M ⊕ P, Tendsto (x ∘ f) atTop (nhds y)) → CompactSpace (M ⊕ P) := by
  intro M P _ _ hSeq
  refine ⟨isCompact_iff_finite_subcover.mpr ?_⟩
  intro ι U hUOpen hCov
  obtain ⟨s, hsCount, hsUnion⟩ := TopologicalSpace.isOpen_iUnion_countable U hUOpen
  by_cases hsEmpty : s = ∅
  · refine ⟨∅, ?_⟩
    rw [hsEmpty, biUnion_empty] at hsUnion
    intro z hz
    have hMem : z ∈ (∅ : Set (M ⊕ P)) := hsUnion.symm ▸ hCov hz
    exact hMem.elim
  · have hsNonempty : s.Nonempty := Set.nonempty_iff_ne_empty.mpr hsEmpty
    obtain ⟨g, hgRange⟩ := hsCount.exists_eq_range hsNonempty
    have hCovNat : ∀ z : M ⊕ P, ∃ k : ℕ, z ∈ U (g k) := by
      intro z
      have hzUnion : z ∈ ⋃ i ∈ s, U i := by
        rw [hsUnion]
        exact hCov (mem_univ z)
      rcases mem_iUnion₂.mp hzUnion with ⟨i, hiS, hzi⟩
      rw [hgRange] at hiS
      rcases hiS with ⟨k, rfl⟩
      exact ⟨k, hzi⟩
    by_contra hNoFin
    have hMiss : ∀ n : ℕ, ∃ z : M ⊕ P, ∀ k ≤ n, z ∉ U (g k) := by
      intro n
      by_contra hNoMiss
      let _ : DecidableEq ι := Classical.decEq ι
      refine hNoFin ⟨(Finset.range (n + 1)).image g, ?_⟩
      intro z _
      have hzHit : ∃ k ≤ n, z ∈ U (g k) := by
        by_contra hzNone
        exact hNoMiss ⟨z, fun k hk hzk => hzNone ⟨k, hk, hzk⟩⟩
      obtain ⟨k, hkLe, hzk⟩ := hzHit
      refine mem_iUnion₂.mpr ⟨g k, ?_, hzk⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkLe), rfl⟩
    let x : ℕ → M ⊕ P := fun n => Classical.choose (hMiss n)
    have hxMiss : ∀ n : ℕ, ∀ k ≤ n, x n ∉ U (g k) := fun n => Classical.choose_spec (hMiss n)
    obtain ⟨f, hfMono, y, hyTend⟩ := hSeq x
    obtain ⟨k₀, hyU⟩ := hCovNat y
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hyTend.eventually ((hUOpen (g k₀)).mem_nhds hyU))
    let n : ℕ := max N k₀
    have hnHit : x (f n) ∈ U (g k₀) := hN n (le_max_left N k₀)
    have hkLeFn : k₀ ≤ f n := le_trans (le_max_right N k₀) (hfMono.id_le n)
    exact hxMiss (f n) k₀ hkLeFn hnHit

theorem the_same_broken_collar_charts_have_their_exact_zeros :
∀ (M : Type w) (P : Type z) [TopologicalSpace (M ⊕ P)] (z₀ : M)
    (T₀ : P → ℝ) (γ : P → ℝ → M) (c : ℝ)
    (e : P → OpenPartialHomeomorph (M ⊕ P) NNReal),
    0 < c → exactCollars T₀ γ c e →
    (∀ p T, T₀ p < T → γ p T ≠ z₀) →
    (∀ p, Sum.inr p ∈ (e p).source) ∧
    ∀ p : P, ∀ x ∈ (e p).source, e p x = 0 ↔ x ∈ distinguishedBoundary (P := P) z₀ := by
  intro M P _ z₀ T₀ γ c e _ hCollars hAvoid
  have hInrMem : ∀ p : P, Sum.inr p ∈ (e p).source := by
    intro p
    rw [(hCollars p).1]
    exact Or.inl rfl
  refine ⟨hInrMem, ?_⟩
  intro p x hx
  rw [(hCollars p).1] at hx
  rcases hx with hxEq | ⟨_, ⟨T, hT, rfl⟩, rfl⟩
  · rw [mem_singleton_iff] at hxEq
    subst hxEq
    constructor
    · intro _
      exact Or.inr ⟨p, rfl⟩
    · intro _
      exact (hCollars p).2.2.1
  · have hVal : e p (Sum.inl (γ p T)) = originalCollarCoordinate c T := (hCollars p).2.2.2 T hT
    constructor
    · intro hZero
      rw [hVal] at hZero
      have hExpZero : Real.exp (-c * T) = 0 := congrArg Subtype.val hZero
      exact False.elim ((Real.exp_pos (-c * T)).ne' hExpZero)
    · intro hBdry
      rcases hBdry with hEqZ | ⟨q, hEqInr⟩
      · rw [mem_singleton_iff] at hEqZ
        exact False.elim (hAvoid p T hT (Sum.inl.inj hEqZ))
      · cases hEqInr

private def liftChart
    {M : Type w} {P : Type z} [TopologicalSpace M] [TopologicalSpace (M ⊕ P)]
    (hInl : Topology.IsOpenEmbedding (Sum.inl : M → M ⊕ P))
    (f : OpenPartialHomeomorph M NNReal) :
    OpenPartialHomeomorph (M ⊕ P) NNReal where
  toFun
    | Sum.inl m => f m
    | Sum.inr _ => 0
  invFun y := Sum.inl (f.symm y)
  source := Sum.inl '' f.source
  target := f.target
  map_source' := by
    rintro _ ⟨m, hm, rfl⟩
    exact f.map_source hm
  map_target' := by
    intro y hy
    exact ⟨f.symm y, f.map_target hy, rfl⟩
  left_inv' := by
    rintro _ ⟨m, hm, rfl⟩
    exact congrArg Sum.inl (f.left_inv hm)
  right_inv' := by
    intro y hy
    exact f.right_inv hy
  open_source := hInl.isOpenMap f.source f.open_source
  open_target := f.open_target
  continuousOn_toFun := by
    rw [continuousOn_open_iff (hInl.isOpenMap f.source f.open_source)]
    intro U hU
    have hPreEq :
        Sum.inl '' f.source ∩ (fun x : M ⊕ P => match x with | Sum.inl m => f m | Sum.inr _ => 0) ⁻¹' U =
          Sum.inl '' (f.source ∩ f ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨⟨m, hm, rfl⟩, hfm⟩
        exact ⟨m, ⟨hm, hfm⟩, rfl⟩
      · rintro ⟨m, ⟨hm, hfm⟩, rfl⟩
        exact ⟨⟨m, hm, rfl⟩, hfm⟩
    rw [hPreEq]
    have hInnerOpen : IsOpen (f.source ∩ f ⁻¹' U) :=
      (continuousOn_open_iff f.open_source).mp f.continuousOn_toFun U hU
    exact hInl.isOpenMap _ hInnerOpen
  continuousOn_invFun := hInl.continuous.comp_continuousOn f.continuousOn_invFun

private def expToNNRealChart : OpenPartialHomeomorph ℝ NNReal where
  toFun x := ⟨Real.exp x, (Real.exp_pos x).le⟩
  invFun y := Real.log (y : ℝ)
  source := Set.univ
  target := Ioi (0 : NNReal)
  map_source' x _ := Real.exp_pos x
  map_target' _ _ := trivial
  left_inv' x _ := Real.log_exp x
  right_inv' y hy := Subtype.ext (Real.exp_log hy)
  open_source := isOpen_univ
  open_target := isOpen_Ioi
  continuousOn_toFun := (Real.continuous_exp.subtype_mk _).continuousOn
  continuousOn_invFun := by
    refine Real.continuousOn_log.comp NNReal.continuous_coe.continuousOn ?_
    intro y hy
    exact ne_of_gt (show (0 : ℝ) < (y : ℝ) from hy)

theorem the_same_open_orbit_keeps_its_ordinary_and_reducer_charts :
∀ (M : Type w) (P : Type z) [TopologicalSpace M] [TopologicalSpace (M ⊕ P)] (z₀ : M)
    (r : OpenPartialHomeomorph M NNReal) (h : {m : M // m ≠ z₀} → OpenPartialHomeomorph M ℝ),
    Topology.IsOpenEmbedding (Sum.inl : M → M ⊕ P) →
    z₀ ∈ r.source → r z₀ = 0 →
    (∀ m : {m : M // m ≠ z₀}, m.val ∈ (h m).source ∧ z₀ ∉ (h m).source) →
    ∃ (R : OpenPartialHomeomorph (M ⊕ P) NNReal)
      (C : {m : M // m ≠ z₀} → OpenPartialHomeomorph (M ⊕ P) NNReal),
      R.source = Sum.inl '' r.source ∧
      (∀ m ∈ r.source, R (Sum.inl m) = r m) ∧
      (∀ m : {m : M // m ≠ z₀}, (C m).source = Sum.inl '' (h m).source) ∧
      ∀ m : {m : M // m ≠ z₀}, ∀ x ∈ (h m).source, ((C m) (Sum.inl x) : ℝ) = Real.exp ((h m) x) := by
  intro M P _ _ z₀ r h hInl _ _ _
  refine ⟨liftChart hInl r, fun m => liftChart hInl ((h m).trans expToNNRealChart), rfl, ?_, ?_, ?_⟩
  · intro m _
    rfl
  · intro m
    change Sum.inl '' ((h m).source ∩ (h m) ⁻¹' Set.univ) = Sum.inl '' (h m).source
    rw [preimage_univ, inter_univ]
  · intro m x _
    rfl

theorem the_original_three_chart_families_have_their_exact_boundary :
∀ (M : Type w) (P : Type z) [TopologicalSpace M] [TopologicalSpace (M ⊕ P)] (z₀ : M)
    (r : OpenPartialHomeomorph M NNReal) (h : {m : M // m ≠ z₀} → OpenPartialHomeomorph M ℝ)
    (T₀ : P → ℝ) (γ : P → ℝ → M) (c : ℝ)
    (e : P → OpenPartialHomeomorph (M ⊕ P) NNReal),
    Topology.IsOpenEmbedding (Sum.inl : M → M ⊕ P) →
    z₀ ∈ r.source → r z₀ = 0 →
    (∀ m : {m : M // m ≠ z₀}, m.val ∈ (h m).source ∧ z₀ ∉ (h m).source) →
    0 < c → exactCollars T₀ γ c e → (∀ p T, T₀ p < T → γ p T ≠ z₀) →
    ∃ (R : OpenPartialHomeomorph (M ⊕ P) NNReal)
      (C : {m : M // m ≠ z₀} → OpenPartialHomeomorph (M ⊕ P) NNReal),
      exactAtlas z₀ e R C := by
  intro M P _ _ z₀ r h T₀ γ c e hInl hz0 hrz0 hh hc hCollars hAvoid
  obtain ⟨R, C, hRSource, hRVal, hCSource, hCVal⟩ :=
    the_same_open_orbit_keeps_its_ordinary_and_reducer_charts M P z₀ r h hInl hz0 hrz0 hh
  obtain ⟨hEInr, hEZeros⟩ :=
    the_same_broken_collar_charts_have_their_exact_zeros M P z₀ T₀ γ c e hc hCollars hAvoid
  refine ⟨R, C, ?_, ?_, ?_, hEInr, ?_, ?_, hEZeros⟩
  · rw [hRSource]
    exact ⟨z₀, hz0, rfl⟩
  · rw [hRVal z₀ hz0, hrz0]
  · intro m
    rw [hCSource m]
    exact ⟨m.val, (hh m).1, rfl⟩
  · intro x hxR
    rw [hRSource] at hxR
    rcases hxR with ⟨y, hyr, rfl⟩
    rw [hRVal y hyr]
    constructor
    · intro hry
      have hyz : y = z₀ := r.injOn hyr hz0 (by rw [hry, hrz0])
      rw [hyz]
      exact Or.inl rfl
    · intro hBdry
      rcases hBdry with hEqZ | ⟨q, hEqInr⟩
      · rw [mem_singleton_iff] at hEqZ
        rw [Sum.inl.inj hEqZ, hrz0]
      · cases hEqInr
  · intro m x hxC
    rw [hCSource m] at hxC
    rcases hxC with ⟨y, hyh, rfl⟩
    constructor
    · intro hZero
      have hExpZero : Real.exp ((h m) y) = 0 := by
        rw [← hCVal m y hyh, hZero]
        rfl
      exact False.elim ((Real.exp_pos ((h m) y)).ne' hExpZero)
    · intro hBdry
      rcases hBdry with hEqZ | ⟨q, hEqInr⟩
      · rw [mem_singleton_iff] at hEqZ
        have hyz : y = z₀ := Sum.inl.inj hEqZ
        exact False.elim ((hh m).2 (hyz ▸ hyh))
      · cases hEqInr

theorem the_same_ranked_physical_compactification_has_its_exact_boundary :
∀ (X : Type u) (M : Type w) (P : Type z) [TopologicalSpace X] [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [Finite P]
    (q : X → M) (label : P → X → ℕ → Prop) (middle : P → X → ℝ)
    (high : P → ℕ → X → ℝ) (length : P → X → ℝ)
    (T₀ : P → ℝ) (γ : P → ℝ → M) (c : ℝ)
    (y : P → ℝ → X) (test : ℕ → M → ℝ) (ref : P → ℕ → ℝ)
    (z₀ : M) (r : OpenPartialHomeomorph M NNReal)
    (h : {m : M // m ≠ z₀} → OpenPartialHomeomorph M ℝ),
    IsOpenMap q → 0 < c →
    (∀ p n, IsOpen {x | label p x n}) →
    (∀ p x i j, i ≤ j → label p x j → label p x i) →
    (∀ p, Continuous (middle p)) → (∀ p i, Continuous (high p i)) →
    (∀ p, Continuous (length p)) →
    (∀ p x, 0 ≤ middle p x ∧ ∀ i, 0 ≤ high p i x) →
    (∀ p, Topology.IsOpenEmbedding (fun T : Ioi (T₀ p) => γ p T.val)) →
    OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar.forwardProfiles q label middle high length γ y →
    OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar.recovery q label middle high length γ →
    OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar.interiorLengthBound q label length →
    (∀ p q' : P, p ≠ q' → ∃ i, ref p i ≠ ref q' i) →
    (∀ p x n, label p x n → ∀ i < n, |test i (q x) - ref p i| ≤ high p i x) →
    (∀ x : ℕ → M, ∃ f : ℕ → ℕ, StrictMono f ∧
      ((∃ m : M, Tendsto (x ∘ f) atTop (nhds m)) ∨
        ∃ p : P, ∀ n, x (f n) ∈ OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar.ranked q label middle high length p n)) →
    z₀ ∈ r.source → r z₀ = 0 →
    (∀ m : {m : M // m ≠ z₀}, m.val ∈ (h m).source ∧ z₀ ∉ (h m).source) →
    (∀ p T, T₀ p < T → γ p T ≠ z₀) →
    ∃ t : TopologicalSpace (M ⊕ P),
      letI : TopologicalSpace (M ⊕ P) := t
      (∀ V : Set (M ⊕ P), IsOpen V ↔ OriginalASDLongNeckGivesItsActualCollar.originalExtractionOpen (OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar.ranked q label middle high length) V) ∧
      T2Space (M ⊕ P) ∧ SecondCountableTopology (M ⊕ P) ∧ CompactSpace (M ⊕ P) ∧
      Topology.IsOpenEmbedding (Sum.inl : M → M ⊕ P) ∧
      ∃ (e : P → OpenPartialHomeomorph (M ⊕ P) NNReal)
        (R : OpenPartialHomeomorph (M ⊕ P) NNReal)
        (C : {m : M // m ≠ z₀} → OpenPartialHomeomorph (M ⊕ P) NNReal),
        exactCollars T₀ γ c e ∧ exactAtlas z₀ e R C := by
  intro X M P _ _ _ _ _ q label middle high length T₀ γ c y test ref z₀ r h
    hqOpen hc hLabelOpen hLabelMono hMiddle hHigh hLength hNonneg hγEmb
    hFwd hRec hIntBound hSepRef hTestLe hExt hz0 hrz0 hh hAvoid
  obtain ⟨t, hOpen, hT2, hInlEmb, hCollarEx⟩ :=
    OriginalASDRankedPhysicalProfilesSupplyTheirActualCollar.the_actual_physical_profile_limits_supply_the_same_original_collar
      X M P q label middle high length T₀ γ c y test ref
      hqOpen hc hLabelOpen hLabelMono hMiddle hHigh hLength hNonneg hγEmb
      hFwd hRec hIntBound hSepRef hTestLe
  let : TopologicalSpace (M ⊕ P) := t
  have hBasis : actualRankedBasis (ranked q label middle high length) :=
    the_actual_ranked_tests_give_the_same_nested_open_basis
      X M P q label middle high length hqOpen hLabelOpen hLabelMono hMiddle hHigh hLength hOpen
  have hSC : SecondCountableTopology (M ⊕ P) :=
    the_same_original_extraction_topology_is_second_countable
      M P (ranked q label middle high length) hBasis hInlEmb
  have : SecondCountableTopology (M ⊕ P) := hSC
  have hSeq : ∀ x : ℕ → M ⊕ P, ∃ f : ℕ → ℕ, StrictMono f ∧
      ∃ y : M ⊕ P, Tendsto (x ∘ f) atTop (nhds y) :=
    the_same_original_space_has_its_extracted_subsequences
      M P (ranked q label middle high length) hBasis hInlEmb hExt
  have hComp : CompactSpace (M ⊕ P) :=
    the_actual_extracted_subsequences_make_the_same_space_compact M P hSeq
  let e : P → OpenPartialHomeomorph (M ⊕ P) NNReal := fun p => Classical.choose (hCollarEx p)
  have hCollars : exactCollars T₀ γ c e := fun p => Classical.choose_spec (hCollarEx p)
  obtain ⟨R, C, hAtlas⟩ :=
    the_original_three_chart_families_have_their_exact_boundary
      M P z₀ r h T₀ γ c e hInlEmb hz0 hrz0 hh hc hCollars hAvoid
  exact ⟨t, hOpen, hT2, hSC, hComp, hInlEmb, e, R, C, hCollars, hAtlas⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRankedCompactificationHasItsExactBoundary
