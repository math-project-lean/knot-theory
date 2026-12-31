import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCutoffAndItsDerivativeLiftAcrossBothAxes

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000
open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

open OriginalThePhysicalCutoffAndItsDerivativeLiftAcrossBothAxes

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalHeightCutoffIsConstantOffTheTwoActualEnds

universe u

variable {K : Representative} {disk : ImmersedDisk K}

private theorem constant_derivative (G : Completion.Geometry disk)
    (f : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G)
    (c : ℝ) (h : f =ᶠ[𝓝 q] fun _ => c) :
    mvfderiv (𝓡 4) f q = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  unfold mvfderiv
  rw [h.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℝ))]
  simp only [mfderiv_const, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero]

/-- Keep the positive-time coordinate and its actual value in the inverse
direction. This makes it possible to cut down a transition integral without
choosing a parametrization of either component of the complement. -/
private theorem height_end_iff (disk : ImmersedDisk K)
    (x : Completion.Ambient disk) :
    1 < actualCompletedHeight disk x ↔
      ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime),
        1 < p.2.val ∧ x = ASDGeometry.openEndMap (d := disk) e p ∧
        actualCompletedHeight disk x = p.2.val := by
  constructor
  · intro hx
    obtain ⟨e, p, hp, he⟩ :=
      actual_completed_height_above_core_is_on_an_original_end
        disk 1 (by norm_num) x hx
    refine ⟨e, p, hp, he.symm, ?_⟩
    rw [← he]
    exact actualCompletedHeight_openEnd disk e p
  · rintro ⟨_, _, hp, _, ht⟩
    exact lt_of_lt_of_eq hp ht.symm

/-- On the open complement the two constant regions give actual zero
differentials. The strict inequalities here leave both seam levels in the
closed transition strip. -/
private theorem plateaus (G : Completion.Geometry disk)
    (τ : ASDGeometry.Complement G → ℝ)
    (hl : ∀ q : ASDGeometry.Complement G, actualCompletedHeight disk q.val ≤ 5 / 4 → τ q = 1)
    (hh : ∀ q : ASDGeometry.Complement G, 7 / 4 ≤ actualCompletedHeight disk q.val → τ q = 0) :
    let P := ASDGeometry.Complement G
    let t := fun q : P => actualCompletedHeight disk q.val
    (∀ q : P, t q < 5 / 4 →
      (τ =ᶠ[𝓝 q] fun _ => 1) ∧ mvfderiv (𝓡 4) τ q = 0) ∧
    (∀ q : P, 7 / 4 < t q →
      (τ =ᶠ[𝓝 q] fun _ => 0) ∧ mvfderiv (𝓡 4) τ q = 0) ∧
    (∀ q : P, mvfderiv (𝓡 4) τ q ≠ 0 → t q ∈ Icc (5 / 4) (7 / 4)) ∧
    (∀ q : P, τ q ≠ 1 ∨ mvfderiv (𝓡 4) τ q ≠ 0 → 5 / 4 ≤ t q) := by
  intro P t
  have hv : Continuous (Subtype.val : P → Completion.Ambient disk) :=
    continuous_subtype_val
  have ht : Continuous t := (actualCompletedHeight_continuous disk).comp hv
  have low (q : P) (hq : t q < 5 / 4) :
      (τ =ᶠ[𝓝 q] fun _ => 1) ∧ mvfderiv (𝓡 4) τ q = 0 := by
    have ho : IsOpen {r : P | t r < 5 / 4} := isOpen_lt ht continuous_const
    have he : τ =ᶠ[𝓝 q] fun _ => 1 := by
      filter_upwards [ho.mem_nhds hq] with r hr
      exact hl r (le_of_lt hr)
    exact ⟨he, constant_derivative G τ q 1 he⟩
  have high (q : P) (hq : 7 / 4 < t q) :
      (τ =ᶠ[𝓝 q] fun _ => 0) ∧ mvfderiv (𝓡 4) τ q = 0 := by
    have ho : IsOpen {r : P | 7 / 4 < t r} := isOpen_lt continuous_const ht
    have he : τ =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [ho.mem_nhds hq] with r hr
      exact hh r (le_of_lt hr)
    exact ⟨he, constant_derivative G τ q 0 he⟩
  refine ⟨low, high, ?_, ?_⟩
  · intro q hq
    exact ⟨le_of_not_gt fun h => hq (low q h).2,
      le_of_not_gt fun h => hq (high q h).2⟩
  · intro q hq
    apply le_of_not_gt
    intro h
    rcases hq with hq | hq
    · exact hq (hl q h.le)
    · exact hq (low q h).2

/-- These closures are taken in the complement. In particular, compactness
of the ambient sublevel alone would not imply compactness of the first one. -/
private theorem three_closed_bounds (G : Completion.Geometry disk)
    (τ : ASDGeometry.Complement G → ℝ)
    (hl : ∀ q : ASDGeometry.Complement G, actualCompletedHeight disk q.val ≤ 5 / 4 → τ q = 1)
    (hh : ∀ q : ASDGeometry.Complement G, 7 / 4 ≤ actualCompletedHeight disk q.val → τ q = 0)
    (hd : ∀ q, mvfderiv (𝓡 4) τ q ≠ 0 →
      actualCompletedHeight disk q.val ∈ Icc (5 / 4) (7 / 4)) :
    let P := ASDGeometry.Complement G
    let t := fun q : P => actualCompletedHeight disk q.val
    tsupport τ ⊆ {q | t q ≤ 7 / 4} ∧
    tsupport (fun q => 1 - τ q) ⊆ {q | 5 / 4 ≤ t q} ∧
    closure {q | mvfderiv (𝓡 4) τ q ≠ 0} ⊆
      {q | t q ∈ Icc (5 / 4) (7 / 4)} := by
  intro P t
  have hv : Continuous (Subtype.val : P → Completion.Ambient disk) :=
    continuous_subtype_val
  have ht : Continuous t := (actualCompletedHeight_continuous disk).comp hv
  refine ⟨?_, ?_, ?_⟩
  · refine closure_minimal ?_ (isClosed_le ht continuous_const)
    intro q hq
    change t q ≤ 7 / 4
    exact le_of_not_gt fun h => hq (hh q h.le)
  · refine closure_minimal ?_ (isClosed_le continuous_const ht)
    intro q hq
    change 5 / 4 ≤ t q
    apply le_of_not_gt
    intro h
    apply hq
    change 1 - τ q = 0
    rw [hl q h.le, sub_self]
  · exact closure_minimal (fun q hq => hd q hq) (isClosed_Icc.preimage ht)

/-- Removing an ambient open neighbourhood of the entire surface leaves
a compact subset even in the topology of the punctured manifold. -/
private theorem excised_sublevel (G : Completion.Geometry disk)
    (C V : Set (Completion.Ambient disk))
    (hc : IsCompact C) (ho : IsOpen V)
    (hv : range (Completion.surfaceMap disk) ⊆ V) :
    let P := ASDGeometry.Complement G
    let D := {q : P | q.val ∈ C ∧ q.val ∉ V}
    (Subtype.val : P → Completion.Ambient disk) '' D = C \ V ∧
    IsCompact D := by
  intro P D
  have hi : (Subtype.val : P → Completion.Ambient disk) '' D = C \ V := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · rintro ⟨hx, hnv⟩
      have hmiss : x ∉ range (Completion.surfaceMap disk) :=
        fun h => hnv (hv h)
      let q : P := ⟨x, hmiss⟩
      exact ⟨q, ⟨hx, hnv⟩, rfl⟩
  refine ⟨hi, ?_⟩
  apply Subtype.isCompact_iff.mpr
  rw [hi]
  exact hc.diff ho

/-- Excise the axis before taking support. The product is compact on the
open complement even if neither factor is compact there. The differential
of the first factor vanishes throughout the removed open set. -/
private theorem punctured_product (G : Completion.Geometry disk)
    (ψ τ : ASDGeometry.Complement G → ℝ)
    (V : Set (Completion.Ambient disk))
    (ho : IsOpen V)
    (hz : ∀ q : ASDGeometry.Complement G, q.val ∈ V → ψ q = 0)
    (hc : IsCompact {q : ASDGeometry.Complement G |
      actualCompletedHeight disk q.val ≤ 7 / 4 ∧ q.val ∉ V})
    (hh : ∀ q : ASDGeometry.Complement G,
      7 / 4 ≤ actualCompletedHeight disk q.val → τ q = 0) :
    let P := ASDGeometry.Complement G
    let t := fun q : P => actualCompletedHeight disk q.val
    let R := {q : P | t q ≤ 7 / 4 ∧ q.val ∉ V}
    tsupport (ψ * τ) ⊆ R ∧ HasCompactSupport (ψ * τ) ∧
    (∀ q : P, q.val ∈ V →
      (ψ =ᶠ[𝓝 q] fun _ => 0) ∧ mvfderiv (𝓡 4) ψ q = 0) ∧
    (∀ q : P, q ∉ R → mvfderiv (𝓡 4) (ψ * τ) q = 0) ∧
    IsCompact (closure {q : P | mvfderiv (𝓡 4) (ψ * τ) q ≠ 0}) := by
  intro P t R
  have hclosed : IsClosed R := hc.isClosed
  have hz' (q : P) (hq : q ∉ R) : (ψ * τ) q = 0 := by
    change ψ q * τ q = 0
    by_cases h : q.val ∈ V
    · rw [hz q h, zero_mul]
    · have ht : 7 / 4 < t q := lt_of_not_ge fun ht => hq ⟨ht, h⟩
      rw [hh q ht.le, mul_zero]
  have hs : tsupport (ψ * τ) ⊆ R := by
    refine closure_minimal ?_ hclosed
    intro q hq
    by_contra h
    exact hq (hz' q h)
  have hd (q : P) (hq : q ∉ R) : mvfderiv (𝓡 4) (ψ * τ) q = 0 := by
    apply constant_derivative G (ψ * τ) q 0
    filter_upwards [hclosed.isOpen_compl.mem_nhds hq] with r hr
    exact hz' r hr
  refine ⟨hs, hc.of_isClosed_subset (isClosed_tsupport _) hs, ?_, hd, ?_⟩
  · intro q hq
    have hv : Continuous (Subtype.val : P → Completion.Ambient disk) :=
      continuous_subtype_val
    have he : ψ =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [(ho.preimage hv).mem_nhds hq] with r hr
      exact hz r hr
    exact ⟨he, constant_derivative G ψ q 0 he⟩
  · refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hclosed)
    intro q hq
    by_contra h
    exact hq (hd q h)

theorem physical_height_cutoff_is_constant_off_the_two_actual_ends :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    let G := S.completion
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    let H := actualCompletedHeight disk
    let B := {y : M | H y ≤ 7 / 4}
    let C := {y : M | H y ≤ 1}
    let D := {y : M | H y ∈ Icc (5 / 4) (7 / 4)}
    let ℓ := fun y : M => 1 - χ (H y)
    let τ := fun q : P => ℓ q.val
    let t := fun q : P => H q.val
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ ∧
    (∀ q : P, τ q ≠ 1 ∨ mvfderiv (𝓡 4) τ q ≠ 0 →
      ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime),
        1 < p.2.val ∧ q.val = ASDGeometry.openEndMap (d := disk) e p) ∧
    IsCompact B ∧ tsupport ℓ ⊆ B ∧
    tsupport τ ⊆ {q | t q ≤ 7 / 4} ∧
    tsupport (fun q => 1 - τ q) ⊆ {q | 5 / 4 ≤ t q} ∧
    closure {q | mvfderiv (𝓡 4) τ q ≠ 0} ⊆
      {q | t q ∈ Icc (5 / 4) (7 / 4)} ∧
    (∀ q : P, τ q ∈ Icc (0 : ℝ) 1) ∧
    (∀ q : P, t q ≤ 5 / 4 → τ q = 1) ∧
    (∀ q : P, 7 / 4 ≤ t q → τ q = 0) ∧
    (∀ q : P, t q < 5 / 4 →
      (τ =ᶠ[𝓝 q] fun _ => 1) ∧ mvfderiv (𝓡 4) τ q = 0) ∧
    (∀ q : P, 7 / 4 < t q →
      (τ =ᶠ[𝓝 q] fun _ => 0) ∧ mvfderiv (𝓡 4) τ q = 0) ∧
    (∀ q : P, mvfderiv (𝓡 4) τ q ≠ 0 →
      ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime),
        p.2.val ∈ Icc (5 / 4) (7 / 4) ∧
        q.val = ASDGeometry.openEndMap (d := disk) e p ∧ τ q = 1 - χ p.2.val) ∧
    (∀ q : P, q ∈ nativeCore G ↔ t q ≤ 1) ∧
    (∀ q : P, 1 < t q ↔
      ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime),
        1 < p.2.val ∧ q.val = ASDGeometry.openEndMap (d := disk) e p ∧
        t q = p.2.val) ∧
    ∀ V : Set M, IsOpen V → range (Completion.surfaceMap disk) ⊆ V →
      IsCompact {q : P | q.val ∈ B ∧ q.val ∉ V} ∧
      IsCompact {q : P | q.val ∈ C ∧ q.val ∉ V} ∧
      IsCompact {q : P | q.val ∈ D ∧ q.val ∉ V} ∧
      (Subtype.val : P → M) '' {q : P | q.val ∈ C ∧ q.val ∉ V} = C \ V ∧
      ∀ ψ : P → ℝ, (∀ q : P, q.val ∈ V → ψ q = 0) →
        (∀ q ∈ nativeCore G, (ψ * τ) =ᶠ[𝓝 q] ψ) ∧
        (∀ q : P, 7 / 4 < t q → (ψ * τ) =ᶠ[𝓝 q] fun _ => 0) ∧
        let R := {q : P | t q ≤ 7 / 4 ∧ q.val ∉ V}
        tsupport (ψ * τ) ⊆ R ∧ HasCompactSupport (ψ * τ) ∧
        (∀ q : P, q.val ∈ V →
          (ψ =ᶠ[𝓝 q] fun _ => 0) ∧ mvfderiv (𝓡 4) ψ q = 0) ∧
        (∀ q : P, q ∉ R → mvfderiv (𝓡 4) (ψ * τ) q = 0) ∧
        IsCompact (closure {q : P | mvfderiv (𝓡 4) (ψ * τ) q ≠ 0}) := by
  intro K disk ν omega S hG χ χ' hχ hd hc hbox hlo hhi G M P H B C D ℓ τ t
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨hs, _, hb, hsupp, _, hstrip, hunit, hlow, hhigh, hcore, _, _, _⟩ :=
    physical_cutoff_and_derivative_lift_across_both_axes S hG χ χ'
      hχ hd hc hbox hlo hhi
  have hv : ContMDiff (𝓡 4) (𝓡 4) ∞ (Subtype.val : P → M) :=
    contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)
  have hτ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ := hs.comp hv
  have hl (q : P) (hq : t q ≤ 5 / 4) : τ q = 1 := (hlow q.val hq).1
  have hh (q : P) (hq : 7 / 4 ≤ t q) : τ q = 0 := (hhigh q.val hq).1
  obtain ⟨hlg, hhg, hder, hchange⟩ := plateaus G τ hl hh
  obtain ⟨hsτ, hsdef, hsd⟩ := three_closed_bounds G τ hl hh hder
  have hend (q : P) (hq : τ q ≠ 1 ∨ mvfderiv (𝓡 4) τ q ≠ 0) :
      ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime),
        1 < p.2.val ∧ q.val = ASDGeometry.openEndMap (d := disk) e p := by
    have ht : 1 < t q := lt_of_lt_of_le (by norm_num) (hchange q hq)
    obtain ⟨e, p, hp, he, _⟩ := (height_end_iff disk q.val).mp ht
    exact ⟨e, p, hp, he⟩
  refine ⟨hτ, hend, hb, hsupp, hsτ, hsdef, hsd, fun q => hunit q.val,
    hl, hh, hlg, hhg, ?_, hcore, fun q => height_end_iff disk q.val, ?_⟩
  · intro q hq
    have ht := hder q hq
    have hgt : 1 < t q := lt_of_lt_of_le (by norm_num) ht.1
    obtain ⟨e, p, _, he, hp⟩ := (height_end_iff disk q.val).mp hgt
    refine ⟨e, p, ?_, he, ?_⟩
    · rw [← hp]
      exact ht
    · exact congrArg (fun r : ℝ => 1 - χ r) hp
  · intro V ho ha
    have hC : IsCompact C :=
      actualCompletedHeight_sublevel_isCompact disk 1 (by norm_num)
    have hB' := excised_sublevel G B V hb ho ha
    have hC' := excised_sublevel G C V hC ho ha
    have hD' := excised_sublevel G D V hstrip.1 ho ha
    refine ⟨hB'.2, hC'.2, hD'.2, hC'.1, ?_⟩
    intro ψ hz
    refine ⟨?_, ?_, punctured_product G ψ τ V ho hz hB'.2 hh⟩
    · intro q hq
      have ht : t q < 5 / 4 :=
        lt_of_le_of_lt ((hcore q).mp hq) (by norm_num)
      filter_upwards [(hlg q ht).1] with r hr
      change ψ r * τ r = ψ r
      rw [show τ r = 1 from hr, mul_one]
    · intro q hq
      filter_upwards [(hhg q hq).1] with r hr
      change ψ r * τ r = 0
      rw [show τ r = 0 from hr, mul_zero]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hG : S.GeometryConditions)
    (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    let G := S.completion
    let M := Completion.Ambient disk
    let P := ASDGeometry.Complement G
    let H := actualCompletedHeight disk
    let B := {y : M | H y ≤ 7 / 4}
    let C := {y : M | H y ≤ 1}
    let D := {y : M | H y ∈ Icc (5 / 4) (7 / 4)}
    let ℓ := fun y : M => 1 - χ (H y)
    let τ := fun q : P => ℓ q.val
    let t := fun q : P => H q.val
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ ∧
    (∀ q : P, τ q ≠ 1 ∨ mvfderiv (𝓡 4) τ q ≠ 0 →
      ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime),
        1 < p.2.val ∧ q.val = ASDGeometry.openEndMap (d := disk) e p) ∧
    IsCompact B ∧ tsupport ℓ ⊆ B ∧
    tsupport τ ⊆ {q | t q ≤ 7 / 4} ∧
    tsupport (fun q => 1 - τ q) ⊆ {q | 5 / 4 ≤ t q} ∧
    closure {q | mvfderiv (𝓡 4) τ q ≠ 0} ⊆
      {q | t q ∈ Icc (5 / 4) (7 / 4)} ∧
    (∀ q : P, τ q ∈ Icc (0 : ℝ) 1) ∧
    (∀ q : P, t q ≤ 5 / 4 → τ q = 1) ∧
    (∀ q : P, 7 / 4 ≤ t q → τ q = 0) ∧
    (∀ q : P, t q < 5 / 4 →
      (τ =ᶠ[𝓝 q] fun _ => 1) ∧ mvfderiv (𝓡 4) τ q = 0) ∧
    (∀ q : P, 7 / 4 < t q →
      (τ =ᶠ[𝓝 q] fun _ => 0) ∧ mvfderiv (𝓡 4) τ q = 0) ∧
    (∀ q : P, mvfderiv (𝓡 4) τ q ≠ 0 →
      ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime),
        p.2.val ∈ Icc (5 / 4) (7 / 4) ∧
        q.val = ASDGeometry.openEndMap (d := disk) e p ∧ τ q = 1 - χ p.2.val) ∧
    (∀ q : P, q ∈ nativeCore G ↔ t q ≤ 1) ∧
    (∀ q : P, 1 < t q ↔
      ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime),
        1 < p.2.val ∧ q.val = ASDGeometry.openEndMap (d := disk) e p ∧
        t q = p.2.val) ∧
    ∀ V : Set M, IsOpen V → range (Completion.surfaceMap disk) ⊆ V →
      IsCompact {q : P | q.val ∈ B ∧ q.val ∉ V} ∧
      IsCompact {q : P | q.val ∈ C ∧ q.val ∉ V} ∧
      IsCompact {q : P | q.val ∈ D ∧ q.val ∉ V} ∧
      (Subtype.val : P → M) '' {q : P | q.val ∈ C ∧ q.val ∉ V} = C \ V ∧
      ∀ ψ : P → ℝ, (∀ q : P, q.val ∈ V → ψ q = 0) →
        (∀ q ∈ nativeCore G, (ψ * τ) =ᶠ[𝓝 q] ψ) ∧
        (∀ q : P, 7 / 4 < t q → (ψ * τ) =ᶠ[𝓝 q] fun _ => 0) ∧
        let R := {q : P | t q ≤ 7 / 4 ∧ q.val ∉ V}
        tsupport (ψ * τ) ⊆ R ∧ HasCompactSupport (ψ * τ) ∧
        (∀ q : P, q.val ∈ V →
          (ψ =ᶠ[𝓝 q] fun _ => 0) ∧ mvfderiv (𝓡 4) ψ q = 0) ∧
        (∀ q : P, q ∉ R → mvfderiv (𝓡 4) (ψ * τ) q = 0) ∧
        IsCompact (closure {q : P | mvfderiv (𝓡 4) (ψ * τ) q ≠ 0}) := physical_height_cutoff_is_constant_off_the_two_actual_ends.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalHeightCutoffIsConstantOffTheTwoActualEnds
