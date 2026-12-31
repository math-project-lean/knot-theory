import KnotHolonomy.ProofExecution20261113.OriginalTheSameRawTimeGraphCanImposeEveryFirstTestAtOnce
import KnotHolonomy.ProofExecution20261113.OriginalOneCorrectedSlabPairSatisfiesEveryFirstAndAdjointQuaternionTest
import KnotHolonomy.ProofExecution20261113.OriginalEveryCompactCovariantProbeUsesTheSamePulledFirstRow

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open Filter MeasureTheory Set
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise InnerProductSpace Classical ENNReal ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.ProofExecution20261113
open OriginalTheSameRawTimeGraphCanImposeEveryFirstTestAtOnce
open OriginalOneCorrectedSlabPairSatisfiesEveryFirstAndAdjointQuaternionTest
open OriginalEveryCompactCovariantProbeUsesTheSamePulledFirstRow

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "ℍᵣ" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalOneLongSlabProjectionPreservesItsFirstTestsAndAllActualAdjointRows

universe u

section Representatives

variable {X : Type u} [MeasurableSpace X] {ν : Measure (ℝ × X)}

private abbrev Directions := PiLp 2 (fun _ : Fin 4 => ℍᵣ)

private abbrev SlabGraph (ν : Measure (ℝ × X)) :=
  WithLp 2 (Lp ℍᵣ 2 ν × Lp Directions 2 ν)

-- The relation specifies both L² entries, including the inhomogeneous
-- time component. It need not choose representatives simultaneously
-- over the whole family of real multipliers.
private def shifted (η h : ℝ → ℝ) (q z : SlabGraph ν) : Prop :=
  ∀ᵐ p ∂ν, z.fst p = η p.1 • q.fst p ∧
    ∀ i : Fin 4, z.snd p i = η p.1 • q.snd p i +
      if i = 0 then h p.1 • q.fst p else 0

private theorem shifted_unique (η h : ℝ → ℝ) (q z z' : SlabGraph ν)
    (hz : shifted η h q z) (hz' : shifted η h q z') :
    z = z' := by
  unfold shifted at hz hz'
  have hfst : z.fst = z'.fst := by
    apply Lp.ext
    filter_upwards [hz, hz'] with p hp hp'
    exact hp.1.trans hp'.1.symm
  have hsnd : z.snd = z'.snd := by
    apply Lp.ext
    filter_upwards [hz, hz'] with p hp hp'
    apply PiLp.ext
    intro i
    exact (hp.2 i).trans (hp'.2 i).symm
  apply WithLp.ofLp_injective 2
  exact Prod.ext hfst hsnd

end Representatives

section FirstTests

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

-- The algebraic graph sees the linear parts. Retain the original
-- continuous maps for the closed graph used by the projection.
private def linearTests (tests : Set (W →L[ℝ] ℝ)) : Set (W →ₗ[ℝ] ℝ) :=
  (fun ℓ : W →L[ℝ] ℝ => ℓ.toLinearMap) '' tests

private theorem linearTests_iff (tests : Set (W →L[ℝ] ℝ)) (q : W) :
    (∀ L ∈ linearTests tests, L q = 0) ↔
      (∀ ℓ ∈ tests, ℓ q = 0) := by
  constructor
  · intro hall ℓ hℓ
    exact hall ℓ.toLinearMap ⟨ℓ, hℓ, rfl⟩
  · intro hall L hL
    obtain ⟨ℓ, hℓ, rfl⟩ := hL
    exact hall ℓ hℓ

-- B5127 supplies existence of a shifted element of the raw graph.
-- To characterize that graph by tests on *every* representative
-- satisfying the formula, use uniqueness for each fixed multiplier.
private theorem trial_characterization
    (tests : Set (W →L[ℝ] ℝ)) (Test : W → Prop)
    (Good : (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    (shift : (ℝ → ℝ) → (ℝ → ℝ) → W → W → Prop)
    (unique : ∀ η h q z z', shift η h q z → shift η h q z' → z = z')
    (raw : Submodule ℝ W)
    (hTest : ∀ q ∈ raw, Test q)
    (hzero : ∀ q ∈ raw, ∀ ℓ ∈ tests, ℓ q = 0)
    (hstable : ∀ η h, Good η h → ∀ q ∈ raw, ∃ z ∈ raw, shift η h q z)
    (hmax : ∀ q : W, Test q →
      (∀ η h, Good η h → ∀ z, shift η h q z →
        ∀ L ∈ linearTests tests, L z = 0) → q ∈ raw) :
    ∀ q, q ∈ raw ↔ Test q ∧
      ∀ η h, Good η h → ∀ z, shift η h q z → ∀ ℓ ∈ tests, ℓ z = 0 := by
  intro q
  constructor
  · intro hq
    refine ⟨hTest q hq, ?_⟩
    intro η h hg z hz
    obtain ⟨z', hmem, hz'⟩ := hstable η h hg q hq
    have heq := unique η h q z z' hz hz'
    exact hzero z (heq.symm ▸ hmem)
  · rintro ⟨ht, hall⟩
    apply hmax q ht
    intro η h hg z hz
    exact (linearTests_iff tests z).mpr (hall η h hg z hz)

-- Closedness is needed only for each original scalar test. No
-- topological assumption on the indexing set of tests is used.
private theorem closed_graph_tests
    (tests : Set (W →L[ℝ] ℝ)) (raw : Submodule ℝ W)
    (hzero : ∀ q ∈ raw, ∀ ℓ ∈ tests, ℓ q = 0) :
    ∀ x : raw.topologicalClosure, ∀ ℓ ∈ tests, ℓ x.val = 0 := by
  intro x ℓ hℓ
  have hc : IsClosed {q : W | ℓ q = 0} :=
    isClosed_eq ℓ.continuous continuous_const
  have hi : (raw : Set W) ⊆ {q : W | ℓ q = 0} := by
    intro q hq
    exact hzero q hq ℓ hℓ
  exact (closure_minimal hi hc) x.property

private theorem subtract_graph_tests
    (tests : Set (W →L[ℝ] ℝ)) (raw : Submodule ℝ W)
    (hzero : ∀ q ∈ raw, ∀ ℓ ∈ tests, ℓ q = 0)
    (x : raw.topologicalClosure) (p : W) :
    ∀ ℓ ∈ tests, ℓ p = 0 → ℓ (p - x.val) = 0 := by
  intro ℓ hℓ hp
  have hx := closed_graph_tests tests raw hzero x ℓ hℓ
  rw [map_sub, hp, hx, sub_zero]

end FirstTests

theorem one_long_slab_projection_preserves_its_first_tests_and_all_actual_adjoint_rows :
∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ) (B A : ℝ × X → Matrix2),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    let ψ := fun C : Matrix2 =>
      (⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩ : Quaternion ℝ)
    let Test := fun q : W =>
      ∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          U t = q.fst (t, y) ∧
          q.snd (t, y) 0 =
            deriv U t + ψ (B (t, y)) * U t - U t * ψ (A (t, y))
    a < b → (∀ᵐ p ∂ν, B p ∈ su2 ∧ A p ∈ su2) →
    ∀ tests : Set (W →L[ℝ] ℝ),
    let Good := fun η h : ℝ → ℝ => (∀ t, HasDerivAt η (h t) t) ∧ Continuous h
    let shift := fun (η h : ℝ → ℝ) (q q' : W) =>
      ∀ᵐ p ∂ν, q'.fst p = η p.1 • q.fst p ∧
        ∀ i : Fin 4, q'.snd p i = η p.1 • q.snd p i +
          if i = 0 then h p.1 • q.fst p else 0
    let trial := fun q : W =>
      Test q ∧ ∀ η h, Good η h → ∀ q' : W, shift η h q q' → ∀ ℓ ∈ tests, ℓ q' = 0
    ∃ raw : Submodule ℝ W,
      (∀ q, q ∈ raw ↔ trial q) ∧
      (∀ q ∈ raw, Test q) ∧
      (∀ η h, Good η h → ∀ q ∈ raw, ∃ q' ∈ raw, shift η h q q') ∧
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∃ S : Y →L[ℝ] V,
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      (∀ f, ∀ q ∈ raw, ⟪f - D (S f), q.snd⟫_ℝ = 0) ∧
      (∀ (g : H) (f : Y),
        let w := g - J (S f)
        let r := f - D (S f)
        (∀ ℓ ∈ tests, ℓ (WithLp.toLp 2 (g, f)) = 0 →
          ℓ (WithLp.toLp 2 (w, r)) = 0) ∧
        (∀ q : W, trial q →
          (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂ν) = 0)) ∧
      ∀ (U : Set E₄) (π : E₄ → ℝ × X) (c : ℝ≥0∞),
        let τ := volume.restrict U
        let Z := Lp ℍᵣ 2 τ
        c ≠ (⊤ : ℝ≥0∞) → Measurable π → τ.map π ≤ c • ν →
        IsOpen U →
        ∀ (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ) (K : ℝ),
        0 ≤ K →
        ContinuousOn (fun z => (A z).toContinuousLinearEquiv.toContinuousLinearMap) U →
        (∀ k i, ContinuousOn (M k i) U) →
        (∀ z ∈ U, ∀ i, ∑ k, (M k i z) ^ 2 ≤ K ^ 2) →
        ∃ (P : H →L[ℝ] Z) (T : Fin 4 → Y →L[ℝ] Z),
          (∀ z : H, ⇑(P z) =ᵐ[τ] fun u => A u (z (π u))) ∧
          (∀ i d, ⇑(T i d) =ᵐ[τ] fun u => ∑ k : Fin 4, M k i u • A u (d (π u) k)) ∧
          (∀ z, ‖P z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖) ∧
          (∀ i d, ‖T i d‖ ≤ 4 * K * c.toReal ^ (1 / 2 : ℝ) * ‖d‖) ∧
          ∀ (g : H) (f : Y),
            let w := g - J (S f)
            let r := f - D (S f)
            ‖P w - P g‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ((b - a) * ‖f‖) ∧
            (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) * ‖f‖ ∧
            ((∀ᵐ p ∂ν, ‖g p‖ = 1) → ∀ᵐ z ∂τ, ‖P g z‖ = 1) ∧
            ∀ (C B' : Fin 4 → E₄ → ℍᵣ),
              (∀ i, ContinuousOn (C i) U) → (∀ i, ContinuousOn (B' i) U) →
              ∀ (i : Fin 4) (φ : E₄ → ℍᵣ),
              ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
              let u := fun z => fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)) +
                B' i z * φ z - φ z * C i z
              let row := fun (z : H) (d : Y) =>
                (∫ x, ⟪T i d x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪P z x, u x⟫_ℝ ∂τ)
              (∀ q ∈ raw, row q.fst q.snd = 0) → row g f = 0 → row w r = 0 := by
  intro X _ μ _ a b B A ν H F Y W ψ Test hab hBA tests Good shift trial
  obtain ⟨raw, hTest, hlinear, hstable, hmax⟩ :=
    the_same_raw_time_graph_can_impose_every_first_test_at_once
      X μ a b B A hab hBA (linearTests tests)
  have hzero : ∀ q ∈ raw, ∀ ℓ ∈ tests, ℓ q = 0 := by
    intro q hq
    exact (linearTests_iff tests q).mp (hlinear q hq)
  have huniq : ∀ η h q z z', shift η h q z → shift η h q z' → z = z' := by
    intro η h q z z' hz hz'
    exact shifted_unique (ν := ν) η h q z z' hz hz'
  have htrial : ∀ q, q ∈ raw ↔ trial q :=
    trial_characterization tests Test Good shift huniq raw hTest hzero hstable hmax
  refine ⟨raw, htrial, hTest, hstable, ?_⟩
  intro V J D

  -- Keep the projection that already carries the full physical
  -- pullback statement, with its quantifiers outside the choice of P,T.
  obtain ⟨S, hleft, _, hcost, hpull⟩ :=
    every_compact_covariant_probe_uses_the_same_pulled_first_row
      X μ a b B A hab hBA raw hTest
  have horth : ∀ f, ∀ q ∈ raw, ⟪f - D (S f), q.snd⟫_ℝ = 0 := by
    intro f
    exact (hcost (0 : H) f).1

  -- The second parent computes the integrated row on this same raw
  -- space. Uniqueness requires orthogonality only on raw elements.
  obtain ⟨R, _, hcanonical, _, hpairs, _⟩ :=
    one_corrected_slab_pair_satisfies_every_first_and_adjoint_quaternion_test
      X μ a b B A hab hBA raw hTest
  have hSR : S = R := hcanonical S horth
  have hadjoint (g : H) (f : Y) :
      ∀ q : W, trial q →
        (∫ p, ∑ i : Fin 4, ⟪(f - D (S f)) p i, q.snd p i⟫_ℝ ∂ν) = 0 := by
    intro q hq
    have hmem : q ∈ raw := (htrial q).mpr hq
    rw [hSR]
    exact (hpairs g f).2.1 q hmem

  refine ⟨S, hleft, horth, ?_, hpull⟩
  intro g f w r
  refine ⟨?_, hadjoint g f⟩
  -- Subtraction in the product is the actual pair of corrected
  -- coordinates. It does not change the representatives in the row.
  have hpair : WithLp.toLp 2 (w, r) =
      WithLp.toLp 2 (g, f) - (S f).val := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · rfl
  rw [hpair]
  exact subtract_graph_tests tests raw hzero (S f) (WithLp.toLp 2 (g, f))

private theorem checkedExpected :
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ) (B A : ℝ × X → Matrix2),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    let ψ := fun C : Matrix2 =>
      (⟨(C 0 0).re, (C 0 0).im, (C 0 1).re, (C 0 1).im⟩ : Quaternion ℝ)
    let Test := fun q : W =>
      ∀ᵐ y ∂μ, ∃ U : ℝ → Quaternion ℝ,
        ContDiff ℝ 1 U ∧ U a = 0 ∧ U b = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          U t = q.fst (t, y) ∧
          q.snd (t, y) 0 =
            deriv U t + ψ (B (t, y)) * U t - U t * ψ (A (t, y))
    a < b → (∀ᵐ p ∂ν, B p ∈ su2 ∧ A p ∈ su2) →
    ∀ tests : Set (W →L[ℝ] ℝ),
    let Good := fun η h : ℝ → ℝ => (∀ t, HasDerivAt η (h t) t) ∧ Continuous h
    let shift := fun (η h : ℝ → ℝ) (q q' : W) =>
      ∀ᵐ p ∂ν, q'.fst p = η p.1 • q.fst p ∧
        ∀ i : Fin 4, q'.snd p i = η p.1 • q.snd p i +
          if i = 0 then h p.1 • q.fst p else 0
    let trial := fun q : W =>
      Test q ∧ ∀ η h, Good η h → ∀ q' : W, shift η h q q' → ∀ ℓ ∈ tests, ℓ q' = 0
    ∃ raw : Submodule ℝ W,
      (∀ q, q ∈ raw ↔ trial q) ∧
      (∀ q ∈ raw, Test q) ∧
      (∀ η h, Good η h → ∀ q ∈ raw, ∃ q' ∈ raw, shift η h q q') ∧
    let V := raw.topologicalClosure
    let J := (WithLp.fstL 2 ℝ H Y).comp V.subtypeL
    let D := (WithLp.sndL 2 ℝ H Y).comp V.subtypeL
    ∃ S : Y →L[ℝ] V,
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      (∀ f, ∀ q ∈ raw, ⟪f - D (S f), q.snd⟫_ℝ = 0) ∧
      (∀ (g : H) (f : Y),
        let w := g - J (S f)
        let r := f - D (S f)
        (∀ ℓ ∈ tests, ℓ (WithLp.toLp 2 (g, f)) = 0 →
          ℓ (WithLp.toLp 2 (w, r)) = 0) ∧
        (∀ q : W, trial q →
          (∫ p, ∑ i : Fin 4, ⟪r p i, q.snd p i⟫_ℝ ∂ν) = 0)) ∧
      ∀ (U : Set E₄) (π : E₄ → ℝ × X) (c : ℝ≥0∞),
        let τ := volume.restrict U
        let Z := Lp ℍᵣ 2 τ
        c ≠ (⊤ : ℝ≥0∞) → Measurable π → τ.map π ≤ c • ν →
        IsOpen U →
        ∀ (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ) (K : ℝ),
        0 ≤ K →
        ContinuousOn (fun z => (A z).toContinuousLinearEquiv.toContinuousLinearMap) U →
        (∀ k i, ContinuousOn (M k i) U) →
        (∀ z ∈ U, ∀ i, ∑ k, (M k i z) ^ 2 ≤ K ^ 2) →
        ∃ (P : H →L[ℝ] Z) (T : Fin 4 → Y →L[ℝ] Z),
          (∀ z : H, ⇑(P z) =ᵐ[τ] fun u => A u (z (π u))) ∧
          (∀ i d, ⇑(T i d) =ᵐ[τ] fun u => ∑ k : Fin 4, M k i u • A u (d (π u) k)) ∧
          (∀ z, ‖P z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖) ∧
          (∀ i d, ‖T i d‖ ≤ 4 * K * c.toReal ^ (1 / 2 : ℝ) * ‖d‖) ∧
          ∀ (g : H) (f : Y),
            let w := g - J (S f)
            let r := f - D (S f)
            ‖P w - P g‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ((b - a) * ‖f‖) ∧
            (∑ i, ‖T i r‖) ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) * ‖f‖ ∧
            ((∀ᵐ p ∂ν, ‖g p‖ = 1) → ∀ᵐ z ∂τ, ‖P g z‖ = 1) ∧
            ∀ (C B' : Fin 4 → E₄ → ℍᵣ),
              (∀ i, ContinuousOn (C i) U) → (∀ i, ContinuousOn (B' i) U) →
              ∀ (i : Fin 4) (φ : E₄ → ℍᵣ),
              ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
              let u := fun z => fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)) +
                B' i z * φ z - φ z * C i z
              let row := fun (z : H) (d : Y) =>
                (∫ x, ⟪T i d x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪P z x, u x⟫_ℝ ∂τ)
              (∀ q ∈ raw, row q.fst q.snd = 0) → row g f = 0 → row w r = 0 := one_long_slab_projection_preserves_its_first_tests_and_all_actual_adjoint_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneLongSlabProjectionPreservesItsFirstTestsAndAllActualAdjointRows
