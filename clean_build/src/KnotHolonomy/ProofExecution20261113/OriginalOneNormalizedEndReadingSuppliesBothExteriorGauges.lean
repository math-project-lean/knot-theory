import KnotHolonomy.ProofExecution20261113.OriginalTheSameEscapingGaugeWorksAtEverySmallPhysicalCost
import KnotHolonomy.ProofExecution20261113.OriginalTheActualUnitRampIsAnOpenTailUpToOneNullTimeSlice
import KnotHolonomy.ProofExecution20261113.OriginalAnActualIdentityGaugeHasZeroPositiveJetOnEveryOpenIdentitySet

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open scoped Manifold BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Analysis.SU2AngularConnection
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalASDEndHigherGraphAndPhysicalDecay
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)

set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000000
set_option maxRecDepth 65536

namespace KnotHolonomy.ProofExecution20261113.OriginalOneNormalizedEndReadingSuppliesBothExteriorGauges

universe u

private theorem unit_reading (t : ℝ) (ht : t = 1) (w : Quaternion ℝ) (Y : Matrix2) :
    let v := (1 - t) • w + t • (1 : Quaternion ℝ)
    let y := ‖v‖⁻¹ • v
    Y 0 0 = ⟨y.re, y.imI⟩ → Y 0 1 = ⟨y.imJ, y.imK⟩ →
    Y 1 0 = -star (Y 0 1) → Y 1 1 = star (Y 0 0) → Y = 1 := by
  intro v y h₀₀ h₀₁ h₁₀ h₁₁
  have hv : v = 1 := by simp [v, ht]
  have hy : y = 1 := by simp [y, hv]
  rw [hy] at h₀₀ h₀₁
  change Y 0 0 = 1 at h₀₀
  change Y 0 1 = 0 at h₀₁
  rw [h₀₁, star_zero, neg_zero] at h₁₀
  rw [h₀₀, star_one] at h₁₁
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [h₀₀, h₀₁, h₁₀, h₁₁]

theorem one_normalized_end_reading_supplies_both_exterior_gauges :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let M := Completion.Ambient disk
    S.GeometryConditions → Measured S →
    ∀ n N : ℕ,
    let L := n+1
    n + L + 12 + L^6 ≤ N →
    let j₀ := N - L - 3
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun s : ℝ =>
      (∑ i ∈ Finset.range L, θ (s - ((j₀ : ℝ) + (i : ℝ)) + 3)) / (L : ℝ)
    let h := fun p : P => actualCompletedHeight disk p.val
    let c := (N : ℝ) - 29 / 8
    ∀ g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
    (∀ p : P, c < h p →
      ∃ (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (w : Quaternion ℝ) (Y : Matrix2),
        let v := (1 - q (h p)) • w + q (h p) • (1 : Quaternion ℝ)
        let y := ‖v‖⁻¹ • v
        (∀ s, F (g p s) = op Y (F s)) ∧
        Y 0 0 = ⟨y.re, y.imI⟩ ∧ Y 0 1 = ⟨y.imJ, y.imK⟩ ∧
        Y 1 0 = -star (Y 0 1) ∧ Y 1 1 = star (Y 0 0)) →
    (∀ p : P, c < h p → ∀ s : E.Fiber p, g p s = s) ∧
    (∃ (K : Set M) (O₁ O₂ : Set P) (u₁ u₂ : S.Gauge),
        IsCompact K ∧ IsOpen O₁ ∧ IsOpen O₂ ∧
        (Subtype.val : P → M) ⁻¹' Kᶜ ⊆ O₁ ∪ O₂ ∧
        (∀ p ∈ O₁, g p = u₁.val.1.map p) ∧
        (∀ p ∈ O₂, g p = u₂.val.1.map p)) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel P
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro op M hg hm n N L hN j₀ θ q h c g hread
  obtain ⟨hq, hW, _⟩ :=
    OriginalTheActualUnitRampIsAnOpenTailUpToOneNullTimeSlice.the_actual_unit_ramp_is_an_open_tail_up_to_one_null_time_slice
      S hg n N hN
  have hid (p : P) (hp : c < h p) (s : E.Fiber p) : g p s = s := by
    obtain ⟨F, w, Y, hF, h₀₀, h₀₁, h₁₀, h₁₁⟩ := hread p hp
    have hY := unit_reading (q (h p)) ((hq (h p)).mpr hp.le) w Y h₀₀ h₀₁ h₁₀ h₁₁
    apply F.injective
    exact (hF s).trans (by simp [hY])
  obtain ⟨one, _, _, _, _, hOne, _, _, _, _, _, _, _⟩ :=
    OriginalASDNativeGaugeFirstJetAndOrbit.the_same_original_gauge_has_its_weak_first_leibniz_and_orbit_equivalence
      S hg (fun p : P => (hm.1 p).2.2.2) hm.2
  change one.val.1 = ASDWeightedGauge.ContinuousGauge.identity E at hOne
  let W := {p : P | c < h p}
  have hagree (p : P) (hp : p ∈ W) : g p = one.val.1.map p := by
    rw [hOne]
    apply ContinuousLinearEquiv.ext
    funext s
    exact hid p hp s
  let K := {x : M | actualCompletedHeight disk x ≤ (N : ℝ)}
  have hK : IsCompact K :=
    actualCompletedHeight_sublevel_isCompact disk (N : ℝ) (by positivity)
  refine ⟨hid, K, W, W, one, one, hK, hW, hW, ?_, hagree, hagree⟩
  intro p hp
  change ¬ h p ≤ (N : ℝ) at hp
  exact Or.inl (lt_trans (show c < (N : ℝ) from sub_lt_self _ (by norm_num))
    (lt_of_not_ge hp))

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let M := Completion.Ambient disk
    S.GeometryConditions → Measured S →
    ∀ n N : ℕ,
    let L := n+1
    n + L + 12 + L^6 ≤ N →
    let j₀ := N - L - 3
    let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun s : ℝ =>
      (∑ i ∈ Finset.range L, θ (s - ((j₀ : ℝ) + (i : ℝ)) + 3)) / (L : ℝ)
    let h := fun p : P => actualCompletedHeight disk p.val
    let c := (N : ℝ) - 29 / 8
    ∀ g : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
    (∀ p : P, c < h p →
      ∃ (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (w : Quaternion ℝ) (Y : Matrix2),
        let v := (1 - q (h p)) • w + q (h p) • (1 : Quaternion ℝ)
        let y := ‖v‖⁻¹ • v
        (∀ s, F (g p s) = op Y (F s)) ∧
        Y 0 0 = ⟨y.re, y.imI⟩ ∧ Y 0 1 = ⟨y.imJ, y.imK⟩ ∧
        Y 1 0 = -star (Y 0 1) ∧ Y 1 1 = star (Y 0 0)) →
    (∀ p : P, c < h p → ∀ s : E.Fiber p, g p s = s) ∧
    (∃ (K : Set M) (O₁ O₂ : Set P) (u₁ u₂ : S.Gauge),
        IsCompact K ∧ IsOpen O₁ ∧ IsOpen O₂ ∧
        (Subtype.val : P → M) ⁻¹' Kᶜ ⊆ O₁ ∪ O₂ ∧
        (∀ p ∈ O₁, g p = u₁.val.1.map p) ∧
        (∀ p ∈ O₂, g p = u₂.val.1.map p)) := one_normalized_end_reading_supplies_both_exterior_gauges.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneNormalizedEndReadingSuppliesBothExteriorGauges
