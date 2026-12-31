import KnotHolonomy.ProofExecution20261113.OriginalEveryRetainedDiskReadsItsPhysicalTraceDifference

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 380000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Filter Topology MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise unitInterval ENNReal NNReal
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofExecution20261113
open OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalRetainedAnchorsHaveTheirUniformPhysicalGradient
open B2825ActualDiskDirectionMassPhysicalL2
open OriginalEveryRetainedDiskReadsItsPhysicalTraceDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalAUniformDiskTraceGapForcesPhysicalRowSeparation

private theorem cancel_area (v Δ b r : ℝ)
    (hv : 0 ≤ v) (hΔ : 0 ≤ Δ) (hb : 0 < b) (hr : 0 ≤ r)
    (h : |v * Δ| ≤ 16 * b * Real.sqrt v * r) :
    Δ * Real.sqrt v ≤ 16 * b * r := by
  rcases (Real.sqrt_nonneg v).eq_or_lt with hz | hs
  · rw [← hz, mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hb.le) hr
  apply le_of_mul_le_mul_right _ hs
  calc
    _ = Δ * (Real.sqrt v)^2 := by ring
    _ = |v * Δ| := by
      rw [Real.sq_sqrt hv, abs_of_nonneg (mul_nonneg hv hΔ), mul_comm]
    _ ≤ 16 * b * Real.sqrt v * r := h
    _ = _ := by ring

private theorem constant_gap (X : ℂ → ℝ) (E : Set ℂ)
    (Δ b r : ℝ) (hΔ : 0 ≤ Δ) (hb : 0 < b) (hr : 0 ≤ r)
    (hX : ∀ᵐ z ∂volume.restrict E, Δ ≤ 8 * X z)
    (havg : ∀ f : ℂ → ℝ, AEStronglyMeasurable f (volume.restrict E) →
      (∀ᵐ z ∂volume.restrict E, |f z| ≤ 8 * X z) →
      IntegrableOn f E volume ∧
      |∫ z in E, f z| ≤ 16 * b * Real.sqrt (volume.real E) * r) :
    Δ * Real.sqrt (volume.real E) ≤ 16 * b * r := by
  have habs : ∀ᵐ z ∂volume.restrict E, |Δ| ≤ 8 * X z := by
    rw [abs_of_nonneg hΔ]
    exact hX
  have h := (havg (fun _ => Δ) aestronglyMeasurable_const habs).2
  rw [setIntegral_const, smul_eq_mul] at h
  exact cancel_area _ _ _ _ measureReal_nonneg hΔ hb hr h

private theorem area_positive (E : Set ℂ)
    (hE : E ⊆ Metric.closedBall (0 : ℂ) 1) (hp : 0 < volume E) :
    0 < Real.sqrt (volume.real E) := by
  have hfin : volume E < ⊤ :=
    (measure_mono hE).trans_lt (isCompact_closedBall (0 : ℂ) 1).measure_lt_top
  exact Real.sqrt_pos.2 (ENNReal.toReal_pos hp.ne' hfin.ne)

private theorem avoid_zero {F : Type*} [NormedAddCommGroup F]
    (ρ : ℝ) (hρ : 0 < ρ) (a : ℕ → F)
    (h : ∀ᶠ n in atTop, ρ ≤ ‖a n‖) :
    ¬ Tendsto a atTop (𝓝 0) := by
  intro ht
  have hlim : Tendsto (fun n => ‖a n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using ht.norm
  exact hρ.not_ge (ge_of_tendsto hlim h)

private theorem separated {S F : Type*} [NormedAddCommGroup F]
    (Gap : S → S → F → Prop) (d c : ℝ) (hd : 0 < d) (hc : 0 < c)
    (h : ∀ A B a, Gap A B a → d ≤ c * ‖a‖) :
    let ρ := d / c
    0 < ρ ∧
    (∀ A B a, Gap A B a → ρ ≤ ‖a‖ ∧ 0 < ‖a‖ ∧ a ≠ 0) ∧
    ∀ (A B : ℕ → S) (a : ℕ → F),
      (∀ᶠ n in atTop, Gap (A n) (B n) (a n)) → ¬ Tendsto a atTop (𝓝 0) := by
  intro ρ
  have hρ : 0 < ρ := div_pos hd hc
  have hl (A B : S) (a : F) (ha : Gap A B a) : ρ ≤ ‖a‖ := by
    apply (div_le_iff₀ hc).2
    rw [mul_comm]
    exact h A B a ha
  refine ⟨hρ, ?_, ?_⟩
  · intro A B a ha
    have hb := hl A B a ha
    have hp := hρ.trans_le hb
    exact ⟨hb, hp, norm_pos_iff.mp hp⟩
  · intro A B a ha
    apply avoid_zero ρ hρ a
    filter_upwards [ha] with n hn
    exact hl (A n) (B n) (a n) hn

private theorem four_readings (u v u₀ v₀ x y t Δ : ℝ)
    (hu : |u - u₀| ≤ 8 * x) (hv : |v - v₀| ≤ 8 * y)
    (hgap : Δ ≤ |u₀ - v₀|) (hmove : |u - v| ≤ t) :
    Δ ≤ 8 * x + t + 8 * y := by
  have hleft : |u₀ - u| ≤ 8 * x := by
    rw [abs_sub_comm]
    exact hu
  calc
    _ ≤ |u₀ - v₀| := hgap
    _ ≤ |u₀ - v| + |v - v₀| := abs_sub_le _ _ _
    _ ≤ (|u₀ - u| + |u - v|) + |v - v₀| :=
      add_le_add (abs_sub_le _ _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add hleft hmove) hv

private theorem two_end_energy (b v Δ r s Jreal C L energy : ℝ)
    (hb : 0 < b)
    (h : Δ * v ≤ 16 * b * Real.sqrt v * (r + s) + Jreal)
    (hi : Jreal ≤ C * Real.sqrt energy)
    (hr : r ≤ L * Real.sqrt energy) (hs : s ≤ L * Real.sqrt energy) :
    Δ * v ≤ (32 * b * Real.sqrt v * L + C) * Real.sqrt energy := by
  have hcoef : 0 ≤ 16 * b * Real.sqrt v :=
    mul_nonneg (mul_nonneg (by norm_num) hb.le) (Real.sqrt_nonneg _)
  calc
    _ ≤ 16 * b * Real.sqrt v * (r + s) + Jreal := h
    _ ≤ 16 * b * Real.sqrt v * (L * Real.sqrt energy + L * Real.sqrt energy)
          + C * Real.sqrt energy :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hr hs) hcoef) hi
    _ = _ := by ring

private theorem squared_lower_bound (q D energy : ℝ)
    (hq : 0 < q) (hD : 0 < D) (he : 0 ≤ energy)
    (h : q ≤ D * Real.sqrt energy) :
    (q / D)^2 ≤ energy := by
  have hl : q / D ≤ Real.sqrt energy := by
    apply (div_le_iff₀ hD).2
    rw [mul_comm]
    exact h
  calc
    _ ≤ (Real.sqrt energy)^2 :=
      pow_le_pow_left₀ (div_pos hq hD).le hl 2
    _ = energy := Real.sq_sqrt he

private theorem energy_obstruction (b v Δ r s Jreal : ℝ)
    (hb : 0 < b) (hv : 0 < v) (hd : 0 < Δ)
    (h : Δ * v ≤ 16 * b * Real.sqrt v * (r + s) + Jreal) (C L : ℝ) :
    let D := max 1 (32 * b * Real.sqrt v * L + C)
    let ε := (Δ * v / D)^2
    0 < ε ∧
    ∀ energy : ℝ, 0 ≤ energy →
      Jreal ≤ C * Real.sqrt energy →
      r ≤ L * Real.sqrt energy → s ≤ L * Real.sqrt energy →
      ε ≤ energy ∧ (energy < ε → False) := by
  intro D ε
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hq := mul_pos hd hv
  refine ⟨pow_pos (div_pos hq hD) 2, ?_⟩
  intro energy he hi hr hs
  have hl := two_end_energy b v Δ r s Jreal C L energy hb h hi hr hs
  have hu : 32 * b * Real.sqrt v * L + C ≤ D := le_max_right _ _
  have hm : Δ * v ≤ D * Real.sqrt energy :=
    hl.trans (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _))
  have hε : ε ≤ energy := squared_lower_bound _ _ _ hq hD he hm
  exact ⟨hε, fun hsmall => hsmall.not_ge hε⟩

theorem a_uniform_disk_trace_gap_forces_physical_row_separation :
  ∀ (K : Representative) (g : IntrinsicGenerator K) (ν : ℕ), 0 < (ν : ℝ) →
    ∃ b : ℝ, 0 < b ∧
      (∀ E : Set ℂ, MeasurableSet E → E ⊆ Metric.closedBall (0 : ℂ) 1 →
      ∀ Δ : ℝ, 0 ≤ Δ →
        let Gap := fun (A A₀ : SmoothConnection K)
            (a : Lp Triples 2 (patchedConeMeasure K (ν : ℝ))) =>
          (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
            a y = formRows ν (nativeDifference A A₀) y) ∧
          (∀ᵐ z ∂volume.restrict E,
            ∃ (hz : ‖z‖ ≤ 1) (j : Fin g.arity) (G H : SU2),
              let U := (intrinsicHolonomyTuple g A z hz j : Matrix2)
              let V := (intrinsicHolonomyTuple g A₀ z hz j : Matrix2)
              Δ ≤ |(Matrix.trace ((G : Matrix2) * U * ((G⁻¹ : SU2) : Matrix2))).re -
                   (Matrix.trace ((H : Matrix2) * V * ((H⁻¹ : SU2) : Matrix2))).re|)
        (∀ A A₀ a, Gap A A₀ a → Δ * Real.sqrt (volume.real E) ≤ 16 * b * ‖a‖) ∧
        (0 < Δ → 0 < volume E →
          let ρ := Δ * Real.sqrt (volume.real E) / (16 * b)
          0 < ρ ∧
          (∀ A A₀ a, Gap A A₀ a → ρ ≤ ‖a‖ ∧ 0 < ‖a‖ ∧ a ≠ 0) ∧
          ∀ (A A₀ : ℕ → SmoothConnection K)
            (a : ℕ → Lp Triples 2 (patchedConeMeasure K (ν : ℝ))),
            (∀ᶠ n in atTop, Gap (A n) (A₀ n) (a n)) →
            ¬ Tendsto a atTop (𝓝 0))) ∧
      ∀ (A₁ A₀₁ A₂ A₀₂ : SmoothConnection K)
        (a₁ a₂ : Lp Triples 2 (patchedConeMeasure K (ν : ℝ))),
        (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
          a₁ y = formRows ν (nativeDifference A₁ A₀₁) y) →
        (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
          a₂ y = formRows ν (nativeDifference A₂ A₀₂) y) →
        ∀ E : Set ℂ, MeasurableSet E → E ⊆ Metric.closedBall (0 : ℂ) 1 →
        ∀ (Δ : ℝ) (H : ℂ → ℝ), 0 ≤ Δ → IntegrableOn H E volume →
          (∀ᵐ z ∂volume.restrict E,
            ∃ (hz : ‖z‖ ≤ 1) (j : Fin g.arity) (G₁ G₀₁ G₂ G₀₂ : SU2),
              let T := fun (A : SmoothConnection K) (G : SU2) =>
                (Matrix.trace ((G : Matrix2) *
                  (intrinsicHolonomyTuple g A z hz j : Matrix2) *
                  ((G⁻¹ : SU2) : Matrix2))).re
              Δ ≤ |T A₀₁ G₀₁ - T A₀₂ G₀₂| ∧ |T A₁ G₁ - T A₂ G₂| ≤ H z) →
          (Δ * volume.real E ≤
            16 * b * Real.sqrt (volume.real E) * (‖a₁‖ + ‖a₂‖) + ∫ z in E, H z) ∧
          (∀ᵐ z ∂volume.restrict E, 0 ≤ H z) ∧
          (0 < Δ → 0 < volume E →
            ∀ C L : ℝ,
              let D := max 1 (32 * b * Real.sqrt (volume.real E) * L + C)
              let ε := (Δ * volume.real E / D)^2
              0 < ε ∧
              ∀ energy : ℝ, 0 ≤ energy →
                (∫ z in E, H z) ≤ C * Real.sqrt energy →
                ‖a₁‖ ≤ L * Real.sqrt energy → ‖a₂‖ ≤ L * Real.sqrt energy →
                ε ≤ energy ∧ (energy < ε → False)) := by
  intro K g ν hν
  obtain ⟨b, hb, hread, hcompare⟩ :=
    every_retained_disk_reads_its_physical_trace_difference K g ν hν
  refine ⟨b, hb, ?_, ?_⟩
  · intro E _hmeas hE Δ hΔ Gap
    have hbound : ∀ A A₀ a, Gap A A₀ a →
        Δ * Real.sqrt (volume.real E) ≤ 16 * b * ‖a‖ := by
      intro A A₀ a ha
      obtain ⟨hrows, hgap⟩ := ha
      obtain ⟨_, _, hpoint, havg⟩ := hread A A₀ a hrows
      let X := fun z : ℂ => ∑ i : Fin g.arity,
        sameOriginalDiskTimeMass K g (nativeDifference A A₀) i z
      have hx : ∀ᵐ z ∂volume.restrict E, Δ ≤ 8 * X z := by
        filter_upwards [hgap] with z hz
        obtain ⟨hd, j, G, H, hj⟩ := hz
        exact hj.trans ((hpoint z hd j).2 G H)
      exact constant_gap X E Δ b ‖a‖ hΔ hb (norm_nonneg _) hx (havg E hE)
    refine ⟨hbound, ?_⟩
    intro hd hp
    exact separated Gap _ _ (mul_pos hd (area_positive E hE hp))
      (mul_pos (by norm_num : (0 : ℝ) < 16) hb) hbound
  · intro A₁ A₀₁ A₂ A₀₂ a₁ a₂ ha₁ ha₂ E hm hE Δ H hΔ hH hgap
    obtain ⟨_, _, hpoint₁, _⟩ := hread A₁ A₀₁ a₁ ha₁
    obtain ⟨_, _, hpoint₂, _⟩ := hread A₂ A₀₂ a₂ ha₂
    let X₁ := fun z : ℂ => ∑ i : Fin g.arity,
      sameOriginalDiskTimeMass K g (nativeDifference A₁ A₀₁) i z
    let X₂ := fun z : ℂ => ∑ i : Fin g.arity,
      sameOriginalDiskTimeMass K g (nativeDifference A₂ A₀₂) i z
    have hbridge : ∀ᵐ z ∂volume.restrict E, Δ ≤ 8 * X₁ z + H z + 8 * X₂ z := by
      filter_upwards [hgap] with z hz
      obtain ⟨hd, j, G₁, G₀₁, G₂, G₀₂, hj⟩ := hz
      have h₁ := (hpoint₁ z hd j).2 G₁ G₀₁
      have h₂ := (hpoint₂ z hd j).2 G₂ G₀₂
      exact four_readings _ _ _ _ (X₁ z) (X₂ z) (H z) Δ h₁ h₂ hj.1 hj.2
    have hint := hcompare A₁ A₀₁ A₂ A₀₂ a₁ a₂ ha₁ ha₂ E hm hE Δ H hΔ hH hbridge
    have hnonneg : ∀ᵐ z ∂volume.restrict E, 0 ≤ H z := by
      filter_upwards [hgap] with z hz
      obtain ⟨hd, j, G₁, G₀₁, G₂, G₀₂, hj⟩ := hz
      exact (abs_nonneg _).trans hj.2
    refine ⟨hint, hnonneg, ?_⟩
    intro hd hp C L
    have hv : 0 < volume.real E := Real.sqrt_pos.mp (area_positive E hE hp)
    exact energy_obstruction b (volume.real E) Δ ‖a₁‖ ‖a₂‖ (∫ z in E, H z)
      hb hv hd hint C L

private theorem checkedExpected :
  ∀ (K : Representative) (g : IntrinsicGenerator K) (ν : ℕ), 0 < (ν : ℝ) →
    ∃ b : ℝ, 0 < b ∧
      (∀ E : Set ℂ, MeasurableSet E → E ⊆ Metric.closedBall (0 : ℂ) 1 →
      ∀ Δ : ℝ, 0 ≤ Δ →
        let Gap := fun (A A₀ : SmoothConnection K)
            (a : Lp Triples 2 (patchedConeMeasure K (ν : ℝ))) =>
          (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
            a y = formRows ν (nativeDifference A A₀) y) ∧
          (∀ᵐ z ∂volume.restrict E,
            ∃ (hz : ‖z‖ ≤ 1) (j : Fin g.arity) (G H : SU2),
              let U := (intrinsicHolonomyTuple g A z hz j : Matrix2)
              let V := (intrinsicHolonomyTuple g A₀ z hz j : Matrix2)
              Δ ≤ |(Matrix.trace ((G : Matrix2) * U * ((G⁻¹ : SU2) : Matrix2))).re -
                   (Matrix.trace ((H : Matrix2) * V * ((H⁻¹ : SU2) : Matrix2))).re|)
        (∀ A A₀ a, Gap A A₀ a → Δ * Real.sqrt (volume.real E) ≤ 16 * b * ‖a‖) ∧
        (0 < Δ → 0 < volume E →
          let ρ := Δ * Real.sqrt (volume.real E) / (16 * b)
          0 < ρ ∧
          (∀ A A₀ a, Gap A A₀ a → ρ ≤ ‖a‖ ∧ 0 < ‖a‖ ∧ a ≠ 0) ∧
          ∀ (A A₀ : ℕ → SmoothConnection K)
            (a : ℕ → Lp Triples 2 (patchedConeMeasure K (ν : ℝ))),
            (∀ᶠ n in atTop, Gap (A n) (A₀ n) (a n)) →
            ¬ Tendsto a atTop (𝓝 0))) ∧
      ∀ (A₁ A₀₁ A₂ A₀₂ : SmoothConnection K)
        (a₁ a₂ : Lp Triples 2 (patchedConeMeasure K (ν : ℝ))),
        (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
          a₁ y = formRows ν (nativeDifference A₁ A₀₁) y) →
        (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
          a₂ y = formRows ν (nativeDifference A₂ A₀₂) y) →
        ∀ E : Set ℂ, MeasurableSet E → E ⊆ Metric.closedBall (0 : ℂ) 1 →
        ∀ (Δ : ℝ) (H : ℂ → ℝ), 0 ≤ Δ → IntegrableOn H E volume →
          (∀ᵐ z ∂volume.restrict E,
            ∃ (hz : ‖z‖ ≤ 1) (j : Fin g.arity) (G₁ G₀₁ G₂ G₀₂ : SU2),
              let T := fun (A : SmoothConnection K) (G : SU2) =>
                (Matrix.trace ((G : Matrix2) *
                  (intrinsicHolonomyTuple g A z hz j : Matrix2) *
                  ((G⁻¹ : SU2) : Matrix2))).re
              Δ ≤ |T A₀₁ G₀₁ - T A₀₂ G₀₂| ∧ |T A₁ G₁ - T A₂ G₂| ≤ H z) →
          (Δ * volume.real E ≤
            16 * b * Real.sqrt (volume.real E) * (‖a₁‖ + ‖a₂‖) + ∫ z in E, H z) ∧
          (∀ᵐ z ∂volume.restrict E, 0 ≤ H z) ∧
          (0 < Δ → 0 < volume E →
            ∀ C L : ℝ,
              let D := max 1 (32 * b * Real.sqrt (volume.real E) * L + C)
              let ε := (Δ * volume.real E / D)^2
              0 < ε ∧
              ∀ energy : ℝ, 0 ≤ energy →
                (∫ z in E, H z) ≤ C * Real.sqrt energy →
                ‖a₁‖ ≤ L * Real.sqrt energy → ‖a₂‖ ≤ L * Real.sqrt energy →
                ε ≤ energy ∧ (energy < ε → False)) := a_uniform_disk_trace_gap_forces_physical_row_separation

end KnotHolonomy.ProofExecution20261113.OriginalAUniformDiskTraceGapForcesPhysicalRowSeparation
