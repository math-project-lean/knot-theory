import KnotHolonomy.ProofExecution20261113.OriginalRetainedAnchorsHaveTheirUniformPhysicalGradient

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
open private totalDirectionalMass totalDirectionalMass_nonneg nonnegative_holder_real_lp_two from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
open B2825ActualDiskDirectionMassPhysicalL2

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryRetainedDiskReadsItsPhysicalTraceDifference

private theorem trace_size (T : Matrix2) :
    |(Matrix.trace T).re| ≤ 2 * ‖T‖ := by
  have ht := (Matrix.norm_le_iff (norm_nonneg T)).1 (le_refl ‖T‖)
  calc
    _ ≤ ‖Matrix.trace T‖ := Complex.abs_re_le_norm _
    _ = ‖T 0 0 + T 1 1‖ := by rw [Matrix.trace_fin_two]
    _ ≤ ‖T 0 0‖ + ‖T 1 1‖ := norm_add_le _ _
    _ ≤ ‖T‖ + ‖T‖ := add_le_add (ht 0 0) (ht 1 1)
    _ = _ := (two_mul _).symm

private theorem trace_difference (U V : Matrix2) (x : ℝ)
    (h : ‖U - V‖ ≤ 4 * x) :
    |(Matrix.trace U).re - (Matrix.trace V).re| ≤ 8 * x := by
  rw [← Complex.sub_re, ← Matrix.trace_sub]
  calc
    _ ≤ 2 * ‖U - V‖ := trace_size _
    _ ≤ 2 * (4 * x) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

private theorem conjugation (G : SU2) (U : Matrix2) :
    Matrix.trace ((G : Matrix2) * U * ((G⁻¹ : SU2) : Matrix2)) = Matrix.trace U := by
  have hc : ((G⁻¹ : SU2) : Matrix2) * (G : Matrix2) = 1 := by
    change ((G⁻¹ * G : SU2) : Matrix2) = 1
    simp
  rw [Matrix.trace_mul_comm ((G : Matrix2) * U), ← Matrix.mul_assoc, hc, Matrix.one_mul]

private theorem pointwise (K : Representative) (g : IntrinsicGenerator K)
    (A A₀ : SmoothConnection K) (z : ℂ) (hz : ‖z‖ ≤ 1) (j : Fin g.arity) :
    let X := totalDirectionalMass K g (nativeDifference A A₀)
    let U := (intrinsicHolonomyTuple g A z hz j : Matrix2)
    let V := (intrinsicHolonomyTuple g A₀ z hz j : Matrix2)
    |(Matrix.trace U).re - (Matrix.trace V).re| ≤ 8 * X z ∧
    ∀ G H : SU2,
      |(Matrix.trace ((G : Matrix2) * U * ((G⁻¹ : SU2) : Matrix2))).re -
       (Matrix.trace ((H : Matrix2) * V * ((H⁻¹ : SU2) : Matrix2))).re| ≤ 8 * X z := by
  intro X U V
  let D := (fun i => (intrinsicHolonomyTuple g A z hz i : Matrix2)) -
    (fun i => (intrinsicHolonomyTuple g A₀ z hz i : Matrix2))
  have hd : ‖D‖ ≤ 4 * X z := (tupleMixed K g A A₀ A 0 z hz).1
  have hj : ‖U - V‖ ≤ 4 * X z := (norm_le_pi_norm D j).trans hd
  have ht := trace_difference U V (X z) hj
  refine ⟨ht, ?_⟩
  intro G H
  rw [conjugation, conjugation]
  exact ht

private theorem norm_one_on (E : Set ℂ) :
    (eLpNorm (fun _ : ℂ => (1 : ℝ)) 2 (volume.restrict E)).toReal =
      Real.sqrt (volume.real E) := by
  rw [eLpNorm_const' _ (by norm_num) (by simp), Measure.restrict_apply_univ,
    enorm_one, one_mul, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow, Measure.real_def]
  norm_num

private theorem mass_integral (E : Set ℂ) [IsFiniteMeasure (volume.restrict E)]
    (X : ℂ → ℝ) (hx : MemLp X 2 (volume.restrict E)) (hn : ∀ z, 0 ≤ X z) :
    (∫ z in E, X z) ≤
      Real.sqrt (volume.real E) * (eLpNorm X 2 (volume.restrict E)).toReal := by
  have h := nonnegative_holder_real_lp_two (volume.restrict E)
    (fun _ => 1) X (memLp_const _) hx (fun _ => zero_le_one) hn
  rw [norm_one_on] at h
  simpa only [one_mul] using h

private theorem integral_control (X : ℂ → ℝ)
    (hx : MemLp X 2 ((volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) 1)))
    (hn : ∀ z, 0 ≤ X z) (b r : ℝ)
    (hb : (eLpNorm X 2 ((volume : Measure ℂ).restrict
      (Metric.closedBall (0 : ℂ) 1))).toReal ≤ 2 * b * r)
    (E : Set ℂ) (hE : E ⊆ Metric.closedBall (0 : ℂ) 1)
    (f : ℂ → ℝ) (hf : AEStronglyMeasurable f (volume.restrict E))
    (h : ∀ᵐ z ∂volume.restrict E, |f z| ≤ 8 * X z) :
    IntegrableOn f E volume ∧ |∫ z in E, f z| ≤ 16 * b * Real.sqrt (volume.real E) * r := by
  have hfin : volume E < ⊤ :=
    (measure_mono hE).trans_lt (isCompact_closedBall (0 : ℂ) 1).measure_lt_top
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hfin.ne
  have hm := Measure.restrict_mono_set volume hE
  have he : MemLp X 2 (volume.restrict E) := hx.mono_measure hm
  have hnrm : (eLpNorm X 2 (volume.restrict E)).toReal ≤ 2 * b * r :=
    (ENNReal.toReal_mono hx.eLpNorm_lt_top.ne (eLpNorm_mono_measure X hm)).trans hb
  have hi : Integrable (fun z => 8 * X z) (volume.restrict E) :=
    (he.integrable (by norm_num)).const_mul _
  have hnorm : ∀ᵐ z ∂volume.restrict E, ‖f z‖ ≤ 8 * X z := by
    simpa only [Real.norm_eq_abs] using h
  refine ⟨hi.mono' hf hnorm, ?_⟩
  calc
    _ = ‖∫ z in E, f z‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z in E, 8 * X z := norm_integral_le_of_norm_le hi hnorm
    _ = 8 * ∫ z in E, X z := integral_const_mul _ _
    _ ≤ 8 * (Real.sqrt (volume.real E) * (eLpNorm X 2 (volume.restrict E)).toReal) :=
      mul_le_mul_of_nonneg_left (mass_integral E X he hn) (by norm_num)
    _ ≤ 8 * (Real.sqrt (volume.real E) * (2 * b * r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnrm (Real.sqrt_nonneg _))
        (by norm_num)
    _ = _ := by ring

private theorem single_reading :
  ∀ (K : Representative) (g : IntrinsicGenerator K) (ν : ℕ), 0 < (ν : ℝ) →
    ∃ b : ℝ, 0 < b ∧
      ∀ (A A₀ : SmoothConnection K) (a : Lp Triples 2 (patchedConeMeasure K (ν : ℝ))),
        (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ), a y = formRows ν (nativeDifference A A₀) y) →
        let μD := (volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) 1)
        let X := totalDirectionalMass K g (nativeDifference A A₀)
        MemLp X 2 μD ∧
        (eLpNorm X 2 μD).toReal ≤ 2 * b * ‖a‖ ∧
        (∀ (z : ℂ) (hz : ‖z‖ ≤ 1) (j : Fin g.arity),
          let U := (intrinsicHolonomyTuple g A z hz j : Matrix2)
          let V := (intrinsicHolonomyTuple g A₀ z hz j : Matrix2)
          |(Matrix.trace U).re - (Matrix.trace V).re| ≤ 8 * X z ∧
          ∀ G H : SU2,
            |(Matrix.trace ((G : Matrix2) * U * ((G⁻¹ : SU2) : Matrix2))).re -
             (Matrix.trace ((H : Matrix2) * V * ((H⁻¹ : SU2) : Matrix2))).re| ≤ 8 * X z) ∧
        ∀ E : Set ℂ, E ⊆ Metric.closedBall (0 : ℂ) 1 →
          ∀ f : ℂ → ℝ, AEStronglyMeasurable f (volume.restrict E) →
            (∀ᵐ z ∂volume.restrict E, |f z| ≤ 8 * X z) →
            IntegrableOn f E volume ∧
            |∫ z in E, f z| ≤ 16 * b * Real.sqrt (volume.real E) * ‖a‖ := by
  intro K g ν hν
  obtain ⟨c, hc, hmass⟩ := nativeNoncompactMass K g ν hν
  let b := c + 1
  have hb : 0 < b := add_pos_of_nonneg_of_pos hc zero_lt_one
  refine ⟨b, hb, ?_⟩
  intro A A₀ a ha μD X
  obtain ⟨hfin, hsize⟩ := physicalOfRows hν (nativeDifference A A₀) a ha
  obtain ⟨hx, hbound⟩ := hmass (nativeDifference A A₀) hfin
  have hX : (eLpNorm X 2 μD).toReal ≤ 2 * b * ‖a‖ := by
    calc
      _ ≤ c * actualPhysicalTestL2 ν (nativeDifference A A₀) := hbound
      _ ≤ c * (2 * ‖a‖) := mul_le_mul_of_nonneg_left hsize hc
      _ ≤ b * (2 * ‖a‖) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = _ := by ring
  exact ⟨hx, hX, pointwise K g A A₀,
    integral_control X hx (totalDirectionalMass_nonneg K g (nativeDifference A A₀)) b ‖a‖ hX⟩

private theorem one_end_integral (E : Set ℂ) (hE : E ⊆ Metric.closedBall (0 : ℂ) 1)
    (X : ℂ → ℝ) (hX : MemLp X 2 ((volume : Measure ℂ).restrict
      (Metric.closedBall (0 : ℂ) 1))) (hn : ∀ z, 0 ≤ X z)
    (b r : ℝ)
    (havg : ∀ f : ℂ → ℝ, AEStronglyMeasurable f (volume.restrict E) →
      (∀ᵐ z ∂volume.restrict E, |f z| ≤ 8 * X z) →
      IntegrableOn f E volume ∧
      |∫ z in E, f z| ≤ 16 * b * Real.sqrt (volume.real E) * r) :
    Integrable (fun z => 8 * X z) (volume.restrict E) ∧
    (∫ z in E, 8 * X z) ≤ 16 * b * Real.sqrt (volume.real E) * r := by
  have hlocal : MemLp X 2 (volume.restrict E) :=
    hX.mono_measure (Measure.restrict_mono_set volume hE)
  have hmeas : AEStronglyMeasurable (fun z => 8 * X z) (volume.restrict E) :=
    aestronglyMeasurable_const.mul hlocal.aestronglyMeasurable
  have hle : ∀ᵐ z ∂volume.restrict E, |8 * X z| ≤ 8 * X z := by
    apply Eventually.of_forall
    intro z
    exact (abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (hn z))).le
  obtain ⟨hi, hbound⟩ := havg _ hmeas hle
  exact ⟨hi, (le_abs_self _).trans hbound⟩

private theorem compare_integrals (E : Set ℂ) (hE : E ⊆ Metric.closedBall (0 : ℂ) 1)
    (f H g : ℂ → ℝ) (Δ d r s : ℝ)
    (hf : Integrable f (volume.restrict E))
    (hH : Integrable H (volume.restrict E))
    (hg : Integrable g (volume.restrict E))
    (h₁ : (∫ z in E, f z) ≤ d * r) (h₂ : (∫ z in E, g z) ≤ d * s)
    (h : ∀ᵐ z ∂volume.restrict E, Δ ≤ f z + H z + g z) :
    Δ * volume.real E ≤ d * (r + s) + ∫ z in E, H z := by
  have hfin : volume E < ⊤ :=
    (measure_mono hE).trans_lt (isCompact_closedBall (0 : ℂ) 1).measure_lt_top
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hfin.ne
  have hsum : Integrable (fun z => f z + H z) (volume.restrict E) := hf.add hH
  calc
    _ = ∫ _z in E, Δ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ z in E, f z + H z + g z :=
      integral_mono_ae (integrable_const Δ) (hsum.add hg) h
    _ = (∫ z in E, f z) + (∫ z in E, H z) + (∫ z in E, g z) := by
      rw [integral_add hsum hg, integral_add hf hH]
    _ ≤ d * r + (∫ z in E, H z) + d * s := add_le_add (add_le_add h₁ le_rfl) h₂
    _ = _ := by ring

theorem every_retained_disk_reads_its_physical_trace_difference :
  ∀ (K : Representative) (g : IntrinsicGenerator K) (ν : ℕ), 0 < (ν : ℝ) →
    ∃ b : ℝ, 0 < b ∧
      (∀ (A A₀ : SmoothConnection K) (a : Lp Triples 2 (patchedConeMeasure K (ν : ℝ))),
        (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ), a y = formRows ν (nativeDifference A A₀) y) →
        let μD := (volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) 1)
        let X := fun z : ℂ => ∑ i : Fin g.arity,
          sameOriginalDiskTimeMass K g (nativeDifference A A₀) i z
        MemLp X 2 μD ∧
        (eLpNorm X 2 μD).toReal ≤ 2 * b * ‖a‖ ∧
        (∀ (z : ℂ) (hz : ‖z‖ ≤ 1) (j : Fin g.arity),
          let U := (intrinsicHolonomyTuple g A z hz j : Matrix2)
          let V := (intrinsicHolonomyTuple g A₀ z hz j : Matrix2)
          |(Matrix.trace U).re - (Matrix.trace V).re| ≤ 8 * X z ∧
          ∀ G H : SU2,
            |(Matrix.trace ((G : Matrix2) * U * ((G⁻¹ : SU2) : Matrix2))).re -
             (Matrix.trace ((H : Matrix2) * V * ((H⁻¹ : SU2) : Matrix2))).re| ≤ 8 * X z) ∧
        ∀ E : Set ℂ, E ⊆ Metric.closedBall (0 : ℂ) 1 →
          ∀ f : ℂ → ℝ, AEStronglyMeasurable f (volume.restrict E) →
            (∀ᵐ z ∂volume.restrict E, |f z| ≤ 8 * X z) →
            IntegrableOn f E volume ∧
            |∫ z in E, f z| ≤ 16 * b * Real.sqrt (volume.real E) * ‖a‖) ∧
      ∀ (A₁ A₀₁ A₂ A₀₂ : SmoothConnection K)
        (a₁ a₂ : Lp Triples 2 (patchedConeMeasure K (ν : ℝ))),
        (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
          a₁ y = formRows ν (nativeDifference A₁ A₀₁) y) →
        (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
          a₂ y = formRows ν (nativeDifference A₂ A₀₂) y) →
        ∀ E : Set ℂ, MeasurableSet E → E ⊆ Metric.closedBall (0 : ℂ) 1 →
        ∀ (Δ : ℝ) (H : ℂ → ℝ), 0 ≤ Δ → IntegrableOn H E volume →
          let X₁ := fun z : ℂ => ∑ i : Fin g.arity,
            sameOriginalDiskTimeMass K g (nativeDifference A₁ A₀₁) i z
          let X₂ := fun z : ℂ => ∑ i : Fin g.arity,
            sameOriginalDiskTimeMass K g (nativeDifference A₂ A₀₂) i z
          (∀ᵐ z ∂volume.restrict E, Δ ≤ 8 * X₁ z + H z + 8 * X₂ z) →
          Δ * volume.real E ≤
            16 * b * Real.sqrt (volume.real E) * (‖a₁‖ + ‖a₂‖) + ∫ z in E, H z := by
  intro K g ν hν
  obtain ⟨b, hb, hread⟩ := single_reading K g ν hν
  refine ⟨b, hb, hread, ?_⟩
  intro A₁ A₀₁ A₂ A₀₂ a₁ a₂ ha₁ ha₂ E _hm hE Δ H _hd hH X₁ X₂ hgap
  obtain ⟨hm₁, _, _, havg₁⟩ := hread A₁ A₀₁ a₁ ha₁
  obtain ⟨hm₂, _, _, havg₂⟩ := hread A₂ A₀₂ a₂ ha₂
  obtain ⟨hi₁, hb₁⟩ := one_end_integral E hE X₁ hm₁
    (totalDirectionalMass_nonneg K g (nativeDifference A₁ A₀₁)) b ‖a₁‖ (havg₁ E hE)
  obtain ⟨hi₂, hb₂⟩ := one_end_integral E hE X₂ hm₂
    (totalDirectionalMass_nonneg K g (nativeDifference A₂ A₀₂)) b ‖a₂‖ (havg₂ E hE)
  exact compare_integrals E hE (fun z => 8 * X₁ z) H (fun z => 8 * X₂ z)
    Δ (16 * b * Real.sqrt (volume.real E)) ‖a₁‖ ‖a₂‖ hi₁ hH hi₂ hb₁ hb₂ hgap

private theorem checkedExpected :
  ∀ (K : Representative) (g : IntrinsicGenerator K) (ν : ℕ), 0 < (ν : ℝ) →
    ∃ b : ℝ, 0 < b ∧
      (∀ (A A₀ : SmoothConnection K) (a : Lp Triples 2 (patchedConeMeasure K (ν : ℝ))),
        (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ), a y = formRows ν (nativeDifference A A₀) y) →
        let μD := (volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) 1)
        let X := fun z : ℂ => ∑ i : Fin g.arity,
          sameOriginalDiskTimeMass K g (nativeDifference A A₀) i z
        MemLp X 2 μD ∧
        (eLpNorm X 2 μD).toReal ≤ 2 * b * ‖a‖ ∧
        (∀ (z : ℂ) (hz : ‖z‖ ≤ 1) (j : Fin g.arity),
          let U := (intrinsicHolonomyTuple g A z hz j : Matrix2)
          let V := (intrinsicHolonomyTuple g A₀ z hz j : Matrix2)
          |(Matrix.trace U).re - (Matrix.trace V).re| ≤ 8 * X z ∧
          ∀ G H : SU2,
            |(Matrix.trace ((G : Matrix2) * U * ((G⁻¹ : SU2) : Matrix2))).re -
             (Matrix.trace ((H : Matrix2) * V * ((H⁻¹ : SU2) : Matrix2))).re| ≤ 8 * X z) ∧
        ∀ E : Set ℂ, E ⊆ Metric.closedBall (0 : ℂ) 1 →
          ∀ f : ℂ → ℝ, AEStronglyMeasurable f (volume.restrict E) →
            (∀ᵐ z ∂volume.restrict E, |f z| ≤ 8 * X z) →
            IntegrableOn f E volume ∧
            |∫ z in E, f z| ≤ 16 * b * Real.sqrt (volume.real E) * ‖a‖) ∧
      ∀ (A₁ A₀₁ A₂ A₀₂ : SmoothConnection K)
        (a₁ a₂ : Lp Triples 2 (patchedConeMeasure K (ν : ℝ))),
        (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
          a₁ y = formRows ν (nativeDifference A₁ A₀₁) y) →
        (∀ᵐ y ∂patchedConeMeasure K (ν : ℝ),
          a₂ y = formRows ν (nativeDifference A₂ A₀₂) y) →
        ∀ E : Set ℂ, MeasurableSet E → E ⊆ Metric.closedBall (0 : ℂ) 1 →
        ∀ (Δ : ℝ) (H : ℂ → ℝ), 0 ≤ Δ → IntegrableOn H E volume →
          let X₁ := fun z : ℂ => ∑ i : Fin g.arity,
            sameOriginalDiskTimeMass K g (nativeDifference A₁ A₀₁) i z
          let X₂ := fun z : ℂ => ∑ i : Fin g.arity,
            sameOriginalDiskTimeMass K g (nativeDifference A₂ A₀₂) i z
          (∀ᵐ z ∂volume.restrict E, Δ ≤ 8 * X₁ z + H z + 8 * X₂ z) →
          Δ * volume.real E ≤
            16 * b * Real.sqrt (volume.real E) * (‖a₁‖ + ‖a₂‖) + ∫ z in E, H z := every_retained_disk_reads_its_physical_trace_difference

end KnotHolonomy.ProofExecution20261113.OriginalEveryRetainedDiskReadsItsPhysicalTraceDifference
