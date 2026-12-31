import KnotHolonomy.ProofExecution20261113.OriginalAWholePhysicalConnectionReturnsFromEitherFarEndToOneFixedThickStrip
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalBothPhysicalTailsMoveByLiteralIsometricTimeTranslationWithTheRestrictedMeasure OriginalTheSameSmoothShiftPassesToTheFullPhysicalConnectionWithAllTranslatedJets
set_option maxHeartbeats 670000000
set_option maxRecDepth 137000

open KnotHolonomy.ProofExecution20261113.OriginalAWholePhysicalConnectionReturnsFromEitherFarEndToOneFixedThickStrip

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameLastRampBlocksHaveSmallFullJetsAtEveryShift

universe u


private theorem vanishing_height_integrals
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {h : P → ℝ} (hh : Measurable h)
    {g : P → ℝ} (hg : Integrable g μ) :
    Tendsto (fun m : ℕ =>
      ∫ p in {p : P | (m : ℝ) ≤ h p}, g p ∂μ) atTop (𝓝 0) := by
  classical
  let T (m : ℕ) := {p : P | (m : ℝ) ≤ h p}
  have hT (m : ℕ) : MeasurableSet (T m) :=
    measurableSet_le measurable_const hh
  let f (m : ℕ) := (T m).indicator g
  have hf (m : ℕ) : AEStronglyMeasurable (f m) μ :=
    hg.aestronglyMeasurable.indicator (hT m)
  have hbound (m : ℕ) : ∀ᵐ p ∂μ, ‖f m p‖ ≤ ‖g p‖ := by
    refine Eventually.of_forall fun p => ?_
    by_cases hp : p ∈ T m
    · exact le_of_eq (congrArg norm (Set.indicator_of_mem hp g))
    · change ‖(T m).indicator g p‖ ≤ _
      rw [Set.indicator_of_notMem hp, norm_zero]
      exact norm_nonneg _
  have hlim : ∀ᵐ p ∂μ, Tendsto (fun m => f m p) atTop (𝓝 0) := by
    refine Eventually.of_forall fun p => ?_
    obtain ⟨i, hi⟩ := exists_nat_gt (h p)
    have heq : (fun m => f m p) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_ge_atTop i] with m hm
      have hmp : h p < (m : ℝ) := hi.trans_le (Nat.cast_le.mpr hm)
      have hout : p ∉ T m := not_le.mpr hmp
      exact Set.indicator_of_notMem hout g
    exact tendsto_const_nhds.congr' heq.symm
  have ht := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := f) (f := fun _ => (0 : ℝ))
    (fun p => ‖g p‖) hf hg.norm hbound hlim
  have heq (m : ℕ) :
      (∫ p, f m p ∂μ) = ∫ p in T m, g p ∂μ :=
    integral_indicator (hT m)
  simp only [heq, integral_zero] at ht
  exact ht

private theorem common_terminal_heights
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {h : P → ℝ} (hh : Measurable h)
    (g : ℕ → P → ℝ) (hg : ∀ n, Integrable (g n) μ)
    (L : ℕ → ℕ) :
    ∃ N : ℕ → ℕ, ∀ n,
      n + L n + 12 + L n ^ 6 ≤ N n ∧
      (∫ p in {p : P | ((N n - L n - 4 : ℕ) : ℝ) ≤ h p}, g n p ∂μ) ≤
        (1/4 : ℝ)^n := by
  classical
  have selectHeight (n : ℕ) :
      ∃ b : ℕ, n + L n + 12 + L n ^ 6 ≤ b ∧
        (∫ p in {p : P | ((b - L n - 4 : ℕ) : ℝ) ≤ h p}, g n p ∂μ) ≤
          (1/4 : ℝ)^n := by
    have hpos : 0 < (1/4 : ℝ)^n := by positivity
    have hsmall := (vanishing_height_integrals hh (hg n)).eventually
      (Iio_mem_nhds hpos)
    obtain ⟨m, hm, hm'⟩ :=
      (hsmall.and (eventually_ge_atTop (n + 8 + L n ^ 6))).exists
    refine ⟨m + L n + 4, by omega, ?_⟩
    rw [show m + L n + 4 - L n - 4 = m by omega]
    exact le_of_lt hm
  exact ⟨fun n => (selectHeight n).choose,
    fun n => (selectHeight n).choose_spec⟩

private theorem enlarged_slab_in_tail
    {P : Type*} {h : P → ℝ} {W : Set P}
    {n l b t : ℕ} (hb : n + l + 12 + l ^ 6 ≤ b)
    (ht : b - l - 3 ≤ t)
    (hW : ∀ p ∈ W, ((t - 1 : ℕ) : ℝ) ≤ h p) :
    3 ≤ t ∧ W ⊆ {p : P | ((b - l - 4 : ℕ) : ℝ) ≤ h p} := by
  have hleft : b - l - 4 ≤ t - 1 := by omega
  exact ⟨by omega, fun p hp =>
    (show ((b - l - 4 : ℕ) : ℝ) ≤ ((t - 1 : ℕ) : ℝ) from Nat.cast_le.mpr hleft).trans (hW p hp)⟩

private theorem control_shifted_norm
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {g : P → ℝ} (hg : Integrable g μ)
    (hpos : ∀ᵐ p ∂μ, 0 ≤ g p)
    {W T : Set P} (hWT : W ⊆ T)
    {D ε c : ℝ} (hD : 0 < D)
    (hsmall : (∫ p in T, g p ∂μ) ≤ ε)
    (hlocal : c ≤ D * (∫ p in W, g p ∂μ)) :
    c ≤ D * ε := by
  have hmono : (∫ p in W, g p ∂μ) ≤ (∫ p in T, g p ∂μ) :=
    setIntegral_mono_set hg.integrableOn (ae_restrict_of_ae hpos)
      (Eventually.of_forall fun _ hp => hWT hp)
  exact hlocal.trans (mul_le_mul_of_nonneg_left (hmono.trans hsmall) hD.le)

theorem the_same_last_ramp_blocks_have_small_full_jets_at_every_shift :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    let F := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
    0 < ν → S.GeometryConditions → Measured S →
    ∀ (x : ℕ → S.Configuration) (A : ℕ → H), (∀ n, Phys (x n) (A n)) →
    let L := fun n : ℕ => n + 1
    ∃ (N : ℕ → ℕ) (D : ℝ), 0 < D ∧ ∀ n : ℕ,
      n + L n + 12 + L n ^ 6 ≤ N n ∧
      (∫ p in {p : P | ((N n - L n - 4 : ℕ) : ℝ) ≤ h p}, F (x n) p ∂μ) ≤ (1/4 : ℝ)^n ∧
      ∀ (e : Bool) (t : ℕ), N n - L n - 3 ≤ t → t < N n - 3 →
      3 ≤ t ∧ W e t 1 ⊆ {p : P | ((N n - L n - 4 : ℕ) : ℝ) ≤ h p} ∧
      let a := ((t - 3 : ℕ) : ℝ)
      let ha : 0 ≤ a := Nat.cast_nonneg _
      ∃ f : OpenPartialHomeomorph P P,
        f.source = U e ∧ f.target = {q | q ∈ U e ∧ 1 + a < h q} ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target ∧
        (∀ q ∈ U e, ∀ (u v : TangentSpace (𝓡 4) q),
          S.metricData.metric.tensor q u v =
            S.metricData.metric.tensor (f q)
              (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q u)
              (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q v)) ∧
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) ∧
        (∀ q ∈ U e, h (f q) = h q + a) ∧
        (let push : P → P := by classical exact (U e).piecewise f id
         MeasurePreserving push (μ.restrict (U e)) (μ.restrict f.target) ∧
         ∀ l : ℕ, l ≤ 1 →
           MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e t l))) ∧
          ∃ (y : S.Configuration) (B : H), Phys y B ∧
            (∀ p ∈ mid e, B p = originalActualAdjointTensorPullback E J e f (A n) p) ∧
            (∀ j : Fin (k+1),
              (∀ᵐ q ∂μ.restrict (mid e), ‖y.val j q‖ = ‖(x n).val j (f q)‖) ∧
              (∀ᵐ q ∂μ, q ∉ W e 3 1 → y.val j q = 0)) ∧
            (∫ p in W e 3 0, F y p ∂μ) = (∫ p in W e t 0, F (x n) p ∂μ) ∧
            ‖y.val‖ ^ 2 ≤ D * (∫ p in W e t 1, F (x n) p ∂μ) ∧
            ‖y.val‖ ^ 2 ≤ D * (1/4 : ℝ)^n := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ k H Phys h Emap W U mid F hν hGeom hMeasured x A hx L
  have hh : Continuous h :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  have hint (z : S.Configuration) (j : Fin (k+1)) :
      Integrable (fun p : P => ‖z.val j p‖ ^ 2) μ :=
    (Lp.memLp (z.val j)).norm.integrable_sq
  have energy (n : ℕ) : Integrable (F (x n)) μ :=
    integrable_finsetSum Finset.univ (fun j _ => hint (x n) j)
  have nonneg (n : ℕ) : ∀ᵐ p ∂μ, 0 ≤ F (x n) p :=
    Eventually.of_forall fun p =>
      Finset.sum_nonneg fun j _ => sq_nonneg ‖(x n).val j p‖
  obtain ⟨N, hN⟩ := common_terminal_heights hh.measurable
    (fun n => F (x n)) energy L
  obtain ⟨D, hD, translate⟩ :=
    the_actual_height_translation_returns_every_connection_on_a_neighborhood_of_the_full_closed_unit_slab_with_all_jets
      S hν hGeom hMeasured
  refine ⟨N, D, hD, ?_⟩
  intro n
  obtain ⟨hlarge, htail⟩ := hN n
  refine ⟨hlarge, htail, ?_⟩
  intro e t hstart _hend
  obtain ⟨ht, hWT⟩ :=
    enlarged_slab_in_tail (h := h) (W := W e t 1)
      hlarge hstart (fun _ hp => hp.2.1)
  refine ⟨ht, hWT, ?_⟩
  intro a ha
  obtain ⟨f, hsource, htarget, hsmooth, hinv, hmetric,
    hlaw, htime, hpush, transport⟩ := translate e t ht
  obtain ⟨y, B, hy, hpull, hjets, hmass, hnorm⟩ :=
    transport (x n) (A n) (hx n)
  exact ⟨f, hsource, htarget, hsmooth, hinv, hmetric,
    hlaw, htime, hpush, y, B, hy, hpull, hjets, hmass, hnorm,
    control_shifted_norm (energy n) (nonneg n) hWT hD htail hnorm⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    let F := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
    0 < ν → S.GeometryConditions → Measured S →
    ∀ (x : ℕ → S.Configuration) (A : ℕ → H), (∀ n, Phys (x n) (A n)) →
    let L := fun n : ℕ => n + 1
    ∃ (N : ℕ → ℕ) (D : ℝ), 0 < D ∧ ∀ n : ℕ,
      n + L n + 12 + L n ^ 6 ≤ N n ∧
      (∫ p in {p : P | ((N n - L n - 4 : ℕ) : ℝ) ≤ h p}, F (x n) p ∂μ) ≤ (1/4 : ℝ)^n ∧
      ∀ (e : Bool) (t : ℕ), N n - L n - 3 ≤ t → t < N n - 3 →
      3 ≤ t ∧ W e t 1 ⊆ {p : P | ((N n - L n - 4 : ℕ) : ℝ) ≤ h p} ∧
      let a := ((t - 3 : ℕ) : ℝ)
      let ha : 0 ≤ a := Nat.cast_nonneg _
      ∃ f : OpenPartialHomeomorph P P,
        f.source = U e ∧ f.target = {q | q ∈ U e ∧ 1 + a < h q} ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target ∧
        (∀ q ∈ U e, ∀ (u v : TangentSpace (𝓡 4) q),
          S.metricData.metric.tensor q u v =
            S.metricData.metric.tensor (f q)
              (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q u)
              (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q v)) ∧
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) ∧
        (∀ q ∈ U e, h (f q) = h q + a) ∧
        (let push : P → P := by classical exact (U e).piecewise f id
         MeasurePreserving push (μ.restrict (U e)) (μ.restrict f.target) ∧
         ∀ l : ℕ, l ≤ 1 →
           MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e t l))) ∧
          ∃ (y : S.Configuration) (B : H), Phys y B ∧
            (∀ p ∈ mid e, B p = originalActualAdjointTensorPullback E J e f (A n) p) ∧
            (∀ j : Fin (k+1),
              (∀ᵐ q ∂μ.restrict (mid e), ‖y.val j q‖ = ‖(x n).val j (f q)‖) ∧
              (∀ᵐ q ∂μ, q ∉ W e 3 1 → y.val j q = 0)) ∧
            (∫ p in W e 3 0, F y p ∂μ) = (∫ p in W e t 0, F (x n) p ∂μ) ∧
            ‖y.val‖ ^ 2 ≤ D * (∫ p in W e t 1, F (x n) p ∂μ) ∧
            ‖y.val‖ ^ 2 ≤ D * (1/4 : ℝ)^n := the_same_last_ramp_blocks_have_small_full_jets_at_every_shift.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameLastRampBlocksHaveSmallFullJetsAtEveryShift
