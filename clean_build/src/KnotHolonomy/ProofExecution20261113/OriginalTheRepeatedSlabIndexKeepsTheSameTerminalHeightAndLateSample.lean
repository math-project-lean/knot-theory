import KnotHolonomy.ProofExecution20261113.OriginalTheSameLastRampBlocksHaveSmallFullJetsAtEveryShift
import Mathlib.Data.Nat.Pairing
import Mathlib.Analysis.SpecificLimits.Basic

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

open KnotHolonomy.ProofExecution20261113.OriginalTheSameLastRampBlocksHaveSmallFullJetsAtEveryShift

namespace KnotHolonomy.ProofExecution20261113.OriginalTheRepeatedSlabIndexKeepsTheSameTerminalHeightAndLateSample

universe u


private theorem late_repetitions (N : ℕ → ℕ) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ n, (Nat.unpair (j n)).1 = n ∧
        ((N n : ℝ) + 2)^4 * (1/2 : ℝ)^(j n) ≤ (1/2 : ℝ)^n := by
  classical
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have late (n : ℕ) :
      ∃ a : ℕ, ∀ k ≥ a,
        ((N n : ℝ) + 2)^4 * (1/2 : ℝ)^k ≤ (1/2 : ℝ)^n := by
    have ht : Tendsto (fun k : ℕ =>
        ((N n : ℝ) + 2)^4 * (1/2 : ℝ)^k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hpow.const_mul (((N n : ℝ) + 2)^4)
    have hpos : 0 < (1/2 : ℝ)^n := by positivity
    exact eventually_atTop.1 ((ht.eventually (Iio_mem_nhds hpos)).mono
      fun _ hk => le_of_lt hk)
  let a (n : ℕ) := (late n).choose
  let j : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ)
    (Nat.pair 0 (a 0))
    (fun n prev => Nat.pair (n + 1) (max (prev + 1) (a (n + 1))))
  have hstep (n : ℕ) :
      j (n + 1) = Nat.pair (n + 1) (max (j n + 1) (a (n + 1))) := rfl
  have hmono : StrictMono j := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [hstep]
    exact lt_of_lt_of_le (Nat.lt_succ_self (j n))
      ((le_max_left _ _).trans (Nat.right_le_pair _ _))
  refine ⟨j, hmono, ?_⟩
  intro n
  have code : ∃ m : ℕ, a n ≤ m ∧ j n = Nat.pair n m := by
    cases n with
    | zero => exact ⟨a 0, le_rfl, rfl⟩
    | succ i => exact ⟨_, le_max_right _ _, hstep i⟩
  obtain ⟨m, hm, hcode⟩ := code
  rw [hcode, Nat.unpair_pair]
  exact ⟨rfl, (late n).choose_spec _ (hm.trans (Nat.right_le_pair n m))⟩

private theorem fixed_anchor_last_cell
    (N : ℕ → ℕ) (hN : ∀ n, n ≤ N n) (r : ℝ) :
    ∀ᶠ n in atTop,
      let i := N n - ⌈r⌉₊
      0 ≤ r → (N n : ℝ) - 1 < r + i ∧ r + i ≤ N n ∧
        ∀ b ∈ Set.Ioc (r + i) (r + i + 1),
          (N n : ℝ) - 1 < b ∧ b ≤ (N n : ℝ) + 1 := by
  filter_upwards [eventually_ge_atTop ⌈r⌉₊] with n hn
  intro i hr
  have hi : (i : ℝ) = (N n : ℝ) - (⌈r⌉₊ : ℝ) :=
    Nat.cast_sub (hn.trans (hN n))
  have hl : (N n : ℝ) - 1 < r + i := by
    linarith only [hi, Nat.ceil_lt_add_one hr]
  have hu : r + i ≤ (N n : ℝ) := by
    linarith only [hi, Nat.le_ceil r]
  refine ⟨hl, hu, ?_⟩
  intro b hb
  exact ⟨hl.trans hb.1, hb.2.trans (add_le_add hu le_rfl)⟩

theorem the_repeated_slab_index_keeps_the_same_terminal_height_and_late_sample :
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
    ∃ (N : ℕ → ℕ) (D : ℝ), (0 < D ∧ ∀ n : ℕ,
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
            ‖y.val‖ ^ 2 ≤ D * (1/4 : ℝ)^n) ∧
    ∃ j : ℕ → ℕ, StrictMono j ∧
      (∀ n, (Nat.unpair (j n)).1 = n ∧
        ((N n : ℝ) + 2)^4 * (1/2 : ℝ)^(j n) ≤ (1/2 : ℝ)^n) ∧
      ∀ r : ℝ, ∀ᶠ n in atTop,
        let i := N n - ⌈r⌉₊
        0 ≤ r → (N n : ℝ) - 1 < r + i ∧ r + i ≤ N n ∧
          ∀ b ∈ Set.Ioc (r + i) (r + i + 1),
            (N n : ℝ) - 1 < b ∧ b ≤ (N n : ℝ) + 1 := by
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
  obtain ⟨N, D, hD, blocks⟩ :=
    the_same_last_ramp_blocks_have_small_full_jets_at_every_shift
      S hν hGeom hMeasured x A hx
  obtain ⟨j, hj, hlate⟩ := late_repetitions N
  have hN (n : ℕ) : n ≤ N n := by
    have hlarge : n + L n + 12 + L n ^ 6 ≤ N n := (blocks n).1
    omega
  exact ⟨N, D, ⟨hD, blocks⟩, j, hj, hlate, fixed_anchor_last_cell N hN⟩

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
    ∃ (N : ℕ → ℕ) (D : ℝ), (0 < D ∧ ∀ n : ℕ,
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
            ‖y.val‖ ^ 2 ≤ D * (1/4 : ℝ)^n) ∧
    ∃ j : ℕ → ℕ, StrictMono j ∧
      (∀ n, (Nat.unpair (j n)).1 = n ∧
        ((N n : ℝ) + 2)^4 * (1/2 : ℝ)^(j n) ≤ (1/2 : ℝ)^n) ∧
      ∀ r : ℝ, ∀ᶠ n in atTop,
        let i := N n - ⌈r⌉₊
        0 ≤ r → (N n : ℝ) - 1 < r + i ∧ r + i ≤ N n ∧
          ∀ b ∈ Set.Ioc (r + i) (r + i + 1),
            (N n : ℝ) - 1 < b ∧ b ≤ (N n : ℝ) + 1 := the_repeated_slab_index_keeps_the_same_terminal_height_and_late_sample.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheRepeatedSlabIndexKeepsTheSameTerminalHeightAndLateSample
