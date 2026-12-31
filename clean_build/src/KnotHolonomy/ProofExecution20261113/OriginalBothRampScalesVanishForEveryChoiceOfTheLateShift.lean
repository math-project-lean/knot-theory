import KnotHolonomy.ProofExecution20261113.OriginalTheRepeatedSlabIndexKeepsTheSameTerminalHeightAndLateSample
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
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
open OriginalTheRepeatedSlabIndexKeepsTheSameTerminalHeightAndLateSample

namespace KnotHolonomy.ProofExecution20261113.OriginalBothRampScalesVanishForEveryChoiceOfTheLateShift

universe u

private theorem late_time_bound
    (n m T t : ℕ) (hn : n ≤ m)
    (hT : m + (m + 1) + 12 + (m + 1) ^ 6 ≤ T)
    (ht : T - (m + 1) - 3 ≤ t) :
    2*n+5 ≤ t := by
  have hp : m + 1 ≤ (m + 1) ^ 6 :=
    Nat.le_self_pow (by decide) (m + 1)
  omega

private theorem quarter_power_bound
    {D a : ℝ} (hD : 0 < D) (ha : 0 ≤ a)
    (m : ℕ) (hsq : a ^ 2 ≤ D * (1/4 : ℝ)^m) :
    a ≤ Real.sqrt D * (1/2 : ℝ)^m := by
  have hnonneg : 0 ≤ Real.sqrt D * (1/2 : ℝ)^m :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by norm_num) _)
  apply (sq_le_sq₀ ha hnonneg).mp
  calc
    a ^ 2 ≤ D * (1/4 : ℝ)^m := hsq
    _ = D * ((1/2 : ℝ)^2)^m := by norm_num
    _ = D * ((1/2 : ℝ)^m)^2 := by rw [pow_right_comm]
    _ = (Real.sqrt D * (1/2 : ℝ)^m)^2 := by
      rw [mul_pow, Real.sq_sqrt hD.le]

private theorem quadratic_decay (D : ℝ) :
    Tendsto (fun m : ℕ =>
      ((m + 1 : ℕ) : ℝ)^2 * (Real.sqrt D * (1/2 : ℝ)^m))
      atTop (𝓝 0) := by
  have hbase : Tendsto (fun m : ℕ =>
      (m : ℝ)^2 * (1/2 : ℝ)^m) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have hnext : Tendsto (fun m : ℕ =>
      ((m + 1 : ℕ) : ℝ)^2 * (1/2 : ℝ)^(m+1)) atTop (𝓝 0) :=
    hbase.comp (tendsto_add_atTop_nat 1)
  have hscaled := hnext.const_mul (2 * Real.sqrt D)
  rw [mul_zero] at hscaled
  refine hscaled.congr' (Eventually.of_forall ?_)
  intro m
  change 2 * Real.sqrt D * (((m + 1 : ℕ) : ℝ)^2 * (1/2 : ℝ)^(m+1)) =
    ((m + 1 : ℕ) : ℝ)^2 * (Real.sqrt D * (1/2 : ℝ)^m)
  rw [pow_succ (1/2 : ℝ) m]
  ring

private theorem all_three_limits
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (d : ℕ → ℕ) (hd : ∀ n, n ≤ d n)
    (z : ℕ → V) (D : ℝ) (hD : 0 < D)
    (hsq : ∀ n, ‖z n‖ ^ 2 ≤ D * (1/4 : ℝ)^(d n)) :
    Tendsto z atTop (𝓝 0) ∧
    Tendsto (fun n => ((d n + 1 : ℕ) : ℝ) • z n) atTop (𝓝 0) ∧
    Tendsto (fun n => ((d n + 1 : ℕ) : ℝ)^2 • z n) atTop (𝓝 0) := by
  let R := fun n => ((d n + 1 : ℕ) : ℝ)
  let b := fun n => Real.sqrt D * (1/2 : ℝ)^(d n)
  have hd' : Tendsto d atTop atTop :=
    tendsto_atTop_mono (f := id) hd tendsto_id
  have hlim : Tendsto (fun n => R n ^ 2 * b n) atTop (𝓝 0) :=
    (quadratic_decay D).comp hd'
  have hnorm (n : ℕ) : ‖z n‖ ≤ b n :=
    quarter_power_bound hD (norm_nonneg _) (d n) (hsq n)
  have hone (n : ℕ) : 1 ≤ R n := by
    change (1 : ℝ) ≤ ((d n + 1 : ℕ) : ℝ)
    have hnat : 1 ≤ d n + 1 := Nat.succ_pos _
    exact_mod_cast hnat
  have hlinear (n : ℕ) : R n ≤ R n ^ 2 :=
    le_self_pow₀ (hone n) (by decide)
  have hmax (n : ℕ) : R n ^ 2 * ‖z n‖ ≤ R n ^ 2 * b n :=
    mul_le_mul_of_nonneg_left (hnorm n) (sq_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · refine squeeze_zero_norm ?_ hlim
    intro n
    calc
      ‖z n‖ = 1 * ‖z n‖ := (one_mul _).symm
      _ ≤ R n ^ 2 * ‖z n‖ :=
        mul_le_mul_of_nonneg_right ((hone n).trans (hlinear n)) (norm_nonneg _)
      _ ≤ R n ^ 2 * b n := hmax n
  · refine squeeze_zero_norm ?_ hlim
    intro n
    change ‖R n • z n‖ ≤ R n ^ 2 * b n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hone n))]
    exact (mul_le_mul_of_nonneg_right (hlinear n) (norm_nonneg _)).trans (hmax n)
  · refine squeeze_zero_norm ?_ hlim
    intro n
    change ‖R n ^ 2 • z n‖ ≤ R n ^ 2 * b n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hmax n

theorem both_ramp_scales_vanish_for_every_choice_of_the_late_shift :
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
    let X := originalNativeSobolevSubmodule S 1 k
    let enc := fun a : S.Configuration => (⟨a.val, by
      change a.val ∈ (X : Set (ASDDomains.JetSpace μ 1 k))
      rw [show (X : Set (ASDDomains.JetSpace μ 1 k)) = _ from
        originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k]
      exact a.property⟩ : X)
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
    ∃ (N : ℕ → ℕ) (D : ℝ) (j : ℕ → ℕ), 0 < D ∧
      (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) ∧
      (∀ n, (∫ p in {p : P | ((N n - L n - 4 : ℕ) : ℝ) ≤ h p}, F (x n) p ∂μ)
        ≤ (1/4 : ℝ)^n) ∧
      StrictMono j ∧
      (∀ n, (Nat.unpair (j n)).1 = n ∧
        ((N n : ℝ) + 2)^4 * (1/2 : ℝ)^(j n) ≤ (1/2 : ℝ)^n) ∧
      (∀ r : ℝ, ∀ᶠ n in atTop,
        let i := N n - ⌈r⌉₊
        0 ≤ r → (N n : ℝ) - 1 < r + i ∧ r + i ≤ N n ∧
          ∀ b ∈ Set.Ioc (r + i) (r + i + 1),
            (N n : ℝ) - 1 < b ∧ b ≤ (N n : ℝ) + 1) ∧
      ∀ (d : ℕ → ℕ), (∀ n, n ≤ d n) → ∀ (e : Bool) (t : ℕ → ℕ),
        (∀ n, N (d n) - L (d n) - 3 ≤ t n ∧ t n < N (d n) - 3) →
        ∃ (f : ℕ → OpenPartialHomeomorph P P) (y : ℕ → S.Configuration) (B : ℕ → H),
          (∀ n, 2*n+5 ≤ t n ∧
            3 ≤ t n ∧ W e (t n) 1 ⊆ {p : P | ((N (d n) - L (d n) - 4 : ℕ) : ℝ) ≤ h p} ∧
            let a := (((t n) - 3 : ℕ) : ℝ)
            let ha : 0 ≤ a := Nat.cast_nonneg _
            (f n).source = U e ∧ (f n).target = {q | q ∈ U e ∧ 1 + a < h q} ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target ∧
            (∀ q ∈ U e, ∀ (u v : TangentSpace (𝓡 4) q),
              S.metricData.metric.tensor q u v =
                S.metricData.metric.tensor ((f n) q)
                  (mfderiv (𝓡 4) (𝓡 4) ((f n) : P → P) q u)
                  (mfderiv (𝓡 4) (𝓡 4) ((f n) : P → P) q v)) ∧
            (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
              ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
                ((f n) (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) ∧
            (∀ q ∈ U e, h ((f n) q) = h q + a) ∧
            (let push : P → P := by classical exact (U e).piecewise (f n) id
             MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f n).target) ∧
             ∀ l : ℕ, l ≤ 1 →
               MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e (t n) l))) ∧
            Phys (y n) (B n) ∧
            (∀ p ∈ mid e, (B n) p = originalActualAdjointTensorPullback E J e (f n) (A (d n)) p) ∧
            (∀ j : Fin (k+1),
              (∀ᵐ q ∂μ.restrict (mid e), ‖(y n).val j q‖ = ‖(x (d n)).val j ((f n) q)‖) ∧
              (∀ᵐ q ∂μ, q ∉ W e 3 1 → (y n).val j q = 0)) ∧
            (∫ p in W e 3 0, F (y n) p ∂μ) = (∫ p in W e (t n) 0, F (x (d n)) p ∂μ) ∧
            ‖(y n).val‖ ^ 2 ≤ D * (∫ p in W e (t n) 1, F (x (d n)) p ∂μ) ∧
            ‖(y n).val‖ ^ 2 ≤ D * (1/4 : ℝ)^(d n)) ∧
          Tendsto (fun n => enc (y n)) atTop (𝓝 0) ∧
          Tendsto (fun n => (L (d n) : ℝ) • enc (y n)) atTop (𝓝 0) ∧
          Tendsto (fun n => (L (d n) : ℝ)^2 • enc (y n)) atTop (𝓝 0) := by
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
  intro μ k X enc H Phys h Emap W U mid F hν hGeom hMeasured x A hx L
  obtain ⟨N, D, ⟨hD, blocks⟩, j, hj, hjbound, harith⟩ :=
    the_repeated_slab_index_keeps_the_same_terminal_height_and_late_sample
      S hν hGeom hMeasured x A hx
  have hlarge (m : ℕ) : m + L m + 12 + L m ^ 6 ≤ N m :=
    (blocks m).1
  have htail (m : ℕ) :
      (∫ p in {p : P | ((N m - L m - 4 : ℕ) : ℝ) ≤ h p}, F (x m) p ∂μ)
        ≤ (1/4 : ℝ)^m :=
    (blocks m).2.1
  refine ⟨N, D, j, hD, hlarge, htail, hj, hjbound, harith, ?_⟩
  intro d hd e t ht
  have htime (n : ℕ) : 2*n+5 ≤ t n :=
    late_time_bound n (d n) (N (d n)) (t n)
      (hd n) (hlarge (d n)) (ht n).1
  have hshift := fun n =>
    (blocks (d n)).2.2 e (t n) (ht n).1 (ht n).2
  have hthree (n : ℕ) : 3 ≤ t n :=
    (hshift n).1
  have hwindow (n : ℕ) :
      W e (t n) 1 ⊆ {p : P | ((N (d n) - L (d n) - 4 : ℕ) : ℝ) ≤ h p} :=
    (hshift n).2.1
  have hex := fun n => (hshift n).2.2
  let f : ℕ → OpenPartialHomeomorph P P := fun n =>
    Classical.choose (hex n)
  have hf := fun n => Classical.choose_spec (hex n)
  have hreal := fun n => (hf n).2.2.2.2.2.2.2.2
  let y : ℕ → S.Configuration := fun n =>
    Classical.choose (hreal n)
  have hy := fun n => Classical.choose_spec (hreal n)
  let B : ℕ → H := fun n =>
    Classical.choose (hy n)
  have hB := fun n => Classical.choose_spec (hy n)
  have hsq (n : ℕ) :
      ‖enc (y n)‖ ^ 2 ≤ D * (1/4 : ℝ)^(d n) := by
    change ‖(y n).val‖ ^ 2 ≤ D * (1/4 : ℝ)^(d n)
    exact (hB n).2.2.2.2.2
  have hlimits :=
    all_three_limits d hd (fun n => enc (y n)) D hD hsq
  refine ⟨f, y, B, ?_, hlimits⟩
  intro n
  obtain ⟨hsource, htarget, hforward, hinverse, hisometry,
    hcylinder, hheight, hmeasure, _⟩ := hf n
  exact ⟨htime n, hthree n, hwindow n,
    hsource, htarget, hforward, hinverse, hisometry,
    hcylinder, hheight, hmeasure, hB n⟩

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
    let X := originalNativeSobolevSubmodule S 1 k
    let enc := fun a : S.Configuration => (⟨a.val, by
      change a.val ∈ (X : Set (ASDDomains.JetSpace μ 1 k))
      rw [show (X : Set (ASDDomains.JetSpace μ 1 k)) = _ from
        originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k]
      exact a.property⟩ : X)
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
    ∃ (N : ℕ → ℕ) (D : ℝ) (j : ℕ → ℕ), 0 < D ∧
      (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) ∧
      (∀ n, (∫ p in {p : P | ((N n - L n - 4 : ℕ) : ℝ) ≤ h p}, F (x n) p ∂μ)
        ≤ (1/4 : ℝ)^n) ∧
      StrictMono j ∧
      (∀ n, (Nat.unpair (j n)).1 = n ∧
        ((N n : ℝ) + 2)^4 * (1/2 : ℝ)^(j n) ≤ (1/2 : ℝ)^n) ∧
      (∀ r : ℝ, ∀ᶠ n in atTop,
        let i := N n - ⌈r⌉₊
        0 ≤ r → (N n : ℝ) - 1 < r + i ∧ r + i ≤ N n ∧
          ∀ b ∈ Set.Ioc (r + i) (r + i + 1),
            (N n : ℝ) - 1 < b ∧ b ≤ (N n : ℝ) + 1) ∧
      ∀ (d : ℕ → ℕ), (∀ n, n ≤ d n) → ∀ (e : Bool) (t : ℕ → ℕ),
        (∀ n, N (d n) - L (d n) - 3 ≤ t n ∧ t n < N (d n) - 3) →
        ∃ (f : ℕ → OpenPartialHomeomorph P P) (y : ℕ → S.Configuration) (B : ℕ → H),
          (∀ n, 2*n+5 ≤ t n ∧
            3 ≤ t n ∧ W e (t n) 1 ⊆ {p : P | ((N (d n) - L (d n) - 4 : ℕ) : ℝ) ≤ h p} ∧
            let a := (((t n) - 3 : ℕ) : ℝ)
            let ha : 0 ≤ a := Nat.cast_nonneg _
            (f n).source = U e ∧ (f n).target = {q | q ∈ U e ∧ 1 + a < h q} ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target ∧
            (∀ q ∈ U e, ∀ (u v : TangentSpace (𝓡 4) q),
              S.metricData.metric.tensor q u v =
                S.metricData.metric.tensor ((f n) q)
                  (mfderiv (𝓡 4) (𝓡 4) ((f n) : P → P) q u)
                  (mfderiv (𝓡 4) (𝓡 4) ((f n) : P → P) q v)) ∧
            (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
              ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
                ((f n) (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) ∧
            (∀ q ∈ U e, h ((f n) q) = h q + a) ∧
            (let push : P → P := by classical exact (U e).piecewise (f n) id
             MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f n).target) ∧
             ∀ l : ℕ, l ≤ 1 →
               MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e (t n) l))) ∧
            Phys (y n) (B n) ∧
            (∀ p ∈ mid e, (B n) p = originalActualAdjointTensorPullback E J e (f n) (A (d n)) p) ∧
            (∀ j : Fin (k+1),
              (∀ᵐ q ∂μ.restrict (mid e), ‖(y n).val j q‖ = ‖(x (d n)).val j ((f n) q)‖) ∧
              (∀ᵐ q ∂μ, q ∉ W e 3 1 → (y n).val j q = 0)) ∧
            (∫ p in W e 3 0, F (y n) p ∂μ) = (∫ p in W e (t n) 0, F (x (d n)) p ∂μ) ∧
            ‖(y n).val‖ ^ 2 ≤ D * (∫ p in W e (t n) 1, F (x (d n)) p ∂μ) ∧
            ‖(y n).val‖ ^ 2 ≤ D * (1/4 : ℝ)^(d n)) ∧
          Tendsto (fun n => enc (y n)) atTop (𝓝 0) ∧
          Tendsto (fun n => (L (d n) : ℝ) • enc (y n)) atTop (𝓝 0) ∧
          Tendsto (fun n => (L (d n) : ℝ)^2 • enc (y n)) atTop (𝓝 0) := both_ramp_scales_vanish_for_every_choice_of_the_late_shift.{u}

end KnotHolonomy.ProofExecution20261113.OriginalBothRampScalesVanishForEveryChoiceOfTheLateShift
