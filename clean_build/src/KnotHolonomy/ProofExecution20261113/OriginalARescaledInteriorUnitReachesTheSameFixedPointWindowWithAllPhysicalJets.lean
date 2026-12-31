import KnotHolonomy.ProofExecution20261113.OriginalAWholePhysicalConnectionReturnsFromEitherFarEndToOneFixedThickStrip
import KnotHolonomy.ProofExecution20261113.OriginalTheActualEscapingConnectionYieldsANormalizedNonzeroSingleEndProfile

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
open OriginalAWholePhysicalConnectionReturnsFromEitherFarEndToOneFixedThickStrip
open private scaleNative from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualEscapingConnectionYieldsANormalizedNonzeroSingleEndProfile

namespace KnotHolonomy.ProofExecution20261113.OriginalARescaledInteriorUnitReachesTheSameFixedPointWindowWithAllPhysicalJets

universe u


private theorem scaledMass {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, NormedSpace ℝ (V i)]
    (a b : ∀ i, P → V i) (c : ℝ)
    (h : ∀ i, a i =ᵐ[μ] fun p => c • b i p) (U : Set P) :
    (∫ p in U, ∑ j, ‖a j p‖ ^ 2 ∂μ) = c ^ 2 * ∫ p in U, ∑ j, ‖b j p‖ ^ 2 ∂μ := by
  have hall : ∀ᵐ p ∂μ, ∀ j, a j p = c • b j p := ae_all_iff.mpr h
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hall] with p hp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hp j, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem shiftBounds (t : ℕ) (ht : 3 ≤ t) (r s : ℝ)
    (hl : 5/2 < r) (hr : r < 129/32) (hs : s = r + ((t - 3 : ℕ) : ℝ)) :
    (t : ℝ) - 1/2 < s ∧ s < (t : ℝ) + 1 + 1/32 := by
  rw [Nat.cast_sub ht, Nat.cast_ofNat] at hs
  constructor
  · linarith only [hl, hs]
  · linarith only [hr, hs]

private theorem beforeTerminal (t b : ℕ) (htb : t < b) (s : ℝ)
    (hs : s < (t : ℝ) + 1 + 1/32) : s < (b : ℝ) + 1/8 := by
  have hstep : ((t + 1 : ℕ) : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr htb
  rw [Nat.cast_add, Nat.cast_one] at hstep
  linarith only [hstep, hs]

theorem a_rescaled_interior_unit_reaches_the_same_fixed_point_window_with_all_physical_jets :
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
    ∀ e : Bool, ∀ (t : ℕ → ℕ) (c : ℕ → ℝ) (x : ℕ → S.Configuration) (A : ℕ → H),
      (∀ n, 3 ≤ t n ∧ 0 < c n ∧ Phys (x n) (A n)) →
      ∃ (f : ℕ → OpenPartialHomeomorph P P) (y : ℕ → S.Configuration) (B : ℕ → H),
        ∀ n : ℕ,
        let a := ((t n - 3 : ℕ) : ℝ)
        let ha : 0 ≤ a := Nat.cast_nonneg _
        (f n).source = U e ∧ (f n).target = {q | q ∈ U e ∧ 1 + a < h q} ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target ∧
        (∀ q ∈ U e, ∀ (u v : TangentSpace (𝓡 4) q),
          S.metricData.metric.tensor q u v =
            S.metricData.metric.tensor (f n q)
              (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q u)
              (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q v)) ∧
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f n (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) ∧
        (∀ q ∈ U e, h (f n q) = h q + a) ∧
        (let push : P → P := by classical exact (U e).piecewise (f n) id
         MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f n).target) ∧
         ∀ l : ℕ, l ≤ 1 →
           MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e (t n) l))) ∧
        Phys (y n) (B n) ∧
        (∀ p ∈ mid e, B n p =
          c n • originalActualAdjointTensorPullback E J e (f n) (A n) p) ∧
        (∀ j : Fin (k+1), ∀ᵐ q ∂μ.restrict (mid e),
          ‖(y n).val j q‖ = c n * ‖(x n).val j (f n q)‖) ∧
        (∫ p in W e 3 0, F (y n) p ∂μ) =
          (c n)^2 * (∫ p in W e (t n) 0, F (x n) p ∂μ) ∧
        (∀ p ∈ mid e, (t n : ℝ) - 1/2 < h (f n p) ∧
          h (f n p) < (t n : ℝ) + 1 + 1/32) ∧
        (∀ b : ℕ, t n < b → ∀ p ∈ mid e, h (f n p) < (b : ℝ) + 1/8) := by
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
  intro μ k H Phys h Emap W U mid F hν hGeom hMeasured e t c x A hx
  obtain ⟨_, _, translate⟩ :=
    the_actual_height_translation_returns_every_connection_on_a_neighborhood_of_the_full_closed_unit_slab_with_all_jets
      S hν hGeom hMeasured
  choose f hf using fun n => translate e (t n) (hx n).1
  have build (n : ℕ) :
      ∃ (y : S.Configuration) (B : H), Phys y B ∧
        (∀ p ∈ mid e, B p = c n • originalActualAdjointTensorPullback E J e (f n) (A n) p) ∧
        (∀ j : Fin (k+1), ∀ᵐ q ∂μ.restrict (mid e),
          ‖y.val j q‖ = c n * ‖(x n).val j (f n q)‖) ∧
        (∫ p in W e 3 0, F y p ∂μ) =
          (c n)^2 * (∫ p in W e (t n) 0, F (x n) p ∂μ) := by
    obtain ⟨_, hc, hA⟩ := hx n
    obtain ⟨_, _, _, _, _, _, _, _, pull⟩ := hf n
    obtain ⟨z, T, hz, hT, hslots, hcenter, _⟩ := pull (x n) (A n) hA
    obtain ⟨v, hv, hscale, _⟩ := scaleNative S z T (c n) hz
    refine ⟨v, (fun p => c n • T p), hv, ?_, ?_, ?_⟩
    · intro p hp
      exact congrArg (c n • ·) (hT p hp)
    · intro j
      filter_upwards [ae_restrict_of_ae (hscale j), (hslots j).1] with q h₁ h₂
      rw [h₁, norm_smul, Real.norm_eq_abs, abs_of_pos hc, h₂]
    · have hmass : (∫ p in W e 3 0, F v p ∂μ) =
          (c n)^2 * (∫ p in W e 3 0, F z p ∂μ) :=
        scaledMass (V := fun j : Fin (k+1) =>
          CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val)
          (fun j p => v.val j p) (fun j p => z.val j p) (c n) hscale (W e 3 0)
      rw [hmass, hcenter]
  choose y B hbuild using build
  refine ⟨f, y, B, ?_⟩
  intro n a ha
  obtain ⟨hsource, htarget, hsmooth, hinv, hmetric, hlaw, htime, hpush, _⟩ := hf n
  obtain ⟨hy, hB, hslots, hmass⟩ := hbuild n
  have bounds (p : P) (hp : p ∈ mid e) :
      (t n : ℝ) - 1/2 < h (f n p) ∧ h (f n p) < (t n : ℝ) + 1 + 1/32 :=
    shiftBounds (t n) (hx n).1 (h p) (h (f n p)) hp.2.1 hp.2.2 (htime p hp.1)
  refine ⟨hsource, htarget, hsmooth, hinv, hmetric, hlaw, htime, hpush,
    hy, hB, hslots, hmass, bounds, ?_⟩
  intro b hb p hp
  exact beforeTerminal (t n) b hb _ (bounds p hp).2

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
    ∀ e : Bool, ∀ (t : ℕ → ℕ) (c : ℕ → ℝ) (x : ℕ → S.Configuration) (A : ℕ → H),
      (∀ n, 3 ≤ t n ∧ 0 < c n ∧ Phys (x n) (A n)) →
      ∃ (f : ℕ → OpenPartialHomeomorph P P) (y : ℕ → S.Configuration) (B : ℕ → H),
        ∀ n : ℕ,
        let a := ((t n - 3 : ℕ) : ℝ)
        let ha : 0 ≤ a := Nat.cast_nonneg _
        (f n).source = U e ∧ (f n).target = {q | q ∈ U e ∧ 1 + a < h q} ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n).symm (f n).target ∧
        (∀ q ∈ U e, ∀ (u v : TangentSpace (𝓡 4) q),
          S.metricData.metric.tensor q u v =
            S.metricData.metric.tensor (f n q)
              (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q u)
              (mfderiv (𝓡 4) (𝓡 4) (f n : P → P) q v)) ∧
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
            (f n (ASDGeometry.endPoint G e z hz)).val = Emap e (originalCylinderTimeShift a ha z)) ∧
        (∀ q ∈ U e, h (f n q) = h q + a) ∧
        (let push : P → P := by classical exact (U e).piecewise (f n) id
         MeasurePreserving push (μ.restrict (U e)) (μ.restrict (f n).target) ∧
         ∀ l : ℕ, l ≤ 1 →
           MeasurePreserving push (μ.restrict (W e 3 l)) (μ.restrict (W e (t n) l))) ∧
        Phys (y n) (B n) ∧
        (∀ p ∈ mid e, B n p =
          c n • originalActualAdjointTensorPullback E J e (f n) (A n) p) ∧
        (∀ j : Fin (k+1), ∀ᵐ q ∂μ.restrict (mid e),
          ‖(y n).val j q‖ = c n * ‖(x n).val j (f n q)‖) ∧
        (∫ p in W e 3 0, F (y n) p ∂μ) =
          (c n)^2 * (∫ p in W e (t n) 0, F (x n) p ∂μ) ∧
        (∀ p ∈ mid e, (t n : ℝ) - 1/2 < h (f n p) ∧
          h (f n p) < (t n : ℝ) + 1 + 1/32) ∧
        (∀ b : ℕ, t n < b → ∀ p ∈ mid e, h (f n p) < (b : ℝ) + 1/8) := a_rescaled_interior_unit_reaches_the_same_fixed_point_window_with_all_physical_jets.{u}

end KnotHolonomy.ProofExecution20261113.OriginalARescaledInteriorUnitReachesTheSameFixedPointWindowWithAllPhysicalJets
