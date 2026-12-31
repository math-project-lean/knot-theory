import KnotHolonomy.ProofExecution20261113.OriginalTheAlreadyChosenTranslationCarriesTheActualConnectionOnBothBranches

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

open OriginalTheAlreadyChosenTranslationCarriesTheActualConnectionOnBothBranches

namespace KnotHolonomy.ProofExecution20261113.OriginalOneMovingCostAndTheConnectionNowUseExactlyTheSameShift

universe u

theorem one_moving_cost_and_the_connection_now_use_exactly_the_same_shift :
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
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    let F := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
    0 < ν → S.GeometryConditions → Measured S →
    ∀ (x : ℕ → S.Configuration) (A : ℕ → H), (∀ n, Phys (x n) (A n)) →
    let L := fun n : ℕ => n + 1
    ∀ N : ℕ → ℕ,
    (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) →
    (∀ n, (∫ p in {p : P | ((N n - L n - 4 : ℕ) : ℝ) ≤ h p}, F (x n) p ∂μ) ≤ (1/4 : ℝ)^n) →
    ∀ (e : Bool) (d t : ℕ → ℕ) (c : ℕ → ℝ) (a bLate : ℕ),
    3 ≤ a → StrictMono d →
    let len := fun n => L (d n)
    let j₀ := fun n => N (d n) - len n - 3
    (∀ n, a ≤ d n ∧ a + 2 ≤ t n ∧ bLate ≤ t n ∧
      t n + 4 ≤ N (d n) ∧ len n + 3 ≤ N (d n)) →
    ((∀ n, t n < j₀ n) ∨
      (∀ n, j₀ n ≤ t n ∧ t n < j₀ n + len n ∧ c n = (len n : ℝ))) →
    ∀ (f : ℕ → OpenPartialHomeomorph P P) (ycost : ℕ → S.Configuration)
      (Ycost Zcost : ℕ → H),
    let s := fun n => ((t n - 3 : ℕ) : ℝ)
    let law := fun n => ∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
      ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
        (f n (ASDGeometry.endPoint G e z hz)).val =
          Emap e (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)
    let cost := fun n => Phys (ycost n) (Ycost n) ∧
      ∀ p ∈ mid e, Ycost n p =
        c n • originalActualAdjointTensorPullback E J e (f n) (Zcost n) p
    (∀ n, (f n).source = U e ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧ law n ∧ cost n) →
    ∃ (y : ℕ → S.Configuration) (B : ℕ → H),
      (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (U e)) ∧
      (∀ n, law n) ∧ (∀ n, cost n) ∧
      (∀ n, Phys (y n) (B n) ∧
        ∀ p ∈ mid e, B n p = originalActualAdjointTensorPullback E J e (f n) (A (d n)) p) ∧
      ((∀ n, t n < j₀ n) ∨
        ((∀ n, j₀ n ≤ t n ∧ t n < j₀ n + len n ∧ c n = (len n : ℝ)) ∧
          Tendsto (fun n => c n • (y n).val) atTop (𝓝 0))) := by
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
  intro μ k H Phys h Emap U mid F hν hGeom hMeasured x A hx L
    N hN htail e d t c a bLate ha hd len j₀ hindex hbranch f ycost Ycost Zcost s law cost hf
  have ht (n : ℕ) : 3 ≤ t n := ha.trans ((Nat.le_add_right a 2).trans (hindex n).2.1)
  obtain ⟨y, B, hconn, hlimit⟩ :=
    the_already_chosen_translation_carries_the_actual_connection_on_both_branches
      S hν hGeom hMeasured x A hx N hN htail e d t hd ht f
      (fun n => ⟨(hf n).1, (hf n).2.2.1⟩)
  refine ⟨y, B, ?_, fun n => (hf n).2.2.1, fun n => (hf n).2.2.2, hconn, ?_⟩
  · intro n
    rw [← (hf n).1]
    exact (hf n).2.1
  · rcases hbranch with hearly | hlate
    · exact Or.inl hearly
    · refine Or.inr ⟨hlate, ?_⟩
      have hc : c = fun n => (L (d n) : ℝ) := funext fun n => (hlate n).2.2
      rw [hc]
      exact hlimit fun n => (hlate n).1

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
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let mid := fun e => {p : P | p ∈ U e ∧ 5/2 < h p ∧ h p < 129/32}
    let F := fun (x : S.Configuration) (p : P) => ∑ j, ‖x.val j p‖ ^ 2
    0 < ν → S.GeometryConditions → Measured S →
    ∀ (x : ℕ → S.Configuration) (A : ℕ → H), (∀ n, Phys (x n) (A n)) →
    let L := fun n : ℕ => n + 1
    ∀ N : ℕ → ℕ,
    (∀ n, n + L n + 12 + L n ^ 6 ≤ N n) →
    (∀ n, (∫ p in {p : P | ((N n - L n - 4 : ℕ) : ℝ) ≤ h p}, F (x n) p ∂μ) ≤ (1/4 : ℝ)^n) →
    ∀ (e : Bool) (d t : ℕ → ℕ) (c : ℕ → ℝ) (a bLate : ℕ),
    3 ≤ a → StrictMono d →
    let len := fun n => L (d n)
    let j₀ := fun n => N (d n) - len n - 3
    (∀ n, a ≤ d n ∧ a + 2 ≤ t n ∧ bLate ≤ t n ∧
      t n + 4 ≤ N (d n) ∧ len n + 3 ≤ N (d n)) →
    ((∀ n, t n < j₀ n) ∨
      (∀ n, j₀ n ≤ t n ∧ t n < j₀ n + len n ∧ c n = (len n : ℝ))) →
    ∀ (f : ℕ → OpenPartialHomeomorph P P) (ycost : ℕ → S.Configuration)
      (Ycost Zcost : ℕ → H),
    let s := fun n => ((t n - 3 : ℕ) : ℝ)
    let law := fun n => ∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
      ∀ hz : Emap e z ∉ Set.range (Completion.surfaceMap disk),
        (f n (ASDGeometry.endPoint G e z hz)).val =
          Emap e (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)
    let cost := fun n => Phys (ycost n) (Ycost n) ∧
      ∀ p ∈ mid e, Ycost n p =
        c n • originalActualAdjointTensorPullback E J e (f n) (Zcost n) p
    (∀ n, (f n).source = U e ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (f n).source ∧ law n ∧ cost n) →
    ∃ (y : ℕ → S.Configuration) (B : ℕ → H),
      (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) (U e)) ∧
      (∀ n, law n) ∧ (∀ n, cost n) ∧
      (∀ n, Phys (y n) (B n) ∧
        ∀ p ∈ mid e, B n p = originalActualAdjointTensorPullback E J e (f n) (A (d n)) p) ∧
      ((∀ n, t n < j₀ n) ∨
        ((∀ n, j₀ n ≤ t n ∧ t n < j₀ n + len n ∧ c n = (len n : ℝ)) ∧
          Tendsto (fun n => c n • (y n).val) atTop (𝓝 0))) := one_moving_cost_and_the_connection_now_use_exactly_the_same_shift.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneMovingCostAndTheConnectionNowUseExactlyTheSameShift
