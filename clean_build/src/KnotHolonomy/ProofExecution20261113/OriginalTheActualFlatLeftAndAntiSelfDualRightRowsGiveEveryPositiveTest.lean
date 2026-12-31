import KnotHolonomy.ProofExecution20261113.OriginalTheProjectedCurvatureOfTheSmoothReadingsVanishesOnEachCompactTest
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Compactness.LocallyCompact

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

open scoped ContDiff InnerProductSpace Classical Topology
open MeasureTheory Filter
open KnotHolonomy.ProofExecution20261113
open OriginalTheProjectedCurvatureOfTheSmoothReadingsVanishesOnEachCompactTest

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualFlatLeftAndAntiSelfDualRightRowsGiveEveryPositiveTest

private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev Q := Quaternion ℝ
private abbrev FieldQ := X → Q
private abbrev Conn := Fin 4 → FieldQ
private abbrev Weights := Fin 4 → Fin 4 → X → ℝ

private theorem local_continuity {U : Set X} (ho : IsOpen U) (A : Conn)
    (ha : ∀ K : Set X, IsCompact K → K ⊆ U →
      ∃ An : ℕ → Conn, (∀ n i, ContDiff ℝ ∞ (An n i)) ∧
        ∀ i, TendstoUniformlyOn (fun n => An n i) (A i) atTop K) :
    ∀ i, ContinuousOn (A i) U := by
  intro i x hx
  obtain ⟨K, hk, hki, hu⟩ := exists_compact_subset ho hx
  obtain ⟨An, hn, ht⟩ := ha K hk hu
  have hc : ContinuousOn (A i) K := (ht i).continuousOn
    (Eventually.of_forall fun n => (hn n i).continuous.continuousOn).frequently
  exact (hc.continuousAt (mem_interior_iff_mem_nhds.mp hki)).continuousWithinAt

private theorem rescale (c : Weights) (F : X → Fin 4 → Fin 4 → Q)
    (μ : Measure X) (t : X → ℝ)
    (hz : ∀ᵐ x ∂μ, ∑ i, ∑ j, c i j x • F x i j = 0) :
    ∀ᵐ x ∂μ, ∑ i, ∑ j, (t x * c i j x) • F x i j = 0 := by
  filter_upwards [hz] with x hx
  calc
    _ = t x • (∑ i, ∑ j, c i j x • F x i j) := by
      simp only [Finset.smul_sum, mul_smul]
    _ = 0 := by rw [hx, smul_zero]

theorem the_actual_flat_left_and_anti_self_dual_right_rows_give_every_positive_test :
∀ (U : Set (EuclideanSpace ℝ (Fin 4)))
    (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (a : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (c : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ),
  IsOpen U → (∀ i, ContDiff ℝ ∞ (B i)) → (∀ i j, ContDiff ℝ ∞ (c i j)) →
  let d := fun (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  let D := fun (C E : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
      d i v x + E i x * v x - v x * C i x
  let J := fun (z : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) =>
      z i j x - z j i x + C i x * C j x - C j x * C i x
  let μ := volume.restrict U
  (∀ x ∈ U, ∀ i j, J (fun i j => d i (B j)) B x i j = 0) →
  (∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → K ⊆ U →
    ∃ An : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ,
      (∀ n i, ContDiff ℝ ∞ (An n i)) ∧
      (∀ i, TendstoUniformlyOn (fun n => An n i) (A i) atTop K) ∧
      ∀ i j,
        (∀ n, MemLp (fun x => d i (An n j) x - a i j x) 2 (volume.restrict K)) ∧
        Tendsto (fun n => eLpNorm (fun x => d i (An n j) x - a i j x) 2
          (volume.restrict K)) atTop (𝓝 0)) →
  (∀ᵐ x ∂μ, ∑ i, ∑ j, c i j x • J a A x i j = 0) →
  let valid := fun (q : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ) =>
    (∀ᵐ x ∂μ, ∑ i, ∑ j, q i j x • J a A x i j = 0) ∧
    ∀ (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (r : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    MemLp w 2 μ → (∀ i, MemLp (r i) 2 μ) →
    (∀ (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
      ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
        (∫ x, ⟪r i x, v x⟫_ℝ ∂μ) + (∫ x, ⟪w x, D A B i v x⟫_ℝ ∂μ) = 0) →
    ∀ (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    let ψ := fun (i j : Fin 4) x => q i j x • φ x
    ∑ i, ∑ j, ((∫ x, ⟪r i x, D A B j (ψ i j) x⟫_ℝ ∂μ) -
      ∫ x, ⟪r j x, D A B i (ψ i j) x⟫_ℝ ∂μ) = 0
  valid c ∧ ∀ t : EuclideanSpace ℝ (Fin 4) → ℝ, ContDiff ℝ ∞ t →
    valid (fun i j x => t x * c i j x) := by
  intro U A B a c ho hB hc d D J μ hflat happ hz valid
  have hA : ∀ i, ContinuousOn (A i) U := by
    apply local_continuity ho A
    intro K hk hu
    obtain ⟨An, hn, ht, _⟩ := happ K hk hu
    exact ⟨An, hn, ht⟩
  have test_all (q : Weights) (hq : ∀ i j, ContDiff ℝ ∞ (q i j))
      (he : ∀ᵐ x ∂μ, ∑ i, ∑ j, q i j x • J a A x i j = 0) : valid q := by
    refine ⟨he, ?_⟩
    intro w r hw hr hd φ hφ hk hu
    obtain ⟨An, hn, ht, hj⟩ := happ (tsupport φ) hk hu
    let b := fun i j => d i (B j)
    have htB (i : Fin 4) :
        TendstoUniformlyOn (fun _ : ℕ => B i) (B i) atTop (tsupport φ) := by
      refine Metric.tendstoUniformlyOn_iff.mpr ?_
      intro ε hε
      exact Eventually.of_forall fun _ x _ => by simpa only [dist_self] using hε
    have heB : ∀ᵐ x ∂volume.restrict (tsupport φ),
        ∑ i, ∑ j, q i j x • J b B x i j = 0 := by
      filter_upwards [ae_restrict_mem (isClosed_tsupport φ).measurableSet] with x hx
      have hf : ∀ i j, J b B x i j = 0 := hflat x (hu hx)
      simp only [hf, smul_zero, Finset.sum_const_zero]
    refine the_projected_curvature_of_the_smooth_readings_vanishes_on_each_compact_test
      A B An (fun _ => B) q φ U ho hu hA (fun i => (hB i).continuous.continuousOn)
      hn (fun _ => hB) hq hφ hk a b ht htB hj ?_
      (ae_restrict_of_ae_restrict_of_subset hu he) heB w r hw hr hd
    intro i j
    simp [b, d]
  exact ⟨test_all c hc hz, fun t ht =>
    test_all (fun i j x => t x * c i j x) (fun i j => ht.mul (hc i j))
      (rescale c (J a A) μ t hz)⟩

private theorem checkedExpected :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4)))
    (A B : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (a : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (c : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ),
  IsOpen U → (∀ i, ContDiff ℝ ∞ (B i)) → (∀ i j, ContDiff ℝ ∞ (c i j)) →
  let d := fun (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  let D := fun (C E : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ) x =>
      d i v x + E i x * v x - v x * C i x
  let J := fun (z : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) =>
      z i j x - z j i x + C i x * C j x - C j x * C i x
  let μ := volume.restrict U
  (∀ x ∈ U, ∀ i j, J (fun i j => d i (B j)) B x i j = 0) →
  (∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → K ⊆ U →
    ∃ An : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ,
      (∀ n i, ContDiff ℝ ∞ (An n i)) ∧
      (∀ i, TendstoUniformlyOn (fun n => An n i) (A i) atTop K) ∧
      ∀ i j,
        (∀ n, MemLp (fun x => d i (An n j) x - a i j x) 2 (volume.restrict K)) ∧
        Tendsto (fun n => eLpNorm (fun x => d i (An n j) x - a i j x) 2
          (volume.restrict K)) atTop (𝓝 0)) →
  (∀ᵐ x ∂μ, ∑ i, ∑ j, c i j x • J a A x i j = 0) →
  let valid := fun (q : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ) =>
    (∀ᵐ x ∂μ, ∑ i, ∑ j, q i j x • J a A x i j = 0) ∧
    ∀ (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
      (r : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    MemLp w 2 μ → (∀ i, MemLp (r i) 2 μ) →
    (∀ (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
      ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
        (∫ x, ⟪r i x, v x⟫_ℝ ∂μ) + (∫ x, ⟪w x, D A B i v x⟫_ℝ ∂μ) = 0) →
    ∀ (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    let ψ := fun (i j : Fin 4) x => q i j x • φ x
    ∑ i, ∑ j, ((∫ x, ⟪r i x, D A B j (ψ i j) x⟫_ℝ ∂μ) -
      ∫ x, ⟪r j x, D A B i (ψ i j) x⟫_ℝ ∂μ) = 0
  valid c ∧ ∀ t : EuclideanSpace ℝ (Fin 4) → ℝ, ContDiff ℝ ∞ t →
    valid (fun i j x => t x * c i j x) := the_actual_flat_left_and_anti_self_dual_right_rows_give_every_positive_test

end KnotHolonomy.ProofExecution20261113.OriginalTheActualFlatLeftAndAntiSelfDualRightRowsGiveEveryPositiveTest
