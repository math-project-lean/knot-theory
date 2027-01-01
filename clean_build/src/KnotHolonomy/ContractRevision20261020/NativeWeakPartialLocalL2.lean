import KnotHolonomy.ContractRevision20261020.NativeWeakPairUniqueness
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The literal original weak partials are locally L², not merely
locally integrable. Every lower-order coefficient is supplied by the SAME
native smooth connection and SAME metric. Compact localization is proved
with the original local L² coefficients and does not assume regularity of
any pointwise representative outside its actual chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ}

theorem nativeCompactContinuous_mul_memLp
    (C : Set (Model n)) (hC : IsCompact C) (f c : Model n → ℝ)
    (hf : MemLp f 2 (volume.restrict C)) (hc : ContinuousOn c C) :
    MemLp (fun z => c z * f z) 2 (volume.restrict C) := by
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hc
  have hcTop : MemLp c ∞ (volume.restrict C) := by
    apply memLp_top_of_bound (hc.aestronglyMeasurable hC.measurableSet) B
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    exact hB z hz
  exact hcTop.mul hf

theorem nativeLocallyL2_mul_continuousOn
    (U : Set (Model n)) (f c : Model n → ℝ)
    (hf : LocallyL2 U f) (hc : ContinuousOn c U) :
    LocallyL2 U (fun z => c z * f z) := by
  intro C hC hCU
  exact nativeCompactContinuous_mul_memLp C hC f c (hf C hC hCU) (hc.mono hCU)

/-- A compactly supported multiplier gives a genuine GLOBAL L² scalar
function from the SAME local coefficient. Values off the compact support
vanish, so no off-chart measurability assumption is needed. -/
theorem nativeLocallyL2_compact_mul_memLp
    (U : Set (Model n)) (f c : Model n → ℝ) (hf : LocallyL2 U f)
    (C : Set (Model n)) (hC : IsCompact C) (hCU : C ⊆ U)
    (hc : ContinuousOn c C) (hzero : ∀ z, z ∉ C → c z = 0) :
    MemLp (fun z => c z * f z) 2 volume := by
  have hCmul := nativeCompactContinuous_mul_memLp C hC f c (hf C hC hCU) hc
  have hind : C.indicator (fun z => c z * f z) = (fun z => c z * f z) := by
    funext z
    by_cases hz : z ∈ C
    · exact Set.indicator_of_mem hz _
    · simp only [Set.indicator_of_notMem hz, hzero z hz, zero_mul]
  rw [← hind]
  exact (memLp_indicator_iff_restrict hC.measurableSet).mpr hCmul

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

/-- Actual ordinary weak scalar derivatives have the same local L²
regularity as the SAME tensor and its SAME actual covariant derivative. -/
theorem nativeWeakPartial_locallyL2 {p : ℕ}
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (a : Tensor (n := n) (V := V) p)
    (da : Tensor (n := n) (V := V) (p + 1))
    (hda : WeakCovariantDerivative F g A b a da)
    (q : M) (i : Fin n) (index : Fin p → Fin n) (out : Fin r)
    (fullIndex : Fin (p + 1) → Fin n) (hfull : fullIndex = Fin.cases i index) :
    LocallyL2 (chartDomain (n := n) F (V := V) q)
      (weakPartialCoefficient F g A b a da q i index out) := by
  intro C hC hCU
  have hinput (j : Fin p → Fin n) (l : Fin r) :
      MemLp (tensorCoefficient F b a q j l) 2 (volume.restrict C) :=
    hda.1 q j l C hC hCU
  have houtput : MemLp (tensorCoefficient F b da q fullIndex out) 2 (volume.restrict C) :=
    hda.2.1 q fullIndex out C hC hCU
  have hconn (l : Fin r) : MemLp
      (fun z => connectionCoefficient F A b q i out l z * tensorCoefficient F b a q index l z)
      2 (volume.restrict C) :=
    nativeCompactContinuous_mul_memLp C hC (tensorCoefficient F b a q index l)
      (connectionCoefficient F A b q i out l) (hinput index l)
      ((nativeConnectionCoefficient_continuousOn F A b hA q i out l).mono hCU)
  have hchrist (slot : Fin p) (j : Fin n) : MemLp
      (fun z => christoffel g q z j i (index slot) *
        tensorCoefficient F b a q (Function.update index slot j) out z)
      2 (volume.restrict C) :=
    nativeCompactContinuous_mul_memLp C hC
      (tensorCoefficient F b a q (Function.update index slot j) out)
      (fun z => christoffel g q z j i (index slot))
      (hinput (Function.update index slot j) out)
      ((nativeChristoffel_continuousOn g q j i (index slot)).mono
        (hCU.trans inter_subset_left))
  have hsumconn := memLp_finsetSum Finset.univ (fun l _ => hconn l)
  have hsumchrist := memLp_finsetSum Finset.univ
    (fun slot _ => memLp_finsetSum Finset.univ (fun j _ => hchrist slot j))
  change MemLp (fun z =>
    tensorCoefficient F b da q (Fin.cases i index) out z -
      (∑ input : Fin r, connectionCoefficient F A b q i out input z *
        tensorCoefficient F b a q index input z) +
      ∑ slot : Fin p, ∑ j : Fin n, christoffel g q z j i (index slot) *
        tensorCoefficient F b a q (Function.update index slot j) out z) 2 (volume.restrict C)
  rw [← hfull]
  exact (houtput.sub hsumconn).add hsumchrist

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
