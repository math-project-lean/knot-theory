import KnotHolonomy.ProofExecution20261113.OriginalEndCompactWeakTestsReachTheirActualGlobalPrimitive
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open Set Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open SingularAnalysis SphereIntegration DiagonalCutoff ReferenceConnection

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndLogCutoffHasItsActualFiniteSmoothChartPartition

def ExpectedWholeB2440 : Prop :=
  ∀ (K : Representative) (n j : ℕ),
    let P := Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let e := patchedConeFrame K (n : ℝ) 1
    let c := nativeCutoff K (nativeCutoffWidth K j)
    let grad := fun (f : P → ℝ) (p : P) => (WithLp.toLp 2
      (fun i : Fin 3 => mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f p (e p i)) : E)
    ∀ V : P → Set P, (∀ q, IsOpen (V q)) → (∀ q, q ∈ V q) →
      ∃ (s : Finset P) (η : P → P → ℝ),
        (∀ q ∈ s, ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (η q) ∧
          HasCompactSupport (η q) ∧ tsupport (η q) ⊆ V q ∩ tsupport c) ∧
        (∀ p, ∑ q ∈ s, η q p = c p) ∧
        (∀ p, ∑ q ∈ s, grad (η q) p = grad c p) ∧
        ∀ (f : P → ℝ) (u : P → E) (p : P),
          (∑ q ∈ s, (η q p • u p + f p • grad (η q) p)) =
            c p • u p + f p • grad c p

set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open Function KnotHolonomy.Family.KnotTubularNeighborhood

private abbrev Spatial := EuclideanSpace ℝ (Fin 3)
private abbrev pack := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

private theorem physical_derivative_finset_sum {K : Representative} {ι : Type*}
    (s : Finset ι) (η : ι → Complement K → ℝ)
    (hη : ∀ q, ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (η q))
    (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    mvfderiv (𝓡 3) (fun x => ∑ q ∈ s, η q x) p v =
      ∑ q ∈ s, mvfderiv (𝓡 3) (η q) p v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mvfderiv_const, _root_.zero_apply]
  | insert q s hq ih =>
    have hs : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fun p => ∑ j ∈ s, η j p) :=
      contMDiff_finsetSum (fun j _ => hη j)
    simp only [Finset.sum_insert hq]
    rw [mvfderiv_fun_add ((hη q).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp)), add_apply, ih]

/-- The original cutoff is exactly a finite sum of smooth chart tests, with the same frame gradient. -/
theorem the_same_original_end_log_cutoff_has_its_actual_finite_smooth_chart_partition :
    ExpectedWholeB2440 := by
  classical
  intro K n j P E e c grad V hV hCover
  have hWidth := nativeCutoffWidth_pos K j
  have hOuter := (nativeCutoffWidth_small K j).trans (innerRadius_lt_outerRadius K)
  have hcSmooth : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ c := nativeCutoff_contMDiff K hWidth hOuter.le
  have hExponent : -2 * nativeCutoffWidth K j ≤ -nativeCutoffWidth K j := by linarith
  have hExp : Real.exp (-2 * nativeCutoffWidth K j) ≤ tubeRadius K :=
    (Real.exp_le_exp.mpr hExponent).trans (hOuter.trans (outerRadius_lt_tubeRadius K)).le
  have hcCompact : HasCompactSupport c := nativeCutoff_hasCompactSupport K hWidth hExp
  let : LocallyCompactSpace P := (complement_isOpen K).locallyCompactSpace
  let : SigmaCompactSpace P := inferInstance
  have hCov : tsupport c ⊆ ⋃ q, V q := fun p _ => mem_iUnion_of_mem p (hCover p)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3)
    (isClosed_closure : IsClosed (tsupport c)) V hV hCov
  have hFinite : {q : P | (support (ρ q) ∩ tsupport c).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hcCompact
  let s := hFinite.toFinset
  let η (q p : P) := c p * ρ q p
  have hηSmooth (q : P) : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (η q) :=
    hcSmooth.mul (ρ q).contMDiff
  have hηCompact (q : P) : HasCompactSupport (η q) := hcCompact.mul_right
  have hηSupp (q : P) : tsupport (η q) ⊆ V q ∩ tsupport c := fun p hp =>
    ⟨hρ q (tsupport_mul_subset_right hp), tsupport_mul_subset_left hp⟩
  have hValue (p : P) : ∑ q ∈ s, η q p = c p := by
    by_cases hp : p ∈ tsupport c
    · have hsub : ρ.finsupport p ⊆ s := by
        intro q hq
        change q ∈ hFinite.toFinset
        rw [hFinite.mem_toFinset]
        exact ⟨p, ((ρ.mem_finsupport p).1 hq), hp⟩
      unfold η
      rw [← Finset.mul_sum, ρ.sum_finsupport' p hp hsub, mul_one]
    · simp only [η, image_eq_zero_of_notMem_tsupport hp, zero_mul, Finset.sum_const_zero]
  have hFunction : (fun p => ∑ q ∈ s, η q p) = c := funext hValue
  have hGrad (p : P) : ∑ q ∈ s, grad (η q) p = grad c p := by
    apply pack.symm.injective
    funext i
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∑ q ∈ s, grad (η q) p) =
      mvfderiv (𝓡 3) c p (e p i)
    rw [map_sum]
    change (∑ q ∈ s, mvfderiv (𝓡 3) (η q) p (e p i)) =
      mvfderiv (𝓡 3) c p (e p i)
    rw [← physical_derivative_finset_sum s η hηSmooth, hFunction]
  refine ⟨s, η, fun q _ => ⟨hηSmooth q,hηCompact q,hηSupp q⟩, hValue, hGrad, ?_⟩
  intro f u p
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum, hValue, hGrad]

end KnotHolonomy.ProofExecution20261113.OriginalEndLogCutoffHasItsActualFiniteSmoothChartPartition
