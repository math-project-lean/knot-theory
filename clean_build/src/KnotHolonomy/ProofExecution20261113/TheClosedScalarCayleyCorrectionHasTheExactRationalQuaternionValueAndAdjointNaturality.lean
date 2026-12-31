import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.TheClosedScalarCayleyCorrectionHasTheExactRationalQuaternionValueAndAdjointNaturality

universe u

/-- Conjugation by a unit quaternion preserves the denominator and the real scalar term. -/
private theorem cayleyConjugation (τ : Quaternion ℝ) (hτ : Quaternion.normSq τ = 1)
    (z : Quaternion ℝ) :
    let cay := fun (w : Quaternion ℝ) =>
      let h := (1 + Quaternion.normSq w / 4)⁻¹
      ((↑(2 * h - 1) : Quaternion ℝ) + h • w)
    cay (star τ * z * τ) = star τ * cay z * τ := by
  have hnorm : Quaternion.normSq (star τ * z * τ) = Quaternion.normSq z := by
    simp only [map_mul, Quaternion.normSq_star, hτ, one_mul, mul_one]
  have hstar : star τ * τ = 1 := by
    rw [Quaternion.star_mul_self, hτ, Quaternion.coe_one]
  have hscalar (a : ℝ) : star τ * (↑a : Quaternion ℝ) * τ = (↑a : Quaternion ℝ) := by
    change star τ * algebraMap ℝ (Quaternion ℝ) a * τ = algebraMap ℝ (Quaternion ℝ) a
    rw [← Algebra.commutes a (star τ), mul_assoc, hstar, mul_one]
  dsimp only
  rw [hnorm, mul_add, add_mul, hscalar, mul_smul_comm, smul_mul_assoc]

/-- Evaluate the first component of the graph product sum at a point of the compact base. -/
private theorem evaluateProductSquares
    {K H : Type u} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type} [Fintype ι]
    (P₀ : (C(K, ℝ) × H) →L[ℝ] (C(K, ℝ) × H) →L[ℝ] C(K, ℝ) × H)
    (hP : ∀ q r, (P₀ q r).1 = q.1 * r.1)
    (x : ι → C(K, ℝ) × H) (p : K) :
    (∑ i, P₀ (x i) (x i)).1 p = ∑ i, (x i).1 p ^ 2 := by
  let ev : C(K, ℝ) × H →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ p).comp (ContinuousLinearMap.fst ℝ C(K, ℝ) H)
  change ev (∑ i, P₀ (x i) (x i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (P₀ (x i) (x i)).1 p = _
  rw [hP, ContinuousMap.mul_apply, pow_two]

/-- The graph inverse equation determines its scalar value through a positive denominator. -/
private theorem inverseFirstComponent
    {K H : Type u} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P₀ : (C(K, ℝ) × H) →L[ℝ] (C(K, ℝ) × H) →L[ℝ] C(K, ℝ) × H)
    (hP : ∀ q r, (P₀ q r).1 = q.1 * r.1)
    (x : Fin 3 → C(K, ℝ) × H) (D : C(K, ℝ) × H)
    (hD : D + P₀ ((1 / 4 : ℝ) • ∑ i, P₀ (x i) (x i)) D = (1, 0)) (p : K) :
    D.1 p =
      (1 + Quaternion.normSq (⟨0, (x 0).1 p, (x 1).1 p, (x 2).1 p⟩ : Quaternion ℝ) / 4)⁻¹ := by
  let t : C(K, ℝ) × H := (1 / 4 : ℝ) • ∑ i, P₀ (x i) (x i)
  let z : Quaternion ℝ := ⟨0, (x 0).1 p, (x 1).1 p, (x 2).1 p⟩
  have htEval : t.1 p = (1 / 4 : ℝ) * ∑ i, (x i).1 p ^ 2 := by
    simp only [t, Prod.smul_fst, ContinuousMap.smul_apply, smul_eq_mul,
      evaluateProductSquares P₀ hP x p]
  have hzNorm : Quaternion.normSq z = ∑ i, (x i).1 p ^ 2 := by
    simp only [z, Quaternion.normSq_def, Quaternion.re_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Fin.sum_univ_three]
    ring
  have ht : t.1 p = Quaternion.normSq z / 4 := by
    rw [htEval, hzNorm]
    ring
  have hval := congrArg (fun q : C(K, ℝ) × H => q.1 p) hD
  change (D.1 + (P₀ t D).1) p = 1 at hval
  rw [ContinuousMap.add_apply, hP, ContinuousMap.mul_apply, ht] at hval
  have hpositive : 0 < 1 + Quaternion.normSq z / 4 := by
    have hnorm : 0 ≤ Quaternion.normSq z := Quaternion.normSq_nonneg
    linarith
  change D.1 p = (1 + Quaternion.normSq z / 4)⁻¹
  rw [← one_div]
  apply (eq_div_iff (ne_of_gt hpositive)).2
  linarith only [hval]

/-- Recover all four coordinates of the rational Cayley value from the same graph inverse. -/
private theorem readCayleyValue
    {K H : Type u} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P₀ : (C(K, ℝ) × H) →L[ℝ] (C(K, ℝ) × H) →L[ℝ] C(K, ℝ) × H)
    (hP : ∀ q r, (P₀ q r).1 = q.1 * r.1)
    (x : Fin 3 → C(K, ℝ) × H) (D : C(K, ℝ) × H)
    (hD : D + P₀ ((1 / 4 : ℝ) • ∑ i, P₀ (x i) (x i)) D = (1, 0)) (p : K) :
    let q := Fin.cases (motive := fun _ : Fin 4 => C(K, ℝ) × H)
      ((2 : ℝ) • D - (1, 0)) (fun i => P₀ D (x i))
    let z : Quaternion ℝ := ⟨0, (x 0).1 p, (x 1).1 p, (x 2).1 p⟩
    let h := (1 + Quaternion.normSq z / 4)⁻¹
    (⟨(q 0).1 p, (q 1).1 p, (q 2).1 p, (q 3).1 p⟩ : Quaternion ℝ) =
      (↑(2 * h - 1) : Quaternion ℝ) + h • z := by
  intro q z h
  have hd : D.1 p = h := inverseFirstComponent P₀ hP x D hD p
  have hhead : (q 0).1 p = 2 * h - 1 := by
    change (((2 : ℝ) • D).1 - (1 : C(K, ℝ))) p = _
    rw [ContinuousMap.sub_apply, Prod.smul_fst, ContinuousMap.smul_apply, smul_eq_mul, hd]
    rfl
  have htail (i : Fin 3) : (q i.succ).1 p = h * (x i).1 p := by
    change (P₀ D (x i)).1 p = _
    rw [hP, ContinuousMap.mul_apply, hd]
  apply Quaternion.ext
  · change (q 0).1 p = (2 * h - 1) + h * 0
    simpa only [mul_zero, add_zero] using hhead
  · change (q ((0 : Fin 3).succ)).1 p = 0 + h * (x 0).1 p
    simpa only [zero_add] using htail 0
  · change (q ((1 : Fin 3).succ)).1 p = 0 + h * (x 1).1 p
    simpa only [zero_add] using htail 1
  · change (q ((2 : Fin 3).succ)).1 p = 0 + h * (x 2).1 p
    simpa only [zero_add] using htail 2

/-- Pull differentiability and the neighborhood condition back along the primitive in each slot. -/
private theorem pullbackDifferential
    {H Y : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : (Fin 3 → H) →L[ℝ] (Fin 3 → Y))
    (f : (Fin 3 → Y) → Fin 4 → Y)
    (hf : ContDiffAt ℝ 1 f 0)
    (hdf : ∀ x, fderiv ℝ f 0 x = Fin.cases 0 x) :
    ContDiffAt ℝ 1 (f ∘ J) 0 ∧
      (∀ x, fderiv ℝ (f ∘ J) 0 x = Fin.cases 0 (J x)) ∧
      Tendsto J (𝓝 0) (𝓝 0) := by
  have hJ₀ : J 0 = 0 := J.map_zero
  have hfJ : ContDiffAt ℝ 1 f (J 0) := by rw [hJ₀]; exact hf
  refine ⟨hfJ.comp 0 J.contDiff.contDiffAt, ?_, ?_⟩
  · intro x
    have hDfJ : HasFDerivAt f (fderiv ℝ f 0) (J 0) := by
      rw [hJ₀]
      exact (hf.differentiableAt (by norm_num)).hasFDerivAt
    rw [(hDfJ.comp 0 J.hasFDerivAt).fderiv]
    exact hdf (J x)
  · simpa only [hJ₀] using J.continuous.tendsto (0 : Fin 3 → H)

theorem the_cayley_gauge_on_the_normalized_graph_has_exact_values_derivative_and_unit_conjugation :
  ∀ (K H : Type u) [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H],
    let X := C(K, ℝ)
    let Y₀ := X × H
    let e₀ : Y₀ := (1,0)
    ∀ (S₀ : Submodule ℝ Y₀) (L : H →L[ℝ] X) (R : H →L[ℝ] H) (I₀ : H →L[ℝ] Y₀)
      (P₀ : Y₀ →L[ℝ] Y₀ →L[ℝ] Y₀),
      (∀ q r, (P₀ q r).1 = q.1 * r.1) →
      (∀ z, I₀ z = (L (R z), R z) ∧ I₀ z ∈ S₀) →
      (
      let t := fun (x : Fin 3 → Y₀) => (1 / 4 : ℝ) • ∑ i, P₀ (x i) (x i)
      let D := fun (x : Fin 3 → Y₀) =>
        ((ContinuousLinearMap.id ℝ Y₀) + P₀ (t x)).inverse e₀
      let g₀ := fun (x : Fin 3 → Y₀) =>
        Fin.cases (motive := fun _ : Fin 4 => Y₀) ((2 : ℝ) • D x - e₀)
          (fun i => P₀ (D x) (x i))
      D 0 = e₀ ∧ ContDiffAt ℝ 1 D 0 ∧ fderiv ℝ D 0 = 0 ∧
      g₀ 0 = Fin.cases (motive := fun _ : Fin 4 => Y₀) e₀ (fun _ => 0) ∧
      ContDiffAt ℝ 1 g₀ 0 ∧
      (∀ x, fderiv ℝ g₀ 0 x = Fin.cases (motive := fun _ : Fin 4 => Y₀) 0 x) ∧
      ∀ᶠ x in 𝓝 (0 : Fin 3 → Y₀),
        ((ContinuousLinearMap.id ℝ Y₀) + P₀ (t x)).IsInvertible ∧
        D x + P₀ (t x) (D x) = e₀ ∧
        ((∀ i, x i ∈ S₀) → D x ∈ S₀ ∧ (∀ j, g₀ x j ∈ S₀) ∧ (∑ j, P₀ (g₀ x j) (g₀ x j)) = e₀)) →
      let Q₀ := Quaternion ℝ
      let cay := fun (z : Q₀) =>
        let h := (1 + Quaternion.normSq z / 4)⁻¹
        ((↑(2 * h - 1) : Q₀) + h • z)
      let pot := fun (x : Fin 3 → H) (p : K) =>
        (⟨0, L (R (x 0)) p, L (R (x 1)) p, L (R (x 2)) p⟩ : Q₀)
      let read := fun (q : Fin 4 → Y₀) (p : K) =>
        (⟨(q 0).1 p, (q 1).1 p, (q 2).1 p, (q 3).1 p⟩ : Q₀)
      (∀ τ : Q₀, Quaternion.normSq τ = 1 →
        ∀ z, cay (star τ * z * τ) = star τ * cay z * τ) ∧
      let a₀ := Fin.cases (motive := fun _ : Fin 4 => Y₀) e₀ (fun _ => 0)
      ∃ g : (Fin 3 → H) → Fin 4 → Y₀, g 0 = a₀ ∧ ContDiffAt ℝ 1 g 0 ∧
        (∀ x, fderiv ℝ g 0 x = Fin.cases (motive := fun _ : Fin 4 => Y₀) 0
          (fun i => (L (R (x i)), R (x i)))) ∧
        ∀ᶠ x in 𝓝 (0 : Fin 3 → H), (∀ j, g x j ∈ S₀) ∧
          (∀ p : K, (∑ j, (g x j).1 p ^ 2) = 1) ∧
          (∀ p : K, read (g x) p = cay (pot x p)) := by
  intro K H _ _ _ _ _ X Y₀ e₀ S₀ L R I₀ P₀ hP hI hchart Q₀ cay pot read
  refine ⟨cayleyConjugation, ?_⟩
  intro a₀
  let t := fun (x : Fin 3 → Y₀) => (1 / 4 : ℝ) • ∑ i, P₀ (x i) (x i)
  let D := fun (x : Fin 3 → Y₀) =>
    ((ContinuousLinearMap.id ℝ Y₀) + P₀ (t x)).inverse e₀
  let g₀ := fun (x : Fin 3 → Y₀) =>
    Fin.cases (motive := fun _ : Fin 4 => Y₀) ((2 : ℝ) • D x - e₀)
      (fun i => P₀ (D x) (x i))
  obtain ⟨_hD₀, _hD, _hdD, hg₀₀, hg₀, hdg₀, hnear⟩ := hchart
  let J : (Fin 3 → H) →L[ℝ] (Fin 3 → Y₀) :=
    ContinuousLinearMap.pi (fun i => I₀.comp (ContinuousLinearMap.proj i))
  have hJ (x : Fin 3 → H) (i : Fin 3) : J x i = I₀ (x i) := rfl
  have hJvalue (x : Fin 3 → H) (i : Fin 3) : J x i = (L (R (x i)), R (x i)) :=
    (hI (x i)).1
  obtain ⟨hg, hdg, hJt⟩ := pullbackDifferential J g₀ hg₀ hdg₀
  refine ⟨g₀ ∘ J, ?_, hg, ?_, ?_⟩
  · change g₀ (J 0) = a₀
    rw [J.map_zero]
    exact hg₀₀
  · intro x
    have hslots : J x = fun i => (L (R (x i)), R (x i)) :=
      funext (hJvalue x)
    rw [hdg, hslots]
  · filter_upwards [hJt.eventually hnear] with x hx
    have hJmem (i : Fin 3) : J x i ∈ S₀ := by
      rw [hJ]
      exact (hI (x i)).2
    obtain ⟨_hDmem, hgmem, hsquares⟩ := hx.2.2 hJmem
    refine ⟨hgmem, ?_, ?_⟩
    · intro p
      change (∑ j, (g₀ (J x) j).1 p ^ 2) = 1
      rw [← evaluateProductSquares P₀ hP (g₀ (J x)) p, hsquares]
      rfl
    · intro p
      let z : Q₀ := ⟨0, (J x 0).1 p, (J x 1).1 p, (J x 2).1 p⟩
      have hz : z = pot x p := by
        simp only [z, pot, hJvalue]
      have hread : read (g₀ (J x)) p = cay z :=
        readCayleyValue P₀ hP (J x) (D (J x)) hx.2.1 p
      change read (g₀ (J x)) p = cay (pot x p)
      rw [← hz]
      exact hread

end KnotHolonomy.ProofExecution20261113.TheClosedScalarCayleyCorrectionHasTheExactRationalQuaternionValueAndAdjointNaturality
