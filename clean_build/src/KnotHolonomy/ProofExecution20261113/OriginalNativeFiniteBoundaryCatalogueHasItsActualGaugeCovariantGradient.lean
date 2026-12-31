import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport
import KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport GaugeGeometry HolonomyPerturbation ManifoldConnections SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open CobordismPerturbations FloerPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act act_apply Gauge)
open KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport
open KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeFiniteBoundaryCatalogueHasItsActualGaugeCovariantGradient

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

private def matrixAdjoint (G : SU2) : Matrix2 →L[ℝ] Matrix2 :=
  ((mulRightLinearMap (Fin 2) ℝ ((G⁻¹ : SU2) : Matrix2)).toContinuousLinearMap).comp
    ((mulLeftLinearMap (Fin 2) ℝ (G : Matrix2)).toContinuousLinearMap)

private theorem matrixAdjoint_apply (G : SU2) (X : Matrix2) :
    matrixAdjoint G X = (G : Matrix2) * X * (G⁻¹ : SU2) := rfl

private theorem inverse_matrix_mul (G : SU2) :
    ((G⁻¹ : SU2) : Matrix2) * (G : Matrix2) = 1 := by
  change ((G⁻¹ * G : SU2) : Matrix2) = 1
  simp

private def adjointDirection {K : Representative} (g : SmoothGauge K)
    (T : SmoothConnection K) : SmoothConnection K := by
  have hProj : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => z.proj) :=
    Bundle.contMDiff_proj (TangentSpace (𝓡 3))
  refine ⟨fun p => (matrixAdjoint (g.val p)).comp (T.val p),
    fun p u => su2_conjugation_mem (g.val p) (T.property.1 p u), ?_⟩
  exact matrix_contMDiff_mul (𝓡 3).tangent
    (matrix_contMDiff_mul (𝓡 3).tangent (g.property.comp hProj) T.property.2)
    ((su2Inverse_contMDiff (𝓡 3) g.val g.property).comp hProj)

private theorem adjointDirection_apply {K : Representative} (g : SmoothGauge K)
    (T : SmoothConnection K) (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    (adjointDirection g T).val p u = (g.val p : Matrix2) * T.val p u * ((g.val p)⁻¹ : SU2) := rfl

private theorem matrixAdjoint_inv_cancel (G : SU2) (X : Matrix2) :
    matrixAdjoint G⁻¹ (matrixAdjoint G X) = X := by
  simp only [matrixAdjoint_apply, inv_inv]
  calc
    _ = (((G⁻¹ : SU2) : Matrix2) * (G : Matrix2)) * X *
        (((G⁻¹ : SU2) : Matrix2) * (G : Matrix2)) := by simp only [mul_assoc]
    _ = X := by rw [inverse_matrix_mul, one_mul, mul_one]

private theorem adjointDirection_inv_cancel {K : Representative} (g : SmoothGauge K)
    (T : SmoothConnection K) : adjointDirection g (adjointDirection (Gauge.inv g) T) = T := by
  apply Subtype.ext
  funext p
  apply ContinuousLinearMap.ext
  intro u
  change matrixAdjoint (g.val p) (matrixAdjoint (g.val p)⁻¹ (T.val p u)) = _
  simpa only [inv_inv] using matrixAdjoint_inv_cancel (g.val p)⁻¹ (T.val p u)

private theorem affineLine_apply {K : Representative} (A T : SmoothConnection K) (t : ℝ)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    (affineLine A T t).val p u = A.val p u + t • T.val p u := by
  change affineTangentForm (𝓡 3) A.val (fun _ : Fin 1 => T.val) (fun _ => t) p u = _
  rw [affineTangentForm_apply, Fin.sum_univ_one]

private theorem act_affineLine {K : Representative} (g : SmoothGauge K)
    (A T : SmoothConnection K) (t : ℝ) :
    act g (affineLine A T t) = affineLine (act g A) (adjointDirection g T) t := by
  apply Subtype.ext
  funext p
  apply ContinuousLinearMap.ext
  intro u
  rw [act_apply, affineLine_apply, affineLine_apply, act_apply, adjointDirection_apply]
  rw [← matrixAdjoint_apply, ← matrixAdjoint_apply, ← matrixAdjoint_apply, map_add, map_smul]
  abel

private theorem matrixAdjoint_trace_product (G : SU2) (X Y : Matrix2) :
    Matrix.trace (matrixAdjoint G X * matrixAdjoint G Y) = Matrix.trace (X * Y) := by
  have hm : matrixAdjoint G X * matrixAdjoint G Y =
      (G : Matrix2) * (X * Y) * (G⁻¹ : SU2) := by
    simp only [matrixAdjoint_apply, mul_assoc,
      ← mul_assoc ((G⁻¹ : SU2) : Matrix2) (G : Matrix2), inverse_matrix_mul, one_mul]
  rw [hm, Matrix.trace_mul_cycle, inverse_matrix_mul, one_mul]

private theorem tracePairing_adjoint {K : Representative} (n : ℕ) (g : SmoothGauge K)
    (F T : SmoothConnection K) (p : Complement K) :
    tracePairingDensity n (adjointDirection g F) (adjointDirection g T) p =
      tracePairingDensity n F T p := by
  unfold tracePairingDensity
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg Complex.re (matrixAdjoint_trace_product (g.val p) _ _)

private def directionDifference {K : Representative} (F G : SmoothConnection K) :
    SmoothConnection K :=
  ⟨fun p => F.val p - G.val p, fun p u => su2.sub_mem (F.property.1 p u) (G.property.1 p u),
    F.property.2.sub G.property.2⟩

private theorem tracePairing_difference {K : Representative} (n : ℕ)
    (F G T : SmoothConnection K) (p : Complement K) :
    tracePairingDensity n (directionDifference F G) T p =
      tracePairingDensity n F T p - tracePairingDensity n G T p := by
  simp only [tracePairingDensity, directionDifference, sub_apply, sub_mul,
    Matrix.trace_sub, Complex.sub_re, Finset.sum_sub_distrib, mul_sub]

/-- The same original scalar affine derivative represented by a smooth physical
cone one-form; no completed weighted series hypothesis is involved. -/
def OriginalNativeJointRateIsItsPhysicalTrace {K : Representative}
    (ν : ℕ) (G : IntrinsicGenerator K) (A F : SmoothConnection K) : Prop :=
  ∀ B : SmoothConnection K,
    Integrable (tracePairingDensity ν F B) (patchedConeMeasure K (ν : ℝ)) ∧
    HasDerivAt (fun t : ℝ => intrinsicValue G (affineLine A B t))
      (∫ p, tracePairingDensity ν F B p ∂patchedConeMeasure K (ν : ℝ)) 0

set_option maxHeartbeats 1400000 in
theorem original_native_joint_rate_representatives_intertwine
    {K : Representative} (ν : ℕ) (hν : (ν : ℝ) ≠ 0) (G : IntrinsicGenerator K)
    (A F Fg : SmoothConnection K) (g : SmoothGauge K)
    (hA : OriginalNativeJointRateIsItsPhysicalTrace ν G A F)
    (hgA : OriginalNativeJointRateIsItsPhysicalTrace ν G (act g A) Fg)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    Fg.val p u = (g.val p : Matrix2) * F.val p u * ((g.val p)⁻¹ : SU2) := by
  let H := adjointDirection g F
  let D := directionDifference Fg H
  let μ := patchedConeMeasure K (ν : ℝ)
  have allTests (B : SmoothConnection K) : (∫ q, tracePairingDensity ν D B q ∂μ) = 0 := by
    let B₀ := adjointDirection (Gauge.inv g) B
    have hB : adjointDirection g B₀ = B := adjointDirection_inv_cancel g B
    have hLine (t : ℝ) : affineLine (act g A) B t = act g (affineLine A B₀ t) :=
      (congrArg (fun Q : SmoothConnection K => affineLine (act g A) Q t) hB).symm.trans
        (act_affineLine g A B₀ t).symm
    have hFun : (fun t : ℝ => intrinsicValue G (affineLine (act g A) B t)) =
        fun t : ℝ => intrinsicValue G (affineLine A B₀ t) := by
      funext t
      exact (congrArg (intrinsicValue G) (hLine t)).trans
        (actual_intrinsic_value_is_invariant_under_the_native_gauge G g (affineLine A B₀ t))
    have hSameIntegral :
        (∫ q, tracePairingDensity ν Fg B q ∂μ) =
          ∫ q, tracePairingDensity ν F B₀ q ∂μ := by
      have hAt : HasDerivAt (fun t : ℝ => intrinsicValue G (affineLine A B₀ t))
          (∫ q, tracePairingDensity ν Fg B q ∂μ) 0 :=
        hFun ▸ (hgA B).2
      exact hAt.unique (hA B₀).2
    have hPoint (q : Complement K) :
        tracePairingDensity ν H B q = tracePairingDensity ν F B₀ q :=
      (congrArg (fun B' : SmoothConnection K => tracePairingDensity ν H B' q) hB).symm.trans
        (tracePairing_adjoint ν g F B₀ q)
    have hH : Integrable (tracePairingDensity ν H B) μ :=
      (hA B₀).1.congr (Filter.Eventually.of_forall fun q => (hPoint q).symm)
    have hHInt : (∫ q, tracePairingDensity ν H B q ∂μ) =
        ∫ q, tracePairingDensity ν F B₀ q ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hPoint)
    have hDiff := funext (tracePairing_difference ν Fg H B)
    change (∫ q, tracePairingDensity ν (directionDifference Fg H) B q ∂μ) = 0
    rw [hDiff, integral_sub (hgA B).1 hH,hSameIntegral,hHInt,sub_self]
  have hZero :=
    @smoothForm_eval_zero_of_compact_tracePairings K ν hν D Set.univ isOpen_univ
      (fun B _ _ => allTests B) p (Set.mem_univ p) u
  change Fg.val p u - H.val p u = 0 at hZero
  exact sub_eq_zero.mp hZero

def ExpectedActualNativeCompactJointGaugeCovariance : Prop :=
  ∀ {K : Representative} (ν : ℕ), (ν : ℝ) ≠ 0 → ∀ (G : IntrinsicGenerator K)
      (A : SmoothConnection K) (g : SmoothGauge K) (R : ℝ), 0 < R → R < 1 →
      (∀ z : ℂ, ‖z‖ ≤ 1 → R ≤ ‖z‖ → G.disk_density.density z = 0) →
      let C : Set (Complement K) :=
        ⋃ i : Fin G.arity, G.tori.q i '' (Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) R)
      IsCompact C ∧ ∃ F Fg : SmoothConnection K,
        (∀ p ∉ C, ∀ u : TangentSpace (𝓡 3) p, F.val p u = 0 ∧ Fg.val p u = 0) ∧
        OriginalNativeJointRateIsItsPhysicalTrace ν G A F ∧
        OriginalNativeJointRateIsItsPhysicalTrace ν G (act g A) Fg ∧
        ∀ (p : Complement K) (u : TangentSpace (𝓡 3) p),
          Fg.val p u = (g.val p : Matrix2) * F.val p u * ((g.val p)⁻¹ : SU2)

/-- Actual same-generator form covariance with both gradient representatives
created by the original compact physical theorem. -/
theorem the_original_compact_joint_physical_gradient_intertwines_the_native_gauge :
    ExpectedActualNativeCompactJointGaugeCovariance := by
  intro K ν hν G A g R hR hR1 hCut C
  obtain ⟨hC,F,hOff,_,_,_,_,hA⟩ :=
    the_original_compact_joint_atom_has_its_actual_smooth_physical_gradient ν hν G A R hR hR1 hCut
  obtain ⟨_,Fg,hOffg,_,_,_,_,hgA⟩ :=
    the_original_compact_joint_atom_has_its_actual_smooth_physical_gradient ν hν G (act g A) R hR hR1 hCut
  exact ⟨hC,F,Fg,fun p hp u => ⟨hOff p hp u,hOffg p hp u⟩,hA,hgA,
    original_native_joint_rate_representatives_intertwine ν hν G A F Fg g hA hgA⟩

end KnotHolonomy.ProofExecution20261113.OriginalNativeFiniteBoundaryCatalogueHasItsActualGaugeCovariantGradient

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeFiniteBoundaryCatalogueHasItsActualGaugeCovariantGradient

open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteTruncationHasItsActualCurveSupport

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

open private scaleConnection
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport

private def nativeConstantScale {K : Representative} (c : ℝ)
    (A : SmoothConnection K) : SmoothConnection K :=
  scaleConnection (fun _ : Complement K => c) contMDiff_const A

private theorem nativeConstantScale_eval {K : Representative} (c : ℝ)
    (A : SmoothConnection K) (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    (nativeConstantScale c A).val p u = c • A.val p u := rfl

/-- A true affine collection with pointwise zero base and fixed real weights,
in the original space of smooth physical connections. -/
def originalWeightedNativeFiniteForm {K : Representative} {n : ℕ}
    (Z : SmoothConnection K) (G : Fin n → SmoothConnection K) (w : Fin n → ℝ) :
    SmoothConnection K :=
  affineConnection (nativeConstantScale 0 Z)
    (fun i => nativeConstantScale (w i) (G i)) (fun _ => 1)

theorem originalWeightedNativeFiniteForm_eval {K : Representative} {n : ℕ}
    (Z : SmoothConnection K) (G : Fin n → SmoothConnection K) (w : Fin n → ℝ)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    (originalWeightedNativeFiniteForm Z G w).val p u =
      ∑ i : Fin n, w i • (G i).val p u := by
  change affineTangentForm (𝓡 3) (nativeConstantScale 0 Z).val
    (fun i => (nativeConstantScale (w i) (G i)).val) (fun _ => (1 : ℝ)) p u = _
  rw [affineTangentForm_apply]
  simp only [nativeConstantScale_eval, zero_smul, one_smul, zero_add]

private theorem nativeConstantScale_tracePair {K : Representative} (ν : ℕ)
    (c : ℝ) (G B : SmoothConnection K) (p : Complement K) :
    tracePairingDensity ν (nativeConstantScale c G) B p =
      c * tracePairingDensity ν G B p := by
  simp only [tracePairingDensity, nativeConstantScale_eval, smul_mul_assoc,
    Matrix.trace_smul, Complex.smul_re, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem originalWeightedNativeFiniteForm_actualTrace {K : Representative} (ν : ℕ) {n : ℕ}
    (Z : SmoothConnection K) (G : Fin n → SmoothConnection K) (w : Fin n → ℝ)
    (B : SmoothConnection K) (p : Complement K) :
    tracePairingDensity ν (originalWeightedNativeFiniteForm Z G w) B p =
      ∑ i : Fin n, w i * tracePairingDensity ν (G i) B p := by
  change tracePairingDensity ν (affineConnection (nativeConstantScale 0 Z)
    (fun i => nativeConstantScale (w i) (G i)) (fun _ => 1)) B p = _
  rw [b2908ExactNativeLinearPairedTraceOfFiniteForm ν _ B _ p]
  simp only [nativeConstantScale_tracePair, zero_mul, zero_add]

theorem originalWeightedNativeFiniteForm_keeps_pointwiseGauge
    {K : Representative} {n : ℕ}
    (Z Zg : SmoothConnection K) (G Gg : Fin n → SmoothConnection K) (w : Fin n → ℝ)
    (g : SmoothGauge K)
    (h : ∀ i p (u : TangentSpace (𝓡 3) p),
      (Gg i).val p u = (g.val p : Matrix2) * (G i).val p u * ((g.val p)⁻¹ : SU2))
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    (originalWeightedNativeFiniteForm Zg Gg w).val p u =
      (g.val p : Matrix2) * (originalWeightedNativeFiniteForm Z G w).val p u *
        ((g.val p)⁻¹ : SU2) := by
  rw [originalWeightedNativeFiniteForm_eval, originalWeightedNativeFiniteForm_eval]
  rw [← matrixAdjoint_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, matrixAdjoint_apply, h i p u]

/-- Finite support is arbitrary; the initial segment is used solely to call
the original B2535 scalar series read and vanishing coefficients are removed. -/
theorem originalFiniteCatalogue_seriesValue_eq_activeSum
    {K : Representative} (P : WeightedFamily K) (pi : Perturbation) (s : Finset ℕ)
    (hpi : ∀ i, i ∉ s → pi i = 0) (D : SmoothConnection K) :
    seriesValue P pi D = ∑ i ∈ s, coefficient P pi i * intrinsicValue (P.generator i) D := by
  classical
  let n : ℕ := s.sup id + 1
  have hs : s ⊆ Finset.range n := by
    intro i hi
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hTail (i : ℕ) (hi : n ≤ i) : pi i = 0 := by
    apply hpi i
    exact fun h => (Nat.not_lt_of_ge hi) (Finset.mem_range.mp (hs h))
  rw [(finiteSeriesAndPairing P n pi hTail).1 D]
  symm
  apply Finset.sum_subset hs
  intro i _ hi
  simp only [coefficient, hpi i hi, zero_div, zero_mul]

end KnotHolonomy.ProofExecution20261113.OriginalNativeFiniteBoundaryCatalogueHasItsActualGaugeCovariantGradient

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeFiniteBoundaryCatalogueHasItsActualGaugeCovariantGradient

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

private theorem finiteTraceRates_assemble
    {X I : Type} [MeasurableSpace X] (μ : Measure X) [DecidableEq I]
    (s : Finset I) (w : I → ℝ) (f : I → ℝ → ℝ) (z : I → X → ℝ)
    (h : ∀ i ∈ s, Integrable (z i) μ ∧
        HasDerivAt (f i) (∫ x, z i x ∂μ) 0) :
    Integrable (fun x => ∑ i ∈ s, w i * z i x) μ ∧
      HasDerivAt (fun t => ∑ i ∈ s, w i * f i t)
        (∫ x, ∑ i ∈ s, w i * z i x ∂μ) 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, integral_zero]
    exact ⟨by simp, hasDerivAt_const (0 : ℝ) (0 : ℝ)⟩
  | @insert i s hi ih =>
    have hh := h i (Finset.mem_insert_self i s)
    have it := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hz : Integrable (fun x => w i * z i x) μ := hh.1.const_mul (w i)
    simp only [Finset.sum_insert hi]
    refine ⟨hz.add it.1, ?_⟩
    rw [integral_add hz it.1, integral_const_mul]
    exact (hh.2.const_mul (w i)).add it.2

/-- Body of the real finite weighted gradient's exact signed first derivative.
The scalar function is the actual native series read, not a substituted
abstract function assumed to have the desired derivative. -/
theorem originalFiniteCatalogue_trueWeightedPhysicalRate
    {K : Representative} (ν : ℕ) {n : ℕ} (P : WeightedFamily K) (pi : Perturbation)
    (index : Fin n → ℕ) (A Z : SmoothConnection K)
    (G : Fin n → SmoothConnection K)
    (hRead : ∀ D : SmoothConnection K,
      seriesValue P pi D = ∑ i : Fin n,
        coefficient P pi (index i) * intrinsicValue (P.generator (index i)) D)
    (hRate : ∀ i : Fin n,
      OriginalNativeJointRateIsItsPhysicalTrace ν (P.generator (index i)) A (G i))
    (B : SmoothConnection K) :
    let F := originalWeightedNativeFiniteForm Z G (fun i => coefficient P pi (index i))
    Integrable (tracePairingDensity ν F B) (patchedConeMeasure K (ν : ℝ)) ∧
      HasDerivAt (fun t : ℝ => seriesValue P pi (affineLine A B t))
        (∫ p, tracePairingDensity ν F B p ∂patchedConeMeasure K (ν : ℝ)) 0 := by
  classical
  let μ := patchedConeMeasure K (ν : ℝ)
  let w : Fin n → ℝ := fun i => coefficient P pi (index i)
  let F := originalWeightedNativeFiniteForm Z G w
  let z := fun i : Fin n => tracePairingDensity ν (G i) B
  let f := fun (i : Fin n) (t : ℝ) =>
    intrinsicValue (P.generator (index i)) (affineLine A B t)
  have h := finiteTraceRates_assemble μ (Finset.univ : Finset (Fin n)) w f z
    (fun i _ => hRate i B)
  have ht : tracePairingDensity ν F B = fun x => ∑ i : Fin n, w i * z i x := by
    funext x
    exact originalWeightedNativeFiniteForm_actualTrace ν Z G w B x
  have hs : (fun t : ℝ => seriesValue P pi (affineLine A B t)) =
      fun t : ℝ => ∑ i : Fin n, w i * f i t := by
    funext t
    exact hRead (affineLine A B t)
  change Integrable (tracePairingDensity ν F B) μ ∧
    HasDerivAt (fun t : ℝ => seriesValue P pi (affineLine A B t))
      (∫ p, tracePairingDensity ν F B p ∂μ) 0
  rw [ht, hs]
  exact h

end KnotHolonomy.ProofExecution20261113.OriginalNativeFiniteBoundaryCatalogueHasItsActualGaugeCovariantGradient

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeFiniteBoundaryCatalogueHasItsActualGaugeCovariantGradient

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

def ExpectedOriginalFiniteNativeBoundaryCatalogueGaugePhysicalGradient : Prop :=
  ∀ {K : Representative} (ν : ℕ), (ν : ℝ) ≠ 0 →
    ∀ (P : WeightedFamily K) (pi : Perturbation) (s : Finset ℕ) (R : ℕ → ℝ),
      (∀ i, i ∉ s → pi i = 0) →
      (∀ i ∈ s, 0 < R i ∧ R i < 1 ∧
        ∀ z : ℂ, ‖z‖ ≤ 1 → R i ≤ ‖z‖ → (P.generator i).disk_density.density z = 0) →
      ∀ (A : SmoothConnection K) (g : SmoothGauge K),
        let C : Set (Complement K) :=
          ⋃ i : ↥s, ⋃ j : Fin (P.generator i.1).arity,
            (P.generator i.1).tori.q j '' (Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) (R i.1))
        IsCompact C ∧
        (∀ D : SmoothConnection K,
          seriesValue P pi D = ∑ i ∈ s, coefficient P pi i * intrinsicValue (P.generator i) D) ∧
        ∃ F Fg : SmoothConnection K,
          (∀ p ∉ C, ∀ u : TangentSpace (𝓡 3) p, F.val p u = 0 ∧ Fg.val p u = 0) ∧
          (∀ B : SmoothConnection K,
            Integrable (tracePairingDensity ν F B) (patchedConeMeasure K (ν : ℝ)) ∧
            HasDerivAt (fun t : ℝ => seriesValue P pi (affineLine A B t))
              (∫ p, tracePairingDensity ν F B p ∂patchedConeMeasure K (ν : ℝ)) 0) ∧
          (∀ B : SmoothConnection K,
            Integrable (tracePairingDensity ν Fg B) (patchedConeMeasure K (ν : ℝ)) ∧
            HasDerivAt (fun t : ℝ => seriesValue P pi (affineLine (act g A) B t))
              (∫ p, tracePairingDensity ν Fg B p ∂patchedConeMeasure K (ν : ℝ)) 0) ∧
          ∀ (p : Complement K) (u : TangentSpace (𝓡 3) p),
            Fg.val p u = (g.val p : Matrix2) * F.val p u * ((g.val p)⁻¹ : SU2)

set_option maxHeartbeats 1800000 in
/-- The actual original finite signed weighted series has its compact smooth
physical gradient and its transformed representative for every same smooth g. -/
theorem the_original_finite_native_catalogue_has_its_actual_gauge_covariant_physical_gradient :
    ExpectedOriginalFiniteNativeBoundaryCatalogueGaugePhysicalGradient := by
  classical
  intro K ν hν P pi s R hpi hR A g C
  let S := ↥s
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let index : Fin (Fintype.card S) → ℕ := fun j => (e j).1
  let w : Fin (Fintype.card S) → ℝ := fun j => coefficient P pi (index j)
  let Ci : S → Set (Complement K) := fun i =>
    ⋃ j : Fin (P.generator i.1).arity, (P.generator i.1).tori.q j ''
      (Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) (R i.1))
  have hAtom (i : S) :=
    the_original_compact_joint_physical_gradient_intertwines_the_native_gauge
      ν hν (P.generator i.1) A g (R i.1) (hR i.1 i.2).1
      (hR i.1 i.2).2.1 (hR i.1 i.2).2.2
  have hCi (i : S) : IsCompact (Ci i) := (hAtom i).1
  have hC : IsCompact C := by
    change IsCompact (⋃ i : S, Ci i)
    exact isCompact_iUnion hCi
  choose F Fg hOff hRate hRateg hCov using fun i : S => (hAtom i).2
  let Fa : SmoothConnection K := originalWeightedNativeFiniteForm A (fun j => F (e j)) w
  let Fag : SmoothConnection K :=
    originalWeightedNativeFiniteForm (act g A) (fun j => Fg (e j)) w
  have hRead (D : SmoothConnection K) :=
    originalFiniteCatalogue_seriesValue_eq_activeSum P pi s hpi D
  have hReadFin (D : SmoothConnection K) :
      seriesValue P pi D =
      ∑ i : Fin (Fintype.card S),
        coefficient P pi (index i) * intrinsicValue (P.generator (index i)) D := by
    rw [hRead]
    let q : ℕ → ℝ := fun i => coefficient P pi i * intrinsicValue (P.generator i) D
    change s.sum q = ∑ i : Fin (Fintype.card S), q (e i).1
    calc
      _ = ∑ i : S, q i.1 := by
        change s.sum q = s.attach.sum (fun i => q i.1)
        symm
        exact Finset.sum_attach s q
      _ = _ := (e.sum_comp (fun i : S => q i.1)).symm
  refine ⟨hC,hRead,Fa,Fag,?_,?_,?_,?_⟩
  · intro p hp u
    have hCiOff (i : S) : p ∉ Ci i := by
      intro hx
      exact hp (Set.mem_iUnion.mpr ⟨i,hx⟩)
    change (originalWeightedNativeFiniteForm A (fun j => F (e j)) w).val p u = 0 ∧
      (originalWeightedNativeFiniteForm (act g A) (fun j => Fg (e j)) w).val p u = 0
    simp only [originalWeightedNativeFiniteForm_eval]
    exact ⟨Finset.sum_eq_zero (fun j _ => by rw [(hOff (e j) p (hCiOff (e j)) u).1,smul_zero]),
      Finset.sum_eq_zero (fun j _ => by rw [(hOff (e j) p (hCiOff (e j)) u).2,smul_zero])⟩
  · intro B
    exact originalFiniteCatalogue_trueWeightedPhysicalRate ν P pi index A A
      (fun j => F (e j)) hReadFin (fun j => hRate (e j)) B
  · intro B
    exact originalFiniteCatalogue_trueWeightedPhysicalRate ν P pi index (act g A) (act g A)
      (fun j => Fg (e j)) hReadFin (fun j => hRateg (e j)) B
  · intro p u
    exact originalWeightedNativeFiniteForm_keeps_pointwiseGauge A (act g A)
      (fun j => F (e j)) (fun j => Fg (e j)) w g (fun j => hCov (e j)) p u

end KnotHolonomy.ProofExecution20261113.OriginalNativeFiniteBoundaryCatalogueHasItsActualGaugeCovariantGradient
