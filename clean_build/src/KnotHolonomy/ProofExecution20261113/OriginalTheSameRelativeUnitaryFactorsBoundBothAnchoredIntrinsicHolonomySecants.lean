import KnotHolonomy.ProofExecution20261113.OriginalRetainedAnchorsHaveTheirUniformPhysicalGradient

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise BigOperators ENNReal NNReal _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113
open OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
open B2825ActualDiskDirectionMassPhysicalL2
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 6000000
open OriginalRetainedAnchorsHaveTheirUniformPhysicalGradient
open OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
open private actual_mul_norm_le_two actual_original_scalar_class_has_global_unitary_tuple_secants from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryGlobalSobolevPerturbationExtension
open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
open private actual_disk_density_abs_bound from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
set_option maxRecDepth 26000
set_option maxHeartbeats 44000000
set_option synthInstance.maxHeartbeats 770000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameRelativeUnitaryFactorsBoundBothAnchoredIntrinsicHolonomySecants

/-- Pointwise estimates for the rectangle with one common right multiplier.
The mixed difference is exactly a product in the given order. -/
private theorem common_factor_rectangle
    (u v r : SU2) (ε Y : ℝ)
    (hu : ‖(u : Matrix2) - (v : Matrix2)‖ ≤ ε)
    (hr : ‖(r : Matrix2) - 1‖ ≤ Y) :
    ‖((u * r : SU2) : Matrix2) - ((v * r : SU2) : Matrix2)‖ ≤ 2 * ε ∧
    ‖((u * r : SU2) : Matrix2) - (u : Matrix2)‖ ≤ 2 * Y ∧
    ‖(((u * r : SU2) : Matrix2) - (u : Matrix2)) -
      (((v * r : SU2) : Matrix2) - (v : Matrix2))‖ ≤ 2 * ε * Y := by
  let A : Matrix2 := u
  let B : Matrix2 := v
  let D : Matrix2 := r
  have hA : ‖A‖ ≤ 1 := actual_su2_norm_le_one u
  have hD : ‖D‖ ≤ 1 := actual_su2_norm_le_one r
  have hε : 0 ≤ ε := (norm_nonneg _).trans hu
  have hAB : 2 * ‖A - B‖ ≤ 2 * ε :=
    mul_le_mul_of_nonneg_left hu (by norm_num)
  have hprod : ‖A * D - B * D‖ ≤ 2 * ε := by
    rw [← sub_mul]
    calc
      _ ≤ 2 * ‖A - B‖ * ‖D‖ := actual_mul_norm_le_two _ _
      _ ≤ 2 * ε * 1 :=
        mul_le_mul hAB hD (norm_nonneg _) (by positivity)
      _ = 2 * ε := mul_one _
  have hstep : ‖A * D - A‖ ≤ 2 * Y := by
    have heq : A * D - A = A * (D - 1) := by
      rw [mul_sub, mul_one]
    rw [heq]
    calc
      _ ≤ 2 * ‖A‖ * ‖D - 1‖ := actual_mul_norm_le_two _ _
      _ ≤ 2 * 1 * Y :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num))
          hr (norm_nonneg _) (by norm_num)
      _ = 2 * Y := by rw [mul_one]
  have hrect : ‖(A * D - A) - (B * D - B)‖ ≤ 2 * ε * Y := by
    have heq : (A * D - A) - (B * D - B) = (A - B) * (D - 1) := by
      rw [sub_mul, mul_sub, mul_sub, mul_one, mul_one]
    rw [heq]
    exact (actual_mul_norm_le_two (A - B) (D - 1)).trans
      (mul_le_mul hAB hr (norm_nonneg _) (by positivity))
  exact ⟨hprod, hstep, hrect⟩

/-- Apply the ambient estimate only after returning the four corners
to the original unitary locus. -/
private theorem common_factor_class_bound
    (K : Representative) (g : IntrinsicGenerator K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (ε Y : ℝ), 0 ≤ ε → 0 ≤ Y →
      ∀ U U₀ R : Fin g.arity → SU2,
        (∀ i, ‖(U i : Matrix2) - (U₀ i : Matrix2)‖ ≤ ε) →
        (∀ i, ‖(R i : Matrix2) - 1‖ ≤ Y) →
        let f := g.class_function.scalar
        |(f (fun i => U i * R i) - f U) -
          (f (fun i => U₀ i * R i) - f U₀)| ≤ c * ε * Y := by
  obtain ⟨F, _, _, hF, -⟩ :=
    the_same_original_boundary_intrinsic_generator_has_its_actual_ambient_class_derivative K g
  obtain ⟨c, hc, hMix⟩ := ambientMixed F
  refine ⟨c, hc, ?_⟩
  intro ε Y hε hY U U₀ R hU hR
  let E (T : Fin g.arity → SU2) := fun i => (T i : Matrix2)
  let V := fun i => U i * R i
  let V₀ := fun i => U₀ i * R i
  have hnorm (T : Fin g.arity → SU2) : ‖E T‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
      actual_su2_norm_le_one (T i)
  have hpoint (i : Fin g.arity) :=
    common_factor_rectangle (U i) (U₀ i) (R i) ε Y (hU i) (hR i)
  have hbase : ‖E U - E U₀‖ ≤ 4 * ε := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 4 * ε)).2
    intro i
    exact (hU i).trans (by linarith only [hε])
  have hend : ‖E V - E V₀‖ ≤ 4 * ε := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 4 * ε)).2
    intro i
    exact (hpoint i).1.trans
      (mul_le_mul_of_nonneg_right (by norm_num) hε)
  have hstep : ‖E V - E U‖ ≤ 4 * Y := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 4 * Y)).2
    intro i
    exact (hpoint i).2.1.trans
      (mul_le_mul_of_nonneg_right (by norm_num) hY)
  have hrect : ‖(E V - E U) - (E V₀ - E U₀)‖ ≤ 48 * ε * Y := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 48 * ε * Y)).2
    intro i
    have hscale : 2 * ε ≤ 48 * ε :=
      mul_le_mul_of_nonneg_right (by norm_num) hε
    exact (hpoint i).2.2.trans (mul_le_mul_of_nonneg_right hscale hY)
  have hval := hMix (E U) (E V) (E U₀) (E V₀)
    (hnorm U) (hnorm V) (hnorm U₀) (hnorm V₀)
    ε Y hε hY hbase hend hstep hrect
  have he (T : Fin g.arity → SU2) :
      F.scalar (E T) = g.class_function.scalar T := hF T
  rw [he V, he U, he V₀, he U₀] at hval
  exact hval

/-- At the second basepoint only, replace the auxiliary endpoint by
the endpoint defined using its own relative unitary. -/
private theorem factor_replacement_bound
    (K : Representative) (g : IntrinsicGenerator K) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ (ε Y : ℝ), 0 ≤ ε → 0 ≤ Y →
      ∀ U₀ R R₀ : Fin g.arity → SU2,
        (∀ i, ‖(R i : Matrix2) - (R₀ i : Matrix2)‖ ≤ ε * Y) →
        let f := g.class_function.scalar
        |f (fun i => U₀ i * R i) - f (fun i => U₀ i * R₀ i)| ≤
          2 * q * ε * Y := by
  obtain ⟨q, hq, hsec⟩ :=
    actual_original_scalar_class_has_global_unitary_tuple_secants K g
  refine ⟨q, hq, ?_⟩
  intro ε Y hε hY U₀ R R₀ hR
  let S := fun i => U₀ i * R i
  let T := fun i => U₀ i * R₀ i
  let E (P : Fin g.arity → SU2) := fun i => (P i : Matrix2)
  have hdist : ‖E S - E T‖ ≤ 2 * (ε * Y) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * (ε * Y))).2
    intro i
    let A : Matrix2 := U₀ i
    let B : Matrix2 := R i
    let D : Matrix2 := R₀ i
    change ‖A * B - A * D‖ ≤ 2 * (ε * Y)
    rw [← mul_sub]
    have hA : 2 * ‖A‖ ≤ 2 * 1 :=
      mul_le_mul_of_nonneg_left (actual_su2_norm_le_one (U₀ i)) (by norm_num)
    calc
      _ ≤ 2 * ‖A‖ * ‖B - D‖ := actual_mul_norm_le_two _ _
      _ ≤ 2 * 1 * (ε * Y) :=
        mul_le_mul hA (hR i) (norm_nonneg _) (by norm_num)
      _ = 2 * (ε * Y) := by rw [mul_one]
  calc
    |g.class_function.scalar S - g.class_function.scalar T|
        ≤ q * ‖E S - E T‖ := hsec T S
    _ ≤ q * (2 * (ε * Y)) := mul_le_mul_of_nonneg_left hdist hq
    _ = 2 * q * ε * Y := by ring

/-- The intermediate endpoint cancels before taking absolute values.
No sign hypothesis on either increment is required. -/
private theorem two_factor_class_bound
    (K : Representative) (g : IntrinsicGenerator K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε Y : ℝ), 0 ≤ ε → 0 ≤ Y →
      ∀ U U₀ R R₀ : Fin g.arity → SU2,
        (∀ i, ‖(U i : Matrix2) - (U₀ i : Matrix2)‖ ≤ ε) →
        (∀ i, ‖(R i : Matrix2) - 1‖ ≤ Y) →
        (∀ i, ‖(R i : Matrix2) - (R₀ i : Matrix2)‖ ≤ ε * Y) →
        let f := g.class_function.scalar
        |(f (fun i => U i * R i) - f U) -
          (f (fun i => U₀ i * R₀ i) - f U₀)| ≤ C * ε * Y := by
  obtain ⟨c, hc, hm⟩ := common_factor_class_bound K g
  obtain ⟨q, hq, hs⟩ := factor_replacement_bound K g
  refine ⟨c + 2 * q, by positivity, ?_⟩
  intro ε Y hε hY U U₀ R R₀ hU hR hRR
  let f := g.class_function.scalar
  let V := fun i => U i * R i
  let V₀ := fun i => U₀ i * R₀ i
  let T := fun i => U₀ i * R i
  have hcommon : |(f V - f U) - (f T - f U₀)| ≤ c * ε * Y :=
    hm ε Y hε hY U U₀ R hU hR
  have hreplace : |f T - f V₀| ≤ 2 * q * ε * Y :=
    hs ε Y hε hY U₀ R R₀ hRR
  have hsplit :
      (f V - f U) - (f V₀ - f U₀) =
        ((f V - f U) - (f T - f U₀)) + (f T - f V₀) := by
    abel
  change |(f V - f U) - (f V₀ - f U₀)| ≤ _
  rw [hsplit]
  exact (abs_add_le _ _).trans
    ((add_le_add hcommon hreplace).trans_eq (by ring))

/-- A single diagonal action transports both ends of one secant. -/
private theorem recover_conjugated_secant
    (K : Representative) (g : IntrinsicGenerator K)
    (a : SU2) (H J : Fin g.arity → SU2) :
    let U := fun i => a * H i * a⁻¹
    let R := fun i => (U i)⁻¹ * (a * J i * a⁻¹)
    let f := g.class_function.scalar
    f (fun i => U i * R i) - f U = f J - f H := by
  intro U R f
  have hend : (fun i => U i * R i) = (fun i => a * J i * a⁻¹) := by
    funext i
    exact mul_inv_cancel_left (U i) (a * J i * a⁻¹)
  have hstart : f U = f H := g.class_function.invariant a H
  have hfinish : f (fun i => a * J i * a⁻¹) = f J :=
    g.class_function.invariant a J
  rw [hend, hfinish, hstart]

theorem common_right_increments_and_aligned_base_values_control_the_original_signed_disk_secants :
  ∀ (K : Representative) (g : IntrinsicGenerator K),
    let moved := fun (a : SU2) (H : Fin g.arity → SU2) i => a * H i * a⁻¹
    let diff := fun (U V : Fin g.arity → SU2) i => (U i)⁻¹ * V i
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      ∀ (ε Y : ℝ), 0 ≤ ε → 0 ≤ Y →
        ∀ (a b : SU2) (H J H₀ J₀ : Fin g.arity → SU2),
          let U := moved a H
          let U₀ := moved b H₀
          let R := diff U (moved a J)
          let R₀ := diff U₀ (moved b J₀)
          (∀ i, ‖(U i : Matrix2) - (U₀ i : Matrix2)‖ ≤ ε) →
          (∀ i, ‖(R i : Matrix2) - 1‖ ≤ Y) →
          (∀ i, ‖(R i : Matrix2) - (R₀ i : Matrix2)‖ ≤ ε * Y) →
          let f := g.class_function.scalar
          |g.disk_density.density z * ((f J - f H) - (f J₀ - f H₀))| ≤ C * ε * Y := by
  intro K g moved diff
  obtain ⟨C, hC, hclass⟩ := two_factor_class_bound K g
  obtain ⟨d, hd, hdisk⟩ := actual_disk_density_abs_bound K g
  refine ⟨d * C, mul_nonneg hd hC, ?_⟩
  intro z hz ε Y hε hY a b H J H₀ J₀ U U₀ R R₀ hU hR hRR f
  have ha : f (fun i => U i * R i) - f U = f J - f H :=
    recover_conjugated_secant K g a H J
  have hb : f (fun i => U₀ i * R₀ i) - f U₀ = f J₀ - f H₀ :=
    recover_conjugated_secant K g b H₀ J₀
  have hraw :
      |(f (fun i => U i * R i) - f U) -
        (f (fun i => U₀ i * R₀ i) - f U₀)| ≤ C * ε * Y :=
    hclass ε Y hε hY U U₀ R R₀ hU hR hRR
  rw [ha, hb] at hraw
  rw [abs_mul]
  calc
    _ ≤ d * (C * ε * Y) := mul_le_mul (hdisk z hz) hraw (abs_nonneg _) hd
    _ = d * C * ε * Y := by ring

end KnotHolonomy.ProofExecution20261113.OriginalTheSameRelativeUnitaryFactorsBoundBothAnchoredIntrinsicHolonomySecants
