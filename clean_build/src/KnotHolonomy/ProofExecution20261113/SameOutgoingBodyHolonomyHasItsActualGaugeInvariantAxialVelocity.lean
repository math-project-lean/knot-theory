import Lean
import Lean.Util.CollectAxioms
import KnotHolonomy.Dots.Development.HolonomyPerturbation.FirstVariation
import KnotHolonomy.Dots.Development.HolonomyPerturbation.CurveGauge
import KnotHolonomy.Dots.Development.HolonomyPerturbation.SmoothVariation
import KnotHolonomy.FullContracts20261013.FloerPerturbations
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedFirstVariation
import KnotHolonomy.ProofExecution20261113.OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization
import KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution
import KnotHolonomy.ProofExecution20261113.OriginalBodyHolonomyAxialPhysicalRows
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualContinuousWeakPairing

noncomputable section
open Set Filter Function Bundle MeasureTheory Manifold Matrix unitInterval
open scoped _root_.Topology ENNReal BigOperators Matrix Matrix.Norms.Elementwise ContDiff Manifold InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.FloerPerturbations KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis DiagonalCutoff
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyEndHasItsActualStrongL2Trace
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyCutCompletesInItsTrueZeroOrder
open KnotHolonomy.ProofExecution20261113.SameOriginalBodyCoreSuppliesItsActualAxialL2Trace
open KnotHolonomy.ProofExecution20261113.SameOriginalBodyTraceSatisfiesItsActualMixedCartanEvolution
open KnotHolonomy.Family.KnotComplement
open FloerGeometricContracts FloerCriticalContracts BoundaryOrbifoldSobolev


section GaugeFrozenB2798

open Set Filter Topology Function unitInterval
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013.FloerPerturbations

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open private rowEnergy rowEnergy_smooth rowMatrix rowUnit rowUnit_coe_formula rowUnit_unit normalizedRow_smoothAt from
  KnotHolonomy.ProofExecution20261113.OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization

/-- Equality of actual coefficient jets in the native sup-norm carrier, not just
pointwise convergence, gives one common derivative by the original Volterra first formula. -/
theorem same_native_holonomy_first_variation_of_equal_time_path_jets
    (A B : ℝ → MatrixTimePath)
    (ha : ∀ x t, A x t ∈ su2) (hb : ∀ x t, B x t ∈ su2)
    (d : MatrixTimePath) (h₀ : A 0 = B 0)
    (hA : HasDerivAt A d 0) (hB : HasDerivAt B d 0) :
    ∃ D : Matrix2,
      HasDerivAt (fun s => (nonflatMatrixHolonomy (A s) (ha s) : Matrix2)) D 0 ∧
      HasDerivAt (fun s => (nonflatMatrixHolonomy (B s) (hb s) : Matrix2)) D 0 := by
  obtain ⟨n, hn, hs⟩ := exists_holonomy_subdivision (matrixMultiplicationPath (A 0))
  have he : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [ne_of_gt hn]
  have hd := nonflatMatrixHolonomy_hasFDerivAt A ha hA.hasFDerivAt (one_div_pos.mpr hn) hs n he
  have hsmall : |1 / (n : ℝ)| * ‖matrixMultiplicationPath (B 0)‖ < 1 := h₀ ▸ hs
  have hd' :=
    nonflatMatrixHolonomy_hasFDerivAt B hb hB.hasFDerivAt (one_div_pos.mpr hn) hsmall n he
  refine ⟨_, hd.hasDerivAt, ?_⟩
  simpa only [← h₀] using hd'.hasDerivAt

/-- Derivative of an actual common basepoint gauge orbit of the full tuple.
The ambient scalar extension is used only for its smooth derivative, and its
invariance is used only on genuine SU2 tuples. -/
theorem shared_base_actual_diagonal_gauge_has_endpoint_commutator_and_zero_class_speed
    {r : ℕ} (U : Fin r → SU2) (f : AmbientClassFunction r)
    (g : ℝ → SU2) (h₀ : g 0 = 1) (X : Matrix2)
    (hg : HasDerivAt (fun s => (g s : Matrix2)) (-X) 0)
    (hgi : HasDerivAt (fun s => (((g s)⁻¹ : SU2) : Matrix2)) X 0) :
    let C (s : ℝ) (i : Fin r) : Matrix2 := ((g s * U i * (g s)⁻¹ : SU2) : Matrix2)
    let Z (i : Fin r) : Matrix2 := (U i : Matrix2) * X - X * (U i : Matrix2)
    HasDerivAt C Z 0 ∧
      fderiv ℝ f.scalar (fun i => (U i : Matrix2)) Z = 0 := by
  classical
  let C (s : ℝ) (i : Fin r) : Matrix2 := ((g s * U i * (g s)⁻¹ : SU2) : Matrix2)
  let Z (i : Fin r) : Matrix2 := (U i : Matrix2) * X - X * (U i : Matrix2)
  have hC0 : C 0 = (fun i => (U i : Matrix2)) := by
    funext i
    simp [C,h₀]
  have hC : HasDerivAt C Z 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    have hi : HasDerivAt (fun _ : ℝ => (U i : Matrix2)) 0 0 := hasDerivAt_const _ _
    have hh := matrix_hasDerivAt_mul (matrix_hasDerivAt_mul hg hi) hgi
    change HasDerivAt
      (fun s => (g s : Matrix2) * (U i : Matrix2) * (((g s)⁻¹ : SU2) : Matrix2)) (Z i) 0
    refine hh.congr_deriv ?_
    simp [Z,h₀,sub_eq_add_neg,add_comm]
  refine ⟨hC,?_⟩
  have hf : DifferentiableAt ℝ f.scalar (C 0) :=
    (f.smooth.differentiable (by simp)) (C 0)
  have hDerivative := hf.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hC
  have hz : HasDerivAt (fun s => f.scalar (C s)) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) (f.scalar (fun i => (U i : Matrix2)))).congr_of_eventuallyEq
    exact Eventually.of_forall fun s => f.diagonal_invariant (g s) U
  simpa only [hC0] using hDerivative.unique hz

private def normalizedActualAxialGauge (s : ℝ) (x : SU2HilbertTrace.HilbertSU2) : SU2 :=
  rowUnit ((1 : Matrix2) - s • SU2HilbertTrace.toMatrix x)

private def axialSquaredCoordinateRadius (x : SU2HilbertTrace.HilbertSU2) : ℝ :=
  x.fst ^ 2 + Complex.normSq x.snd

private theorem rowEnergy_neck_axial_germ (s : ℝ) (x : SU2HilbertTrace.HilbertSU2) :
    rowEnergy ((1 : Matrix2) - s • SU2HilbertTrace.toMatrix x) =
      1 + s ^ 2 * axialSquaredCoordinateRadius x := by
  simp [rowEnergy, Matrix.one_apply, SU2HilbertTrace.toMatrix_apply, coordinateMatrix,
    axialSquaredCoordinateRadius, Complex.normSq_apply, Complex.real_smul,
    Complex.mul_re, Complex.mul_im]
  <;> ring

private theorem recover_axial_matrix_from_original_quaternion_row (s : ℝ)
    (x : SU2HilbertTrace.HilbertSU2) :
    rowMatrix ((1 : Matrix2) - s • SU2HilbertTrace.toMatrix x) =
      (1 : Matrix2) - s • SU2HilbertTrace.toMatrix x := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [rowMatrix, Matrix.one_apply, SU2HilbertTrace.toMatrix_apply, coordinateMatrix,
      Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring

theorem actual_body_axial_gauge_uses_the_original_row_normalization (s : ℝ)
    (x : SU2HilbertTrace.HilbertSU2) :
    (normalizedActualAxialGauge s x : Matrix2) =
      (Real.sqrt (1 + s ^ 2 * axialSquaredCoordinateRadius x))⁻¹ •
        ((1 : Matrix2) - s • SU2HilbertTrace.toMatrix x) := by
  have hc : 0 ≤ axialSquaredCoordinateRadius x :=
    add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  have he : 0 < rowEnergy ((1 : Matrix2) - s • SU2HilbertTrace.toMatrix x) := by
    rw [rowEnergy_neck_axial_germ]
    positivity
  rw [normalizedActualAxialGauge,rowUnit_coe_formula _ he,rowEnergy_neck_axial_germ,
    recover_axial_matrix_from_original_quaternion_row]

theorem actual_body_axial_gauge_is_one_at_zero (x : SU2HilbertTrace.HilbertSU2) :
    normalizedActualAxialGauge 0 x = 1 := by
  apply Subtype.ext
  simpa [normalizedActualAxialGauge] using congrArg (fun z : SU2 => (z : Matrix2)) (rowUnit_unit 1)

theorem actual_body_axial_gauge_has_its_original_negative_generator
    (x : SU2HilbertTrace.HilbertSU2) :
    HasDerivAt (fun s => (normalizedActualAxialGauge s x : Matrix2))
      (- SU2HilbertTrace.toMatrix x) 0 := by
  let c := axialSquaredCoordinateRadius x
  have hq : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * c) 0 0 := by
    simpa [c] using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const c).const_add 1
  have hs : HasDerivAt (fun s : ℝ => Real.sqrt (1 + s ^ 2 * c)) 0 0 := by
    simpa only [zero_div] using hq.sqrt (by simp)
  have hsi : HasDerivAt (fun s : ℝ => (Real.sqrt (1 + s ^ 2 * c))⁻¹) 0 0 := by
    have hi := hs.inv (by simp)
    convert hi using 1 <;> simp
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  let X := SU2HilbertTrace.toMatrix x i j
  have hm : HasDerivAt (fun s : ℝ => (1 : Matrix2) i j - s • X) (-X) 0 := by
    simpa only [zero_sub,one_smul] using
      (hasDerivAt_const (0 : ℝ) ((1 : Matrix2) i j)).fun_sub ((hasDerivAt_id' (0 : ℝ)).smul_const X)
  have h := hsi.smul hm
  have heq : (fun s => (normalizedActualAxialGauge s x : Matrix2) i j) =
      fun s => (Real.sqrt (1 + s ^ 2 * c))⁻¹ • ((1 : Matrix2) i j - s • X) := by
    funext s
    rw [actual_body_axial_gauge_uses_the_original_row_normalization]
    rfl
  rw [heq]
  change HasDerivAt
    ((fun s : ℝ => (Real.sqrt (1 + s ^ 2 * c))⁻¹) •
      (fun s : ℝ => (1 : Matrix2) i j - s • X)) (-X) 0
  simpa only [zero_smul, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero,
    Real.sqrt_one, inv_one, one_smul, zero_add] using h

/-- The same compensating positive-end gauge germ, smooth jointly in its
parameter and in the actual Hilbert color; no gauge is imposed on the connection. -/
theorem actual_body_axial_gauge_is_jointly_smooth_in_its_native_parameter_and_color :
    ContDiff ℝ ∞ (fun p : ℝ × SU2HilbertTrace.HilbertSU2 =>
      (normalizedActualAxialGauge p.1 p.2 : Matrix2)) := by
  let F : ℝ × SU2HilbertTrace.HilbertSU2 → Matrix2 :=
    fun p => (1 : Matrix2) - p.1 • SU2HilbertTrace.toMatrix p.2
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_const.sub
    exact contDiff_fst.smul (SU2HilbertTrace.toMatrix.contDiff.comp contDiff_snd)
  have hE := rowEnergy_smooth.comp hF
  have hp (p : ℝ × SU2HilbertTrace.HilbertSU2) : 0 < rowEnergy (F p) := by
    change 0 < rowEnergy ((1 : Matrix2) - p.1 • SU2HilbertTrace.toMatrix p.2)
    have hNN : 0 ≤ axialSquaredCoordinateRadius p.2 :=
      add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
    rw [rowEnergy_neck_axial_germ]
    positivity
  have hFormula : (fun p : ℝ × SU2HilbertTrace.HilbertSU2 =>
      (normalizedActualAxialGauge p.1 p.2 : Matrix2)) =
      (fun p => (Real.sqrt (rowEnergy (F p)))⁻¹ • F p) := by
    funext p
    change (rowUnit (F p) : Matrix2) = _
    rw [rowUnit_coe_formula _ (hp p)]
    change _ • rowMatrix ((1 : Matrix2) - p.1 • SU2HilbertTrace.toMatrix p.2) = _
    rw [recover_axial_matrix_from_original_quaternion_row]
  rw [hFormula]
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hs := hE.contDiffAt.sqrt (hp x).ne'
  exact (hs.inv (Real.sqrt_pos.mpr (hp x)).ne').smul hF.contDiffAt

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity


namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

open Set Filter Topology

/-- A joint continuous physical coefficient jet on one compact local cylinder
gives the genuine sup-norm coefficient derivative. This applies on the original
unit-interval path space without assuming that pointwise derivatives can be interchanged with a supremum. -/
theorem actual_joint_compact_coefficient_rows_give_the_native_path_derivative
    {Y E : Type*} [MetricSpace Y] [CompactSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F D : ℝ → C(Y,E)) (T η : ℝ) (hη : 0 < η)
    (hJoint : ContinuousOn (fun p : ℝ × Y => D p.1 p.2)
      (Icc (T-η) (T+η) ×ˢ (univ : Set Y)))
    (hD : ∀ u ∈ Icc (T-η) (T+η), ∀ y, HasDerivAt (fun s => F s y) (D u y) u) :
    HasDerivAt F (D T) T := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let W := Icc (T-η) (T+η)
  have hWT : T ∈ W := ⟨by linarith, by linarith⟩
  have hCompact : IsCompact (W ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨δ,hδ,hClose⟩ := Metric.uniformContinuousOn_iff.mp
    (hCompact.uniformContinuousOn_of_continuous hJoint) ε hε
  let ρ := min η (δ/2)
  have hρ : 0 < ρ := lt_min hη (half_pos hδ)
  filter_upwards [Metric.ball_mem_nhds T hρ] with U hU
  have hUd : |U-T| < ρ := by simpa only [Metric.mem_ball,Real.dist_eq] using hU
  let I' := Icc (T-ρ) (T+ρ)
  have hUI : U∈I' := by
    obtain ⟨h1,h2⟩ := abs_lt.mp hUd
    exact ⟨by linarith,by linarith⟩
  have hTI : T∈I' := ⟨by linarith,by linarith⟩
  have hSubI : I' ⊆ W := by
    intro u hu
    have hh : ρ ≤ η := min_le_left _ _
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg (U-T)))).mpr
  intro y
  change ‖F U y - F T y - (U-T) • D T y‖ ≤ ε * ‖U-T‖
  let e := fun u => F u y - F T y - (u-T) • D T y
  have hE (u : ℝ) (hu : u∈I') : HasDerivAt e (D u y-D T y) u := by
    have hlin : HasDerivAt (fun v : ℝ => v-T) 1 u := by
      simpa only [sub_zero] using (hasDerivAt_id' u).fun_sub (hasDerivAt_const u T)
    have ht : HasDerivAt (fun v : ℝ => (v-T) • D T y) (D T y) u := by
      simpa only [one_smul] using hlin.smul_const (D T y)
    simpa only [e,sub_zero] using
      ((hD u (hSubI hu) y).fun_sub (hasDerivAt_const u (F T y))).fun_sub ht
  have hdb (u : ℝ) (hu : u∈I') : ‖deriv e u‖ ≤ ε := by
    rw [(hE u hu).deriv]
    have huρ : |u-T| ≤ ρ := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have hh : dist (u,y) (T,y) < δ := by
      rw [dist_prod_same_right,Real.dist_eq]
      exact huρ.trans_lt ((min_le_right η (δ/2)).trans_lt (half_lt_self hδ))
    have hSmall := hClose (u,y) ⟨hSubI hu,mem_univ _⟩ (T,y) ⟨hWT,mem_univ _⟩ hh
    exact le_of_lt (by simpa only [dist_eq_norm] using hSmall)
  have hmv := (convex_Icc (T-ρ) (T+ρ)).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hE u hu).differentiableAt) hdb hTI hUI
  simpa only [e,sub_self,zero_smul,sub_zero] using hmv

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity


namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

private theorem actual_body_axial_gauge_inverse_is_opposite_native_parameter
    (t : ℝ) (x : SU2HilbertTrace.HilbertSU2) :
    (normalizedActualAxialGauge t x)⁻¹ = normalizedActualAxialGauge (-t) x := by
  apply Subtype.ext
  change (normalizedActualAxialGauge t x : Matrix2)ᴴ = _
  have hskew : (SU2HilbertTrace.toMatrix x)ᴴ = -SU2HilbertTrace.toMatrix x := by
    simpa only [SU2HilbertTrace.toActual_coe] using (SU2HilbertTrace.toActual x).property.1
  rw [actual_body_axial_gauge_uses_the_original_row_normalization,
    actual_body_axial_gauge_uses_the_original_row_normalization]
  have hsq : (-t) ^ 2 = t ^ 2 := by ring
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub]
  rw [Matrix.conjTranspose_smul, hskew]
  simp [hsq,neg_smul,smul_neg,sub_neg_eq_add]

/-- Inverse of the very same genuine shared-endpoint gauge, not an independently chosen
infinitesimal element. Its generator has the opposite sign. -/
theorem actual_body_axial_gauge_inverse_has_its_original_positive_generator
    (x : SU2HilbertTrace.HilbertSU2) :
    HasDerivAt (fun t => (((normalizedActualAxialGauge t x)⁻¹ : SU2) : Matrix2))
      (SU2HilbertTrace.toMatrix x) 0 := by
  have hN : HasDerivAt (fun t : ℝ => -t) (-1) 0 := by
    have hbase := (hasDerivAt_id' (0 : ℝ)).neg
    convert hbase using 1
  have hG : HasDerivAt (fun t => (normalizedActualAxialGauge t x : Matrix2))
      (-SU2HilbertTrace.toMatrix x) (-(0 : ℝ)) := by
    simpa only [neg_zero] using actual_body_axial_gauge_has_its_original_negative_generator x
  have hc := hG.scomp (0 : ℝ) hN
  simpa only [Function.comp_def, neg_smul, one_smul,neg_neg,
    actual_body_axial_gauge_inverse_is_opposite_native_parameter] using hc

/-- Actual shared-base correction for the original smooth ambient class function,
with the specific simultaneous SU2 orbit produced from the original axial color. -/
theorem same_actual_axial_color_gives_one_common_diagonal_commutator
    {r : ℕ} (U : Fin r → SU2) (f : AmbientClassFunction r)
    (x : SU2HilbertTrace.HilbertSU2) :
    let X := SU2HilbertTrace.toMatrix x
    let C (t : ℝ) (i : Fin r) : Matrix2 :=
      ((normalizedActualAxialGauge t x * U i * (normalizedActualAxialGauge t x)⁻¹ : SU2) : Matrix2)
    let Z (i : Fin r) : Matrix2 := (U i : Matrix2) * X - X * (U i : Matrix2)
    HasDerivAt C Z 0 ∧ fderiv ℝ f.scalar (fun i => (U i : Matrix2)) Z = 0 := by
  exact shared_base_actual_diagonal_gauge_has_endpoint_commutator_and_zero_class_speed
    U f (fun s => normalizedActualAxialGauge s x) (actual_body_axial_gauge_is_one_at_zero x)
    (SU2HilbertTrace.toMatrix x) (actual_body_axial_gauge_has_its_original_negative_generator x)
    (actual_body_axial_gauge_inverse_has_its_original_positive_generator x)

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity
open Lean in
run_cmd do
  let std := #[``Classical.choice,``propext,``Quot.sound]
  let names := #[``same_native_holonomy_first_variation_of_equal_time_path_jets,
    ``shared_base_actual_diagonal_gauge_has_endpoint_commutator_and_zero_class_speed,
    ``actual_body_axial_gauge_has_its_original_negative_generator,
    ``actual_body_axial_gauge_is_jointly_smooth_in_its_native_parameter_and_color,
    ``actual_joint_compact_coefficient_rows_give_the_native_path_derivative,
    ``same_actual_axial_color_gives_one_common_diagonal_commutator]
  for n in names do
    let some c := (← getEnv).find? n | throwError "B2798 draft original analytic declaration absent"
    let some e := c.value? (allowOpaque := true) | throwError "B2798 native analytic kernel term absent"
    let ax ← collectAxioms n
    unless !c.type.hasSorry && !e.hasSorry && !e.hasMVar && ax.all std.contains do
      throwError m!"B2798 native auxiliary proof not closed: {n}"
    logInfo m!"B2798_CANDIDATE_NATIVE_COEFFICIENT_GAUGE_STD3 {n}"
end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity


namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

private def actualAxialGaugeScale (ε c : ℝ) : ℝ :=
  (Real.sqrt (1 + ε ^ 2 * c))⁻¹

private def actualAxialGaugeScaleSpatialRow (ε c c' : ℝ) : ℝ :=
  -(ε ^ 2 * c' / (2 * Real.sqrt (1 + ε ^ 2 * c))) /
    (Real.sqrt (1 + ε ^ 2 * c)) ^ 2

private theorem actualAxialGaugeScale_at_zero (c : ℝ) : actualAxialGaugeScale 0 c = 1 := by
  simp [actualAxialGaugeScale]

private theorem actualAxialGaugeScaleSpatialRow_at_zero (c c' : ℝ) :
    actualAxialGaugeScaleSpatialRow 0 c c' = 0 := by
  simp [actualAxialGaugeScaleSpatialRow]

private theorem actualAxialGaugeScale_parameter_derivative_at_zero (c : ℝ) :
    HasDerivAt (fun s => actualAxialGaugeScale s c) 0 0 := by
  have hq : HasDerivAt (fun s : ℝ => 1 + s ^ 2 * c) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const c).const_add 1
  have hs : HasDerivAt (fun s : ℝ => Real.sqrt (1 + s ^ 2 * c)) 0 0 := by
    simpa only [zero_div] using hq.sqrt (by simp)
  have hsi := hs.inv (by simp)
  convert hsi using 1 <;> simp [actualAxialGaugeScale] <;> rfl

/-- The same normalized SU2 row, differentiated in the loop variable at fixed
gauge parameter. Applies to the actual squared axial coordinate norm from the core. -/
private theorem actualAxialGaugeScale_spatial_derivative
    (c : ℝ → ℝ) (r c' ε : ℝ) (hc : HasDerivAt c c' r) (hc₀ : 0 ≤ c r) :
    HasDerivAt (fun s => actualAxialGaugeScale ε (c s))
      (actualAxialGaugeScaleSpatialRow ε (c r) c') r := by
  have hq : HasDerivAt (fun s => 1 + ε ^ 2 * c s) (ε ^ 2 * c') r :=
    (hc.const_mul (ε ^ 2)).const_add 1
  have hp : 0 < 1 + ε ^ 2 * c r := by positivity
  have hs := hq.sqrt hp.ne'
  have hsi := hs.inv (Real.sqrt_pos.mpr hp).ne'
  convert hsi using 1 <;> simp [actualAxialGaugeScale,actualAxialGaugeScaleSpatialRow] <;> rfl

/-- The normalization-only spatial coefficient is O(ε²) at identity. Thus
its first ε-derivative really vanishes; the remaining term is the true τ_s. -/
private theorem actualAxialGaugeScaleSpatialRow_parameter_derivative_at_zero (c c' : ℝ) :
    HasDerivAt (fun ε => actualAxialGaugeScaleSpatialRow ε c c') 0 0 := by
  let q (ε : ℝ) := Real.sqrt (1 + ε ^ 2 * c)
  have hq : DifferentiableAt ℝ q 0 := by
    have hpos : 0 < 1 + (0 : ℝ)^2 * c := by simp
    have hu : ContDiffAt ℝ ∞ (fun ε : ℝ => 1 + ε ^ 2 * c) 0 :=
      contDiffAt_const.add ((contDiffAt_id.pow 2).mul contDiffAt_const)
    exact (hu.sqrt hpos.ne').differentiableAt (by simp)
  let v (ε : ℝ) := -(c' / (2 * q ε)) / (q ε)^2
  have hv : DifferentiableAt ℝ v 0 := by
    have h1 : q 0 = 1 := by simp [q]
    have hC2 : DifferentiableAt ℝ (fun _ : ℝ => (2 : ℝ)) 0 := differentiableAt_const (2 : ℝ)
    have h2 : DifferentiableAt ℝ (fun ε => 2 * q ε) 0 := hC2.mul hq
    have hc' : DifferentiableAt ℝ (fun _ : ℝ => c') 0 := differentiableAt_const c'
    exact ((hc'.div h2 (by simp [h1])).neg).div (hq.pow 2) (by simp [h1])
  have h := ((hasDerivAt_id' (0 : ℝ)).pow 2).mul hv.hasDerivAt
  have heq : (fun ε => actualAxialGaugeScaleSpatialRow ε c c') = fun ε => ε^2 * v ε := by
    funext ε
    unfold actualAxialGaugeScaleSpatialRow
    dsimp only [v,q]
    simp only [div_eq_mul_inv]
    ring
  rw [heq]
  convert h using 1 <;> simp

private def exactActualAxialGaugeLoopDerivative
    (ε : ℝ) (x x' : SU2HilbertTrace.HilbertSU2) (radius' : ℝ) : Matrix2 :=
  let c := axialSquaredCoordinateRadius x
  actualAxialGaugeScaleSpatialRow ε c radius' •
      ((1 : Matrix2) - ε • SU2HilbertTrace.toMatrix x) -
    actualAxialGaugeScale ε c • (ε • SU2HilbertTrace.toMatrix x')

/-- Actual smooth loop-spatial derivative of the normalized same axial gauge;
the line below does not assume a formal commuting mixed derivative. -/
theorem exactActualAxialGaugeLoopDerivative_is_the_true_loop_derivative
    (X : ℝ → SU2HilbertTrace.HilbertSU2) (r : ℝ) (x' : SU2HilbertTrace.HilbertSU2)
    (radius' ε : ℝ) (hX : HasDerivAt X x' r)
    (hradius : HasDerivAt (fun s => axialSquaredCoordinateRadius (X s)) radius' r) :
    HasDerivAt (fun s => (normalizedActualAxialGauge ε (X s) : Matrix2))
      (exactActualAxialGaugeLoopDerivative ε (X r) x' radius') r := by
  have hpos : 0 ≤ axialSquaredCoordinateRadius (X r) :=
    add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  have hrad := actualAxialGaugeScale_spatial_derivative
    (fun s => axialSquaredCoordinateRadius (X s)) r radius' ε hradius hpos
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  let E : SU2HilbertTrace.HilbertSU2 →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj j).comp
      ((ContinuousLinearMap.proj i).comp SU2HilbertTrace.toMatrix)
  have hm := E.hasFDerivAt.comp_hasDerivAt r hX
  have hlin : HasDerivAt (fun s => (1 : Matrix2) i j - ε • E (X s)) (- ε • E x') r := by
    have he := (hasDerivAt_const r ((1 : Matrix2) i j)).fun_sub (hm.const_smul ε)
    convert he using 1 <;> simp [neg_smul]
  have hh := hrad.smul hlin
  have heq : (fun s => (normalizedActualAxialGauge ε (X s) : Matrix2) i j) =
    (fun s => actualAxialGaugeScale ε (axialSquaredCoordinateRadius (X s))) •
      (fun s => (1 : Matrix2) i j - ε • E (X s)) := by
    funext s
    rw [actual_body_axial_gauge_uses_the_original_row_normalization]
    rfl
  rw [heq]
  convert hh using 1
  change _ = _
  change
    actualAxialGaugeScaleSpatialRow ε (axialSquaredCoordinateRadius (X r)) radius' •
        ((1 : Matrix2) i j - ε • E (X r)) -
      actualAxialGaugeScale ε (axialSquaredCoordinateRadius (X r)) • (ε • E x') =
    actualAxialGaugeScale ε (axialSquaredCoordinateRadius (X r)) • (-ε • E x') +
      actualAxialGaugeScaleSpatialRow ε (axialSquaredCoordinateRadius (X r)) radius' •
        ((1 : Matrix2) i j - ε • E (X r))
  simp only [neg_smul,smul_neg,sub_eq_add_neg] <;> abel

private theorem exactActualAxialGaugeLoopDerivative_at_zero
    (x x' : SU2HilbertTrace.HilbertSU2) (c' : ℝ) :
    exactActualAxialGaugeLoopDerivative 0 x x' c' = 0 := by
  simp [exactActualAxialGaugeLoopDerivative,actualAxialGaugeScaleSpatialRow_at_zero]

theorem exactActualAxialGaugeLoopDerivative_parameter_derivative_at_zero
    (x x' : SU2HilbertTrace.HilbertSU2) (c' : ℝ) :
    HasDerivAt (fun ε => exactActualAxialGaugeLoopDerivative ε x x' c')
      (-SU2HilbertTrace.toMatrix x') 0 := by
  let c := axialSquaredCoordinateRadius x
  have hs := actualAxialGaugeScale_parameter_derivative_at_zero c
  have hr := actualAxialGaugeScaleSpatialRow_parameter_derivative_at_zero c c'
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  let X := SU2HilbertTrace.toMatrix x i j
  let X' := SU2HilbertTrace.toMatrix x' i j
  have hm : HasDerivAt (fun ε : ℝ => (1 : Matrix2) i j - ε • X) (-X) 0 := by
    simpa only [zero_sub,one_smul] using
      (hasDerivAt_const (0 : ℝ) ((1 : Matrix2) i j)).fun_sub ((hasDerivAt_id' (0 : ℝ)).smul_const X)
  have hright := (hasDerivAt_id' (0 : ℝ)).smul_const X'
  have hh := (hr.smul hm).fun_sub (hs.smul hright)
  change HasDerivAt
    ((fun ε : ℝ => actualAxialGaugeScaleSpatialRow ε c c') •
        (fun ε : ℝ => (1 : Matrix2) i j - ε • X) -
      (fun ε : ℝ => actualAxialGaugeScale ε c) • (fun ε : ℝ => ε • X')) (-X') 0
  convert hh using 1 <;> simp only [Pi.sub_apply,Pi.smul_apply,
    actualAxialGaugeScaleSpatialRow_at_zero,actualAxialGaugeScale_at_zero,
    zero_smul,one_smul,zero_add,zero_sub,add_zero] <;> rfl

/-- True first jet of the original minus-logarithmic gauge convention. The
correction is D_A τ, including the genuine bracket with the same A. -/
theorem original_actual_normalized_gauge_adds_the_true_covariant_loop_slot
    (A F : Matrix2) (x x' : SU2HilbertTrace.HilbertSU2) (c' : ℝ) :
    let X := SU2HilbertTrace.toMatrix x
    let X' := SU2HilbertTrace.toMatrix x'
    let g (ε : ℝ) : Matrix2 := (normalizedActualAxialGauge ε x : Matrix2)
    let gi (ε : ℝ) : Matrix2 := (((normalizedActualAxialGauge ε x)⁻¹ : SU2) : Matrix2)
    HasDerivAt (fun ε => g ε * (A + ε • F) * gi ε -
      exactActualAxialGaugeLoopDerivative ε x x' c' * gi ε)
      (F + (X' + (A * X - X * A))) 0 := by
  let X := SU2HilbertTrace.toMatrix x
  let X' := SU2HilbertTrace.toMatrix x'
  let g (ε : ℝ) : Matrix2 := (normalizedActualAxialGauge ε x : Matrix2)
  let gi (ε : ℝ) : Matrix2 := (((normalizedActualAxialGauge ε x)⁻¹ : SU2) : Matrix2)
  have hA : HasDerivAt (fun ε : ℝ => A + ε • F) F 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [Matrix.add_apply,Matrix.smul_apply,one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (F i j)).const_add (A i j)
  have hg := actual_body_axial_gauge_has_its_original_negative_generator x
  have hi := actual_body_axial_gauge_inverse_has_its_original_positive_generator x
  have hs := exactActualAxialGaugeLoopDerivative_parameter_derivative_at_zero x x' c'
  have hP := matrix_hasDerivAt_mul (matrix_hasDerivAt_mul hg hA) hi
  have hM := matrix_hasDerivAt_mul hs hi
  have hh := hP.fun_sub hM
  refine hh.congr_deriv ?_
  simp [X,X',actual_body_axial_gauge_is_one_at_zero,exactActualAxialGaugeLoopDerivative_at_zero] <;> noncomm_ring

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity


namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity
open Lean in
run_cmd do
  let allowed := #[``Classical.choice,``propext,``Quot.sound]
  let decls := #[``exactActualAxialGaugeLoopDerivative_is_the_true_loop_derivative,
    ``exactActualAxialGaugeLoopDerivative_parameter_derivative_at_zero,
    ``original_actual_normalized_gauge_adds_the_true_covariant_loop_slot]
  for n in decls do
    let some c := (← getEnv).find? n | throwError "B2798 exact physical gauge-loop derivative absent"
    let some e := c.value? (allowOpaque := true) | throwError "B2798 exact physical gauge-loop proof absent"
    let ax ← collectAxioms n
    unless !c.type.hasSorry && !e.hasSorry && !e.hasMVar && ax.all allowed.contains do
      throwError m!"B2798 actual compensated gauge-loop derivative not closed yet: {n}"
    logInfo m!"B2798_PROVEN_GENUINE_LOOP_COMPENSATION_STD3 {n}"
end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

set_option maxHeartbeats 145000
set_option maxRecDepth 1536

namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act act_apply)
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open Bundle Manifold
open private rowEnergy rowEnergy_smooth
  from KnotHolonomy.ProofExecution20261113.OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization

private theorem same_axial_color_curve_native_derivative
    {Y : Representative} (τ : Complement Y → SU2HilbertTrace.HilbertSU2)
    (hτ : ContMDiff (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ τ)
    (γ : ℝ → Complement Y) (hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ γ) (s : ℝ) :
    HasDerivAt (fun t => τ (γ t))
      (mvfderiv (𝓡 3) τ (γ s) (realCurveTangent (𝓡 3) γ s)) s := by
  let E := SU2HilbertTrace.HilbertSU2
  have hτ' := hτ.mdifferentiable (by simp) (γ s)
  have hγ' := hγ.mdifferentiable (by simp) s
  have hd := (hτ'.comp s hγ').differentiableAt.hasDerivAt
  apply hd.congr_deriv
  have hc := congrArg
    (fun L : TangentSpace 𝓘(ℝ,ℝ) s →L[ℝ] E =>
      L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm 1)) (mvfderiv_comp s hτ' hγ')
  rw [mvfderiv_eq_fderiv] at hc
  simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,
    fderiv_apply_one_eq_deriv,realCurveTangent] using hc

private noncomputable def actualSmoothNormalizedAxialGauge
    {Y : Representative} (τ : Complement Y → SU2HilbertTrace.HilbertSU2)
    (hτ : ContMDiff (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ τ)
    (ε : ℝ) : SmoothGauge Y := by
  let H := SU2HilbertTrace.HilbertSU2
  let v : Complement Y → SU2 := fun y => normalizedActualAxialGauge ε (τ y)
  refine ⟨v,?_⟩
  let k : ℝ × H → Matrix2 := fun p => (normalizedActualAxialGauge p.1 p.2 : Matrix2)
  have hk : ContMDiff 𝓘(ℝ,ℝ × H) 𝓘(ℝ,Matrix2) ∞ k :=
    actual_body_axial_gauge_is_jointly_smooth_in_its_native_parameter_and_color.contMDiff
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fun _ : Complement Y => ε) := contMDiff_const
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ × H) ∞ (fun y : Complement Y => (ε,τ y)) :=
    hc.prodMk_space hτ
  change ContMDiff (𝓡 3) 𝓘(ℝ,Matrix2) ∞ (fun y : Complement Y => k (ε,τ y))
  exact hk.comp hq

private theorem original_affine_connection_eval_literal
    {Y : Representative} (A F : SmoothConnection Y) (ε : ℝ)
    (y : Complement Y) (w : TangentSpace (𝓡 3) y) :
    (affineLine A F ε).val y w = A.val y w + ε • F.val y w := by
  change affineTangentForm (𝓡 3) A.val (fun _ : Fin 1 => F.val) (fun _ => ε) y w = _
  simp only [affineTangentForm_apply,Fin.sum_univ_one]


set_option maxHeartbeats 275000

/-- The spatial derivative in the original gauge action is the partial
derivative of the real two-parameter matrix curve, with the first parameter fixed. -/
private theorem same_native_gauge_spatial_read_equals_joint_partial
    {Y : Representative} (g : SmoothGauge Y) (γ : ℝ → Complement Y)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ γ) (ε s : ℝ)
    (C : ℝ × ℝ → Matrix2) (hC : ContDiff ℝ ∞ C)
    (he : ∀ u, (g.val (γ u) : Matrix2) = C (ε,u)) :
    mvfderiv (𝓡 3) (fun y => (g.val y : Matrix2)) (γ s) (realCurveTangent (𝓡 3) γ s) =
      fderiv ℝ C (ε,s) (0,1) := by
  have hp : HasDerivAt (fun u : ℝ => (ε,u)) (0,1) s :=
    (hasDerivAt_const s ε).prodMk (hasDerivAt_id' s)
  have hF : HasFDerivAt C (fderiv ℝ C (ε,s)) (ε,s) :=
    (hC.differentiable (by simp) (ε,s)).hasFDerivAt
  have hd : HasDerivAt (fun u => C (ε,u)) (fderiv ℝ C (ε,s) (0,1)) s :=
    hF.comp_hasDerivAt s hp
  have hOld := matrixAlongCurve_hasDerivAt (𝓡 3) (fun y => (g.val y : Matrix2)) γ
    (g.property.mdifferentiable (by simp) (γ s)) (hγ.mdifferentiable (by simp) s)
  exact hOld.unique (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall he))


private def actualNormalizedGaugeJointMatrixAlongCurve
    {Y : Representative} (τ : Complement Y → SU2HilbertTrace.HilbertSU2)
    (γ : ℝ → Complement Y) : ℝ × ℝ → Matrix2 := fun p =>
  (normalizedActualAxialGauge p.1 (τ (γ p.2)) : Matrix2)

private theorem actual_normalized_gauge_curve_matrix_contDiff
    {Y : Representative} (τ : Complement Y → SU2HilbertTrace.HilbertSU2)
    (hτ : ContMDiff (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ τ)
    (γ : ℝ → Complement Y) (hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ γ) :
    ContDiff ℝ ∞ (actualNormalizedGaugeJointMatrixAlongCurve τ γ) := by
  let H := SU2HilbertTrace.HilbertSU2
  let k : ℝ × H → Matrix2 := fun p => (normalizedActualAxialGauge p.1 p.2 : Matrix2)
  have hk : ContDiff ℝ ∞ k := actual_body_axial_gauge_is_jointly_smooth_in_its_native_parameter_and_color
  let X : ℝ → H := τ ∘ γ
  have hXM : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,H) ∞ X := hτ.comp hγ
  have hX : ContDiff ℝ ∞ X := hXM.contDiff
  let L : ℝ × ℝ → ℝ × H := fun p => (p.1,X p.2)
  have h₀ : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst
  have h₁ : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd
  have hL₁ : ContDiff ℝ ∞ (X ∘ (Prod.snd : ℝ × ℝ → ℝ)) := hX.comp h₁
  have hL : ContDiff ℝ ∞ L := h₀.prodMk hL₁
  change ContDiff ℝ ∞ (k ∘ L)
  exact hk.comp hL

private theorem actual_axial_gauge_curve_eval_law
    {Y : Representative} (A F : SmoothConnection Y)
    (τ : Complement Y → SU2HilbertTrace.HilbertSU2)
    (hτ : ContMDiff (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ τ)
    (γ : ℝ → Complement Y) (hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ γ) (ε s : ℝ) :
    let g := actualSmoothNormalizedAxialGauge τ hτ ε
    let C : ℝ × ℝ → Matrix2 := fun p => (normalizedActualAxialGauge p.1 (τ (γ p.2)) : Matrix2)
    let B := curveCoefficient (𝓡 3) A.val γ
    let H := curveCoefficient (𝓡 3) F.val γ
    curveCoefficient (𝓡 3) (act g (affineLine A F ε)).val γ s =
      C (ε,s) * (B s + ε • H s) * C (-ε,s) -
        fderiv ℝ C (ε,s) (0,1) * C (-ε,s) := by
  let g : SmoothGauge Y := actualSmoothNormalizedAxialGauge τ hτ ε
  let C : ℝ × ℝ → Matrix2 := fun p => (normalizedActualAxialGauge p.1 (τ (γ p.2)) : Matrix2)
  let w : TangentSpace (𝓡 3) (γ s) := realCurveTangent (𝓡 3) γ s
  let M : Matrix2 := ((g.val (γ s))⁻¹ : SU2)
  let X : Matrix2 := (g.val (γ s) : Matrix2)
  let L : Matrix2 := mvfderiv (𝓡 3) (fun y => (g.val y : Matrix2)) (γ s) w
  have hL : L = fderiv ℝ C (ε,s) (0,1) :=
    same_native_gauge_spatial_read_equals_joint_partial g γ hγ ε s C
      (actual_normalized_gauge_curve_matrix_contDiff τ hτ γ hγ) (fun _ => rfl)
  have hM : M = C (-ε,s) := congrArg (fun u : SU2 => (u : Matrix2))
    (actual_body_axial_gauge_inverse_is_opposite_native_parameter ε (τ (γ s)))
  have hX : X = C (ε,s) := rfl
  have hEval : (affineLine A F ε).val (γ s) w = A.val (γ s) w + ε • F.val (γ s) w :=
    original_affine_connection_eval_literal A F ε (γ s) w
  change (act g (affineLine A F ε)).val (γ s) w = C (ε,s) *
    (A.val (γ s) w + ε • F.val (γ s) w) * C (-ε,s) - fderiv ℝ C (ε,s) (0,1) * C (-ε,s)
  calc
    _ = X * (affineLine A F ε).val (γ s) w * M - L * M := act_apply g (affineLine A F ε) (γ s) w
    _ = _ := by rw [hEval,hX,hM,hL]


/-- A true jointly smooth two-parameter matrix representative can be
differentiated in the original compact path norm along its first parameter. -/
private theorem smooth_joint_original_matrix_rows_give_strong_path_derivative
    (P : ℝ → MatrixTimePath) (J : ℝ × ℝ → Matrix2) (hJ : ContDiff ℝ ∞ J)
    (hLit : ∀ ε (s : I), P ε s = J (ε,s.val)) :
    ∃ D : MatrixTimePath, HasDerivAt P D 0 ∧
      ∀ s : I, HasDerivAt (fun ε => P ε s) (D s) 0 := by
  let J' (p : ℝ × ℝ) := fderiv ℝ J p (1,0)
  have hJ' : Continuous J' := (hJ.continuous_fderiv (by simp)).clm_apply continuous_const
  let D (ε : ℝ) : MatrixTimePath := ⟨fun s => J' (ε,s.val),
    hJ'.comp (continuous_const.prodMk continuous_subtype_val)⟩
  have hDpt (ε : ℝ) (s : I) : HasDerivAt (fun r => P r s) (D ε s) ε := by
    have hdin : HasDerivAt (fun r : ℝ => (r,s.val)) (1,0) ε :=
      (hasDerivAt_id' ε).prodMk (hasDerivAt_const ε s.val)
    have hd := ((hJ.differentiable (by simp) (ε,s.val)).hasFDerivAt.comp_hasDerivAt ε hdin)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => hLit r s)
  have hDjoint : Continuous (fun p : ℝ × I => D p.1 p.2) :=
    hJ'.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hD := actual_joint_compact_coefficient_rows_give_the_native_path_derivative P D 0 1 zero_lt_one
    hDjoint.continuousOn (fun ε _ s => hDpt ε s)
  exact ⟨D 0,hD,hDpt 0⟩


set_option maxHeartbeats 670000 in
/-- The genuine compact-time carrier sees the full signed gauge-corrected
first jet, not merely a formal derivative evaluated at one curve point. -/
theorem actual_gauge_compensated_affine_loop_has_its_true_native_first_jet
    {Y : Representative} (A F : SmoothConnection Y)
    (τ : Complement Y → SU2HilbertTrace.HilbertSU2)
    (hτ : ContMDiff (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ τ)
    (γ : ℝ → Complement Y) (hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ γ) :
    let M := fun ε => act (actualSmoothNormalizedAxialGauge τ hτ ε) (affineLine A F ε)
    let P := fun ε => curveCoefficientPath (𝓡 3) (M ε).val (M ε).property.2 γ hγ
    P 0 = curveCoefficientPath (𝓡 3) A.val A.property.2 γ hγ ∧
    ∃ d : MatrixTimePath, HasDerivAt P d 0 ∧ ∀ s, d s =
      let w := realCurveTangent (𝓡 3) γ s.val
      let X := SU2HilbertTrace.toMatrix (τ (γ s.val))
      let B := A.val (γ s.val) w
      F.val (γ s.val) w +
        (SU2HilbertTrace.toMatrix (mvfderiv (𝓡 3) τ (γ s.val) w) + (B * X - X * B)) := by
  let M := fun ε => act (actualSmoothNormalizedAxialGauge τ hτ ε) (affineLine A F ε)
  let P := fun ε => curveCoefficientPath (𝓡 3) (M ε).val (M ε).property.2 γ hγ
  let C := fun p : ℝ × ℝ => (normalizedActualAxialGauge p.1 (τ (γ p.2)) : Matrix2)
  let B := curveCoefficient (𝓡 3) A.val γ
  let H := curveCoefficient (𝓡 3) F.val γ
  let J := fun p : ℝ × ℝ => C p * (B p.2 + p.1 • H p.2) * C (-p.1,p.2) -
    fderiv ℝ C p (0,1) * C (-p.1,p.2)
  have hC : ContDiff ℝ ∞ C := actual_normalized_gauge_curve_matrix_contDiff τ hτ γ hγ
  have harg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (-p.1,p.2)) :=
    contDiff_fst.neg.prodMk contDiff_snd
  have hCinv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => C (-p.1,p.2)) := hC.comp harg
  have hB0 : ContDiff ℝ ∞ B := curveCoefficient_contDiff (𝓡 3) A.val A.property.2 γ hγ
  have hF0 : ContDiff ℝ ∞ H := curveCoefficient_contDiff (𝓡 3) F.val F.property.2 γ hγ
  have hB : ContDiff ℝ ∞ (fun p : ℝ × ℝ => B p.2) := hB0.comp contDiff_snd
  have hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => H p.2) := hF0.comp contDiff_snd
  have hC' := (hC.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply
    (contDiff_const (c := ((0,1) : ℝ × ℝ)))
  have hJ : ContDiff ℝ ∞ J :=
    (matrix_contDiff_mul_coordinates (matrix_contDiff_mul_coordinates hC (hB.add (contDiff_fst.smul hF))) hCinv).sub
      (matrix_contDiff_mul_coordinates hC' hCinv)
  have hLit (ε : ℝ) (s : I) : P ε s = J (ε,s.val) :=
    actual_axial_gauge_curve_eval_law A F τ hτ γ hγ ε s.val
  obtain ⟨D,hD,hDj⟩ := smooth_joint_original_matrix_rows_give_strong_path_derivative P J hJ hLit
  refine ⟨?_,D,hD,?_⟩
  · apply ContinuousMap.ext
    intro s
    let g₀ := actualSmoothNormalizedAxialGauge τ hτ 0
    have hg : g₀ = KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.one Y := by
      apply Subtype.ext
      funext y
      exact actual_body_axial_gauge_is_one_at_zero (τ y)
    change (act g₀ (affineLine A F 0)).val (γ s.val) _ = _
    rw [hg,KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act_one,original_affine_connection_eval_literal]
    simp
  · intro s
    let X := fun u => τ (γ u)
    let w := realCurveTangent (𝓡 3) γ s.val
    let x' := mvfderiv (𝓡 3) τ (γ s.val) w
    let c' := deriv (fun u => axialSquaredCoordinateRadius (X u)) s.val
    have hX := same_axial_color_curve_native_derivative τ hτ γ hγ s.val
    have hR : DifferentiableAt ℝ (fun u => axialSquaredCoordinateRadius (X u)) s.val := by
      have hXM : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ X := hτ.comp hγ
      have hXc : ContDiff ℝ ∞ X := hXM.contDiff
      have hN : ContDiff ℝ ∞ (fun u => rowEnergy ((1 : Matrix2) - SU2HilbertTrace.toMatrix (X u)) - 1) :=
        (rowEnergy_smooth.comp (contDiff_const.sub (SU2HilbertTrace.toMatrix.contDiff.comp hXc))).sub contDiff_const
      have he : (fun u => rowEnergy ((1 : Matrix2) - SU2HilbertTrace.toMatrix (X u)) - 1)
          = fun u => axialSquaredCoordinateRadius (X u) := by
        funext u
        have hh := rowEnergy_neck_axial_germ 1 (X u)
        rw [one_smul,one_pow,one_mul] at hh
        exact (congrArg (fun r : ℝ => r - 1) hh).trans (by ring)
      rw [he] at hN
      exact hN.differentiable (by simp) _
    have hRule := original_actual_normalized_gauge_adds_the_true_covariant_loop_slot
      (B s.val) (H s.val) (X s.val) x' c'
    have hJRule : HasDerivAt (fun ε => P ε s)
      (H s.val + (SU2HilbertTrace.toMatrix x' +
          (B s.val * SU2HilbertTrace.toMatrix (X s.val) -
            SU2HilbertTrace.toMatrix (X s.val) * B s.val))) 0 := by
      refine hRule.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => ?_)
      let g := actualSmoothNormalizedAxialGauge τ hτ ε
      change (act g (affineLine A F ε)).val (γ s.val) w = _
      rw [act_apply,original_affine_connection_eval_literal]
      have he := matrixAlongCurve_hasDerivAt (𝓡 3) (fun y => (g.val y : Matrix2)) γ
        (g.property.mdifferentiable (by simp) (γ s.val)) (hγ.mdifferentiable (by simp) s.val)
      have hr := exactActualAxialGaugeLoopDerivative_is_the_true_loop_derivative
        X s.val x' c' ε hX hR.hasDerivAt
      rw [show mvfderiv (𝓡 3) (fun y => (g.val y : Matrix2)) (γ s.val) w =
        exactActualAxialGaugeLoopDerivative ε (X s.val) x' c' from he.unique hr]
      rfl
    exact (hDj s).unique hJRule

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

end GaugeFrozenB2798

section DiskFrozenB2798

open Set Filter Topology Function unitInterval Bundle Manifold
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
local instance compactCoefficientPathNormedGroupB2798 : NormedAddCommGroup MatrixCoefficientPath := inferInstance
local instance compactCoefficientPathNormedSpaceB2798 : NormedSpace ℝ MatrixCoefficientPath := inferInstance

namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- Joint continuous coefficient evaluation on a compact transport rectangle
is truly continuous in the existing sup-norm of paths. -/
theorem actual_compact_transport_coefficients_are_continuous_in_sup_norm
    {Z J E : Type*} [MetricSpace Z] [MetricSpace J] [CompactSpace J] [NormedAddCommGroup E]
    (K : Set Z) (hK : IsCompact K) (B : Z → C(J,E))
    (h : ContinuousOn (fun p : Z × J => B p.1 p.2) (K ×ˢ (Set.univ : Set J))) :
    ContinuousOn B K := by
  refine UniformContinuousOn.continuousOn ?_
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod isCompact_univ).uniformContinuousOn_of_continuous h) (ε/2) (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  intro p hp q hq hpq
  rw [dist_eq_norm]
  refine ((ContinuousMap.norm_le _ (half_pos hε).le).mpr ?_).trans_lt (half_lt_self hε)
  intro z
  have hD : dist (p,z) (q,z) < δ := by rwa [dist_prod_same_right]
  exact le_of_lt (by
    simpa only [dist_eq_norm,ContinuousMap.sub_apply] using hU (p,z) ⟨hp,mem_univ _⟩ (q,z) ⟨hq,mem_univ _⟩ hD)

/-- The original chronological subdivision is chosen once on one compact
parameter patch. It gives simultaneous continuity of the actual endpoint
and its true parameter derivative, including disk offsets. -/
theorem actual_tube_nonflat_endpoint_and_first_jet_are_jointly_continuous_on_compact
    (K : Set (ℝ × ℂ)) (hK : IsCompact K) (B dB : ℝ × ℂ → MatrixTimePath)
    (hsu : ∀ p u, B p u ∈ su2) (hB : ContinuousOn B K) (hdB : ContinuousOn dB K)
    (hD : ∀ p ∈ K, HasDerivAt (fun t => B (t,p.2)) (dB p) p.1) :
    let H (p : ℝ × ℂ) : Matrix2 := (nonflatMatrixHolonomy (B p) (hsu p) : Matrix2)
    ∃ V : ℝ × ℂ → Matrix2, ContinuousOn H K ∧ ContinuousOn V K ∧
      ∀ p ∈ K, HasDerivAt (fun r => H (r,p.2)) (V p) p.1 := by
  let H (p : ℝ × ℂ) : Matrix2 := (nonflatMatrixHolonomy (B p) (hsu p) : Matrix2)
  let C (p : ℝ × ℂ) := matrixMultiplicationPath (B p)
  have hc : ContinuousOn C K := matrixMultiplicationPathCLM.continuous.comp_continuousOn hB
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (f := C) hc
  obtain ⟨n,hn⟩ := exists_nat_gt (max M 0 + 1)
  have hn0 : 0 < (n : ℝ) := by linarith [le_max_right M 0]
  let hs : ℝ := 1 / n
  have hhs : 0 < hs := one_div_pos.mpr hn0
  have hend : (n : ℝ) * hs = 1 := by
    dsimp [hs]
    field_simp [ne_of_gt hn0]
  let U : Set MatrixCoefficientPath := { q | |hs| * ‖q‖ < 1 }
  have hU : IsOpen U := isOpen_lt (continuous_const.mul continuous_norm) continuous_const
  have hCU : MapsTo C K U := by
    intro p hp
    change |hs| * ‖C p‖ < 1
    have hpM := hM p hp
    rw [abs_of_pos hhs]
    change (1 / (n : ℝ)) * ‖C p‖ < 1
    rw [one_div, ← div_eq_inv_mul]
    exact (div_lt_one hn0).mpr (hpM.trans_lt (by linarith [le_max_left M 0]))
  let E : MatrixCoefficientPath → Matrix2 := fun q => subdivisionEndpoint hs q n
  have he : ContDiffOn ℝ ∞ E U := by
    intro q hq
    exact (subdivisionEndpoint_contDiffAt hs q hq n).contDiffWithinAt
  have hJet : ContinuousOn (fun q => subdivisionEndpointDerivative hs q n) U := by
    refine (he.continuousOn_fderiv_of_isOpen hU (by simp)).congr ?_
    intro q hq
    exact (subdivisionEndpoint_hasFDerivAt hs q hq n).fderiv.symm
  let V (p : ℝ × ℂ) := subdivisionEndpointDerivative hs (C p) n
    (matrixMultiplicationPathCLM (dB p))
  have hV : ContinuousOn V K :=
    (hJet.comp hc hCU).clm_apply (matrixMultiplicationPathCLM.continuous.comp_continuousOn hdB)
  refine ⟨V, ?_, hV, ?_⟩
  · refine (he.continuousOn.comp hc hCU).congr ?_
    intro p hp
    exact (subdivisionEndpoint_eq_holonomy (B p) (hsu p) hhs (hCU hp) n hend).symm
  · intro p hp
    have hj :=
      nonflatMatrixHolonomy_hasFDerivAt (fun r => B (r,p.2)) (fun r => hsu (r,p.2))
        (hD p hp).hasFDerivAt hhs (hCU hp) n hend
    simpa only [V,C,H,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using hj.hasDerivAt

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)

/-- The old simultaneous intrinsic class read has the same, actual,
conjugating element in every slot of the original tube tuple. -/
theorem actual_intrinsic_tube_gauge_conjugates_by_one_shared_base
    {K : Representative} (P : IntrinsicGenerator K) (g : SmoothGauge K)
    (A : SmoothConnection K) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    let i₀ : Fin P.arity := ⟨0,P.arity_pos⟩
    let b := g.val (P.tori.curve i₀ z 0)
    intrinsicHolonomyTuple P (act g A) z hz =
      (fun i => b * intrinsicHolonomyTuple P A z hz i * b⁻¹) := by
  let i₀ : Fin P.arity := ⟨0,P.arity_pos⟩
  let b := g.val (P.tori.curve i₀ z 0)
  funext i
  have hClose : P.tori.curve i z 1 = P.tori.curve i z 0 := by
    simpa only [IntrinsicTori.curve,zero_add] using P.tori.periodic i 0 z hz
  have hBase : P.tori.curve i z 0 = P.tori.curve i₀ z 0 := by
    exact P.tori.common_base_arc i i₀ 0 z (by simpa only [abs_zero] using P.tori.eta_pos) hz
  change curveHolonomy (𝓡 3) (manifoldGaugeTransform (𝓡 3) A.val g.val) _ _
    (P.tori.curve i z) _ = b * intrinsicHolonomyTuple P A z hz i * b⁻¹
  rw [curveHolonomy_manifoldGauge (𝓡 3) A.val A.property.1 A.property.2 g.val g.property
    (P.tori.curve i z) (P.tori.curve_smooth i z hz), hClose]
  change g.val (P.tori.curve i z 0) * intrinsicHolonomyTuple P A z hz i *
    (g.val (P.tori.curve i z 0))⁻¹ = _
  rw [hBase]

theorem actual_intrinsic_integrand_is_invariant_under_the_native_gauge
    {K : Representative} (P : IntrinsicGenerator K) (g : SmoothGauge K)
    (A : SmoothConnection K) (z : ℂ) :
    intrinsicIntegrand P (act g A) z = intrinsicIntegrand P A z := by
  unfold intrinsicIntegrand
  split_ifs with hz
  · rw [actual_intrinsic_tube_gauge_conjugates_by_one_shared_base P g A z hz,
      P.class_function.invariant]
  · rfl

theorem actual_intrinsic_value_is_invariant_under_the_native_gauge
    {K : Representative} (P : IntrinsicGenerator K) (g : SmoothGauge K) (A : SmoothConnection K) :
    intrinsicValue P (act g A) = intrinsicValue P A := by
  unfold intrinsicValue
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall
    (actual_intrinsic_integrand_is_invariant_under_the_native_gauge P g A))

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

open KnotHolonomy.Dots.Development.GaugeGeometry
open private slice_tangent
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths

private def intrinsicOriginalTorusLoopTangents {Y : Representative} {arity : ℕ}
    (Q : IntrinsicTori Y arity) (i : Fin arity) (p : ℝ × ℂ) :
    TangentBundle (𝓡 3) (Complement Y) :=
  ⟨Q.curve i p.2 p.1,realCurveTangent (𝓡 3) (Q.curve i p.2) p.1⟩

/-- The old native tube tangent is jointly continuous on its actual closed disk,
including the boundary; this is the tangent map on the original convex cylinder. -/
theorem original_intrinsic_loop_tangent_is_jointly_continuous_on_the_closed_disk
    {Y : Representative} {arity : ℕ} (Q : IntrinsicTori Y arity) (i : Fin arity) :
    ContinuousOn (intrinsicOriginalTorusLoopTangents Q i) ((Set.univ : Set ℝ) ×ˢ
      Metric.closedBall (0 : ℂ) 1) := by
  let J := 𝓘(ℝ, ℝ × ℂ)
  let C := (Set.univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1
  have hQ (p : ℝ × ℂ) (hp : p ∈ C) : ContMDiffAt J (𝓡 3) ∞ (Q.q i) p := by
    exact Q.smooth_at i p.1 p.2 (by simpa only [Metric.mem_closedBall,dist_zero_right] using hp.2)
  have hOn : ContMDiffOn J (𝓡 3) ∞ (Q.q i) C := fun p hp => (hQ p hp).contMDiffWithinAt
  have hUnique : UniqueMDiffOn J C := by
    apply UniqueDiffOn.uniqueMDiffOn
    refine uniqueDiffOn_convex (convex_univ.prod (convex_closedBall (0 : ℂ) 1)) ?_
    refine ⟨(0,0),?_⟩
    rw [show C = (Set.univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1 from rfl,
      interior_prod_eq,interior_univ]
    exact ⟨mem_univ _,interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)⟩
  let lift (p : ℝ × ℂ) : TangentBundle J (ℝ × ℂ) :=
    ⟨p,(NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (1,0)⟩
  have hLift : Continuous lift := by
    have hSmooth : ContMDiff J J.tangent ∞ lift :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    exact hSmooth.continuous
  have hWithin : ContinuousOn (tangentMapWithin J (𝓡 3) (Q.q i) C ∘ lift) C :=
    (hOn.continuousOn_tangentMapWithin (by simp) hUnique).comp hLift.continuousOn fun _ hp => hp
  have hTangency : ContinuousOn (tangentMap J (𝓡 3) (Q.q i) ∘ lift) C := by
    apply hWithin.congr
    intro p hp
    exact (tangentMapWithin_eq_tangentMap (p := lift p) (hUnique p hp)
      ((hQ p hp).mdifferentiableAt (by simp))).symm
  refine hTangency.congr ?_
  rintro ⟨s,z⟩ hp
  have hz : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hp.2
  change (⟨Q.q i (s,z),realCurveTangent (𝓡 3) (Q.curve i z) s⟩ :
    TangentBundle (𝓡 3) (Complement Y)) = _
  rw [slice_tangent Q i s (⟨z,hz⟩ : {z : ℂ // ‖z‖ ≤ 1})]
  rfl

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity
open MeasureTheory

/-- Dominated differentiation on the actual compact holonomy disk, using
uniform boundedness of the continuous original derivative on one local compact time strip.
Only representatives on the closed unit disk are required. -/
theorem actual_compact_holonomy_disk_integral_has_the_genuine_derivative
    (F D : ℝ → ℂ → ℝ) (T η : ℝ) (hη : 0 < η)
    (hF : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2)
      (Icc (T-η) (T+η) ×ˢ Metric.closedBall (0 : ℂ) 1))
    (hD : ContinuousOn (fun p : ℝ × ℂ => D p.1 p.2)
      (Icc (T-η) (T+η) ×ˢ Metric.closedBall (0 : ℂ) 1))
    (hVel : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ s ∈ Ioo (T-η) (T+η),
      HasDerivAt (fun r => F r z) (D s z) s) :
    HasDerivAt (fun s => ∫ z in Metric.closedBall (0 : ℂ) 1, F s z)
      (∫ z in Metric.closedBall (0 : ℂ) 1, D T z) T := by
  let K := Metric.closedBall (0 : ℂ) 1
  let Wclosed := Icc (T-η) (T+η)
  let W := Ioo (T-η) (T+η)
  let μ := (volume : Measure ℂ).restrict K
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hT : T ∈ W := ⟨by linarith,by linarith⟩
  have hTW : W ∈ 𝓝 T := Ioo_mem_nhds hT.1 hT.2
  letI : IsFiniteMeasure μ := ⟨by
    simpa [μ,Measure.restrict_apply_univ] using (hK.measure_lt_top (μ := (volume : Measure ℂ)))⟩
  have hF' (s : ℝ) (hs : s ∈ Wclosed) : ContinuousOn (F s) K := by
    have hh : Continuous (fun z : ℂ => (s,z)) := continuous_const.prodMk continuous_id
    have hsmap : MapsTo (fun z : ℂ => (s,z)) K
        (Icc (T-η) (T+η) ×ˢ Metric.closedBall (0 : ℂ) 1) := fun z hz => ⟨hs,hz⟩
    exact hF.comp hh.continuousOn hsmap
  have hD' (s : ℝ) (hs : s ∈ Wclosed) : ContinuousOn (D s) K := by
    have hh : Continuous (fun z : ℂ => (s,z)) := continuous_const.prodMk continuous_id
    have hsmap : MapsTo (fun z : ℂ => (s,z)) K
        (Icc (T-η) (T+η) ×ˢ Metric.closedBall (0 : ℂ) 1) := fun z hz => ⟨hs,hz⟩
    exact hD.comp hh.continuousOn hsmap
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hD
  have hFmeas : ∀ᶠ s in 𝓝 T, AEStronglyMeasurable (F s) μ := by
    filter_upwards [hTW] with s hs
    exact (hF' s (Ioo_subset_Icc_self hs)).aestronglyMeasurable_of_isCompact hK hKm
  have hF0 : Integrable (F T) μ := (hF' T (Ioo_subset_Icc_self hT)).integrableOn_compact hK
  have hD0 : AEStronglyMeasurable (D T) μ :=
    (hD' T (Ioo_subset_Icc_self hT)).aestronglyMeasurable_of_isCompact hK hKm
  have hbound : ∀ᵐ z ∂μ, ∀ s ∈ W, ‖D s z‖ ≤ C := by
    refine (ae_restrict_mem hKm).mono ?_
    intro z hz s hs
    exact hC (s,z) ⟨Ioo_subset_Icc_self hs,hz⟩
  have hjet : ∀ᵐ z ∂μ, ∀ s ∈ W, HasDerivAt (fun r => F r z) (D s z) s :=
    (ae_restrict_mem hKm).mono (fun z hz => hVel z hz)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hTW hFmeas hF0 hD0 hbound
    (integrable_const C) hjet).2

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open MeasureTheory
open KnotHolonomy.ProofExecution20261113.OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)

local notation "𝔻" => Metric.closedBall (0 : ℂ) 1
private theorem norm_le_one_iff_mem_original_disk (z : ℂ) : ‖z‖ ≤ 1 ↔ z ∈ 𝔻 := by
  simp only [Metric.mem_closedBall,dist_zero_right]

/-- The restricted integral is exactly the original observable. The totalization
is merely a convenience for closed-disk differentiation and alters no value. -/
private theorem originalIntrinsicValue_eq_restricted_disk
    {K : Representative} (P : IntrinsicGenerator K) (A : SmoothConnection K)
    (φ : AmbientClassFunction P.arity)
    (hφ : ∀ U : Fin P.arity → SU2,
      φ.scalar (fun i => (U i : Matrix2)) = P.class_function.scalar U) :
    intrinsicValue P A =
      ∫ z in 𝔻, (if hz : ‖z‖ ≤ 1 then P.disk_density.density z *
        φ.scalar (fun i => (intrinsicHolonomyTuple P A z hz i : Matrix2)) else 0) := by
  let F : ℂ → ℝ := fun z => if hz : ‖z‖ ≤ 1 then P.disk_density.density z *
    φ.scalar (fun i => (intrinsicHolonomyTuple P A z hz i : Matrix2)) else 0
  rw [intrinsicValue, ← integral_indicator Metric.isClosed_closedBall.measurableSet]
  congr 1
  funext z
  by_cases h : ‖z‖ ≤ 1
  · rw [indicator_of_mem ((norm_le_one_iff_mem_original_disk z).mp h)]
    simp only [F,intrinsicIntegrand,dite_eq_left h,hφ]
  · rw [indicator_of_notMem (fun hz => h ((norm_le_one_iff_mem_original_disk z).mpr hz))]
    simp only [intrinsicIntegrand,dite_eq_right h]

private theorem native_tube_matrix_endpoint_respects_exact_path_equality
    (Q R : MatrixTimePath) (hQ : ∀ u, Q u ∈ su2) (hR : ∀ u, R u ∈ su2)
    (h : Q = R) : (nonflatMatrixHolonomy Q hQ : Matrix2) = (nonflatMatrixHolonomy R hR : Matrix2) := by
  cases h
  rfl

/-- Both the value and axial derivative of this original holonomy atom have
continuous disk representatives once the actual native loop coefficients
and their actual strong sup-norm jets have continuous disk representatives. -/
theorem actual_intrinsic_disk_current_and_jet_from_native_tube_paths
    {K : Representative} (P : IntrinsicGenerator K) (A : ℝ → SmoothConnection K)
    (C : Set (ℝ × ℂ)) (hC : IsCompact C)
    (hDisk : ∀ p ∈ C, ‖p.2‖ ≤ 1)
    (B D : Fin P.arity → ℝ × ℂ → MatrixTimePath)
    (hBsu : ∀ i p u, B i p u ∈ su2)
    (hB : ∀ i, ContinuousOn (B i) C) (hD : ∀ i, ContinuousOn (D i) C)
    (hJet : ∀ i, ∀ p ∈ C, HasDerivAt (fun t => B i (t,p.2)) (D i p) p.1)
    (hLiteral : ∀ i (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1), B i (t,z) =
      curveCoefficientPath (𝓡 3) (A t).val (A t).property.2
        (P.tori.curve i z) (P.tori.curve_smooth i z hz)) :
    ∃ V : ℝ × ℂ → ℝ,
      ContinuousOn (fun p : ℝ × ℂ => intrinsicIntegrand P (A p.1) p.2) C ∧
      ContinuousOn V C ∧ ∀ p ∈ C,
        HasDerivAt (fun t => intrinsicIntegrand P (A t) p.2) (V p) p.1 := by
  classical
  obtain ⟨φ,hφ,_⟩ :=
    (the_same_original_intrinsic_class_functions_have_their_actual_ambient_realization
      P.arity P.class_function.scalar).mp ⟨P.class_function.smooth,P.class_function.invariant⟩
  let E (i : Fin P.arity) (p : ℝ × ℂ) : Matrix2 := (nonflatMatrixHolonomy (B i p) (hBsu i p) : Matrix2)
  have hE (i : Fin P.arity) := actual_tube_nonflat_endpoint_and_first_jet_are_jointly_continuous_on_compact
    C hC (B i) (D i) (hBsu i) (hB i) (hD i) (hJet i)
  choose W hEc hWc hWj using hE
  let H (p : ℝ × ℂ) (i : Fin P.arity) := E i p
  let dH (p : ℝ × ℂ) (i : Fin P.arity) := W i p
  have hcH : ContinuousOn H C := continuousOn_pi.mpr hEc
  have hcdH : ContinuousOn dH C := continuousOn_pi.mpr hWc
  have hcρ : ContinuousOn (fun p : ℝ × ℂ => P.disk_density.density p.2) C := by
    intro p hp
    exact ((P.disk_density.smooth_at p.2 (hDisk p hp)).continuousAt.comp continuous_snd.continuousAt).continuousWithinAt
  have hScalar (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
      intrinsicIntegrand P (A t) z = P.disk_density.density z * φ.scalar (H (t,z)) := by
    have hH : H (t,z) = (fun i => (intrinsicHolonomyTuple P (A t) z hz i : Matrix2)) := by
      funext i
      let γ := P.tori.curve i z
      let γs := P.tori.curve_smooth i z hz
      let Q := curveCoefficientPath (𝓡 3) (A t).val (A t).property.2 γ γs
      let hQ (u : I) : Q u ∈ su2 := (A t).property.1 (γ u.val) (realCurveTangent (𝓡 3) γ u.val)
      have hQ0 : (nonflatMatrixHolonomy Q hQ : Matrix2) =
          (intrinsicHolonomyTuple P (A t) z hz i : Matrix2) := rfl
      exact (native_tube_matrix_endpoint_respects_exact_path_equality (B i (t,z)) Q
        (hBsu i (t,z)) hQ (hLiteral i t z hz)).trans hQ0
    let U := intrinsicHolonomyTuple P (A t) z hz
    let k := P.disk_density.density z
    have h0 : intrinsicIntegrand P (A t) z = k * P.class_function.scalar U := dif_pos hz
    exact h0.trans (congrArg (fun x : ℝ => k*x)
      ((hφ U).symm.trans (congrArg φ.scalar hH.symm)))
  let V (p : ℝ × ℂ) : ℝ := P.disk_density.density p.2 *
    fderiv ℝ φ.scalar (H p) (dH p)
  have hpφ : Continuous (fderiv ℝ φ.scalar) := φ.smooth.continuous_fderiv (by simp)
  refine ⟨V, (hcρ.mul (φ.smooth.continuous.comp_continuousOn hcH)).congr
    (fun p hp => hScalar p.1 p.2 (hDisk p hp)), hcρ.mul
      ((hpφ.comp_continuousOn hcH).clm_apply hcdH), ?_⟩
  intro p hp
  have hHj : HasDerivAt (fun s => H (s,p.2)) (dH p) p.1 :=
    hasDerivAt_pi.mpr (fun i => hWj i p hp)
  have hφj := ((φ.smooth.differentiable (by simp) (H p)).hasFDerivAt.comp_hasDerivAt p.1 hHj)
  exact (hφj.const_mul (P.disk_density.density p.2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => hScalar s p.2 (hDisk p hp))

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

end DiskFrozenB2798

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 8192
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
open MeasureTheory

open KnotHolonomy.Dots.Development.FlatCorrespondence

private def actualIntrinsicTubePath {Y : Representative} (P : IntrinsicGenerator Y)
    (A : ℝ → SmoothConnection Y) (i : Fin P.arity) (p : ℝ × ℂ) : MatrixTimePath :=
  if hz : ‖p.2‖ ≤ 1 then curveCoefficientPath (𝓡 3) (A p.1).val (A p.1).property.2
    (P.tori.curve i p.2) (P.tori.curve_smooth i p.2 hz) else 0

private theorem actualIntrinsicTubePath_is_su2 {Y : Representative} (P : IntrinsicGenerator Y)
    (A : ℝ → SmoothConnection Y) (i : Fin P.arity) (p : ℝ × ℂ) (u : I) :
    actualIntrinsicTubePath P A i p u ∈ su2 := by
  unfold actualIntrinsicTubePath
  split_ifs with hz
  · exact (A p.1).property.1 _ _
  · simpa only [ContinuousMap.zero_apply] using (su2.zero_mem : (0 : Matrix2) ∈ su2)

private theorem actualIntrinsicTubePath_at_disk {Y : Representative} (P : IntrinsicGenerator Y)
    (A : ℝ → SmoothConnection Y) (i : Fin P.arity) (s : ℝ) (z : ℂ) (u : I) (hz : ‖z‖ ≤ 1) :
    let e := intrinsicOriginalTorusLoopTangents P.tori i (u.val,z)
    actualIntrinsicTubePath P A i (s,z) u = (A s).val e.proj e.2 := by
  have hPath : actualIntrinsicTubePath P A i (s,z) =
      curveCoefficientPath (𝓡 3) (A s).val (A s).property.2
        (P.tori.curve i z) (P.tori.curve_smooth i z hz) := by
    exact dif_pos hz
  exact congrArg (fun d : MatrixTimePath => d u) hPath

private theorem original_coframe_color_evaluation_continuousOn
    {X : Type*} [TopologicalSpace X] (C : Set X) (Y : Representative) {ν : ℝ} (hn : ν ≠ 0)
    (e : X → TangentBundle (𝓡 3) (Complement Y)) (U : X → NativeBodySliceFiber)
    (he : ContinuousOn e C) (hU : ContinuousOn U C) :
    ContinuousOn (fun p => actualOutgoingFixedTangentColorRead Y ν (e p).proj (e p).2 (U p)) C := by
  simp only [actualOutgoingFixedTangentColorRead_apply]
  apply continuousOn_finsetSum
  intro i _
  let L : NativeBodySliceFiber →L[ℝ] Matrix2 := SU2HilbertTrace.toMatrix.comp
    ((ContinuousLinearMap.proj i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => SU2HilbertTrace.HilbertSU2)).toContinuousLinearMap)
  exact ((patchedConeCoframe_contMDiff Y hn 1 i).continuous.comp_continuousOn he).smul
    (L.continuous.comp_continuousOn hU)

set_option maxHeartbeats 2400000 in
/-- From the genuine same-body joint native rows construct full continuous
transport paths and their sup-norm first derivatives for every original strand
and for every time in one compact positive outgoing strip. -/
theorem same_Rbody_native_coframe_rows_give_the_actual_compact_transport_jet
    {Y : Representative} {ν : ℝ} (hn : ν ≠ 0)
    (P : IntrinsicGenerator Y) (A : ℝ → SmoothConnection Y) (Ref : SmoothConnection Y)
    (U₀ U₁ : Complement Y × Completion.PositiveTime → NativeBodySliceFiber)
    (hU₀ : Continuous U₀) (hU₁ : Continuous U₁)
    (hNative : ∀ (t : Completion.PositiveTime), 1 < t.val →
      ∀ (y : Complement Y) (w : TangentSpace (𝓡 3) y),
        (A t.val).val y w = actualOutgoingFixedTangentColorRead Y ν y w (U₀ (y,t)) + Ref.val y w ∧
        HasDerivAt (fun r => (A r).val y w) (actualOutgoingFixedTangentColorRead Y ν y w (U₁ (y,t))) t.val)
    (T η : ℝ) (hη : 0 < η) (hRight : 1 + 2*η < T) :
    let C := Icc (-η) η ×ˢ Metric.closedBall (0 : ℂ) 1
    let A' (s : ℝ) := A (T+s)
    ∃ D : Fin P.arity → ℝ × ℂ → MatrixTimePath,
      (∀ i, ContinuousOn (actualIntrinsicTubePath P A' i) C) ∧ (∀ i, ContinuousOn (D i) C) ∧
      (∀ i, ∀ p ∈ C, HasDerivAt (fun s => actualIntrinsicTubePath P A' i (s,p.2)) (D i p) p.1) ∧
      ∀ i s z (hₛ : s ∈ Icc (-η) η) (hz : ‖z‖ ≤ 1) (u : I),
        let e := intrinsicOriginalTorusLoopTangents P.tori i (u.val,z)
        let t : Completion.PositiveTime := ⟨T+s, by
          change (0 : ℝ) < T+s
          linarith [hₛ.1]⟩
        D i (s,z) u = actualOutgoingFixedTangentColorRead Y ν e.proj e.2 (U₁ (e.proj,t)) := by
  classical
  let C := Icc (-η) η ×ˢ Metric.closedBall (0 : ℂ) 1
  let A' := fun s => A (T+s)
  let J := (Set.univ : Set (ℝ × ℂ)) ×ˢ (Set.univ : Set I)
  let K := (ℝ × ℂ) × I
  let E (i : Fin P.arity) (p : K) := intrinsicOriginalTorusLoopTangents P.tori i (p.2.val,p.1.2)
  let Jdisk := ((Set.univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1) ×ˢ (Set.univ : Set I)
  have hE (i : Fin P.arity) : ContinuousOn (E i) Jdisk := by
    apply (original_intrinsic_loop_tangent_is_jointly_continuous_on_the_closed_disk P.tori i).comp
      (((continuous_subtype_val.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst)).continuousOn)
    exact fun p hp => ⟨mem_univ _,hp.1.2⟩
  let pos (s : ℝ) : Completion.PositiveTime := ⟨max 1 (T+s),by
    change (0 : ℝ) < max 1 (T+s)
    exact zero_lt_one.trans_le (le_max_left _ _)⟩
  have hpos : Continuous pos :=
    (continuous_const.max (continuous_const.add continuous_id)).subtype_mk _
  have hpval (s : ℝ) (hs : 1 < T+s) : (pos s).val = T+s := max_eq_right hs.le
  let row (V : Complement Y × Completion.PositiveTime → NativeBodySliceFiber)
      (i : Fin P.arity) (p : K) : Matrix2 :=
    actualOutgoingFixedTangentColorRead Y ν (E i p).proj (E i p).2 (V ((E i p).proj,pos p.1.1))
  have hrow (V : Complement Y × Completion.PositiveTime → NativeBodySliceFiber) (hV : Continuous V)
      (i : Fin P.arity) : ContinuousOn (row V i) Jdisk := by
    apply original_coframe_color_evaluation_continuousOn Jdisk Y hn (E i) _ (hE i)
    exact hV.comp_continuousOn
      ((FiberBundle.continuous_proj (Model 3) (TangentSpace (𝓡 3))).comp_continuousOn (hE i) |>.prodMk
        (hpos.comp (continuous_fst.comp continuous_fst)).continuousOn)
  let D (i : Fin P.arity) (p : ℝ × ℂ) : MatrixTimePath :=
    if hz : ‖p.2‖ ≤ 1 then
      ⟨fun u => row U₁ i (p,u), by
        have hp : p.2 ∈ Metric.closedBall (0 : ℂ) 1 := by
          simpa only [Metric.mem_closedBall,dist_zero_right] using hz
        exact (hrow U₁ hU₁ i).comp_continuous (continuous_const.prodMk continuous_id)
          (fun u => ⟨⟨mem_univ _,hp⟩,mem_univ u⟩)⟩
    else 0
  have hDval (i : Fin P.arity) (p : ℝ × ℂ) (u : I) (hz : ‖p.2‖ ≤ 1) :
      D i p u = row U₁ i (p,u) := by
    unfold D
    rw [dite_eq_left hz]
    rfl
  have hCsub : C ×ˢ (Set.univ : Set I) ⊆ Jdisk := fun p hp => ⟨⟨mem_univ _,hp.1.2⟩,hp.2⟩
  have hDcont (i : Fin P.arity) : ContinuousOn (D i) C := by
    apply actual_compact_transport_coefficients_are_continuous_in_sup_norm C
      (isCompact_Icc.prod (isCompact_closedBall _ _)) (D i)
    exact ((hrow U₁ hU₁ i).mono hCsub).congr
      (fun p hp => hDval i p.1 p.2 (by simpa only [Metric.mem_closedBall,dist_zero_right] using hp.1.2))
  have hRefCo (i : Fin P.arity) : ContinuousOn (fun p : K => Ref.val (E i p).proj (E i p).2) Jdisk :=
    Ref.property.2.continuous.comp_continuousOn (hE i)
  have hAcont (i : Fin P.arity) : ContinuousOn (actualIntrinsicTubePath P A' i) C := by
    apply actual_compact_transport_coefficients_are_continuous_in_sup_norm C
      (isCompact_Icc.prod (isCompact_closedBall _ _)) (actualIntrinsicTubePath P A' i)
    refine (((hrow U₀ hU₀ i).add (hRefCo i)).mono hCsub).congr ?_
    rintro ⟨⟨s,z⟩,u⟩ hp
    have hz : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hp.1.2
    have hs : 1 < T+s := by linarith [hp.1.1.1]
    let e := E i ((s,z),u)
    calc
      actualIntrinsicTubePath P A' i (s,z) u = (A (T+s)).val e.proj e.2 :=
        actualIntrinsicTubePath_at_disk P A' i s z u hz
      _ = _ := by
        have hh := (hNative (pos s) (by simpa only [hpval s hs] using hs) e.proj e.2).1
        change (A (T+s)).val e.proj e.2 =
          actualOutgoingFixedTangentColorRead Y ν e.proj e.2 (U₀ (e.proj,pos s)) + Ref.val e.proj e.2
        simpa only [hpval s hs] using hh
  refine ⟨D,hAcont,hDcont,?_,?_⟩
  · intro i p hp
    have hz : ‖p.2‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hp.2
    let G (r : ℝ) := actualIntrinsicTubePath P A' i (r,p.2)
    let G' (r : ℝ) := D i (r,p.2)
    have hJ : ContinuousOn (fun x : ℝ × I => G' x.1 x.2)
        (Icc (p.1-η) (p.1+η) ×ˢ (Set.univ : Set I)) := by
      have hc : Continuous (fun x : ℝ × I => ((x.1,p.2),x.2)) :=
        (continuous_fst.prodMk continuous_const).prodMk continuous_snd
      have hf : ContinuousOn (fun x : ℝ × I => row U₁ i ((x.1,p.2),x.2))
          (Icc (p.1-η) (p.1+η) ×ˢ (Set.univ : Set I)) :=
        (hrow U₁ hU₁ i).comp hc.continuousOn (fun x hx =>
          ⟨⟨mem_univ _,by simpa only [Metric.mem_closedBall,dist_zero_right] using hz⟩,hx.2⟩)
      exact hf.congr (fun x _ => hDval i (x.1,p.2) x.2 hz)
    apply actual_joint_compact_coefficient_rows_give_the_native_path_derivative G G' p.1 η hη hJ
    intro s hs u
    have hRight' : 1 < T+s := by linarith [hp.1.1,hs.1]
    let e := E i ((s,p.2),u)
    have hd := (hNative (pos s) (by simpa only [hpval s hRight'] using hRight') e.proj e.2).2
    rw [hpval s hRight'] at hd
    have hx := hd.scomp s ((hasDerivAt_id' s).const_add T)
    have hG (r : ℝ) : G r u = (A (T+r)).val e.proj e.2 :=
      actualIntrinsicTubePath_at_disk P A' i r p.2 u hz
    have hGd : G' s u = actualOutgoingFixedTangentColorRead Y ν e.proj e.2 (U₁ (e.proj,pos s)) :=
      hDval i (s,p.2) u hz
    rw [hGd]
    exact (by simpa only [one_smul,Function.comp_def] using hx : HasDerivAt
      (fun r => (A (T+r)).val e.proj e.2) _ s).congr_of_eventuallyEq (Filter.Eventually.of_forall hG)
  · intro i s z hs hz u
    have hr : 1 < T+s := by linarith [hs.1]
    let e := E i ((s,z),u)
    let t : Completion.PositiveTime := ⟨T+s, by
      change (0 : ℝ) < T+s
      linarith [hs.1]⟩
    have ht : pos s = t := Subtype.ext (hpval s hr)
    calc
      D i (s,z) u =
          actualOutgoingFixedTangentColorRead Y ν e.proj e.2 (U₁ (e.proj,pos s)) :=
        hDval i (s,z) u hz
      _ = actualOutgoingFixedTangentColorRead Y ν e.proj e.2 (U₁ (e.proj,t)) :=
        congrArg (fun q : Completion.PositiveTime =>
          actualOutgoingFixedTangentColorRead Y ν e.proj e.2 (U₁ (e.proj,q))) ht

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity


namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity
open KnotHolonomy.Dots.Development.FlatCorrespondence


attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- Compare the derivatives of the actual old simultaneous holonomy tuple
after applying its old smooth scalar read, at one base coefficient and one true
sup-norm first jet in all components. No invariance assumption off SU2 is used. -/
theorem actual_simultaneous_class_tuple_derivative_agrees_for_same_native_coefficient_jets
    {r : ℕ} (φ : AmbientClassFunction r)
    (A B : Fin r → ℝ → MatrixTimePath)
    (hA : ∀ i s u, A i s u ∈ su2) (hB : ∀ i s u, B i s u ∈ su2)
    (d : Fin r → MatrixTimePath)
    (hBase : ∀ i, A i 0 = B i 0)
    (hA' : ∀ i, HasDerivAt (A i) (d i) 0)
    (hB' : ∀ i, HasDerivAt (B i) (d i) 0) :
    ∃ q : ℝ,
      HasDerivAt (fun s => φ.scalar (fun i => (nonflatMatrixHolonomy (A i s) (hA i s) : Matrix2))) q 0 ∧
      HasDerivAt (fun s => φ.scalar (fun i => (nonflatMatrixHolonomy (B i s) (hB i s) : Matrix2))) q 0 := by
  classical
  let HA (s : ℝ) (i : Fin r) : Matrix2 := (nonflatMatrixHolonomy (A i s) (hA i s) : Matrix2)
  let HB (s : ℝ) (i : Fin r) : Matrix2 := (nonflatMatrixHolonomy (B i s) (hB i s) : Matrix2)
  have hTuple0 : HA 0 = HB 0 := by
    funext i
    change (nonflatMatrixHolonomy (A i 0) (hA i 0) : Matrix2) =
      (nonflatMatrixHolonomy (B i 0) (hB i 0) : Matrix2)
    exact native_tube_matrix_endpoint_respects_exact_path_equality (A i 0) (B i 0) (hA i 0) (hB i 0) (hBase i)
  have hie (i : Fin r) : ∃ v, HasDerivAt (fun s => HA s i) v 0 ∧ HasDerivAt (fun s => HB s i) v 0 :=
    same_native_holonomy_first_variation_of_equal_time_path_jets
      (A i) (B i) (hA i) (hB i) (d i) (hBase i) (hA' i) (hB' i)
  choose D hDA hDB using hie
  have ha : HasDerivAt HA D 0 := hasDerivAt_pi.mpr hDA
  have hb : HasDerivAt HB D 0 := hasDerivAt_pi.mpr hDB
  have hdA : DifferentiableAt ℝ φ.scalar (HA 0) := (φ.smooth.differentiable (by simp)) _
  have hdB : DifferentiableAt ℝ φ.scalar (HB 0) := (φ.smooth.differentiable (by simp)) _
  refine ⟨fderiv ℝ φ.scalar (HA 0) D, hdA.hasFDerivAt.comp_hasDerivAt 0 ha, ?_⟩
  rw [hTuple0]
  exact hdB.hasFDerivAt.comp_hasDerivAt 0 hb

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedFirstVariation
open KnotHolonomy.ProofExecution20261113.OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.FlatCorrespondence
open MeasureTheory
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

private theorem native_intrinsic_value_is_restricted_disk_integral
    {Y : Representative} (P : IntrinsicGenerator Y) (A : SmoothConnection Y) :
    intrinsicValue P A = ∫ z in Metric.closedBall (0 : ℂ) 1, intrinsicIntegrand P A z := by
  rw [intrinsicValue,← integral_indicator Metric.isClosed_closedBall.measurableSet]
  congr 1
  funext z
  by_cases hz : ‖z‖ ≤ 1
  · exact (indicator_of_mem (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)
      (intrinsicIntegrand P A)).symm
  · have hn : z ∉ Metric.closedBall (0 : ℂ) 1 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    rw [indicator_of_notMem hn,intrinsicIntegrand,dite_eq_right hz]

/-- The original integrated affine jet, transported to the actual moving
body tube via equality of the true compact coefficient jets after a genuine
native axial gauge. This preserves the signed intrinsic disk density. -/
theorem original_intrinsic_moving_disk_uses_the_same_curvature_affine_velocity
    {Y : Representative} (P : IntrinsicGenerator Y)
    (A : ℝ → SmoothConnection Y) (F : SmoothConnection Y)
    (τ : Complement Y → SU2HilbertTrace.HilbertSU2)
    (hτ : ContMDiff (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ τ)
    (D : ℝ → ℂ → ℝ) (η : ℝ) (hη : 0 < η)
    (hACont : ContinuousOn (fun p : ℝ × ℂ => intrinsicIntegrand P (A p.1) p.2)
      (Icc (-η) η ×ˢ Metric.closedBall (0 : ℂ) 1))
    (hDCont : ContinuousOn (fun p : ℝ × ℂ => D p.1 p.2)
      (Icc (-η) η ×ˢ Metric.closedBall (0 : ℂ) 1))
    (hDiskJet : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ s ∈ Ioo (-η) η,
      HasDerivAt (fun u => intrinsicIntegrand P (A u) z) (D s z) s)
    (hPathJet : ∀ (i : Fin P.arity) (z : ℂ) (hz : ‖z‖ ≤ 1),
      let γ := P.tori.curve i z
      let hγ := P.tori.curve_smooth i z hz
      ∃ d : MatrixTimePath,
        HasDerivAt (fun s => curveCoefficientPath (𝓡 3) (A s).val (A s).property.2 γ hγ) d 0 ∧
        ∀ u, d u =
          let y := γ u.val
          let w := realCurveTangent (𝓡 3) γ u.val
          let X := SU2HilbertTrace.toMatrix (τ y)
          let B := (A 0).val y w
          F.val y w + (SU2HilbertTrace.toMatrix (mvfderiv (𝓡 3) τ y w) + (B * X - X * B))) :
    ∃ v : ℝ, HasDerivAt (fun s => intrinsicValue P (A s)) v 0 ∧
      HasDerivAt (fun s => intrinsicValue P (affineLine (A 0) F s)) v 0 := by
  classical
  let W : Fin 1 → SmoothConnection Y := fun _ => F
  let rows (c : Fin 1 → ℝ) (z : ℂ) :=
    intrinsicIntegrand P (affineConnection (A 0) W c) z
  let drow (c : Fin 1 → ℝ) (z : ℂ) : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    if ‖z‖ ≤ 1 then fderiv ℝ (fun u => rows u z) c else 0
  let c (s : ℝ) : Fin 1 → ℝ := fun _ => s
  let one : Fin 1 → ℝ := fun _ => 1
  let Q (z : ℂ) := drow 0 z one
  let q := ∫ z : ℂ, Q z
  obtain ⟨hAffinePt,_hAffineIntegrable,hAffineIntegrated,hAffineRead,_hAffineCont⟩ :=
    the_same_original_boundary_intrinsic_generator_has_its_actual_integrated_first_variation Y P 1 (A 0) W
  have hc : HasDerivAt c one 0 := hasDerivAt_pi.mpr (fun _ => hasDerivAt_id' 0)
  have hc0 : c 0 = 0 := rfl
  have hOld : HasDerivAt (fun s => intrinsicValue P (affineLine (A 0) F s)) q 0 := by
    let v := fun c : Fin 1 → ℝ => intrinsicValue P (affineConnection (A 0) W c)
    have hV : HasFDerivAt v (∫ z : ℂ, drow 0 z) (c 0) := hAffineIntegrated 0
    have hF := hV.comp_hasDerivAt 0 hc
    have hRead : (∫ z : ℂ, drow 0 z) one = q := by
      rw [← hV.fderiv,hc0]
      exact hAffineRead 0 one
    rw [hRead] at hF
    have he (s : ℝ) : (v ∘ c) s = intrinsicValue P (affineLine (A 0) F s) := rfl
    exact hF.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (he s).symm)
  have hPtOld (z : ℂ) : HasDerivAt (fun s => intrinsicIntegrand P (affineLine (A 0) F s) z) (Q z) 0 :=
    (hAffinePt (c 0) z).comp_hasDerivAt 0 hc
  let M (s : ℝ) := act (actualSmoothNormalizedAxialGauge τ hτ s) (affineLine (A 0) F s)
  obtain ⟨φ,hφ,_⟩ := (the_same_original_intrinsic_class_functions_have_their_actual_ambient_realization
    P.arity P.class_function.scalar).mp ⟨P.class_function.smooth,P.class_function.invariant⟩
  have hD0 (z : ℂ) (hz : ‖z‖ ≤ 1) : D 0 z = Q z := by
    let γ (i : Fin P.arity) := P.tori.curve i z
    let hγ (i : Fin P.arity) := P.tori.curve_smooth i z hz
    let U (i : Fin P.arity) (s : ℝ) := curveCoefficientPath (𝓡 3) (A s).val (A s).property.2 (γ i) (hγ i)
    let V (i : Fin P.arity) (s : ℝ) := curveCoefficientPath (𝓡 3) (M s).val (M s).property.2 (γ i) (hγ i)
    have hU (i : Fin P.arity) (s : ℝ) (u : I) : U i s u ∈ su2 := (A s).property.1 _ _
    have hV (i : Fin P.arity) (s : ℝ) (u : I) : V i s u ∈ su2 := (M s).property.1 _ _
    have hEach (i : Fin P.arity) : U i 0 = V i 0 ∧
        ∃ d : MatrixTimePath, HasDerivAt (U i) d 0 ∧ HasDerivAt (V i) d 0 := by
      obtain ⟨d,hda,hLit⟩ := hPathJet i z hz
      obtain ⟨hb,e,hde,hLit2⟩ := actual_gauge_compensated_affine_loop_has_its_true_native_first_jet
        (A 0) F τ hτ (γ i) (hγ i)
      have hEq : d = e := ContinuousMap.ext (fun u => (hLit u).trans (hLit2 u).symm)
      exact ⟨hb.symm,d,hda,hEq.symm ▸ hde⟩
    choose d hd hd' using (fun i => (hEach i).2)
    obtain ⟨qz,hAu,hMu⟩ :=
      actual_simultaneous_class_tuple_derivative_agrees_for_same_native_coefficient_jets
        φ U V hU hV d (fun i => (hEach i).1) hd hd'
    have hAφ (s : ℝ) : intrinsicIntegrand P (A s) z =
        P.disk_density.density z * φ.scalar (fun i => (nonflatMatrixHolonomy (U i s) (hU i s) : Matrix2)) := by
      rw [intrinsicIntegrand,dite_eq_left hz,← hφ]
      rfl
    have hMφ (s : ℝ) : intrinsicIntegrand P (affineLine (A 0) F s) z =
        P.disk_density.density z * φ.scalar (fun i => (nonflatMatrixHolonomy (V i s) (hV i s) : Matrix2)) := by
      rw [← actual_intrinsic_integrand_is_invariant_under_the_native_gauge P
        (actualSmoothNormalizedAxialGauge τ hτ s) (affineLine (A 0) F s) z]
      change intrinsicIntegrand P (M s) z = _
      rw [intrinsicIntegrand,dite_eq_left hz,← hφ]
      rfl
    have h1 := (hAu.const_mul (P.disk_density.density z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hAφ)
    have h2 := (hMu.const_mul (P.disk_density.density z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hMφ)
    have hzK : z ∈ Metric.closedBall (0 : ℂ) 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    exact ((hDiskJet z hzK 0 ⟨neg_lt_zero.mpr hη,hη⟩).unique h1).trans (h2.unique (hPtOld z))
  have hA := actual_compact_holonomy_disk_integral_has_the_genuine_derivative
    (fun s z => intrinsicIntegrand P (A s) z) D 0 η hη
    (by simpa only [zero_sub,zero_add] using hACont)
    (by simpa only [zero_sub,zero_add] using hDCont)
    (by simpa only [zero_sub,zero_add] using hDiskJet)
  let disk := Metric.closedBall (0 : ℂ) 1
  have hQ : disk.indicator (D 0) = Q := by
    funext z
    by_cases hz : ‖z‖ ≤ 1
    · rw [indicator_of_mem (by simpa only [disk,Metric.mem_closedBall,dist_zero_right] using hz)]
      exact hD0 z hz
    · rw [indicator_of_notMem (by simpa only [disk,Metric.mem_closedBall,dist_zero_right] using hz)]
      simp only [Q,drow,if_neg hz,ContinuousLinearMap.zero_apply]
  have hI : (∫ z in disk, D 0 z) = q := by
    rw [← integral_indicator (Metric.isClosed_closedBall.measurableSet),hQ]
  refine ⟨q,?_ ,hOld⟩
  rw [← hI]
  exact hA.congr_of_eventuallyEq (Filter.Eventually.of_forall
    (fun s => native_intrinsic_value_is_restricted_disk_integral P (A s)))

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualContinuousWeakPairing
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualActiveCurveSupport
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Analysis.SU2BoundaryPlane KnotHolonomy.Dots.Development.BoundaryTransport
open CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
open private curvePoint_mem_curveSupportOfIndex
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualActiveCurveSupport

universe u

/-- The original outgoing body restriction, its actual mixed curvature, and
the same weighted physical atom. The correction is a gauge direction along
the actual closed tubes, not a temporal gauge choice. -/
def ExpectedWholeB2798 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let Y := ASDGeometry.endKnot (K := K) true
    let B := Complement Y
    ∀ (ell k : ℕ) (hn : (ν : ℝ) ≠ 0) (A : SmoothConnection Y) (c : Core Y ν ell hn A k),
      coreConnection A c.val = S.boundary true →
      ∀ (a : CobordismPerturbations.ConnectionCore S),
      ∃ (Rbody : CobordismPerturbations.EndRestrictionOutput S
          (CobordismPerturbations.coreConnection S a))
        (off : ∀ (y : B) (t : Completion.PositiveTime),
          ASDGeometry.openEndMap (d := disk) true (y.val,t) ∉ range (Completion.surfaceMap disk))
        (c₂ : CobordismPerturbations.EquationCore S),
        ∀ (P : WeightedFamily Y) (_hP : SeriesAnalyticGoal P)
          (V : SmoothGradientOutput ν P) (i : ℕ),
          let pAtom : Perturbation := lp.single 1 i (P.weight i)
          ∃ χ : B → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ χ ∧
            IsCompact (tsupport χ) ∧ (∀ p ∈ curveSupportOfIndex P i, χ p = 1) ∧
            ∀ (t : Completion.PositiveTime) (ht : 1 < t.val),
              ∃ F : SmoothConnection Y, HasCompactSupport (testNormSquare ν F) ∧
                (∀ (p : B) (w : TangentSpace (𝓡 3) p), F.val p w =
                  χ p • actualOutgoingFixedTangentColorRead Y (ν : ℝ) p w
                    (actualMixedOutgoingEquationTape S c₂ off (t.val,p))) ∧
                HasDerivAt (fun r => seriesValue P pAtom (sameOriginalOutgoingBodyConnectionAtReal S a Rbody r))
                  (∫ p, tracePairingDensity ν (V.gradient pAtom (Rbody.connection true t ht)) F p
                    ∂patchedConeMeasure Y (ν : ℝ)) t.val

set_option maxHeartbeats 5000000 in
theorem the_same_original_outgoing_body_atom_has_its_actual_gauge_invariant_axial_velocity :
    ExpectedWholeB2798.{u} := by
  unfold ExpectedWholeB2798
  intro K disk ν omega S hGeom hFrames
  classical
  dsimp only
  intro ell k hn A c hCenter a
  let Y := ASDGeometry.endKnot (K := K) true
  let B := Complement Y
  obtain ⟨R,off,c₂,hCartan⟩ :=
    @the_same_Rbody_has_its_actual_all_tangent_cartan_rate K disk ν omega
      S hGeom hFrames ell k hn A c hCenter a
  let C := sameOriginalOutgoingBodyConnectionAtReal S a R
  obtain ⟨U₀,U₁,hU₀,hU₁,hCU⟩ :=
    same_Rbody_value_and_time_jet_are_the_original_joint_framed_rows S hGeom a R off hn
  obtain ⟨E₂,hE₂,hMix⟩ :=
    same_original_mixed_Cartan_read_has_its_joint_smooth_physical_representative S hGeom c₂ off
  have hReal (t : Completion.PositiveTime) (ht : 1 < t.val) :
      C t.val = R.connection true t ht := by
    unfold C sameOriginalOutgoingBodyConnectionAtReal
    rw [dite_eq_left ht]
  have hCN (t : Completion.PositiveTime) (ht : 1 < t.val) (y : B) (w : TangentSpace (𝓡 3) y) :
      (C t.val).val y w = actualOutgoingFixedTangentColorRead Y (ν : ℝ) y w (U₀ (y,t)) +
        (S.boundary true).val y w ∧ HasDerivAt (fun s => (C s).val y w)
          (actualOutgoingFixedTangentColorRead Y (ν : ℝ) y w (U₁ (y,t))) t.val := by
    exact ⟨by rw [hReal t ht]; exact (hCU t ht y w).1,(hCU t ht y w).2⟩
  refine ⟨R,off,c₂,?_⟩
  intro P hP V i
  let pAtom : Perturbation := lp.single 1 i (P.weight i)
  let P₀ := P.generator i
  have hAtom := (the_same_boundary_holonomy_atoms_keep_their_actual_physical_gradients
    Y ν hn (S.boundary true)).1 P i V
  have hAtomValue (D : SmoothConnection Y) : seriesValue P pAtom D = intrinsicValue P₀ D := hAtom.2.1 D
  have hSupport := hAtom.2.2.2.1
  obtain ⟨χ,hχ,hχcompact,hχone⟩ :=
    original_compact_tube_support_has_a_unit_testing_cutoff (curveSupportOfIndex P i) hSupport
  refine ⟨χ,hχ,hχcompact,hχone,?_⟩
  intro t ht
  let T := t.val
  let η := (T-1)/4
  have hη : 0 < η := by dsimp [η,T]; linarith
  have hRight : 1 + 2 * η < T := by dsimp [η,T]; linarith
  let Ct : ℝ → SmoothConnection Y := fun s => C (T+s)
  have hCt : Ct 0 = R.connection true t ht := by simp only [Ct,T,add_zero]; exact hReal t ht
  let M₂ : B → NativeBodySliceFiber := fun y => E₂ (y,t)
  have hM₂ : ContMDiff (𝓡 3) 𝓘(ℝ,NativeBodySliceFiber) ∞ M₂ :=
    hE₂.comp (contMDiff_id.prodMk contMDiff_const)
  obtain ⟨F,hF,hFcompact⟩ := original_physical_mixed_color_row_has_a_smooth_compact_test
    hn χ hχ hχcompact M₂ hM₂
  have hFullF (p : B) (w : TangentSpace (𝓡 3) p) :
      F.val p w = χ p • actualOutgoingFixedTangentColorRead Y (ν : ℝ) p w
        (actualMixedOutgoingEquationTape S c₂ off (T,p)) := by
    rw [hF,hMix p t ht]
  let Uτ := sameOutwardAxialComponent S a off t
  let τ (y : B) := Uτ y.val
  have hIncl : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : B → UnitS3) := contMDiff_subtype_val
  have hτ : ContMDiff (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ τ := by
    intro y
    exact (same_actual_body_axial_color_is_smooth_on_every_original_tube_germ S hGeom a off t ht y).comp y (hIncl y)
  have hτread (y : B) (w : TangentSpace (𝓡 3) y) :
      mvfderiv (𝓡 3) τ y w = mvfderiv (𝓡 3) Uτ y.val w := by
    have hd := (same_actual_body_axial_color_is_smooth_on_every_original_tube_germ S hGeom a off t ht y).mdifferentiableAt (by simp)
    have hi := hIncl.mdifferentiable (by simp) y
    have hq := congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] SU2HilbertTrace.HilbertSU2 => L w)
      (mvfderiv_comp y hd hi)
    rw [ContinuousLinearMap.comp_apply] at hq
    rw [same_original_boundary_inclusion_derivative_is_identity Y y] at hq
    exact hq
  obtain ⟨D,hB,hD,hJet,hDlit⟩ := same_Rbody_native_coframe_rows_give_the_actual_compact_transport_jet
    hn P₀ C (S.boundary true) U₀ U₁ hU₀.continuous hU₁.continuous hCN T η hη hRight
  let CK := Icc (-η) η ×ˢ Metric.closedBall (0 : ℂ) 1
  have hCK : IsCompact CK := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hDiskP (p : ℝ × ℂ) (hp : p ∈ CK) : ‖p.2‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hp.2
  have hL (j : Fin P₀.arity) (r : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
      actualIntrinsicTubePath P₀ Ct j (r,z) =
        curveCoefficientPath (𝓡 3) (Ct r).val (Ct r).property.2
          (P₀.tori.curve j z) (P₀.tori.curve_smooth j z hz) := by
    unfold actualIntrinsicTubePath
    rw [dite_eq_left hz]
  obtain ⟨d,hACont,hDCont,hPoint⟩ := actual_intrinsic_disk_current_and_jet_from_native_tube_paths
    P₀ Ct CK hCK hDiskP (actualIntrinsicTubePath P₀ Ct) D
    (actualIntrinsicTubePath_is_su2 P₀ Ct) hB hD hJet hL
  have hDiskJ (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) (s : ℝ) (hs : s ∈ Ioo (-η) η) :
      HasDerivAt (fun u => intrinsicIntegrand P₀ (Ct u) z) (d (s,z)) s :=
    hPoint (s,z) ⟨Ioo_subset_Icc_self hs,hz⟩
  have hPath (j : Fin P₀.arity) (z : ℂ) (hz : ‖z‖ ≤ 1) :
      let γ := P₀.tori.curve j z
      let hγ := P₀.tori.curve_smooth j z hz
      ∃ dB : MatrixTimePath,
        HasDerivAt (fun s => curveCoefficientPath (𝓡 3) (Ct s).val (Ct s).property.2 γ hγ) dB 0 ∧
        ∀ u,
          let y := γ u.val
          let w := realCurveTangent (𝓡 3) γ u.val
          let X := SU2HilbertTrace.toMatrix (τ y)
          let B := (Ct 0).val y w
          dB u = F.val y w + (SU2HilbertTrace.toMatrix (mvfderiv (𝓡 3) τ y w) + (B * X - X * B)) := by
    have h0 : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith,by linarith⟩
    have hzD : z ∈ Metric.closedBall (0 : ℂ) 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    refine ⟨D j (0,z),(hJet j (0,z) ⟨h0,hzD⟩).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => (hL j s z hz).symm),?_⟩
    intro u
    let y := P₀.tori.curve j z u.val
    let w := realCurveTangent (𝓡 3) (P₀.tori.curve j z) u.val
    have hy : y ∈ curveSupportOfIndex P i := curvePoint_mem_curveSupportOfIndex P i j z hz u
    have hdU : D j (0,z) u = actualOutgoingFixedTangentColorRead Y (ν : ℝ) y w (U₁ (y,t)) := by
      let t0 : Completion.PositiveTime := ⟨T+0, by
        change (0 : ℝ) < T+0
        simpa only [T,add_zero] using (lt_trans zero_lt_one ht)⟩
      have ht0 : t0 = t := Subtype.ext (add_zero T)
      have hh := hDlit j 0 z h0 hz u
      change D j (0,z) u = actualOutgoingFixedTangentColorRead Y (ν : ℝ) y w (U₁ (y,t0)) at hh
      exact hh.trans (congrArg (fun q : Completion.PositiveTime =>
        actualOutgoingFixedTangentColorRead Y (ν : ℝ) y w (U₁ (y,q))) ht0)
    change D j (0,z) u = F.val y w + (SU2HilbertTrace.toMatrix (mvfderiv (𝓡 3) τ y w) +
      ((Ct 0).val y w * SU2HilbertTrace.toMatrix (τ y) - SU2HilbertTrace.toMatrix (τ y) * (Ct 0).val y w))
    rw [hdU, (hCN t ht y w).2.unique (hCartan t ht y w), map_add,
      hFullF y w,hχone y hy,one_smul,hτread y w,hCt]
    have hh := same_actual_Cartan_axial_tape_is_the_native_matrix_covariant_row S a R off hn t ht y w
    exact congrArg (fun M => actualOutgoingFixedTangentColorRead Y (ν : ℝ) y w
      (actualMixedOutgoingEquationTape S c₂ off (T,y)) + M) hh
  obtain ⟨v,hMoving,hAffine⟩ := original_intrinsic_moving_disk_uses_the_same_curvature_affine_velocity
    P₀ Ct F τ hτ (fun s z => d (s,z)) η hη hACont hDCont hDiskJ hPath
  obtain ⟨L,hPair,hDer,_⟩ :=
    actualGradientHasItsContinuousWeakPairing P hP hn V (R.connection true t ht) F hFcompact
  have hAffReal : HasDerivAt (fun s => intrinsicValue P₀ (affineLine (Ct 0) F s)) (L pAtom) 0 := by
    rw [hCt]
    exact (hDer pAtom).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (hAtomValue _).symm)
  have hv : v = L pAtom := hAffine.unique hAffReal
  have hShift : HasDerivAt (fun r : ℝ => r - t.val) 1 t.val :=
    (hasDerivAt_id' t.val).sub_const t.val
  have hShiftCenter : (0 : ℝ) = (fun r : ℝ => r - t.val) t.val := (sub_self t.val).symm
  have hMoved : HasDerivAt (fun r : ℝ => intrinsicValue P₀ (Ct (r-t.val))) v t.val := by
    have hh := HasDerivAt.scomp_of_eq (h := fun r : ℝ => r - t.val) t.val hMoving hShift hShiftCenter
    simpa only [Function.comp_def,one_smul] using hh
  have hMoved' := hMoved.congr_deriv (hv.trans (hPair pAtom))
  refine ⟨F,hFcompact,hFullF,hMoved'.congr_of_eventuallyEq ?_⟩
  apply Filter.Eventually.of_forall
  intro r
  change seriesValue P pAtom (C r) = intrinsicValue P₀ (C (t.val + (r - t.val)))
  exact (hAtomValue (C r)).trans (congrArg (fun s : ℝ => intrinsicValue P₀ (C s)) (by ring))

end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity

namespace KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity
open Lean in
run_cmd do
  let n := ``the_same_original_outgoing_body_atom_has_its_actual_gauge_invariant_axial_velocity
  let some cc := (← getEnv).find? n | throwError "original B2798 weighted physical velocity declaration absent"
  let some proof := cc.value? (allowOpaque := true) | throwError "actual B2798 native proof body absent"
  let ax ← collectAxioms n
  let std := #[``Classical.choice,``propext,``Quot.sound]
  unless !cc.type.hasSorry && !proof.hasSorry && !proof.hasMVar && ax.all std.contains do
    throwError "original B2798 not recursively native-standard closed"
  let paths : Array (Name × Nat) := #[
    (``the_same_Rbody_has_its_actual_all_tangent_cartan_rate,14),
    (``KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients.the_same_boundary_holonomy_atoms_keep_their_actual_physical_gradients,4),
    (``KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualContinuousWeakPairing.actualGradientHasItsContinuousWeakPairing,9),
    (``original_intrinsic_moving_disk_uses_the_same_curvature_affine_velocity,13)]
  for (head,arity) in paths do
    let some app := proof.find? (fun e => e.isApp && e.getAppFn.isConstOf head && e.getAppArgs.size ≥ arity) |
      throwError m!"missing original actual saturated B2798 path {head} arity {arity}"
    logInfo m!"B2798_GENUINE_SAME_PHYSICAL_WEIGHTED_ATOM_CALL {head} argc={app.getAppArgs.size} STD3"
end KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity
