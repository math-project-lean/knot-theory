import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualStrongPhysicalSecants
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradientKernelSupport
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualGaugeCovariance
import KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedFirstVariation
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryGlobalSobolevPerturbationExtension
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
import KnotHolonomy.ProofExecution20261113.OriginalSignedSliceNormReadsTheActualSpatialAndTemporalRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

open Set Filter Topology MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel
open KnotHolonomy.ProofExecution20261113.B2825NativeVolterraTimeMassBounds
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open private actual_mul_norm_le_two actual_adjoint_norm_le from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryGlobalSobolevPerturbationExtension
open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
open Bundle Manifold
open scoped ENNReal ContDiff Manifold BigOperators
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofExecution20261113.B2822ExplicitDiskSecondRow
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
open KnotHolonomy.ProofExecution20261113.B2825ActualDiskDirectionMassPhysicalL2
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedFirstVariation

open private affineLine_eval from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity
open private total_direction_masses_controlled totalDirectionalMass totalDirectionalMass_nonneg
  one_mass_le_total nonnegative_holder_real_lp_two from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
open scoped _root_.Topology NNReal
open KnotHolonomy.ProofExecution20261113
open OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
open OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
open OriginalBoundaryHolonomyL1GradientsHaveTheirActualStrongPhysicalSecants
open OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient
open OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport
open SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act Gauge)
open private traceSum from KnotHolonomy.ProofExecution20261113.OriginalSignedSliceNormReadsTheActualSpatialAndTemporalRows
open private tracePairingIntegral tracePairingIntegral_affineLine from KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity
open private actual_global_physical_L2_of_original_compact_pairings physical_square_is_continuous
  exact_param_hasSum_norm from KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualStrongPhysicalSecants
open private actual_operator_mass_smul actual_disk_density_abs_bound
  original_signed_disk_total_value_uniform_bound actual_atom_derivative_on_compact_line from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
open private actualCompactTransport_norm actualCompactTransportAdjoint_norm from KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
open private adjointDirection adjointDirection_inv_cancel adjoint_test_support act_affineLine from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualGaugeCovariance

set_option synthInstance.maxHeartbeats 100000
namespace KnotHolonomy.ProofExecution20261113.OriginalRetainedAnchorsHaveTheirUniformPhysicalGradient

def compactAtomRate {K : Representative} (g : IntrinsicGenerator K)
    (A W : SmoothConnection K) : ℝ :=
  deriv (fun t : ℝ => intrinsicValue g (affineLine A W t)) 0

def nativeDifference {K : Representative} (A B : SmoothConnection K) : SmoothConnection K :=
  affineLine A B (-1)

def physicalAtomColumn {K : Representative} (ν : ℕ)
    (g : IntrinsicGenerator K) (c : ℝ) : Prop :=
  0 ≤ c ∧
  (∀ A, |intrinsicValue g A| ≤ c) ∧
  (∀ A W : SmoothConnection K, HasCompactSupport (testNormSquare ν W) → ∀ s t : ℝ,
    |intrinsicValue g (affineLine A W t) - intrinsicValue g (affineLine A W s)| ≤
      c * actualPhysicalTestL2 ν W * |t - s|) ∧
  ∀ A A₀ : SmoothConnection K,
    originalPhysicalL2Finite ν (nativeDifference A A₀) →
    ∀ W : SmoothConnection K, HasCompactSupport (testNormSquare ν W) →
      |compactAtomRate g A W - compactAtomRate g A₀ W| ≤
        c * actualPhysicalTestL2 ν (nativeDifference A A₀) * actualPhysicalTestL2 ν W

def activeAnchor {K : Representative} (ν : ℕ) (P : WeightedFamily K)
    (π₀ : Perturbation) (Z : SmoothConnection K) : Prop :=
  ∀ i : ℕ, π₀ i ≠ 0 → ∀ W : SmoothConnection K,
    HasCompactSupport (testNormSquare ν W) → compactAtomRate (P.generator i) Z W = 0

def UniformPhysicalGradientOnEveryRetainedAnchor : Prop :=
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    ∃ D : IntrinsicGenerator K → ℝ,
      (∀ g, physicalAtomColumn ν g (D g)) ∧
      ∀ P : WeightedFamily K, (∀ i, D (P.generator i) ≤ P.weight i) →
      ∀ V : SmoothGradientOutput ν P,
      (∀ A : SmoothConnection K, ∀ «π» ρ : Perturbation, ∀ s t : ℝ,
        (V.gradient (s • «π» + t • ρ) A).val =
          s • (V.gradient «π» A).val + t • (V.gradient ρ A).val) ∧
      ∀ (π₀ : Perturbation) (A : SmoothConnection K),
        let μ := patchedConeMeasure K (ν : ℝ)
        ∃ G : Lp Triples 2 μ,
          (∀ᵐ y ∂μ, G y = formRows ν (V.gradient π₀ A) y) ∧
          ‖G‖ ≤ 2 * ‖π₀‖ ∧
          (∀ (A₀ : SmoothConnection K) (a : Lp Triples 2 μ),
            (∀ᵐ y ∂μ, a y = formRows ν A y - formRows ν A₀ y) →
            ∃ G₀ : Lp Triples 2 μ,
              (∀ᵐ y ∂μ, G₀ y = formRows ν (V.gradient π₀ A₀) y) ∧
              ‖G - G₀‖ ≤ 4 * ‖π₀‖ * ‖a‖) ∧
          (∀ (Z : SmoothConnection K) (g : SmoothGauge K), activeAnchor ν P π₀ Z →
            (∀ y, formRows ν (V.gradient π₀ (act g Z)) y = 0) ∧
            ∀ a : Lp Triples 2 μ,
              (∀ᵐ y ∂μ, a y = formRows ν A y - formRows ν (act g Z) y) →
              ‖G‖ ≤ 4 * ‖π₀‖ * ‖a‖)

private abbrev mass (D : MatrixTimePath) :=
  actualTimeCoefficientMass (matrixMultiplicationPath D)

private theorem mass_nonneg (D : MatrixTimePath) : 0 ≤ mass D :=
  actualTimeCoefficientMass_nonnegative _

private theorem nativeInsertion (A V D : MatrixTimePath) (a b : ℝ)
    (hA : ∀ s, ‖A s‖ ≤ a) (hV : ∀ s, ‖V s‖ ≤ b) (t : I) :
    ‖matrixTimePrimitive (actualOrderedInsertion A V D) t‖ ≤
      2 * a * b * mass D := by
  have ha := (norm_nonneg _).trans (hA 0)
  have hb := (norm_nonneg _).trans (hV 0)
  let f := matrixTimeExtend (actualOrderedInsertion A V D)
  let q := actualTimeCoefficientNorm (matrixMultiplicationPath D)
  have hq : Continuous q := actualTimeCoefficientNorm_continuous _
  have hPoint (s : ℝ) : ‖f s‖ ≤ 2 * a * b * q s := by
    let u : I := projIcc 0 1 zero_le_one s
    change ‖actualOrderedInsertion A V D u‖ ≤ 2 * a * b * ‖matrixMultiplicationPath D u‖
    rw [actualOrderedInsertion_apply, mul_assoc, ← matrixMultiplicationPath_apply D u (V u)]
    have hr := ((matrixMultiplicationPath D u).le_opNorm (V u)).trans
      (mul_le_mul_of_nonneg_left (hV u) (norm_nonneg (matrixMultiplicationPath D u)))
    calc
      _ ≤ 2 * ‖A u‖ * ‖matrixMultiplicationPath D u (V u)‖ := actual_mul_norm_le_two _ _
      _ ≤ 2 * a * (‖matrixMultiplicationPath D u‖ * b) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hA u) (by norm_num)) hr (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [matrixTimePrimitive_apply]
  change ‖∫ s in (0 : ℝ)..(t:ℝ), f s‖ ≤ 2 * a * b * mass D
  calc
    _ ≤ ∫ s in (0 : ℝ)..(t:ℝ), ‖f s‖ :=
      intervalIntegral.norm_integral_le_integral_norm t.property.1
    _ ≤ ∫ s in (0 : ℝ)..(t:ℝ), 2 * a * b * q s :=
      intervalIntegral.integral_mono_on t.property.1
        (f.continuous.norm.intervalIntegrable _ _)
        ((continuous_const.mul hq).intervalIntegrable _ _) (fun s _ => hPoint s)
    _ = 2 * a * b * ∫ s in (0 : ℝ)..(t:ℝ), q s := by rw [intervalIntegral.integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hq.intervalIntegrable 0 1)) (by positivity)

theorem nativeSecant (B C : MatrixTimePath)
    (hB : ∀ t, B t ∈ su2) (hC : ∀ t, C t ∈ su2) (t : I) :
    ‖actualCompactTransport C hC t - actualCompactTransport B hB t‖ ≤
      4 * mass (B-C) := by
  rw [the_actual_unitary_transport_difference_is_its_ordered_volterra_integral]
  apply (actual_mul_norm_le_two _ _).trans
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (actualCompactTransport_norm B hB t) (by norm_num))
    (nativeInsertion _ _ _ _ _ (actualCompactTransportAdjoint_norm B hB)
      (actualCompactTransport_norm C hC) t) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem nativeMixedTransport (B C F G : MatrixTimePath)
    (hB : ∀ t, B t ∈ su2) (hC : ∀ t, C t ∈ su2)
    (hF : ∀ t, F t ∈ su2) (hG : ∀ t, G t ∈ su2)
    (eq : B - C = F - G) :
    ‖(actualCompactTransport C hC 1 - actualCompactTransport B hB 1) -
      (actualCompactTransport G hG 1 - actualCompactTransport F hF 1)‖ ≤
      48 * mass (F-B) * mass (B-C) := by
  let U := actualCompactTransport B hB
  let V := actualCompactTransport C hC
  let S := actualCompactTransport F hF
  let T := actualCompactTransport G hG
  let X := actualCompactTransportAdjoint B hB
  let Y := actualCompactTransportAdjoint F hF
  let D := B-C
  let J (A W : MatrixTimePath) := matrixTimePrimitive (actualOrderedInsertion A W D) (1:I)
  have hsub : J X V - J Y T = J (X-Y) V + J Y (V-T) := by
    have hadd : actualOrderedInsertion X V D - actualOrderedInsertion Y T D =
        actualOrderedInsertion (X-Y) V D + actualOrderedInsertion Y (V-T) D := by
      apply ContinuousMap.ext
      intro u
      simp only [ContinuousMap.sub_apply,ContinuousMap.add_apply,actualOrderedInsertion_apply,
        sub_mul,mul_sub]
      abel
    change matrixTimePrimitiveCLM (actualOrderedInsertion X V D) (1:I) -
      matrixTimePrimitiveCLM (actualOrderedInsertion Y T D) (1:I) =
      matrixTimePrimitiveCLM (actualOrderedInsertion (X-Y) V D) (1:I) +
      matrixTimePrimitiveCLM (actualOrderedInsertion Y (V-T) D) (1:I)
    exact congrArg (fun f : MatrixTimePath => f (1:I))
      (((matrixTimePrimitiveCLM.map_sub _ _).symm.trans
        (congrArg matrixTimePrimitiveCLM hadd)).trans (matrixTimePrimitiveCLM.map_add _ _))
  have hdx (t : I) : ‖(X-Y) t‖ ≤ 4 * mass (F-B) := by
    change ‖(U t)ᴴ - (S t)ᴴ‖ ≤ _
    rw [← Matrix.conjTranspose_sub]
    exact (actual_adjoint_norm_le _).trans (nativeSecant F B hF hB t)
  have hdv (t : I) : ‖(V-T) t‖ ≤ 4 * mass (F-B) := by
    have he : G-C = F-B := by rw [show G-C = (F-B) + ((B-C) - (F-G)) by abel,eq,sub_self,add_zero]
    exact (nativeSecant G C hG hC t).trans_eq (by rw [he])
  have hJ : ‖J X V - J Y T‖ ≤ 16 * mass (F-B) * mass D := by
    rw [hsub]
    apply (norm_add_le _ _).trans
    exact (add_le_add
      (nativeInsertion _ _ D _ _ hdx (actualCompactTransport_norm C hC) 1)
      (nativeInsertion _ _ D _ _ (actualCompactTransportAdjoint_norm F hF) hdv 1)).trans_eq (by ring)
  rw [the_actual_unitary_transport_difference_is_its_ordered_volterra_integral,
    the_actual_unitary_transport_difference_is_its_ordered_volterra_integral, ← eq]
  change ‖U 1 * J X V - S 1 * J Y T‖ ≤ _
  rw [show U 1 * J X V - S 1 * J Y T =
    (U 1 - S 1) * J X V + S 1 * (J X V - J Y T) by rw [sub_mul,mul_sub]; abel]
  apply (norm_add_le _ _).trans
  have h₀ := mass_nonneg (F-B)
  have h₁ := (actual_mul_norm_le_two (U 1-S 1) (J X V)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (nativeSecant F B hF hB 1) (by norm_num))
      (nativeInsertion X V D 1 1 (actualCompactTransportAdjoint_norm B hB)
        (actualCompactTransport_norm C hC) 1) (norm_nonneg _) (by positivity))
  have h₂ := (actual_mul_norm_le_two (S 1) (J X V - J Y T)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (actualCompactTransport_norm F hF 1) (by norm_num))
      hJ (norm_nonneg _) (by norm_num))
  exact (add_le_add h₁ h₂).trans_eq (by unfold D; ring)

theorem ambientMixed {m : ℕ} (F : AmbientClassFunction m) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ U V U₀ V₀ : Fin m → Matrix2,
      ‖U‖ ≤ 1 → ‖V‖ ≤ 1 → ‖U₀‖ ≤ 1 → ‖V₀‖ ≤ 1 →
      ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y →
        ‖U-U₀‖ ≤ 4*X → ‖V-V₀‖ ≤ 4*X → ‖V-U‖ ≤ 4*Y →
        ‖(V-U)-(V₀-U₀)‖ ≤ 48*X*Y →
        |(F.scalar V - F.scalar U) - (F.scalar V₀ - F.scalar U₀)| ≤ c * X * Y := by
  let E := Fin m → Matrix2
  let ball := Metric.closedBall (0 : E) 1
  let d := fderiv ℝ F.scalar
  have hcom : IsCompact ball := isCompact_closedBall _ _
  have hN : ball.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hD : ContDiff ℝ 1 d := F.smooth.fderiv_right (by simp)
  obtain ⟨x₀,_,h₀⟩ := hcom.exists_isMaxOn hN hD.continuous.norm.continuousOn
  obtain ⟨x₁,_,h₁⟩ := hcom.exists_isMaxOn hN
    (hD.continuous_fderiv (by simp)).norm.continuousOn
  let M := ‖d x₀‖
  let L := ‖fderiv ℝ d x₁‖
  have hM : 0 ≤ M := norm_nonneg _
  have hL : 0 ≤ L := norm_nonneg (fderiv ℝ d x₁)
  have lip (U V : E) (hU : U ∈ ball) (hV : V ∈ ball) :
      ‖d U - d V‖ ≤ L * ‖U-V‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hD.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
      (fun _ hx => h₁ hx) (convex_closedBall _ _) hV hU
  refine ⟨16*L+48*M, by positivity, ?_⟩
  intro U V U₀ V₀ hU hV hU₀ hV₀ X Y hX hY hbase hend hstep hmix
  let seg (u v : E) (t : ℝ) := u + t • (v-u)
  have he (u v : E) (t : ℝ) : seg u v t = (1-t) • u + t • v := by
    unfold seg
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hseg (u v : E) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      seg u v t ∈ ball := by
    rw [he]
    exact (convex_closedBall (0:E) 1) (by simpa [Metric.mem_closedBall] using hu)
      (by simpa [Metric.mem_closedBall] using hv) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖seg U V t - seg U₀ V₀ t‖ ≤ 4 * X := by
    rw [he,he,add_sub_add_comm,← smul_sub,← smul_sub]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht.1,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hend ht.1)).trans_eq (by ring)
  let φ (t : ℝ) := F.scalar (seg U V t) - F.scalar (seg U₀ V₀ t)
  let ψ (t : ℝ) := d (seg U V t) (V-U) - d (seg U₀ V₀ t) (V₀-U₀)
  have hAt (u v : E) (t : ℝ) :
      HasDerivAt (fun s => F.scalar (seg u v s)) (d (seg u v t) (v-u)) t := by
    have hLine : HasDerivAt (seg u v) (v-u) t := by
      simpa only [seg,one_smul] using (((hasDerivAt_id' t).smul_const (v-u)).const_add u)
    exact (F.smooth.differentiable (by simp) (seg u v t)).hasFDerivAt.comp_hasDerivAt t hLine
  have hφ (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt φ (ψ t) (Icc (0:ℝ) 1) t :=
    ((hAt U V t).sub (hAt U₀ V₀ t)).hasDerivWithinAt
  have hψ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖ψ t‖ ≤ (16*L + 48*M)*X*Y := by
    let P := d (seg U V t)
    let Q := d (seg U₀ V₀ t)
    have hq : ‖Q‖ ≤ M := h₀ (hseg U₀ V₀ hU₀ hV₀ t ht)
    have hd : ‖P-Q‖ ≤ L*(4*X) :=
      (lip _ _ (hseg U V hU hV t ht) (hseg U₀ V₀ hU₀ hV₀ t ht)).trans
        (mul_le_mul_of_nonneg_left (hs t ht) hL)
    have heq : ψ t = (P-Q) (V-U) + Q ((V-U)-(V₀-U₀)) := by
      rw [ContinuousLinearMap.sub_apply, map_sub Q (V-U) (V₀-U₀)]
      change P (V-U) - Q (V₀-U₀) = _
      abel
    rw [heq]
    apply (norm_add_le _ _).trans
    exact (add_le_add
      (((P-Q).le_opNorm _).trans (mul_le_mul hd hstep (norm_nonneg _) (by positivity)))
      ((Q.le_opNorm _).trans (mul_le_mul hq hmix (norm_nonneg _) hM))).trans_eq (by ring)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ hψ (convex_Icc (0:ℝ) 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have seg₁ (u v : E) : seg u v 1 = v := by rw [he, sub_self, zero_smul, one_smul, zero_add]
  have seg₀ (u v : E) : seg u v 0 = u := by simp [seg]
  simp only [φ,seg₀,seg₁,sub_zero,Real.norm_eq_abs,abs_one,mul_one] at h
  rw [show (F.scalar V - F.scalar U) - (F.scalar V₀ - F.scalar U₀) =
    (F.scalar V - F.scalar V₀) - (F.scalar U - F.scalar U₀) by abel]
  exact h

set_option maxHeartbeats 750000 in
theorem tupleMixed (K : Representative) (g : IntrinsicGenerator K)
    (A A₀ W : SmoothConnection K) (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    let H := nativeDifference A A₀
    let X := totalDirectionalMass K g H z
    let Y := |t| * totalDirectionalMass K g W z
    let E := fun B (j : Fin g.arity) => (intrinsicHolonomyTuple g B z hz j : Matrix2)
    let U := E A
    let V := E (affineLine A W t)
    let U₀ := E A₀
    let V₀ := E (affineLine A₀ W t)
    ‖U-U₀‖ ≤ 4*X ∧ ‖V-V₀‖ ≤ 4*X ∧ ‖V-U‖ ≤ 4*Y ∧
      ‖(V-U)-(V₀-U₀)‖ ≤ 48*X*Y := by
  intro H X Y E U V U₀ V₀
  let Z : UnitDisk := ⟨z,hz⟩
  let Q (B : SmoothConnection K) (i : Fin g.arity) := actualOriginalDiskCurve K g B i Z
  have hQ (B : SmoothConnection K) (i : Fin g.arity) (u : I) : Q B i u ∈ su2 := by
    simpa only [Q,actualOriginalDiskCurve,curveCoefficientPath_apply,Z] using
      B.property.1 (g.tori.curve i z u.val) (realCurveTangent (𝓡 3) (g.tori.curve i z) u.val)
  have hE (B : SmoothConnection K) (i : Fin g.arity) :
      E B i = actualCompactTransport (Q B i) (hQ B i) 1 := by
    unfold E intrinsicHolonomyTuple curveHolonomy Q actualOriginalDiskCurve
    rfl
  have hX : 0 ≤ X := totalDirectionalMass_nonneg K g H z
  have hY : 0 ≤ Y := mul_nonneg (abs_nonneg _) (totalDirectionalMass_nonneg K g W z)
  have hpoint (i : Fin g.arity) :
      ‖U i - U₀ i‖ ≤ 4*X ∧ ‖V i - V₀ i‖ ≤ 4*X ∧ ‖V i - U i‖ ≤ 4*Y ∧
      ‖(V i-U i)-(V₀ i-U₀ i)‖ ≤ 48*X*Y := by
    let B := Q A i
    let C := Q (affineLine A W t) i
    let F := Q A₀ i
    let G := Q (affineLine A₀ W t) i
    have eq (R : SmoothConnection K) : Q R i - Q (affineLine R W t) i = (-t) • Q W i := by
      apply ContinuousMap.ext
      intro s
      change Q R i s - Q (affineLine R W t) i s = (-t) • Q W i s
      simp only [Q,actualOriginalDiskCurve,curveCoefficientPath_apply,affineLine_eval]
      rw [neg_smul]
      abel
    have eq' : F-B = (-1:ℝ) • Q H i := by
      apply ContinuousMap.ext
      intro s
      change F s - B s = (-1:ℝ) • Q H i s
      simp only [F,B,Q,H,nativeDifference,actualOriginalDiskCurve,
        curveCoefficientPath_apply,affineLine_eval]
      simp only [neg_smul,one_smul]
      abel
    have hD : B-C = F-G := (eq A).trans (eq A₀).symm
    have hD' : G-C = F-B := by rw [show G-C = (F-B)+((B-C)-(F-G)) by abel,hD,sub_self,add_zero]
    have hMass (R : SmoothConnection K) : mass (Q R i) ≤ totalDirectionalMass K g R z := by
      simpa only [mass,Q,Z,sameOriginalDiskTimeMass,dif_pos hz] using one_mass_le_total K g R z i
    have hH : mass (F-B) ≤ X := by
      rw [eq', mass, actual_operator_mass_smul, abs_neg, abs_one,one_mul]
      exact hMass H
    have hW : mass (B-C) ≤ Y := by
      rw [show B-C = _ from eq A,mass,actual_operator_mass_smul,abs_neg]
      exact mul_le_mul_of_nonneg_left (hMass W) (abs_nonneg _)
    have hG := hQ (affineLine A₀ W t) i
    have hC := hQ (affineLine A W t) i
    have hB := hQ A i
    have hF := hQ A₀ i
    have h1 := (nativeSecant F B hF hB 1).trans
      (mul_le_mul_of_nonneg_left hH (by norm_num))
    have hGC : mass (G-C) ≤ X := by rw [hD']; exact hH
    have h2 := (nativeSecant G C hG hC 1).trans
      (mul_le_mul_of_nonneg_left hGC (by norm_num))
    have h3 := (nativeSecant B C hB hC 1).trans
      (mul_le_mul_of_nonneg_left hW (by norm_num))
    have h4 := (nativeMixedTransport B C F G hB hC hF hG hD).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hH (by norm_num)) hW (mass_nonneg _) (mul_nonneg (by norm_num) hX))
    dsimp only [U,V,U₀,V₀]
    simp only [hE]
    exact ⟨h1,h2,h3,h4⟩
  have h4X : 0 ≤ 4 * X := mul_nonneg (by norm_num) hX
  have h4Y : 0 ≤ 4 * Y := mul_nonneg (by norm_num) hY
  have h48 : 0 ≤ 48 * X * Y := mul_nonneg (mul_nonneg (by norm_num) hX) hY
  exact ⟨(pi_norm_le_iff_of_nonneg h4X).2 fun i => (hpoint i).1,
    (pi_norm_le_iff_of_nonneg h4X).2 fun i => (hpoint i).2.1,
    (pi_norm_le_iff_of_nonneg h4Y).2 fun i => (hpoint i).2.2.1,
    (pi_norm_le_iff_of_nonneg h48).2 fun i => (hpoint i).2.2.2⟩

theorem nativeNoncompactMass (K : Representative) (P : IntrinsicGenerator K)
    (ν : ℕ) (hν : 0 < (ν:ℝ)) :
    let μD := (volume : Measure ℂ).restrict (Metric.closedBall (0:ℂ) 1)
    ∃ B : ℝ, 0 ≤ B ∧ ∀ H : SmoothConnection K, originalPhysicalL2Finite ν H →
      MemLp (totalDirectionalMass K P H) 2 μD ∧
      (eLpNorm (totalDirectionalMass K P H) 2 μD).toReal ≤ B * actualPhysicalTestL2 ν H := by
  classical
  intro μD
  let μ := patchedConeMeasure K (ν:ℝ)
  have hp := the_original_disk_time_mass_bound_uses_its_actual_native_physical_L2_only K P ν hν
  choose C hC hMass using hp
  let B := ∑ i : Fin P.arity, C i
  have hB : B < ⊤ := ENNReal.sum_lt_top.mpr fun i _ => hC i
  refine ⟨B.toReal,ENNReal.toReal_nonneg,?_⟩
  intro H hH
  have hA : ∀ i : Fin P.arity, MemLp (sameOriginalDiskTimeMass K P H i) 2 μD :=
    fun i => (hMass i H hH).1
  have hS : MemLp (totalDirectionalMass K P H) 2 μD :=
    memLp_finsetSum Finset.univ (fun i _ => hA i)
  let G := physicalOriginalTestMagnitude ν H
  have hG : MemLp G 2 μ := hH
  have hE : eLpNorm (totalDirectionalMass K P H) 2 μD ≤ B * eLpNorm G 2 μ := calc
    _ ≤ ∑ i : Fin P.arity, eLpNorm (sameOriginalDiskTimeMass K P H i) 2 μD :=
      by
        have heq : (∑ i : Fin P.arity, sameOriginalDiskTimeMass K P H i) =
            totalDirectionalMass K P H := by
          funext z
          simp [totalDirectionalMass,Finset.sum_apply]
        rw [← heq]
        exact eLpNorm_sum_le (μ:=μD) (p:=(2:ℝ≥0∞)) (s:=Finset.univ)
          (f:=fun i : Fin P.arity => sameOriginalDiskTimeMass K P H i) (by norm_num)
    _ ≤ ∑ i : Fin P.arity, C i * eLpNorm G 2 μ := Finset.sum_le_sum fun i _ => (hMass i H hH).2
    _ = _ := by rw [← Finset.sum_mul]
  refine ⟨hS,?_⟩
  have hR := (ENNReal.toReal_le_toReal hS.eLpNorm_lt_top.ne
    (ENNReal.mul_lt_top hB hG.eLpNorm_lt_top).ne).2 hE
  rw [ENNReal.toReal_mul] at hR
  exact hR

set_option maxHeartbeats 750000 in
theorem atomCost (K : Representative) (ν : ℕ) (hν : 0 < (ν:ℝ)) (g : IntrinsicGenerator K) :
    ∃ c : ℝ, physicalAtomColumn ν g c := by
  obtain ⟨F,_,_,hF,-⟩ :=
    the_same_original_boundary_intrinsic_generator_has_its_actual_ambient_class_derivative K g
  obtain ⟨c,hc,hMix⟩ := ambientMixed F
  obtain ⟨d,hd,hD⟩ := actual_disk_density_abs_bound K g
  obtain ⟨b,hb,hB⟩ := nativeNoncompactMass K g ν hν
  obtain ⟨b₀,hb₀,hVal₀⟩ := original_signed_disk_total_value_uniform_bound K g
  obtain ⟨b₁,hb₁,hFirst⟩ := original_signed_disk_atom_has_absolute_compact_physical_first_secants K ν hν g
  let C := max (max b₀ b₁) (d * c * b * b)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdC : d * c * b * b ≤ C := le_max_right _ _
  refine ⟨C,hC,fun A => (hVal₀ A).trans ((le_max_left _ b₁).trans (le_max_left _ _)),?_,?_⟩
  · intro A W hW s t
    exact (hFirst A W hW s t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right b₀ _).trans (le_max_left _ _))
        ENNReal.toReal_nonneg) (abs_nonneg _))
  intro A A₀ hH W hW
  let H := nativeDifference A A₀
  let X := totalDirectionalMass K g H
  let Y := totalDirectionalMass K g W
  let disk := Metric.closedBall (0:ℂ) 1
  let μ := (volume : Measure ℂ).restrict disk
  obtain ⟨hX,hXb⟩ := hB H hH
  obtain ⟨hY,hYb⟩ := hB W (physical_testMagnitude_memLp ν hν W hW)
  let B (Z : SmoothConnection K) (t : ℝ) := intrinsicIntegrand g (affineLine Z W t)
  let f (Z : SmoothConnection K) (t : ℝ) := intrinsicValue g (affineLine Z W t)
  have hInt (Z : SmoothConnection K) (t : ℝ) : Integrable (B Z t) volume :=
    ((the_same_original_boundary_intrinsic_generator_has_its_actual_integrated_first_variation
      K g 1 Z (fun _ => W)).2.1 (fun _ => t)).1
  have h0 (Z : SmoothConnection K) : affineLine Z W 0 = Z := by
    apply Subtype.ext
    funext p
    apply ContinuousLinearMap.ext
    intro v
    rw [affineLine_eval,zero_smul,add_zero]
  have hHolder := nonnegative_holder_real_lp_two μ X Y hX hY
    (totalDirectionalMass_nonneg K g H) (totalDirectionalMass_nonneg K g W)
  have four (t : ℝ) :
      |(f A t - f A 0) - (f A₀ t - f A₀ 0)| ≤
        C * actualPhysicalTestL2 ν H * actualPhysicalTestL2 ν W * |t| := by
    let row := fun z => (B A t z - B A 0 z) - (B A₀ t z - B A₀ 0 z)
    let q := d*c*|t|
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hpoint (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖row z‖ ≤ q * (X z * Y z) := by
      let T (Z : SmoothConnection K) := intrinsicHolonomyTuple g Z z hz
      let E (Z : SmoothConnection K) := fun i => (T Z i : Matrix2)
      have hE (Z : SmoothConnection K) : ‖E Z‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => actual_su2_norm_le_one (T Z i)
      have hx : 0 ≤ X z := totalDirectionalMass_nonneg K g H z
      have hy : 0 ≤ Y z := totalDirectionalMass_nonneg K g W z
      obtain ⟨h₀,h₁,h₂,h₃⟩ := tupleMixed K g A A₀ W t z hz
      have hVal := hMix (E A) (E (affineLine A W t)) (E A₀) (E (affineLine A₀ W t))
        (hE A) (hE (affineLine A W t)) (hE A₀) (hE (affineLine A₀ W t))
        (X z) (|t| * Y z) hx (mul_nonneg (abs_nonneg t) hy) h₀ h₁ h₂ h₃
      have he (Z : SmoothConnection K) : F.scalar (E Z) = g.class_function.scalar (T Z) := hF (T Z)
      simp only [he] at hVal
      simp only [row,B,h0,intrinsicIntegrand,dif_pos hz,← mul_sub,norm_mul,Real.norm_eq_abs]
      exact (mul_le_mul (hD z hz) hVal (abs_nonneg _) hd).trans_eq (by dsimp [q]; ring)
    have hcut : disk.indicator row = row := by
      funext z
      by_cases hz : z ∈ disk
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz]
        have hn : ¬ ‖z‖ ≤ 1 := by simpa [disk,Metric.mem_closedBall,dist_zero_right] using hz
        simp [row,B,intrinsicIntegrand,hn]
    have hrow : ∀ᵐ z ∂μ, ‖row z‖ ≤ q * (X z * Y z) :=
      (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun z hz =>
        hpoint z (by simpa [disk,Metric.mem_closedBall,dist_zero_right] using hz)
    have hi : Integrable (fun z => X z * Y z) μ := hX.integrable_mul hY
    change |((∫ z, B A t z) - ∫ z, B A 0 z) - ((∫ z, B A₀ t z) - ∫ z, B A₀ 0 z)| ≤ _
    have hIA : Integrable (fun z => B A t z - B A 0 z) volume :=
      (hInt A t).sub (hInt A 0)
    have hIB : Integrable (fun z => B A₀ t z - B A₀ 0 z) volume :=
      (hInt A₀ t).sub (hInt A₀ 0)
    rw [← integral_sub (hInt A t) (hInt A 0), ← integral_sub (hInt A₀ t) (hInt A₀ 0),
      ← integral_sub hIA hIB,← Real.norm_eq_abs]
    change ‖∫ z, row z‖ ≤ _
    rw [← hcut,integral_indicator Metric.isClosed_closedBall.measurableSet]
    have hNX : 0 ≤ actualPhysicalTestL2 ν H := ENNReal.toReal_nonneg
    calc
      _ ≤ ∫ z, q * (X z * Y z) ∂μ := norm_integral_le_of_norm_le (hi.const_mul q) hrow
      _ = q * ∫ z, X z * Y z ∂μ := integral_const_mul _ _
      _ ≤ q * ((b * actualPhysicalTestL2 ν H) * (b * actualPhysicalTestL2 ν W)) :=
        mul_le_mul_of_nonneg_left (hHolder.trans
          (mul_le_mul hXb hYb ENNReal.toReal_nonneg (mul_nonneg hb hNX))) hq
      _ = d*c*b*b * actualPhysicalTestL2 ν H * actualPhysicalTestL2 ν W * |t| := by dsimp [q]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdC hNX) ENNReal.toReal_nonneg) (abs_nonneg _)
  have limit := ((actual_atom_derivative_on_compact_line g A W 0).sub
    (actual_atom_derivative_on_compact_line g A₀ W 0)).tendsto_slope
  rw [← Real.norm_eq_abs]
  apply le_of_tendsto limit.norm
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  change ‖slope (fun s => f A s - f A₀ s) 0 t‖ ≤ _
  rw [slope,smul_eq_mul,vsub_eq_sub,sub_zero,norm_mul,Real.norm_eq_abs,abs_inv,Real.norm_eq_abs,
    show (f A t - f A₀ t) - (f A 0 - f A₀ 0) = (f A t - f A 0) - (f A₀ t - f A₀ 0) by abel]
  apply (mul_le_mul_of_nonneg_left (four t) (inv_nonneg.mpr (abs_nonneg _))).trans_eq
  rw [mul_comm |t|⁻¹, mul_assoc _ |t|,mul_inv_cancel₀ (abs_ne_zero.mpr ht0),mul_one]

variable {K : Representative} {ν : ℕ} {P : WeightedFamily K}

private theorem firstBudget {D : IntrinsicGenerator K → ℝ}
    (hD : ∀ g, physicalAtomColumn ν g (D g)) (hw : ∀ i, D (P.generator i) ≤ P.weight i) :
    ActualOriginalCompactFirstBudget ν P := by
  refine ⟨fun i A => ((hD _).2.1 A).trans (hw i),?_⟩
  intro i A W hW s t
  exact ((hD _).2.2.1 A W hW s t).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hw i) ENNReal.toReal_nonneg) (abs_nonneg _))

theorem nativeRate (hQ : ActualOriginalCompactFirstBudget ν P) (V : SmoothGradientOutput ν P)
    (p : Perturbation) (A W : SmoothConnection K) (hW : HasCompactSupport (testNormSquare ν W)) :
    HasSum (fun i => coefficient P p i * compactAtomRate (P.generator i) A W)
      (tracePairingIntegral ν (V.gradient p A) W) ∧
    |tracePairingIntegral ν (V.gradient p A) W| ≤ ‖p‖ * actualPhysicalTestL2 ν W := by
  let f := fun i => coefficient P p i * compactAtomRate (P.generator i) A W
  obtain ⟨h,hS,hB⟩ := original_fixed_family_has_its_actual_compact_test_first_series_derivative
    ν P hQ p A W hW 0
  have hNorm : Summable (fun i => ‖f i‖) := by
    simp only [Real.norm_eq_abs]
    exact hS
  have he : tracePairingIntegral ν (V.gradient p A) W = ∑' i, f i :=
    (V.derivative p A W hW).unique h
  rw [he]
  refine ⟨hNorm.of_norm.hasSum,?_⟩
  calc
    _ ≤ ∑' i, |f i| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hNorm
    _ ≤ actualPhysicalTestL2 ν W * ‖p‖ := hB
    _ = _ := mul_comm _ _

theorem trueLinear (hν : 0 < (ν : ℝ)) (hQ : ActualOriginalCompactFirstBudget ν P)
    (V : SmoothGradientOutput ν P) (A : SmoothConnection K) («π» ρ : Perturbation) (s t : ℝ) :
    (V.gradient (s • «π» + t • ρ) A).val =
      s • (V.gradient «π» A).val + t • (V.gradient ρ A).val := by
  let q := s • «π» + t • ρ
  let E := affineLine (affineLine (V.gradient q A) (V.gradient «π» A) (-s)) (V.gradient ρ A) (-t)
  have hT (W : SmoothConnection K) (hW : HasCompactSupport (testNormSquare ν W)) :
      tracePairingIntegral ν E W = 0 := by
    have h₁ := tracePairingIntegral_affineLine ν (V.gradient q A) (V.gradient «π» A) W (-s)
      (V.integrable q A W hW) (V.integrable «π» A W hW)
    have h₂ := tracePairingIntegral_affineLine ν _ (V.gradient ρ A) W (-t)
      h₁.1 (V.integrable ρ A W hW)
    have hSer := ((nativeRate hQ V «π» A W hW).1.mul_left s).add
      ((nativeRate hQ V ρ A W hW).1.mul_left t)
    have hEq : tracePairingIntegral ν (V.gradient q A) W =
        s * tracePairingIntegral ν (V.gradient «π» A) W +
          t * tracePairingIntegral ν (V.gradient ρ A) W := by
      apply (nativeRate hQ V q A W hW).1.unique
      convert hSer using 1
      funext i
      simp only [coefficient,q,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    unfold E
    rw [h₂.2,h₁.2,hEq]
    ring
  funext y
  apply ContinuousLinearMap.ext
  intro v
  have h := smoothForm_eval_zero_of_compact_tracePairings (ν := ν) hν.ne' E Set.univ isOpen_univ
    (fun W hW _ => hT W hW) y (mem_univ y) v
  change (V.gradient q A).val y v = s • (V.gradient «π» A).val y v + t • (V.gradient ρ A).val y v
  apply sub_eq_zero.mp
  simpa only [E,affineLine_eval,neg_smul,← sub_eq_add_neg,sub_sub] using h

theorem anchorZero (hν : 0 < (ν : ℝ)) (hQ : ActualOriginalCompactFirstBudget ν P)
    (V : SmoothGradientOutput ν P) (p : Perturbation)
    (Z : SmoothConnection K) (g : SmoothGauge K) (hz : activeAnchor ν P p Z) :
    ∀ y, formRows ν (V.gradient p (act g Z)) y = 0 := by
  have ht (W : SmoothConnection K) (hW : HasCompactSupport (testNormSquare ν W)) :
      tracePairingIntegral ν (V.gradient p (act g Z)) W = 0 := by
    let W₀ := adjointDirection (Gauge.inv g) W
    have hw : HasCompactSupport (testNormSquare ν W₀) := by
      change IsCompact (tsupport (testNormSquare ν (adjointDirection (Gauge.inv g) W)))
      rw [adjoint_test_support]
      exact hW
    rw [← (nativeRate hQ V p (act g Z) W hW).1.tsum_eq]
    refine Eq.trans (b := ∑' _i : ℕ, (0 : ℝ)) (tsum_congr ?_) (by simp)
    intro i
    by_cases hi : p i = 0
    · simp [coefficient,hi]
    have he : (fun t => intrinsicValue (P.generator i) (affineLine (act g Z) W t)) =
        fun t => intrinsicValue (P.generator i) (affineLine Z W₀ t) := by
      funext t
      rw [← actual_intrinsic_value_is_invariant_under_the_native_gauge (P.generator i) g
        (affineLine Z W₀ t),act_affineLine]
      simp only [W₀, adjointDirection_inv_cancel]
    have heq : compactAtomRate (P.generator i) (act g Z) W = 0 := by
      unfold compactAtomRate
      rw [he]
      exact hz i hi W₀ hw
    rw [heq,mul_zero]
  intro y
  have hy := smoothForm_eval_zero_of_compact_tracePairings (ν := ν) hν.ne' (V.gradient p (act g Z))
    Set.univ isOpen_univ (fun W hW _ => ht W hW) y (mem_univ y)
  apply WithLp.ofLp_injective
  funext i
  change (Real.sqrt 2)⁻¹ • ((V.gradient p (act g Z)).val y (patchedConeFrame K (ν : ℝ) 1 y i.1) i.2.1 i.2.2) = 0
  rw [hy]
  simp

theorem gradientBound (hν : 0 < (ν : ℝ)) (hQ : ActualOriginalCompactFirstBudget ν P)
    (V : SmoothGradientOutput ν P) (p : Perturbation) (A : SmoothConnection K) :
    originalPhysicalL2Finite ν (V.gradient p A) ∧
      actualPhysicalTestL2 ν (V.gradient p A) ≤ ‖p‖ :=
  actual_global_physical_L2_of_original_compact_pairings ν hν (V.gradient p A) ‖p‖
    (norm_nonneg _) (fun W hW => ⟨V.integrable p A W hW,(nativeRate hQ V p A W hW).2⟩)

theorem gradientDifference (hν : 0 < (ν : ℝ)) {D : IntrinsicGenerator K → ℝ}
    (hD : ∀ g, physicalAtomColumn ν g (D g)) (hw : ∀ i, D (P.generator i) ≤ P.weight i)
    (V : SmoothGradientOutput ν P) (p : Perturbation) (A A₀ : SmoothConnection K)
    (hH : originalPhysicalL2Finite ν (nativeDifference A A₀)) :
    let G := nativeDifference (V.gradient p A) (V.gradient p A₀)
    originalPhysicalL2Finite ν G ∧ actualPhysicalTestL2 ν G ≤
      ‖p‖ * actualPhysicalTestL2 ν (nativeDifference A A₀) := by
  intro G
  let H := nativeDifference A A₀
  let u := actualPhysicalTestL2 ν H
  have hu : 0 ≤ u := ENNReal.toReal_nonneg
  apply actual_global_physical_L2_of_original_compact_pairings ν hν G (‖p‖ * u) (by positivity)
  intro W hW
  have ha := tracePairingIntegral_affineLine ν (V.gradient p A) (V.gradient p A₀) W (-1)
    (V.integrable p A W hW) (V.integrable p A₀ W hW)
  refine ⟨ha.1,?_⟩
  have hQ := firstBudget hD hw
  let v := actualPhysicalTestL2 ν W
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hSum := (nativeRate hQ V p A W hW).1.sub (nativeRate hQ V p A₀ W hW).1
  have hDom (i : ℕ) : ‖coefficient P p i * compactAtomRate (P.generator i) A W -
      coefficient P p i * compactAtomRate (P.generator i) A₀ W‖ ≤ (u * v) * ‖p i‖ := by
    rw [← mul_sub,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    have hC : |coefficient P p i| * P.weight i = ‖p i‖ := by
      rw [coefficient,abs_div,abs_of_pos (P.weight_pos i),div_mul_cancel₀ _ (P.weight_pos i).ne',
        Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left ((hD _).2.2.2 A A₀ hH W hW) (abs_nonneg _)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hw i) hu) hv) (abs_nonneg _)).trans_eq
    rw [← hC]
    ring
  have hb := hSum.norm_le_of_bounded ((exact_param_hasSum_norm p).mul_left (u*v)) hDom
  have he : tracePairingIntegral ν G W = tracePairingIntegral ν (V.gradient p A) W -
      tracePairingIntegral ν (V.gradient p A₀) W := by
    simpa only [G,nativeDifference,neg_mul,one_mul,sub_eq_add_neg] using ha.2
  rw [he,← Real.norm_eq_abs]
  exact hb.trans_eq (by unfold v;ring)

private theorem matrixBounds (M : Matrix2) :
    ‖M‖^2 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖^2 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖^2) ≤ 4 * ‖M‖^2 := by
  let d := ∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖^2
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · have hb : ‖M‖ ≤ Real.sqrt d := by
      apply (Matrix.norm_le_iff (Real.sqrt_nonneg d)).2
      intro i j
      apply (Real.le_sqrt (norm_nonneg _) hd).2
      exact (Finset.single_le_sum (f := fun k : Fin 2 => ‖M i k‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun l : Fin 2 => ∑ k : Fin 2, ‖M l k‖^2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (Real.sq_sqrt hd)
  · have hb := (Matrix.norm_le_iff (norm_nonneg M)).1 (le_refl ‖M‖)
    calc
      _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, ‖M‖^2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hb i j) 2
      _ = _ := by simp;ring

theorem rowBounds (ν : ℕ) (A : SmoothConnection K) (y : Complement K) :
    ‖formRows ν A y‖ ≤ 2 * ‖physicalOriginalTestMagnitude ν A y‖ ∧
      ‖physicalOriginalTestMagnitude ν A y‖ ≤ 2 * ‖formRows ν A y‖ := by
  let M := fun i => A.val y (patchedConeFrame K (ν : ℝ) 1 y i)
  let u := ‖traceRows M‖
  let v := Real.sqrt (∑ i, ‖M i‖^2)
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v^2 = ∑ i, ‖M i‖^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hlow : v^2 ≤ 2 * u^2 := by
    rw [hv2, show 2 * u^2 = _ from traceSum M]
    exact Finset.sum_le_sum fun i _ => (matrixBounds (M i)).1
  have hhigh : 2 * u^2 ≤ 4*v^2 := by
    rw [hv2,show 2*u^2 = _ from traceSum M,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (matrixBounds (M i)).2
  change u ≤ 2 * ‖v‖ ∧ ‖v‖ ≤ 2 * u
  rw [Real.norm_eq_abs,abs_of_nonneg hv]
  constructor <;> nlinarith [sq_nonneg u,sq_nonneg v]

private theorem rows_sub (ν : ℕ) (A A₀ : SmoothConnection K) (y : Complement K) :
    formRows ν (nativeDifference A A₀) y = formRows ν A y - formRows ν A₀ y := by
  apply WithLp.ofLp_injective
  funext i
  let v := patchedConeFrame K (ν : ℝ) 1 y i.1
  change (Real.sqrt 2)⁻¹ • ((nativeDifference A A₀).val y v i.2.1 i.2.2) =
    (Real.sqrt 2)⁻¹ • (A.val y v i.2.1 i.2.2) - (Real.sqrt 2)⁻¹ • (A₀.val y v i.2.1 i.2.2)
  rw [nativeDifference,affineLine_eval,neg_smul,one_smul,← sub_eq_add_neg,
    Matrix.sub_apply,smul_sub]

private theorem boundedL2 {X U V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup U] [NormedAddCommGroup V]
    {f : X → U} {g : X → V} (hg : MemLp g 2 μ) (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ 2 * ‖g x‖) :
    MemLp f 2 μ ∧ (eLpNorm f 2 μ).toReal ≤ 2 * (eLpNorm g 2 μ).toReal := by
  have hb : eLpNorm f 2 μ ≤ ENNReal.ofReal 2 * eLpNorm g 2 μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf h 2
  have he := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top).ne hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2)] at he
  exact ⟨MemLp.of_le_mul hg hf h,he⟩

theorem physicalOfRows (hν : 0 < (ν : ℝ)) (A : SmoothConnection K)
    (a : Lp Triples 2 (patchedConeMeasure K (ν:ℝ)))
    (ha : ∀ᵐ y ∂patchedConeMeasure K (ν:ℝ), a y = formRows ν A y) :
    originalPhysicalL2Finite ν A ∧ actualPhysicalTestL2 ν A ≤ 2 * ‖a‖ := by
  rw [Lp.norm_def]
  apply boundedL2 (Lp.memLp a) (physical_square_is_continuous ν hν A).sqrt.aestronglyMeasurable
  filter_upwards [ha] with y hy
  rw [hy]
  exact (rowBounds ν A y).2

theorem rowsOfPhysical (hν : 0 < (ν : ℝ)) (A : SmoothConnection K)
    (ha : originalPhysicalL2Finite ν A) :
    let μ := patchedConeMeasure K (ν:ℝ)
    ∃ a : Lp Triples 2 μ, (∀ᵐ y ∂μ, a y = formRows ν A y) ∧
      ‖a‖ ≤ 2 * actualPhysicalTestL2 ν A := by
  intro μ
  have hc : Continuous (formRows ν A) := by
    unfold formRows traceRows
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    have h : Continuous (fun y => A.val y (patchedConeFrame K (ν : ℝ) 1 y i.1)) :=
      (A.2.2.continuous).comp (patchedConeFrame_contMDiff K hν.ne' 1 i.1).continuous
    have hs : Continuous (fun _ : Complement K => (Real.sqrt 2)⁻¹) := continuous_const
    exact hs.smul ((continuous_apply i.2.2).comp ((continuous_apply i.2.1).comp h))
  obtain ⟨hm,hb⟩ := boundedL2 (g := physicalOriginalTestMagnitude ν A) (μ := μ)
    ha hc.aestronglyMeasurable (Filter.Eventually.of_forall fun y => (rowBounds ν A y).1)
  exact ⟨hm.toLp _,hm.coeFn_toLp,(Lp.norm_toLp _ hm).trans_le hb⟩

theorem the_original_retained_anchors_have_their_uniform_physical_gradient :
    UniformPhysicalGradientOnEveryRetainedAnchor := by
  intro K ν hν
  choose D hD using atomCost K ν hν
  refine ⟨D,hD,?_⟩
  intro P hw V
  have hQ := firstBudget hD hw
  refine ⟨trueLinear hν hQ V,?_⟩
  intro p A μ
  have hG := gradientBound hν hQ V p A
  obtain ⟨G,hRead,hB⟩ := rowsOfPhysical hν (V.gradient p A) hG.1
  have hLip (A₀ : SmoothConnection K) (a : Lp Triples 2 μ)
      (ha : ∀ᵐ y ∂μ, a y = formRows ν A y - formRows ν A₀ y) :
      ∃ G₀ : Lp Triples 2 μ, (∀ᵐ y ∂μ, G₀ y = formRows ν (V.gradient p A₀) y) ∧
        ‖G - G₀‖ ≤ 4 * ‖p‖ * ‖a‖ := by
    have hA := physicalOfRows hν (nativeDifference A A₀) a (by
      filter_upwards [ha] with y hy
      rw [rows_sub,hy])
    have hDiff := gradientDifference hν hD hw V p A A₀ hA.1
    obtain ⟨G₀,hRead₀,-⟩ := rowsOfPhysical hν (V.gradient p A₀) (gradientBound hν hQ V p A₀).1
    refine ⟨G₀,hRead₀,?_⟩
    obtain ⟨d,hd,hb⟩ := rowsOfPhysical hν (nativeDifference (V.gradient p A) (V.gradient p A₀)) hDiff.1
    have he : G - G₀ = d := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub G G₀,hRead,hRead₀,hd] with y he h h₀ h'
      rw [he,Pi.sub_apply,h,h₀,h',rows_sub]
    rw [he]
    exact hb.trans ((mul_le_mul_of_nonneg_left
      (hDiff.2.trans (mul_le_mul_of_nonneg_left hA.2 (norm_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring))
  refine ⟨G,hRead,hB.trans (mul_le_mul_of_nonneg_left hG.2 (by norm_num)),hLip,?_⟩
  intro Z g hz
  have hz' := anchorZero hν hQ V p Z g hz
  refine ⟨hz',?_⟩
  intro a ha
  obtain ⟨G₀,h₀,hL⟩ := hLip (act g Z) a ha
  have he : G₀ = 0 := by
    apply Lp.ext
    filter_upwards [h₀,Lp.coeFn_zero Triples 2 μ] with y hy hzero
    rw [hy,hz',hzero]
    rfl
  simpa only [he,sub_zero] using hL

open Lean in
run_cmd do
  let env ← getEnv
  let checks : List (Name × List (Name × Nat)) := [
    (``nativeSecant, [(``KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel.the_actual_unitary_transport_difference_is_its_ordered_volterra_integral, 5),
      (``actual_mul_norm_le_two, 2)]),
    (``nativeMixedTransport, [(``nativeSecant, 5),
      (``actual_adjoint_norm_le, 1)]),
    (``tupleMixed, [(``nativeMixedTransport, 9),
      (``actual_operator_mass_smul, 2),
      (``one_mass_le_total, 5)]),
    (``nativeNoncompactMass, [(``KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomHasItsActualSmoothPhysicalHilbertGradient.the_original_disk_time_mass_bound_uses_its_actual_native_physical_L2_only, 4)]),
    (``atomCost, [(``KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative.the_same_original_boundary_intrinsic_generator_has_its_actual_ambient_class_derivative, 2),
      (``KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedFirstVariation.the_same_original_boundary_intrinsic_generator_has_its_actual_integrated_first_variation, 5),
      (``KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation.original_signed_disk_atom_has_absolute_compact_physical_first_secants, 4),
      (``nonnegative_holder_real_lp_two, 7),
      (``nativeNoncompactMass, 4),
      (``tupleMixed, 8),
      (``ambientMixed, 2)]),
    (``nativeRate, [(``KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation.original_fixed_family_has_its_actual_compact_test_first_series_derivative, 8)]),
    (``trueLinear, [(``KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport.smoothForm_eval_zero_of_compact_tracePairings, 8),
      (``tracePairingIntegral_affineLine, 8),
      (``nativeRate, 8)]),
    (``anchorZero, [(``KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity.actual_intrinsic_value_is_invariant_under_the_native_gauge, 4),
      (``act_affineLine, 5),
      (``adjointDirection_inv_cancel, 3),
      (``KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport.smoothForm_eval_zero_of_compact_tracePairings, 8)]),
    (``gradientDifference, [(``actual_global_physical_L2_of_original_compact_pairings, 7),
      (``exact_param_hasSum_norm, 1)]),
    (``rowBounds, [(``traceSum, 1)]),
    (``the_original_retained_anchors_have_their_uniform_physical_gradient, [(``atomCost, 3),
      (``trueLinear, 4),
      (``gradientBound, 6),
      (``gradientDifference, 9),
      (``anchorZero, 7),
      (``physicalOfRows, 6),
      (``rowsOfPhysical, 5)])]
  for (decl,edges) in checks do
    let some (.thmInfo info) := env.find? decl | throwError "B3024 theorem absent {decl}"
    for (head, minimum) in edges do
      let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
        throwError "B3024 missing original applied proof head {decl} {head} {minimum}"
      logInfo m!"B3024_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
    let axs ← Lean.collectAxioms decl
    unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
      throwError "B3024 unexpected axioms {decl} {axs}"
    logInfo m!"B3024_STD3 {decl} {axs}"

#print axioms the_original_retained_anchors_have_their_uniform_physical_gradient
end KnotHolonomy.ProofExecution20261113.OriginalRetainedAnchorsHaveTheirUniformPhysicalGradient
