import KnotHolonomy.ProofExecution20261113.OriginalTheSameRelativeUnitaryFactorsBoundBothAnchoredIntrinsicHolonomySecants
import KnotHolonomy.ProofExecution20261113.OriginalHolonomyTubesControlTheirActualDiskTimeMassInLOne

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

open OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedFirstVariation
open OriginalHolonomyTubesControlTheirActualDiskTimeMassInLOne
open OriginalTheSameRelativeUnitaryFactorsBoundBothAnchoredIntrinsicHolonomySecants
open private weightedAtom_hasDerivAt from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients
open private affineLine_eval from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity
open private totalDirectionalMass totalDirectionalMass_nonneg from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
set_option maxRecDepth 35000
set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 920000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalAlignedFiniteHolonomyIncrementsControlTheActualPhysicalDerivativePairings

/-- Both affine lines have their own prescribed basepoint. -/
private theorem line_origin {K : Representative} (A D : SmoothConnection K) :
    affineLine A D 0 = A := by
  apply Subtype.ext
  funext p
  apply ContinuousLinearMap.ext
  intro v
  rw [affineLine_eval, zero_smul, add_zero]

/-- The four signed integrands are combined before estimating. The two
conjugators are chosen at a single disk point, so no measurable choice
of a frame over the disk is needed. -/
private theorem aligned_disk_rows (K : Representative) (g : IntrinsicGenerator K) :
    let moved := fun (a : SU2) (H : Fin g.arity → SU2) i => a * H i * a⁻¹
    let diff := fun (U V : Fin g.arity → SU2) i => (U i)⁻¹ * V i
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (A A₀ W D D₀ : SmoothConnection K)
        (ε T : ℝ), 0 ≤ ε → 0 ≤ T →
        ∀ (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1),
        (∃ a b : SU2,
          let H := intrinsicHolonomyTuple g A z hz
          let J := intrinsicHolonomyTuple g (affineLine A D t) z hz
          let H₀ := intrinsicHolonomyTuple g A₀ z hz
          let J₀ := intrinsicHolonomyTuple g (affineLine A₀ D₀ t) z hz
          let Y := T * |t| * totalDirectionalMass K g W z
          let U := moved a H
          let U₀ := moved b H₀
          let R := diff U (moved a J)
          let R₀ := diff U₀ (moved b J₀)
          (∀ i, ‖(U i : Matrix2) - (U₀ i : Matrix2)‖ ≤ ε) ∧
          (∀ i, ‖(R i : Matrix2) - 1‖ ≤ Y) ∧
          (∀ i, ‖(R i : Matrix2) - (R₀ i : Matrix2)‖ ≤ ε * Y)) →
        ‖(intrinsicIntegrand g (affineLine A D t) z -
            intrinsicIntegrand g (affineLine A D 0) z) -
          (intrinsicIntegrand g (affineLine A₀ D₀ t) z -
            intrinsicIntegrand g (affineLine A₀ D₀ 0) z)‖ ≤
          c * ε * T * |t| * totalDirectionalMass K g W z := by
  intro moved diff
  obtain ⟨c, hc, hsec⟩ :=
    common_right_increments_and_aligned_base_values_control_the_original_signed_disk_secants K g
  refine ⟨c, hc, ?_⟩
  intro A A₀ W D D₀ ε T hε hT t z hz hmove
  obtain ⟨a, b, hbase, hstep, hrect⟩ := hmove
  let X := totalDirectionalMass K g W z
  let Y := T * |t| * X
  have hX : 0 ≤ X := totalDirectionalMass_nonneg K g W z
  have hY : 0 ≤ Y := mul_nonneg (mul_nonneg hT (abs_nonneg _)) hX
  let H := intrinsicHolonomyTuple g A z hz
  let J := intrinsicHolonomyTuple g (affineLine A D t) z hz
  let H₀ := intrinsicHolonomyTuple g A₀ z hz
  let J₀ := intrinsicHolonomyTuple g (affineLine A₀ D₀ t) z hz
  have hval := hsec z hz ε Y hε hY a b H J H₀ J₀ hbase hstep hrect
  simp only [line_origin, intrinsicIntegrand, dite_eq_left hz, ← mul_sub, Real.norm_eq_abs]
  exact hval.trans_eq (by dsimp [Y, X]; ring)

/-- Write the difference of actual affine-line secants as a single
integral on the closed disk. Integrability here concerns the original
scalar integrands, independently of any mass estimate. -/
private theorem disk_integral_identity
    (K : Representative) (g : IntrinsicGenerator K)
    (A A₀ D D₀ : SmoothConnection K) (t : ℝ) :
    let F := fun (Z L : SmoothConnection K) s => intrinsicValue g (affineLine Z L s)
    let B := fun (Z L : SmoothConnection K) s => intrinsicIntegrand g (affineLine Z L s)
    let row := fun z => (B A D t z - B A D 0 z) - (B A₀ D₀ t z - B A₀ D₀ 0 z)
    let μD := (volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) 1)
    (F A D t - F A D 0) - (F A₀ D₀ t - F A₀ D₀ 0) =
      ∫ z, row z ∂μD := by
  intro F B row μD
  let disk := Metric.closedBall (0 : ℂ) 1
  have hInt (Z L : SmoothConnection K) (s : ℝ) :
      Integrable (B Z L s) volume :=
    ((the_same_original_boundary_intrinsic_generator_has_its_actual_integrated_first_variation
      K g 1 Z (fun _ => L)).2.1 (fun _ => s)).1
  have hi : Integrable (fun z => B A D t z - B A D 0 z) volume :=
    (hInt A D t).sub (hInt A D 0)
  have hi₀ : Integrable (fun z => B A₀ D₀ t z - B A₀ D₀ 0 z) volume :=
    (hInt A₀ D₀ t).sub (hInt A₀ D₀ 0)
  have hcut : disk.indicator row = row := by
    funext z
    by_cases hz : z ∈ disk
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      have hn : ¬ ‖z‖ ≤ 1 := by
        simpa [disk, Metric.mem_closedBall, dist_zero_right] using hz
      simp [row, B, intrinsicIntegrand, hn]
  change ((∫ z, B A D t z) - ∫ z, B A D 0 z) -
    ((∫ z, B A₀ D₀ t z) - ∫ z, B A₀ D₀ 0 z) = _
  rw [← integral_sub (hInt A D t) (hInt A D 0),
    ← integral_sub (hInt A₀ D₀ t) (hInt A₀ D₀ 0),
    ← integral_sub hi hi₀]
  change (∫ z, row z) = ∫ z, row z ∂μD
  calc
    _ = ∫ z, disk.indicator row z := by rw [hcut]
    _ = ∫ z, row z ∂μD :=
      integral_indicator Metric.isClosed_closedBall.measurableSet

/-- The only integrated majorant is the mass of W. In particular, the
coefficient of the bound does not depend on either line direction. -/
private theorem integrate_disk_rows
    (K : Representative) (ν : ℕ) (g : IntrinsicGenerator K)
    (A A₀ W D D₀ : SmoothConnection K) (t c ε T b : ℝ)
    (hc : 0 ≤ c) (hε : 0 ≤ ε) (hT : 0 ≤ T) :
    let X := totalDirectionalMass K g W
    let μ := patchedConeMeasure K (ν : ℝ)
    let μD := (volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) 1)
    let F := fun (Z L : SmoothConnection K) s => intrinsicValue g (affineLine Z L s)
    let B := fun (Z L : SmoothConnection K) s => intrinsicIntegrand g (affineLine Z L s)
    let row := fun z => (B A D t z - B A D 0 z) - (B A₀ D₀ t z - B A₀ D₀ 0 z)
    Integrable X μD →
    (∫ z, X z ∂μD) ≤ b * (∫ x, physicalOriginalTestMagnitude ν W x ∂μ) →
    (∀ z : ℂ, ‖z‖ ≤ 1 → ‖row z‖ ≤ c * ε * T * |t| * X z) →
    |(F A D t - F A D 0) - (F A₀ D₀ t - F A₀ D₀ 0)| ≤
      c * b * ε * T * (∫ x, physicalOriginalTestMagnitude ν W x ∂μ) * |t| := by
  intro X μ μD F B row hX hbound hpoint
  let q := c * ε * T * |t|
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hrow : ∀ᵐ z ∂μD, ‖row z‖ ≤ q * X z :=
    (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun z hz =>
      hpoint z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  have hid :
      (F A D t - F A D 0) - (F A₀ D₀ t - F A₀ D₀ 0) =
        ∫ z, row z ∂μD :=
    disk_integral_identity K g A A₀ D D₀ t
  rw [hid, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, q * X z ∂μD :=
      norm_integral_le_of_norm_le (hX.const_mul q) hrow
    _ = q * ∫ z, X z ∂μD := integral_const_mul _ _
    _ ≤ q * (b * (∫ x, physicalOriginalTestMagnitude ν W x ∂μ)) :=
      mul_le_mul_of_nonneg_left hbound hq
    _ = _ := by dsimp [q]; ring

/-- Compare the two derivatives at the origin through nonzero slopes.
The two compact-support hypotheses are used at their respective
basepoints with the actual weighted single generator. -/
private theorem pass_to_actual_pairings
    (K : Representative) (ν : ℕ) (P : WeightedFamily K) (k : ℕ)
    (V : SmoothGradientOutput ν P) (A A₀ D D₀ : SmoothConnection K)
    (hD : HasCompactSupport (testNormSquare ν D))
    (hD₀ : HasCompactSupport (testNormSquare ν D₀)) (L : ℝ) :
    let g := P.generator k
    let F := fun t => intrinsicValue g (affineLine A D t)
    let G := fun t => intrinsicValue g (affineLine A₀ D₀ t)
    let μ := patchedConeMeasure K (ν : ℝ)
    let p : Perturbation := lp.single 1 k (P.weight k)
    (∀ t : ℝ, |(F t - F 0) - (G t - G 0)| ≤ L * |t|) →
    |(∫ x, tracePairingDensity ν (V.gradient p A) D x ∂μ) -
      (∫ x, tracePairingDensity ν (V.gradient p A₀) D₀ x ∂μ)| ≤ L := by
  intro g F G μ p hfour
  have hd : HasDerivAt F
      (∫ x, tracePairingDensity ν (V.gradient p A) D x ∂μ) 0 :=
    weightedAtom_hasDerivAt P V k A D hD
  have hd₀ : HasDerivAt G
      (∫ x, tracePairingDensity ν (V.gradient p A₀) D₀ x ∂μ) 0 :=
    weightedAtom_hasDerivAt P V k A₀ D₀ hD₀
  have hlim := (hd.sub hd₀).tendsto_slope
  rw [← Real.norm_eq_abs]
  apply le_of_tendsto hlim.norm
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  change ‖slope (fun s => F s - G s) 0 t‖ ≤ L
  have hswap : (F t - G t) - (F 0 - G 0) =
      (F t - F 0) - (G t - G 0) := by abel
  rw [slope, smul_eq_mul, vsub_eq_sub, sub_zero, norm_mul,
    Real.norm_eq_abs, abs_inv, Real.norm_eq_abs, hswap]
  apply (mul_le_mul_of_nonneg_left (hfour t)
    (inv_nonneg.mpr (abs_nonneg _))).trans_eq
  rw [mul_comm |t|⁻¹, mul_assoc _ |t|, mul_inv_cancel₀ (abs_ne_zero.mpr ht0), mul_one]

theorem two_actual_single_generator_tests_are_close_for_aligned_holonomies_and_their_right_increments :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    ∀ (P : WeightedFamily K) (k : ℕ),
    let g := P.generator k
    let μ := patchedConeMeasure K (ν : ℝ)
    let moved := fun (a : SU2) (H : Fin g.arity → SU2) i => a * H i * a⁻¹
    let diff := fun (U V : Fin g.arity → SU2) i => (U i)⁻¹ * V i
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : SmoothGradientOutput ν P) (A A₀ W D D₀ : SmoothConnection K)
      (ε T : ℝ), 0 ≤ ε → 0 ≤ T →
      HasCompactSupport (testNormSquare ν W) →
      HasCompactSupport (testNormSquare ν D) →
      HasCompactSupport (testNormSquare ν D₀) →
      (∀ (t : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1), ∃ a b : SU2,
          let H := intrinsicHolonomyTuple g A z hz
          let J := intrinsicHolonomyTuple g (affineLine A D t) z hz
          let H₀ := intrinsicHolonomyTuple g A₀ z hz
          let J₀ := intrinsicHolonomyTuple g (affineLine A₀ D₀ t) z hz
          let Y := T * |t| * (∑ i : Fin g.arity, sameOriginalDiskTimeMass K g W i z)
          let U := moved a H
          let U₀ := moved b H₀
          let R := diff U (moved a J)
          let R₀ := diff U₀ (moved b J₀)
          (∀ i, ‖(U i : Matrix2) - (U₀ i : Matrix2)‖ ≤ ε) ∧
          (∀ i, ‖(R i : Matrix2) - 1‖ ≤ Y) ∧
          (∀ i, ‖(R i : Matrix2) - (R₀ i : Matrix2)‖ ≤ ε * Y)) →
      let p : Perturbation := lp.single 1 k (P.weight k)
      |(∫ x, tracePairingDensity ν (V.gradient p A) D x ∂μ) -
        (∫ x, tracePairingDensity ν (V.gradient p A₀) D₀ x ∂μ)| ≤
        C * ε * T * (∫ x, physicalOriginalTestMagnitude ν W x ∂μ) := by
  intro K ν hν P k g μ moved diff
  obtain ⟨c, hc, hrows⟩ := aligned_disk_rows K g
  obtain ⟨b, hb, hmass⟩ :=
    the_original_disk_time_masses_are_controlled_by_the_actual_physical_lone_test K ν hν g
  refine ⟨c * b, mul_nonneg hc hb, ?_⟩
  intro V A A₀ W D D₀ ε T hε hT hW hD hD₀ halign p
  obtain ⟨_, hX, hbound⟩ := hmass W hW
  let L := c * b * ε * T * (∫ x, physicalOriginalTestMagnitude ν W x ∂μ)
  refine pass_to_actual_pairings K ν P k V A A₀ D D₀ hD hD₀ L ?_
  intro t
  refine integrate_disk_rows K ν g A A₀ W D D₀ t c ε T b hc hε hT
    hX hbound ?_
  intro z hz
  exact hrows A A₀ W D D₀ ε T hε hT t z hz (halign t z hz)

end KnotHolonomy.ProofExecution20261113.OriginalAlignedFiniteHolonomyIncrementsControlTheActualPhysicalDerivativePairings
