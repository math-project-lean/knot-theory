import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsHaveTheirActualInteriorDiskApproximations
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFamilyHasItsActualFirstTameDivisor

noncomputable section
open Set Filter Function Bundle Manifold MeasureTheory unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorDiskCutoffCatalogueHasItsActualFullDensity

open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsHaveTheirActualInteriorDiskApproximations
  (the_same_original_boundary_holonomy_atoms_have_their_actual_interior_disk_approximations)
open private disk_boundary_compl_ae disk_density_tendsto_abs_error from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsHaveTheirActualInteriorDiskApproximations
open private original_native_actual_atom_basics from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries

private theorem original_normalized_mask_l1
    (χ : ℕ → ℂ → ℝ) (m : ℕ → ℝ)
    (hχCont : ∀ n, Continuous (χ n)) (hχRange : ∀ n z, χ n z ∈ Set.Icc (0 : ℝ) 1)
    (hχLimit : ∀ z : ℂ, ‖z‖ < 1 → Tendsto (fun n => χ n z) atTop (𝓝 1))
    (hm : Tendsto m atTop (𝓝 1)) (hmPos : ∀ n, (1 / 2 : ℝ) < m n) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) 1, |χ n z / m n - 1|) atTop (𝓝 0) := by
  let Ω := Metric.closedBall (0 : ℂ) 1
  let μ := (volume : Measure ℂ).restrict Ω
  have hΩ : MeasurableSet Ω := Metric.isClosed_closedBall.measurableSet
  have hDisk : ∀ᵐ z ∂μ, z ∈ Ω := ae_restrict_mem hΩ
  have hBoundary : ∀ᵐ z : ℂ ∂μ, ‖z‖ ≠ 1 := ae_mono Measure.restrict_le_self disk_boundary_compl_ae
  have ha : ∀ᵐ z ∂μ, Tendsto (fun n => χ n z) atTop (𝓝 1) := by
    filter_upwards [hDisk, hBoundary] with z hz hne
    exact hχLimit z (lt_of_le_of_ne
      (by simpa only [Ω,Metric.mem_closedBall,dist_zero_right] using hz) hne)
  have hi : Integrable (fun _ : ℂ => (1 : ℝ)) μ := by
    change IntegrableOn (fun _ : ℂ => (1 : ℝ)) Ω
    exact continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
  have h := disk_density_tendsto_abs_error (μ := μ) (f := fun _ : ℂ => (1 : ℝ))
    hχCont hχRange ha hi hm hmPos
  simpa only [Ω,μ,mul_one] using h

private theorem original_strict_disk_support
    (D : IntrinsicDiskForm) (r : ℝ) (hr : r < 1)
    (hv : ∀ z : ℂ, r ≤ ‖z‖ → D.density z = 0) :
    tsupport D.density ⊆ Metric.ball (0 : ℂ) 1 := by
  have hSupport : Function.support D.density ⊆ Metric.closedBall (0 : ℂ) r := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! hrz
    exact hz (hv z hrz.le)
  exact (closure_minimal hSupport Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball hr)

/-- The actual B1777 normalized internal masks are used, with no signed-density
positivity assumption. L¹ convergence here is for the rescaling multipliers
on the original closed disk, not uniform convergence on its boundary. -/
def ExpectedB2896OriginalSignedNormalizedInteriorCutoffs : Prop :=
  ∀ (K : Representative) (G : IntrinsicGenerator K),
    ∃ (χ : ℕ → ℂ → ℝ) (r : ℕ → ℝ) (D : ℕ → IntrinsicDiskForm),
      (∀ n, 0 < r n ∧ r n < 1 ∧ ContDiff ℝ ∞ (χ n) ∧
        (∀ z, χ n z ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ z : ℂ, r n ≤ ‖z‖ → χ n z = 0) ∧
      (∀ z : ℂ, ‖z‖ < 1 → Tendsto (fun n => χ n z) atTop (𝓝 1)) ∧
      let Ω := Metric.closedBall (0 : ℂ) 1
      let m := fun n => ∫ z in Ω, χ n z * G.disk_density.density z
      (∀ n, (1 / 2 : ℝ) < m n) ∧ Tendsto m atTop (𝓝 1) ∧
      (∀ n z, (D n).density z = χ n z * G.disk_density.density z / m n) ∧
      (∀ n, ContDiff ℝ ∞ (D n).density ∧ HasCompactSupport (D n).density ∧
        tsupport (D n).density ⊆ Metric.ball (0 : ℂ) 1 ∧
        (∀ z : ℂ, r n ≤ ‖z‖ → (D n).density z = 0) ∧
        (∫ z in Ω, (D n).density z) = 1) ∧
      Tendsto (fun n => ∫ z in Ω, |χ n z / m n - 1|) atTop (𝓝 0)

theorem actual_normalized_interior_cutoffs_with_their_original_signed_multiplier : ExpectedB2896OriginalSignedNormalizedInteriorCutoffs := by
  intro K G
  obtain ⟨χ,r,D,hχ,hlim,hmPos,hm,hD,hSD,_,_,_,_⟩ :=
    the_same_original_boundary_holonomy_atoms_have_their_actual_interior_disk_approximations
      K G (original_native_actual_atom_basics K G)
  refine ⟨χ,r,D,hχ,hlim,hmPos,hm,hD,?_,?_⟩
  · intro n
    exact ⟨(hSD n).1,(hSD n).2.1,original_strict_disk_support (D n) (r n)
      (hχ n).2.1 (hSD n).2.2,(hSD n).2.2,(D n).normalized⟩
  · exact original_normalized_mask_l1 χ _ (fun n => (hχ n).2.2.1.continuous)
      (fun n => (hχ n).2.2.2.1) hlim hm hmPos

/-- Only the signed disk density changes. Both endpoints and the class
read are the same function of the native affine physical connection. -/
private theorem actual_signed_row_rescaled_at_the_same_disk_point
    {K : Representative} {r m : ℕ} (G : ActualFixedArityCylinder K r)
    (D : IntrinsicDiskForm) (a : ℂ → ℝ)
    (hD : ∀ z, D.density z = a z * G.signedDisk.density z)
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K) (z : ActualDisk) :
    actualNativeSignedClassRow { G with signedDisk := D } A V z =
      fun c => a z.val * actualNativeSignedClassRow G A V z c := by
  funext c
  have hc : actualNativeClassRow { G with signedDisk := D } A V z c =
    actualNativeClassRow G A V z c := rfl
  change D.density z.val * actualNativeClassRow { G with signedDisk := D } A V z c =
    a z.val * (G.signedDisk.density z.val * actualNativeClassRow G A V z c)
  rw [hc,hD,mul_assoc]

def ExpectedB2896NativeSignedPointwiseJet : Prop :=
  ∀     {K : Representative} {r m : ℕ} (G : ActualFixedArityCylinder K r)
    (D : IntrinsicDiskForm) (a : ℂ → ℝ)
    (hD : ∀ z, D.density z = a z * G.signedDisk.density z)
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K) (z : ActualDisk)
    (c : NativeParameters m) (j : ℕ),
    iteratedFDeriv ℝ j (actualNativeSignedClassRow { G with signedDisk := D } A V z) c =
      a z.val • iteratedFDeriv ℝ j (actualNativeSignedClassRow G A V z) c

theorem actual_signed_jet_rescaled_at_the_same_disk_point : ExpectedB2896NativeSignedPointwiseJet := by
  intro K r m G D a hD A V z c j
  rw [actual_signed_row_rescaled_at_the_same_disk_point G D a hD A V z]
  let T : ℝ →L[ℝ] ℝ := (a z.val) • ContinuousLinearMap.id ℝ ℝ
  change iteratedFDeriv ℝ j (T ∘ actualNativeSignedClassRow G A V z) c = _
  rw [T.iteratedFDeriv_comp_left (actualNativeSignedClassRow_smooth G A V z).contDiffAt
    (show (j : ℕ∞ω) ≤ ∞ by simp)]
  rfl


open private diskSet zeroOutsideActualDisk actual_disk_zero_extended_integrable_restrict
  actual_closed_disk_compact from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets

private theorem actual_rescaled_signed_jet_integral_le {K : Representative} {r m : ℕ}
    (G : ActualFixedArityCylinder K r) (D : IntrinsicDiskForm) (a : ℂ → ℝ)
    (ha : Continuous a) (hD : ∀ z, D.density z = a z * G.signedDisk.density z)
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (c : NativeParameters m) (j : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z : ActualDisk, ‖iteratedFDeriv ℝ j (actualNativeSignedClassRow G A V z) c‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (fun y => intrinsicValue ({ G with signedDisk := D }).toOriginal
        (affineConnection A V y)) c -
      iteratedFDeriv ℝ j (fun y => intrinsicValue G.toOriginal (affineConnection A V y)) c‖ ≤
        M * (∫ z in Metric.closedBall (0 : ℂ) 1, |a z - 1|) := by
  let Gn : ActualFixedArityCylinder K r := { G with signedDisk := D }
  let R := fun (H : ActualFixedArityCylinder K r) =>
    zeroOutsideActualDisk (fun z => iteratedFDeriv ℝ j (actualNativeSignedClassRow H A V z) c)
  let μ := (volume : Measure ℂ).restrict diskSet
  have hInt (H : ActualFixedArityCylinder K r) : Integrable (R H) μ :=
    actual_disk_zero_extended_integrable_restrict
      ((the_actual_signed_class_parameter_and_disk_jet_is_joint_continuous K r m H A V j).comp
        (continuous_const.prodMk continuous_id))
  have hDset : diskSet = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp only [diskSet,mem_setOf_eq,Metric.mem_closedBall,dist_zero_right]
  have hAint : Integrable (fun z : ℂ => M * |a z - 1|) μ := by
    change IntegrableOn _ diskSet
    rw [hDset]
    exact (continuous_const.mul ((ha.sub continuous_const).abs)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hLe (z : ℂ) : ‖R Gn z - R G z‖ ≤ M * |a z - 1| := by
    by_cases hz : ‖z‖ ≤ 1
    · let zD : ActualDisk := ⟨z,hz⟩
      let X := iteratedFDeriv ℝ j (actualNativeSignedClassRow G A V zD) c
      have hE : R Gn z - R G z = (a z - 1) • X := by
        have hd := actual_signed_jet_rescaled_at_the_same_disk_point G D a hD A V zD c j
        have hR : R Gn z = a z • X := by
          simpa only [R,Gn,zeroOutsideActualDisk,dif_pos hz,X,zD] using hd
        have hX : R G z = X := by
          simp only [R,zeroOutsideActualDisk,dif_pos hz,X,zD]
        rw [hR,hX,sub_smul,one_smul]
      rw [hE,norm_smul,Real.norm_eq_abs,mul_comm M]
      exact mul_le_mul_of_nonneg_left (hb zD) (abs_nonneg _)
    · have hZ : R Gn z = 0 := by simp only [R,zeroOutsideActualDisk,dif_neg hz]
      have hZ' : R G z = 0 := by simp only [R,zeroOutsideActualDisk,dif_neg hz]
      rw [hZ,hZ',sub_zero,norm_zero]
      exact mul_nonneg hM (abs_nonneg _)
  change ‖iteratedFDeriv ℝ j (fun y => intrinsicValue Gn.toOriginal (affineConnection A V y)) c -
    iteratedFDeriv ℝ j (fun y => intrinsicValue G.toOriginal (affineConnection A V y)) c‖ ≤ _
  rw [original_native_affine_scalar_jet_is_the_actual_signed_closed_disk_integral K r m Gn A V c j,
      original_native_affine_scalar_jet_is_the_actual_signed_closed_disk_integral K r m G A V c j]
  change ‖(∫ z, R Gn z ∂μ) - ∫ z, R G z ∂μ‖ ≤ _
  rw [← integral_sub (hInt Gn) (hInt G)]
  calc
    ‖∫ z, (R Gn z - R G z) ∂μ‖ ≤ ∫ z, ‖R Gn z - R G z‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, M * |a z - 1| ∂μ := integral_mono ((hInt Gn).sub (hInt G)).norm hAint hLe
    _ = _ := by rw [integral_const_mul]; exact congrArg (fun s : Set ℂ =>
        M * (∫ z in s, |a z - 1|)) hDset

/-- On each compact affine parameter set, every fixed jet order converges
for the actual same holonomy and class; no derivative acts on the disk mask. -/
def ExpectedB2896AllOriginalCompactAffineJetLimits : Prop :=
  ∀ (K : Representative) (H : IntrinsicGenerator K),
    ∃ (χ : ℕ → ℂ → ℝ) (r : ℕ → ℝ) (D : ℕ → IntrinsicDiskForm),
      (∀ n, 0 < r n ∧ r n < 1 ∧ ContDiff ℝ ∞ (D n).density ∧
        HasCompactSupport (D n).density ∧ tsupport (D n).density ⊆ Metric.ball (0 : ℂ) 1 ∧
        (∀ z : ℂ, r n ≤ ‖z‖ → (D n).density z = 0) ∧
        (∫ z in Metric.closedBall (0 : ℂ) 1, (D n).density z) = 1) ∧
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ (∀ z, χ n z ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ z : ℂ, r n ≤ ‖z‖ → χ n z = 0) ∧
        let mass := ∫ z in Metric.closedBall (0 : ℂ) 1, χ n z * H.disk_density.density z
        (1 / 2 : ℝ) < mass ∧
        ∀ z, (D n).density z = χ n z * H.disk_density.density z / mass) ∧
      ∀ (m : ℕ) (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
        (S : Set (Fin m → ℝ)), IsCompact S → ∀ j : ℕ,
        TendstoUniformlyOn
          (fun n => iteratedFDeriv ℝ j (fun y : Fin m → ℝ =>
            intrinsicValue { H with disk_density := D n } (affineConnection A V y)))
          (iteratedFDeriv ℝ j (fun y : Fin m → ℝ => intrinsicValue H (affineConnection A V y)))
          atTop S

theorem the_actual_original_normalized_cutoffs_approximate_all_compact_affine_jets : ExpectedB2896AllOriginalCompactAffineJetLimits := by
  intro K H
  obtain ⟨χ,r,D,hχ,_hχLimit,hmPos,_hm,hD,hSupport,hL1⟩ :=
    actual_normalized_interior_cutoffs_with_their_original_signed_multiplier K H
  refine ⟨χ,r,D,?_,?_,?_⟩
  · intro n
    exact ⟨(hχ n).1,(hχ n).2.1,hSupport n⟩
  · intro n
    exact ⟨(hχ n).2.2.1,(hχ n).2.2.2.1,(hχ n).2.2.2.2,hmPos n,hD n⟩
  intro m A V S hS j
  letI : CompactSpace ActualDisk := actual_closed_disk_compact
  let G := captureActualFixedArityCylinder H
  have hG : G.toOriginal = H := capture_fixed_arity_has_the_same_original_cylinder K H
  have hNew (n : ℕ) : ({ G with signedDisk := D n }).toOriginal =
      { H with disk_density := D n } := by
    change { G.toOriginal with disk_density := D n } = _
    rw [hG]
  let a := fun n z => χ n z / (∫ w in Metric.closedBall (0 : ℂ) 1, χ n w * H.disk_density.density w)
  have hScale (n : ℕ) (z : ℂ) : (D n).density z = a n z * G.signedDisk.density z := by
    change (D n).density z = a n z * H.disk_density.density z
    rw [hD n z]
    dsimp only [a]
    simp only [div_eq_mul_inv]
    ring
  let J := fun p : (Fin m → ℝ) × ActualDisk =>
    iteratedFDeriv ℝ j (actualNativeSignedClassRow G A V p.2) p.1
  have hJ : Continuous J :=
    the_actual_signed_class_parameter_and_disk_jet_is_joint_continuous K H.arity m G A V j
  obtain ⟨M₀,hM₀⟩ := (hS.prod (isCompact_univ : IsCompact (Set.univ : Set ActualDisk))).exists_bound_of_continuousOn
    hJ.continuousOn
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hj (c : Fin m → ℝ) (hc : c ∈ S) (z : ActualDisk) :
      ‖iteratedFDeriv ℝ j (actualNativeSignedClassRow G A V z) c‖ ≤ M :=
    (hM₀ (c,z) ⟨hc,Set.mem_univ _⟩).trans (le_max_left _ _)
  have hRate : Tendsto (fun n => M * (∫ z in Metric.closedBall (0 : ℂ) 1, |a n z - 1|)) atTop (𝓝 0) := by
    have hA : Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) 1, |a n z - 1|) atTop (𝓝 0) := hL1
    simpa only [mul_zero] using (tendsto_const_nhds (x := M)).mul hA
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [hRate.eventually (Iio_mem_nhds he)] with n hn c hc
  have hA : Continuous (a n) := (hχ n).2.2.1.continuous.div_const _
  have hI := actual_rescaled_signed_jet_integral_le G (D n) (a n) hA (hScale n) A V c j M hM (hj c hc)
  rw [hNew,hG] at hI
  exact lt_of_le_of_lt (by simpa only [dist_eq_norm,norm_sub_rev] using hI) hn

open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue
  (one_original_catalogue_contains_the_actual_fixed_order_approximation_sequences
   one_original_weighted_singleton_approximates_the_actual_difference_jets
   the_actual_original_atom_affine_scalar_is_smooth)
open private singleton_coefficient singleton_series_value from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFamilyHasItsActualFirstTameDivisor

private theorem actual_intrinsic_singleton_affine_function_eq {K : Representative}
    (P : WeightedFamily K) (i m : ℕ) (A : SmoothConnection K) (V : Fin m → SmoothConnection K) :
    (fun y : Fin m → ℝ => seriesValue P (lp.single 1 i (P.weight i)) (affineConnection A V y)) =
      (fun y : Fin m → ℝ => intrinsicValue (P.generator i) (affineConnection A V y)) :=
  funext (fun y => singleton_series_value P i (affineConnection A V y))

/-- One single catalogue of actual interior normalized disk atoms. It works
for all choices of weights, using an actual singleton for each physical
compact finite-affine jet request, including order zero. -/
def ExpectedB2896OriginalFullInteriorCatalogueDensity : Prop :=
    ∀ K : Representative, ∃ Gs : ℕ → IntrinsicGenerator K,
      (∀ i, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
        ContDiff ℝ ∞ (Gs i).disk_density.density ∧
        HasCompactSupport (Gs i).disk_density.density ∧
        tsupport (Gs i).disk_density.density ⊆ Metric.ball (0 : ℂ) 1 ∧
        (∀ z : ℂ, r ≤ ‖z‖ → (Gs i).disk_density.density z = 0) ∧
        (∫ z in Metric.closedBall (0 : ℂ) 1, (Gs i).disk_density.density z) = 1) ∧
      (∃ G₀ : ℕ → IntrinsicGenerator K, ∀ i, ∃ (j : ℕ) (r : ℝ) (χ : ℂ → ℝ),
        0 < r ∧ r < 1 ∧ ContDiff ℝ ∞ χ ∧ (∀ z, χ z ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ z : ℂ, r ≤ ‖z‖ → χ z = 0) ∧
        (Gs i) = { G₀ j with disk_density := (Gs i).disk_density } ∧
        let mass := ∫ z in Metric.closedBall (0 : ℂ) 1, χ z * (G₀ j).disk_density.density z
        (1 / 2 : ℝ) < mass ∧
        ∀ z, (Gs i).disk_density.density z = χ z * (G₀ j).disk_density.density z / mass) ∧
      ∀ (P : WeightedFamily K), P.generator = Gs → CylinderDensityGoal P ∧
        ∀ (Q : IntrinsicGenerator K) (m : ℕ) (A : SmoothConnection K)
          (V : Fin m → SmoothConnection K) (S : Set (Fin m → ℝ)), IsCompact S →
          ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ i : ℕ,
            coefficient P (lp.single 1 i (P.weight i)) i = 1 ∧
            ∀ c ∈ S, ∀ j : ℕ, j ≤ k →
              ‖iteratedFDeriv ℝ j (fun y : Fin m → ℝ =>
                seriesValue P (lp.single 1 i (P.weight i)) (affineConnection A V y) -
                  intrinsicValue Q (affineConnection A V y)) c‖ < ε

theorem the_original_interior_disk_catalogue_has_its_actual_full_density : ExpectedB2896OriginalFullInteriorCatalogueDensity := by
  classical
  intro K
  obtain ⟨G₀,hCat⟩ := one_original_catalogue_contains_the_actual_fixed_order_approximation_sequences K
  choose χ r D hD using fun i => the_actual_original_normalized_cutoffs_approximate_all_compact_affine_jets K (G₀ i)
  let decodePair (q : ℕ) : ℕ × ℕ := (Encodable.decode q : Option (ℕ × ℕ)).getD (0,0)
  let Gs : ℕ → IntrinsicGenerator K := fun q =>
    { G₀ (decodePair q).1 with disk_density := D (decodePair q).1 (decodePair q).2 }
  refine ⟨Gs, ?_, ?_, ?_⟩
  · intro i
    exact ⟨r (decodePair i).1 (decodePair i).2, (hD (decodePair i).1).1 (decodePair i).2⟩
  · refine ⟨G₀,?_⟩
    intro i
    let j := (decodePair i).1
    let n := (decodePair i).2
    have hr := (hD j).1 n
    obtain ⟨hχ,hRange,hVan,hMass,hEq⟩ := (hD j).2.1 n
    exact ⟨j,r j n,χ j n,hr.1,hr.2.1,hχ,hRange,hVan,rfl,hMass,hEq⟩
  intro P hP
  have actual_find (Q : IntrinsicGenerator K) (m : ℕ)
      (A : SmoothConnection K) (V : Fin m → SmoothConnection K) (S : Set (Fin m → ℝ))
      (hS : IsCompact S) (k : ℕ) (ε : ℝ) (he : 0 < ε) :
      ∃ q : ℕ, coefficient P (lp.single 1 q (P.weight q)) q = 1 ∧
        ∀ c ∈ S, ∀ j : ℕ, j ≤ k →
          ‖iteratedFDeriv ℝ j (fun y : Fin m → ℝ =>
            seriesValue P (lp.single 1 q (P.weight q)) (affineConnection A V y) -
              intrinsicValue Q (affineConnection A V y)) c‖ < ε := by
    let P₀ : WeightedFamily K := ⟨G₀,fun _ => 1,fun _ => zero_lt_one⟩
    have hh : 0 < ε / 2 := by positivity
    obtain ⟨i,_hi,hNear⟩ := one_original_weighted_singleton_approximates_the_actual_difference_jets
      G₀ hCat P₀ rfl Q m A V S hS k (ε / 2) hh
    let old := fun y : Fin m → ℝ => intrinsicValue (G₀ i) (affineConnection A V y)
    let goal := fun y : Fin m → ℝ => intrinsicValue Q (affineConnection A V y)
    let inside := fun n (y : Fin m → ℝ) =>
      intrinsicValue { G₀ i with disk_density := D i n } (affineConnection A V y)
    have oldSmooth : ContDiff ℝ ∞ old := the_actual_original_atom_affine_scalar_is_smooth (G₀ i) A V
    have goalSmooth : ContDiff ℝ ∞ goal := the_actual_original_atom_affine_scalar_is_smooth Q A V
    have hOld : ∀ c ∈ S, ∀ j : ℕ, j ≤ k →
        ‖iteratedFDeriv ℝ j old c - iteratedFDeriv ℝ j goal c‖ < ε / 2 := by
      intro c hc j hj
      have ht := hNear c hc j hj
      change ‖iteratedFDeriv ℝ j
        ((fun y : Fin m → ℝ => seriesValue P₀ (lp.single 1 i (P₀.weight i)) (affineConnection A V y)) - goal) c‖ < _ at ht
      rw [actual_intrinsic_singleton_affine_function_eq P₀ i m A V] at ht
      change ‖iteratedFDeriv ℝ j (old - goal) c‖ < _ at ht
      have hOrder : (j : ℕ∞ω) ≤ ∞ := by simp
      rwa [iteratedFDeriv_sub_apply (oldSmooth.of_le hOrder).contDiffAt
        (goalSmooth.of_le hOrder).contDiffAt] at ht
    have hAll : ∀ᶠ n in atTop, ∀ j : Fin (k+1), ∀ c ∈ S,
        ‖iteratedFDeriv ℝ j.val (inside n) c - iteratedFDeriv ℝ j.val old c‖ < ε / 2 := by
      apply Filter.eventually_all.mpr
      intro j
      have ht := (hD i).2.2 m A V S hS j.val
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht (ε / 2) hh] with n hn c hc
      simpa only [dist_eq_norm,norm_sub_rev,inside,old] using hn c hc
    obtain ⟨n,hn⟩ := hAll.exists
    let q := Encodable.encode (i,n)
    have hDecode : decodePair q = (i,n) := by simp [decodePair,q,Encodable.encodek]
    have hQ : P.generator q = { G₀ i with disk_density := D i n } := by
      rw [hP]
      change { G₀ (decodePair q).1 with disk_density := D (decodePair q).1 (decodePair q).2 } = _
      rw [hDecode]
    have hRead : (fun y : Fin m → ℝ => seriesValue P (lp.single 1 q (P.weight q))
        (affineConnection A V y)) = inside n := by
      rw [actual_intrinsic_singleton_affine_function_eq P q m A V,hQ]
    have hSmooth : ContDiff ℝ ∞ (inside n) :=
      the_actual_original_atom_affine_scalar_is_smooth { G₀ i with disk_density := D i n } A V
    refine ⟨q,by rw [singleton_coefficient P q q,ite_eq_left rfl],?_⟩
    intro c hc j hj
    change ‖iteratedFDeriv ℝ j ((fun y : Fin m → ℝ =>
      seriesValue P (lp.single 1 q (P.weight q)) (affineConnection A V y)) - goal) c‖ < ε
    have hOrder : (j : ℕ∞ω) ≤ ∞ := by simp
    rw [hRead,iteratedFDeriv_sub_apply (hSmooth.of_le hOrder).contDiffAt
      (goalSmooth.of_le hOrder).contDiffAt]
    let newRow := iteratedFDeriv ℝ j (inside n) c
    let oldRow := iteratedFDeriv ℝ j old c
    let goalRow := iteratedFDeriv ℝ j goal c
    change ‖newRow - goalRow‖ < ε
    calc
      ‖newRow - goalRow‖ ≤ ‖newRow - oldRow‖ + ‖oldRow - goalRow‖ := by
        simpa only [dist_eq_norm] using dist_triangle newRow oldRow goalRow
      _ < ε / 2 + ε / 2 := add_lt_add (hn ⟨j,Nat.lt_succ_of_le hj⟩ c hc) (hOld c hc j hj)
      _ = ε := by ring
  refine ⟨?_,actual_find⟩
  intro Q m A V S hS k ε he
  obtain ⟨i,_,hi⟩ := actual_find Q m A V S hS k ε he
  exact ⟨lp.single 1 i (P.weight i),hi⟩

open Lean in
run_cmd do
  let home := `KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorDiskCutoffCatalogueHasItsActualFullDensity
  let roots : Array Name := #[`KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorDiskCutoffCatalogueHasItsActualFullDensity.the_actual_original_normalized_cutoffs_approximate_all_compact_affine_jets,`KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorDiskCutoffCatalogueHasItsActualFullDensity.the_original_interior_disk_catalogue_has_its_actual_full_density]
  let expected : Array (Name × String) := #[
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsHaveTheirActualInteriorDiskApproximations, "the_same_original_boundary_holonomy_atoms_have_their_actual_interior_disk_approximations"),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsHaveTheirActualInteriorDiskApproximations, "disk_density_tendsto_abs_error"),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries, "original_native_actual_atom_basics"),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets, "actualNativeSignedClassRow_smooth"),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets, "actual_disk_zero_extended_integrable_restrict"),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets, "the_actual_signed_class_parameter_and_disk_jet_is_joint_continuous"),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets, "original_native_affine_scalar_jet_is_the_actual_signed_closed_disk_integral"),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability, "capture_fixed_arity_has_the_same_original_cylinder"),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue, "one_original_catalogue_contains_the_actual_fixed_order_approximation_sequences"),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue, "one_original_weighted_singleton_approximates_the_actual_difference_jets"),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue, "the_actual_original_atom_affine_scalar_is_smooth"),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFamilyHasItsActualFirstTameDivisor, "singleton_coefficient"),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFamilyHasItsActualFirstTameDivisor, "singleton_series_value")]
  let env ← getEnv
  let seen ← IO.mkRef roots
  let work ← IO.mkRef roots
  let hits ← IO.mkRef (#[] : Array (Name × Nat))
  for _ in List.range 400 do
    let entries ← work.get
    if entries.isEmpty then break
    let n := entries.back!
    work.set entries.pop
    let some item := env.find? n | throwError "B2896_WHOLE_ROOT_MISSING {n}"
    let some proof := item.value? (allowOpaque := true) | continue
    let walk : BaseIO Unit := proof.forEach fun t => do
      if let .const child _ := t then
        let s := child.toString
        if s.startsWith home.toString || s.startsWith ("_private." ++ home.toString ++ ".") then
          unless (← seen.get).contains child do
            seen.modify (·.push child)
            work.modify (·.push child)
      if t.isApp then
        if let .const head _ := t.getAppFn then
          if expected.any (fun z => head.toString.endsWith ("." ++ z.2)) then
            hits.modify (·.push (head,t.getAppNumArgs'))
    liftM walk
  unless (← work.get).isEmpty do throwError "B2896_WHOLE_PROOF_WALK_INCOMPLETE"
  let h ← hits.get
  for (owner,leaf) in expected do
    let hh := h.filter (fun t => t.1.toString.endsWith ("." ++ leaf))
    unless !hh.isEmpty do throwError "B2896_WHOLE_NO_ACTUAL_CALL {leaf}"
    let applied := hh.foldl (fun n row => max n row.2) 0
    for (name,argc) in hh.filter (fun z => z.2 == applied) do
      let some v := env.find? name | throwError "B2896_WHOLE_ACTUAL_HEAD_MISSING {name}"
      let mut known := 0
      let mut cursor := v.type
      let mut stopped := false
      for _ in List.range 400 do
        match cursor with
        | .forallE _ _ b _ => known := known + 1; cursor := b
        | .letE _ _ v b _ => cursor := b.instantiate1 v
        | .mdata _ b => cursor := b
        | _ => stopped := true; break
      unless stopped do throwError "B2896_WHOLE_ACTUAL_TYPE_CENSUS_INCOMPLETE {name}"
      let origin := (env.getModuleIdxFor? name).map (fun i => env.header.moduleNames[i]!)
      unless origin == some owner && known > 0 && argc == known do
        throwError "B2896_WHOLE_ACTUAL_BAD_ARITY {name} expected {known} applied {argc} owner {origin}"
    logInfo m!"B2896_WHOLE_ORIGINAL_ACTUAL {leaf} argv={applied} module={owner}"
  for root in roots do
    let aa ← Lean.collectAxioms root
    unless aa.all (fun a => [`propext,`Classical.choice,`Quot.sound].contains a) do
      throwError "B2896_WHOLE_NONSTANDARD_AXIOMS {root} {aa}"
    logInfo m!"B2896_WHOLE_STD3 {root} {aa}"

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorDiskCutoffCatalogueHasItsActualFullDensity
