import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualStrongPhysicalSecants
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsSupplyTheirActualCoreReadouts
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySmoothGradientAgreesWithItsActualHilbertGradient
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.Complete

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

open Set Filter Function MeasureTheory Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise BigOperators ENNReal NNReal Topology InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport HolonomyPerturbation SphereIntegration ManifoldConnections SingularAnalysis
open FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.FullContracts20261013
open FloerPerturbations CobordismPerturbations FloerCriticalContracts FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
open KnotHolonomy.ProofExecution20261113.B2825ActualDiskDirectionMassPhysicalL2
open KnotHolonomy.ProofExecution20261113.B2825ActualAtomTraceHessianIdentification
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualStrongPhysicalSecants
open KnotHolonomy.ProofExecution20261113.B2828NativeSU2SelfTraceControlsPhysicalEntryNorm

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualMixedHessian
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open private affineLine_eval tracePairingIntegral tracePairingIntegral_affineLine from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity
open private native_actual_affine_axis_add from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientsHaveTheirActualStrongPhysicalL2AffineLipschitz
open private scaleConnection scaleConnection_apply from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport
open private testNormSquare_support_of_zero_off from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients

/-- The measured first variation of the actual chosen smooth gradient. -/
def originalMixedReadPair {K : Representative} (ν : ℕ) {Q : WeightedFamily K}
    (VQ : SmoothGradientOutput ν Q) (p : Perturbation)
    (A H W : SmoothConnection K) (s : ℝ) : ℝ :=
  ∫ x, tracePairingDensity ν (VQ.gradient p (affineLine A H s)) W x ∂patchedConeMeasure K (ν : ℝ)

/-- Exactly the chronological native atom Hessian of B2825, not a new derivative supplier. -/
def originalAtomMixedEntry {K : Representative} (Q : WeightedFamily K) (i : ℕ)
    (A H W : SmoothConnection K) : ℝ :=
  let f := fun u : TwoOriginalDirections =>
    intrinsicValue (Q.generator i) (affineConnection A ![H,W] u)
  fderiv ℝ (fun u => fderiv ℝ f u secondCoordinate) 0 firstCoordinate

def originalWeightedMixedEntry {K : Representative} (Q : WeightedFamily K) (p : Perturbation)
    (A H W : SmoothConnection K) : ℝ :=
  ∑' i : ℕ, coefficient Q p i * originalAtomMixedEntry Q i A H W

/-- The precise scalar assertion on the fixed countable catalogue already admitted by B2830. -/
def ActualInfiniteMixedCatalogue {K : Representative} (ν : ℕ) (Q : WeightedFamily K)
    (VQ : SmoothGradientOutput ν Q) (A H : ℕ → SmoothConnection K) (M : ℕ → ℝ) : Prop :=
  (∀ (j : ℕ) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
    ∀ (p : Perturbation) (W : SmoothConnection K), HasCompactSupport (testNormSquare ν W) →
      let X := affineLine (A j) (H j) s
      HasDerivAt (originalMixedReadPair ν VQ p (A j) (H j) W)
        (originalWeightedMixedEntry Q p X (H j) W) s ∧
      Summable (fun i : ℕ => |coefficient Q p i * originalAtomMixedEntry Q i X (H j) W|) ∧
      (∑' i : ℕ, |coefficient Q p i * originalAtomMixedEntry Q i X (H j) W|) ≤
        M j * actualPhysicalTestL2 ν (H j) * ‖p‖ * actualPhysicalTestL2 ν W ∧
      originalWeightedMixedEntry Q p X (H j) W = originalWeightedMixedEntry Q p X W (H j)) ∧
  ∀ (j k : ℕ) (s t : ℝ), s ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 →
    affineLine (A j) (H j) s = affineLine (A k) (H k) t →
    ∀ p : Perturbation,
      let D := originalWeightedMixedEntry Q p (affineLine (A j) (H j) s) (H j) (H k)
      HasDerivAt (originalMixedReadPair ν VQ p (A j) (H j) (H k)) D s ∧
      HasDerivAt (originalMixedReadPair ν VQ p (A k) (H k) (H j)) D t

open private weighted_single_eq_coeff_smul exact_param_hasSum_norm from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualStrongPhysicalSecants

private theorem original_atom_both_derivatives {K : Representative} (ν : ℕ)
    (hν : 0 < (ν : ℝ)) (Q : WeightedFamily K) (VQ : SmoothGradientOutput ν Q)
    (i : ℕ) (X H W : SmoothConnection K)
    (hH : HasCompactSupport (testNormSquare ν H))
    (hW : HasCompactSupport (testNormSquare ν W)) :
    let a : Perturbation := lp.single 1 i (Q.weight i)
    HasDerivAt (originalMixedReadPair ν VQ a X H W) (originalAtomMixedEntry Q i X H W) 0 ∧
    HasDerivAt (originalMixedReadPair ν VQ a X W H) (originalAtomMixedEntry Q i X H W) 0 := by
  let Z : Fin 0 → SmoothConnection K := Fin.elim0
  obtain ⟨_,_,hRaw⟩ :=
    the_same_original_physical_boundary_atom_has_its_actual_symmetric_L2_mixed_hessian
      K ν hν Q i VQ 0 X Z 0 0 le_rfl
  have hC : (0 : Fin 0 → ℝ) ∈ Metric.closedBall (0 : Fin 0 → ℝ) 0 := by simp
  have hX : affineConnection X Z (0 : Fin 0 → ℝ) = X := by
    apply Subtype.ext
    funext p
    apply ContinuousLinearMap.ext
    intro u
    change affineTangentForm (𝓡 3) X.val (fun i => (Z i).val) 0 p u = X.val p u
    simp only [affineTangentForm_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  obtain ⟨_,_,h₁,h₂,_⟩ := hRaw 0 hC H W hH hW
  rw [hX] at h₁ h₂
  exact ⟨h₁,h₂⟩

private theorem original_atom_entry_is_symmetric {K : Representative} (ν : ℕ)
    (hν : 0 < (ν : ℝ)) (Q : WeightedFamily K) (VQ : SmoothGradientOutput ν Q)
    (i : ℕ) (X H W : SmoothConnection K)
    (hH : HasCompactSupport (testNormSquare ν H))
    (hW : HasCompactSupport (testNormSquare ν W)) :
    originalAtomMixedEntry Q i X H W = originalAtomMixedEntry Q i X W H :=
  ((original_atom_both_derivatives ν hν Q VQ i X H W hH hW).2).unique
    ((original_atom_both_derivatives ν hν Q VQ i X W H hW hH).1)

private theorem original_read_pair_smul_parameter {K : Representative} (ν : ℕ)
    (hν : 0 < (ν : ℝ)) (Q : WeightedFamily K) (hQ : SeriesAnalyticGoal Q)
    (VQ : SmoothGradientOutput ν Q) (z : ℝ) (p : Perturbation)
    (A H W : SmoothConnection K) (t : ℝ) :
    originalMixedReadPair ν VQ (z • p) A H W t = z * originalMixedReadPair ν VQ p A H W t := by
  have hs :=
    (OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity.actualGradientKeepsItsActualFiniteLinearity.{0}
      Q hQ hν.ne' VQ (affineLine A H t)).2.2.1 z p
  have he (x : Complement K) :
      tracePairingDensity ν (VQ.gradient (z • p) (affineLine A H t)) W x =
      z * tracePairingDensity ν (VQ.gradient p (affineLine A H t)) W x := by
    simp only [tracePairingDensity, hs, Pi.smul_apply, ContinuousLinearMap.smul_apply,
      smul_mul_assoc, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, ← Finset.mul_sum]
    ring
  unfold originalMixedReadPair
  simp_rw [he, integral_const_mul]

private theorem original_coordinate_atom_derivative {K : Representative} (ν : ℕ)
    (hν : 0 < (ν : ℝ)) (Q : WeightedFamily K) (hQ : SeriesAnalyticGoal Q)
    (VQ : SmoothGradientOutput ν Q) (p : Perturbation) (i : ℕ) (A H W : SmoothConnection K)
    (hH : HasCompactSupport (testNormSquare ν H))
    (hW : HasCompactSupport (testNormSquare ν W)) (s : ℝ) :
    HasDerivAt (originalMixedReadPair ν VQ (lp.single 1 i (p i)) A H W)
      (coefficient Q p i * originalAtomMixedEntry Q i (affineLine A H s) H W) s := by
  let X := affineLine A H s
  let a : Perturbation := lp.single 1 i (Q.weight i)
  let c := coefficient Q p i
  have hb : HasDerivAt (originalMixedReadPair ν VQ a X H W) (originalAtomMixedEntry Q i X H W) 0 :=
    (original_atom_both_derivatives ν hν Q VQ i X H W hH hW).1
  have hz := hb.const_mul c
  have ht : HasDerivAt (fun x : ℝ => x-s) 1 s := (hasDerivAt_id' s).sub_const s
  have hc := hz.comp_of_eq s ht (sub_self s).symm
  have he : (fun t => c * originalMixedReadPair ν VQ a X H W (t-s)) =
      originalMixedReadPair ν VQ (lp.single 1 i (p i)) A H W := by
    funext t
    rw [weighted_single_eq_coeff_smul Q p i, original_read_pair_smul_parameter ν hν Q hQ]
    have hh : affineLine X H (t-s) = affineLine A H t := by
      rw [show X = affineLine A H s from rfl, native_actual_affine_axis_add,
        show s + (t-s) = t by ring]
    simp only [originalMixedReadPair, hh, a, c]
  rw [← he]
  simpa only [Function.comp_def,mul_one] using hc

private theorem original_read_secant_eq_difference {K : Representative} (ν : ℕ)
    {Q : WeightedFamily K} (VQ : SmoothGradientOutput ν Q) (p : Perturbation)
    (A H W : SmoothConnection K) (hW : HasCompactSupport (testNormSquare ν W))
    (s t : ℝ) :
    tracePairingIntegral ν (originalNativeGradientSecant VQ p A H s t) W =
      originalMixedReadPair ν VQ p A H W t - originalMixedReadPair ν VQ p A H W s := by
  have z := (tracePairingIntegral_affineLine ν
    (VQ.gradient p (affineLine A H t)) (VQ.gradient p (affineLine A H s)) W (-1)
    (VQ.integrable p _ W hW) (VQ.integrable p _ W hW)).2
  simpa only [originalNativeGradientSecant, originalMixedReadPair, tracePairingIntegral,
    neg_mul,one_mul,sub_eq_add_neg] using z

private def NativeCatalogueSecantPairBound {K : Representative} (ν : ℕ) {Q : WeightedFamily K}
    (VQ : SmoothGradientOutput ν Q) (A H : ℕ → SmoothConnection K) (M : ℕ → ℝ) : Prop :=
  ∀ j (q : Perturbation) (W : SmoothConnection K), HasCompactSupport (testNormSquare ν W) →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |originalMixedReadPair ν VQ q (A j) (H j) W t -
        originalMixedReadPair ν VQ q (A j) (H j) W s| ≤
        M j * actualPhysicalTestL2 ν (H j) * |t-s| * ‖q‖ * actualPhysicalTestL2 ν W

private theorem original_same_coefficient_pointwise_hasSum {K : Representative} (ν : ℕ)
    (hν : 0 < (ν : ℝ)) (Q : WeightedFamily K) (hQ : SeriesAnalyticGoal Q)
    (VQ : SmoothGradientOutput ν Q) (p : Perturbation) (A H W : SmoothConnection K)
    (hW : HasCompactSupport (testNormSquare ν W)) (t : ℝ) :
    HasSum (fun i : ℕ => originalMixedReadPair ν VQ (lp.single 1 i (p i)) A H W t)
      (originalMixedReadPair ν VQ p A H W t) := by
  obtain ⟨_,_,_,hS,_,_,_⟩ :=
    OriginalBoundaryHolonomyGradientHasItsActualContinuousWeakPairing.actualGradientHasItsContinuousWeakPairing
      Q hQ hν.ne' VQ (affineLine A H t) W hW
  exact (hS p).1

private theorem actual_infinite_mixed_hessian_on_catalogue {K : Representative} (ν : ℕ)
    (hν : 0 < (ν : ℝ)) (Q : WeightedFamily K) (hQ : SeriesAnalyticGoal Q)
    (VQ : SmoothGradientOutput ν Q) (A H : ℕ → SmoothConnection K) (M : ℕ → ℝ)
    (hH : ∀ j, HasCompactSupport (testNormSquare ν (H j)))
    (hM : ∀ j, 1 ≤ M j) (hSec : NativeCatalogueSecantPairBound ν VQ A H M) :
    ActualInfiniteMixedCatalogue ν Q VQ A H M := by
  have hOne (j : ℕ) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1)
      (p : Perturbation) (W : SmoothConnection K)
      (hW : HasCompactSupport (testNormSquare ν W)) :
      let X := affineLine (A j) (H j) s
      HasDerivAt (originalMixedReadPair ν VQ p (A j) (H j) W)
        (originalWeightedMixedEntry Q p X (H j) W) s ∧
      Summable (fun i : ℕ => |coefficient Q p i * originalAtomMixedEntry Q i X (H j) W|) ∧
      (∑' i : ℕ, |coefficient Q p i * originalAtomMixedEntry Q i X (H j) W|) ≤
        M j * actualPhysicalTestL2 ν (H j) * ‖p‖ * actualPhysicalTestL2 ν W ∧
      originalWeightedMixedEntry Q p X (H j) W = originalWeightedMixedEntry Q p X W (H j) := by
    let X := affineLine (A j) (H j) s
    let F := originalMixedReadPair ν VQ p (A j) (H j) W
    let Fy (i : ℕ) := originalMixedReadPair ν VQ (lp.single 1 i (p i)) (A j) (H j) W
    let k (i : ℕ) := coefficient Q p i * originalAtomMixedEntry Q i X (H j) W
    let B : ℝ := M j * actualPhysicalTestL2 ν (H j) * actualPhysicalTestL2 ν W
    let b (i : ℕ) := B * ‖p i‖
    have hb : HasSum b (B * ‖p‖) := (exact_param_hasSum_norm p).mul_left B
    have ha (i : ℕ) : HasDerivAt (Fy i) (k i) s :=
      original_coordinate_atom_derivative ν hν Q hQ VQ p i (A j) (H j) W (hH j) hW s
    have ha' (i : ℕ) : Tendsto (slope (Fy i) s) (𝓝[≠] s) (𝓝 (k i)) :=
      (ha i).tendsto_slope
    have hS : ∀ t, HasSum (fun i : ℕ => Fy i t) (F t) :=
      original_same_coefficient_pointwise_hasSum ν hν Q hQ VQ p (A j) (H j) W hW
    have hSlope (t : ℝ) : HasSum (fun i : ℕ => slope (Fy i) s t) (slope F s t) := by
      simpa only [slope, smul_eq_mul, vsub_eq_sub] using ((hS t).sub (hS s)).mul_left (t-s)⁻¹
    have hsC : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
    have hNear : ∀ᶠ t in 𝓝[≠] s, t ∈ Icc (0 : ℝ) 1 :=
      mem_of_superset
        (nhdsWithin_le_nhds (IsOpen.mem_nhds isOpen_Ioo hs))
        (fun _ ht => ⟨ht.1.le,ht.2.le⟩)
    have hNo : ∀ᶠ t in 𝓝[≠] s, t ≠ s := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ht
    have hDom : ∀ᶠ t in 𝓝[≠] s, ∀ i : ℕ, ‖slope (Fy i) s t‖ ≤ b i := by
      filter_upwards [hNear,hNo] with t ht hts i
      have hq : ‖(lp.single 1 i (p i) : Perturbation)‖ = ‖p i‖ :=
        lp.norm_single (E := fun _ : ℕ => ℝ) (p := 1) zero_lt_one i (p i)
      have hz : |t-s| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hts)
      have hb' := hSec j (lp.single 1 i (p i)) W hW s hsC t ht
      rw [hq] at hb'
      change |Fy i t - Fy i s| ≤ _ at hb'
      rw [slope, smul_eq_mul, vsub_eq_sub, norm_mul, Real.norm_eq_abs, abs_inv, Real.norm_eq_abs]
      calc
        _ ≤ |t-s|⁻¹ * (M j * actualPhysicalTestL2 ν (H j) * |t-s| * ‖p i‖ * actualPhysicalTestL2 ν W) :=
          mul_le_mul_of_nonneg_left hb' (inv_nonneg.mpr (abs_nonneg _))
        _ = b i := by
          dsimp [B,b]
          field_simp [hz] <;> ring
    have hLim := tendsto_tsum_of_dominated_convergence hb.summable ha' hDom
    have hEnd : Tendsto (slope F s) (𝓝[≠] s) (𝓝 (∑' i : ℕ, k i)) :=
      hLim.congr' (Filter.Eventually.of_forall fun t => (hSlope t).tsum_eq)
    have hLimBound (i : ℕ) : |k i| ≤ b i := by
      rw [← Real.norm_eq_abs]
      exact le_of_tendsto (ha' i).norm (hDom.mono (fun t ht => ht i))
    have hAbs : Summable (fun i : ℕ => |k i|) :=
      Summable.of_nonneg_of_le (fun i => abs_nonneg (k i)) hLimBound hb.summable
    have hAbsB : (∑' i : ℕ, |k i|) ≤ B * ‖p‖ :=
      (hAbs.tsum_le_tsum hLimBound hb.summable).trans_eq hb.tsum_eq
    have hFinal : B * ‖p‖ = M j * actualPhysicalTestL2 ν (H j) * ‖p‖ * actualPhysicalTestL2 ν W := by
      dsimp [B]
      ring
    have hd : HasDerivAt F (∑' i : ℕ,k i) s := (hasDerivAt_iff_tendsto_slope).2 hEnd
    refine ⟨hd,hAbs,hAbsB.trans_eq hFinal,?_⟩
    unfold originalWeightedMixedEntry
    apply tsum_congr
    intro i
    rw [original_atom_entry_is_symmetric ν hν Q VQ i X (H j) W (hH j) hW]
  refine ⟨hOne,?_⟩
  intro j k s t hs ht he p D
  have hj := hOne j s hs p (H k) (hH k)
  have hr := hOne k t ht p (H j) (hH j)
  refine ⟨hj.1,?_⟩
  have hr' := hr.1
  rw [← he, ← hj.2.2.2] at hr'
  exact hr'

open private coreField_memL2 physicalZeroJet_core nativeMatrixConnection native_tracePairing from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySmoothGradientAgreesWithItsActualHilbertGradient
open private test_eq_zero_outside_support from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsSupplyTheirActualCoreReadouts

abbrev NativeCompactDirection (K : Representative) (ν : ℕ) :=
  {W : SmoothConnection K // HasCompactSupport (testNormSquare ν W)}

private def compactCoreZero {K : Representative} (ν ell : ℕ) (hn : (ν : ℝ) ≠ 0)
    (R : SmoothConnection K) (W : NativeCompactDirection K ν) : Core K ν ell hn R 0 :=
  ⟨FixedConeBridge.nativeMatrixSmoothOneForm K W.1.val W.1.property.1 W.1.property.2,
   (OriginalBoundaryCompactTestsSupplyTheirActualCoreReadouts.actualCompactTestsSupplyTheirCoreReadouts
     K ν ell hn R W.1 W.2).2.1, fun i => Fin.elim0 i⟩

/-- The compact test is read in the exact original Core 0 physical zero slot. -/
def actualCompactNativeL2Readout {K : Representative} (ν ell : ℕ) (hn : (ν : ℝ) ≠ 0)
    (R : SmoothConnection K) (W : NativeCompactDirection K ν) : H K (ν : ℝ) :=
  physicalZeroJet K ν ell hn R 0 (coreToBanach K ν ell hn R 0 (compactCoreZero ν ell hn R W))

private theorem actualCompactNativeL2Readout_ae {K : Representative} (ν ell : ℕ)
    (hn : (ν : ℝ) ≠ 0) (R : SmoothConnection K) (W : NativeCompactDirection K ν) :
    (actualCompactNativeL2Readout ν ell hn R W : Complement K → RealForm) =ᵐ[patchedConeMeasure K (ν : ℝ)]
      fieldCoordinates K (ν : ℝ) 1 (nativePerturbationField K (compactCoreZero ν ell hn R W).val) := by
  unfold actualCompactNativeL2Readout
  rw [physicalZeroJet_core]
  exact toH_ae _ _ _ _ _

private theorem actual_compact_core_reads_matrix {K : Representative} (ν ell : ℕ)
    (hn : (ν : ℝ) ≠ 0) (R : SmoothConnection K) (W : NativeCompactDirection K ν)
    (x : Complement K) (u : TangentSpace (𝓡 3) x) :
    matrixOneForm (compactCoreZero ν ell hn R W).val x u = W.1.val x u :=
  FixedConeBridge.nativeMatrixOneForm_toMatrix K W.1.val W.1.property.1 x u

private theorem test_matrix_zero_off_physical_support {K : Representative} (ν : ℕ) (hn : (ν : ℝ) ≠ 0)
    (W : NativeCompactDirection K ν) (x : Complement K)
    (hx : x ∉ tsupport (testNormSquare ν W.1)) (u : TangentSpace (𝓡 3) x) :
    W.1.val x u = 0 := by
  calc
    W.1.val x u =
        toMatrix ((FixedConeBridge.nativeMatrixSmoothOneForm K W.1.val W.1.property.1 W.1.property.2) x u) :=
      (FixedConeBridge.nativeMatrixOneForm_toMatrix K W.1.val W.1.property.1 x u).symm
    _ = 0 := by
      rw [test_eq_zero_outside_support hn W.1 x hx, ContinuousLinearMap.zero_apply, map_zero]

private def compactNativeAdd {K : Representative} (ν : ℕ) (hn : (ν : ℝ) ≠ 0)
    (W Z : NativeCompactDirection K ν) : NativeCompactDirection K ν := by
  refine ⟨affineLine W.1 Z.1 1, ?_⟩
  have hK : IsCompact (tsupport (testNormSquare ν W.1) ∪ tsupport (testNormSquare ν Z.1)) := (show IsCompact (tsupport (testNormSquare ν W.1)) from W.2).union Z.2
  apply (testNormSquare_support_of_zero_off ν _ hK ?_).1
  intro x hx u
  have hA : x ∉ tsupport (testNormSquare ν W.1) := fun h => hx (Or.inl h)
  have hB : x ∉ tsupport (testNormSquare ν Z.1) := fun h => hx (Or.inr h)
  rw [affineLine_eval, test_matrix_zero_off_physical_support ν hn W x hA u,
    test_matrix_zero_off_physical_support ν hn Z x hB u, smul_zero, add_zero]

private def compactNativeSmul {K : Representative} (ν : ℕ) (hn : (ν : ℝ) ≠ 0)
    (a : ℝ) (W : NativeCompactDirection K ν) : NativeCompactDirection K ν := by
  refine ⟨scaleConnection (fun _ => a) contMDiff_const W.1, ?_⟩
  apply (testNormSquare_support_of_zero_off ν _ W.2 ?_).1
  intro x hx u
  rw [scaleConnection_apply, test_matrix_zero_off_physical_support ν hn W x hx u, smul_zero]

private def compactNativeZero {K : Representative} (ν : ℕ) (R : SmoothConnection K) :
    NativeCompactDirection K ν := by
  refine ⟨scaleConnection (fun _ => 0) contMDiff_const R, ?_⟩
  apply (testNormSquare_support_of_zero_off ν _ (isCompact_empty : IsCompact (∅ : Set (Complement K))) ?_).1
  intro x _ u
  rw [scaleConnection_apply, zero_smul]

private def compactNativeCutoff {K : Representative} (ν : ℕ) (T : SmoothConnection K)
    (S : Set (Complement K)) (hS : IsCompact S) (χ : Complement K → ℝ)
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hOff : ∀ x ∉ S, χ x = 0) :
    NativeCompactDirection K ν := by
  refine ⟨scaleConnection χ hχ T, ?_⟩
  apply (testNormSquare_support_of_zero_off ν _ hS ?_).1
  intro x hx u
  rw [scaleConnection_apply, hOff x hx, zero_smul]

private theorem matrix_color_readout_injective : Function.Injective toMatrix := by
  intro a b h
  apply toActual.injective
  exact Subtype.val_injective h

private theorem native_field_zero_part_frame {K : Representative} (ν : ℕ)
    (x : Complement K) (a : ConeSmoothOneForm K HilbertSU2) :
    fieldCoordinates K (ν : ℝ) 1 (nativePerturbationField K a) x =
      WithLp.toLp 2 ![(0 : HilbertSU2), a x (patchedConeFrame K (ν : ℝ) 1 x 0),
        a x (patchedConeFrame K (ν : ℝ) 1 x 1), a x (patchedConeFrame K (ν : ℝ) 1 x 2)] :=
  rfl

private theorem compactNative_readout_add {K : Representative} (ν ell : ℕ) (hn : (ν : ℝ) ≠ 0)
    (R : SmoothConnection K) (W Z : NativeCompactDirection K ν) :
    actualCompactNativeL2Readout ν ell hn R (compactNativeAdd ν hn W Z) =
      actualCompactNativeL2Readout ν ell hn R W + actualCompactNativeL2Readout ν ell hn R Z := by
  let f := actualCompactNativeL2Readout ν ell hn R
  let U := compactNativeAdd ν hn W Z
  have hEval (x : Complement K) (u : TangentSpace (𝓡 3) x) :
      (compactCoreZero ν ell hn R U).val x u =
        (compactCoreZero ν ell hn R W).val x u + (compactCoreZero ν ell hn R Z).val x u := by
    apply matrix_color_readout_injective
    rw [map_add]
    change matrixOneForm (compactCoreZero ν ell hn R U).val x u =
      matrixOneForm (compactCoreZero ν ell hn R W).val x u +
        matrixOneForm (compactCoreZero ν ell hn R Z).val x u
    simp only [actual_compact_core_reads_matrix, U, compactNativeAdd, affineLine_eval, one_smul]
  apply Lp.ext
  filter_upwards [actualCompactNativeL2Readout_ae ν ell hn R U, actualCompactNativeL2Readout_ae ν ell hn R W,
    actualCompactNativeL2Readout_ae ν ell hn R Z, Lp.coeFn_add (f W) (f Z)] with x hU hW hZ hSum
  change f U x = (f W + f Z) x
  rw [hU, hSum, Pi.add_apply, hW, hZ]
  simp only [native_field_zero_part_frame, hEval]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [PiLp.add_apply]

private theorem compactNative_readout_smul {K : Representative} (ν ell : ℕ) (hn : (ν : ℝ) ≠ 0)
    (R : SmoothConnection K) (a : ℝ) (W : NativeCompactDirection K ν) :
    actualCompactNativeL2Readout ν ell hn R (compactNativeSmul ν hn a W) =
      a • actualCompactNativeL2Readout ν ell hn R W := by
  let f := actualCompactNativeL2Readout ν ell hn R
  let U := compactNativeSmul ν hn a W
  have hEval (x : Complement K) (u : TangentSpace (𝓡 3) x) :
      (compactCoreZero ν ell hn R U).val x u = a • (compactCoreZero ν ell hn R W).val x u := by
    apply matrix_color_readout_injective
    rw [map_smul]
    change matrixOneForm (compactCoreZero ν ell hn R U).val x u =
      a • matrixOneForm (compactCoreZero ν ell hn R W).val x u
    simp only [actual_compact_core_reads_matrix, U, compactNativeSmul, scaleConnection_apply]
  apply Lp.ext
  filter_upwards [actualCompactNativeL2Readout_ae ν ell hn R U, actualCompactNativeL2Readout_ae ν ell hn R W,
    Lp.coeFn_smul a (f W)] with x hU hW hSmul
  change f U x = (a • f W) x
  rw [hU, hSmul, Pi.smul_apply, hW]
  simp only [native_field_zero_part_frame, hEval]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [PiLp.smul_apply]

private theorem compactNative_readout_zero {K : Representative} (ν ell : ℕ) (hn : (ν : ℝ) ≠ 0)
    (R : SmoothConnection K) : actualCompactNativeL2Readout ν ell hn R (compactNativeZero ν R) = 0 := by
  have he : compactNativeZero ν R = compactNativeSmul ν hn 0 (compactNativeZero ν R) := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    apply ContinuousLinearMap.ext
    intro u
    simp only [compactNativeZero,compactNativeSmul,scaleConnection_apply,zero_smul]
  rw [he, compactNative_readout_smul, zero_smul]

/-- The actual smooth compact zero-slot images, before completion. -/
def actualCompactNativeTestSubmodule {K : Representative} (ν ell : ℕ) (hn : (ν : ℝ) ≠ 0)
    (R : SmoothConnection K) : Submodule ℝ (H K (ν : ℝ)) where
  carrier := Set.range (actualCompactNativeL2Readout ν ell hn R)
  zero_mem' := ⟨compactNativeZero ν R, compactNative_readout_zero ν ell hn R⟩
  add_mem' := by
    rintro _ _ ⟨W,rfl⟩ ⟨Z,rfl⟩
    exact ⟨compactNativeAdd ν hn W Z, compactNative_readout_add ν ell hn R W Z⟩
  smul_mem' := by
    rintro c _ ⟨W,rfl⟩
    exact ⟨compactNativeSmul ν hn c W, compactNative_readout_smul ν ell hn R c W⟩

private theorem actual_compact_metric_dominates_physical_read_norm {K : Representative}
    (ν ell : ℕ) (hν : 0 < (ν : ℝ)) (R : SmoothConnection K) (W : NativeCompactDirection K ν) :
    actualPhysicalTestL2 ν W.1 ≤ ‖actualCompactNativeL2Readout ν ell hν.ne' R W‖ := by
  let b := compactCoreZero ν ell hν.ne' R W
  let μ := patchedConeMeasure K (ν : ℝ)
  have hMatrix : nativeMatrixConnection b.val = W.1 := by
    apply Subtype.ext
    funext x
    apply ContinuousLinearMap.ext
    intro u
    exact actual_compact_core_reads_matrix ν ell hν.ne' R W x u
  have hPoint (x : Complement K) :
      extendedInner K (ν : ℝ) 1 x (nativePerturbationField K b.val x)
        (nativePerturbationField K b.val x) = tracePairingDensity ν W.1 W.1 x := by
    exact (native_tracePairing hν.ne' b.val b.val W.1
      (actual_compact_core_reads_matrix ν ell hν.ne' R W) x).trans
        (congrArg (fun G : SmoothConnection K => tracePairingDensity ν G W.1 x) hMatrix)
  have hRead :
      ‖actualCompactNativeL2Readout ν ell hν.ne' R W‖ ^ 2 =
        ∫ x, tracePairingDensity ν W.1 W.1 x ∂μ := by
    rw [← real_inner_self_eq_norm_sq]
    unfold actualCompactNativeL2Readout
    rw [physicalZeroJet_core, toH_inner K hν.ne']
    apply integral_congr_ae
    exact Filter.Eventually.of_forall hPoint
  have hI := native_pairing_integrable K hν.ne' 1 _ _
    (coreField_memL2 b) (coreField_memL2 b)
  have hI' : Integrable (tracePairingDensity ν W.1 W.1) μ :=
    hI.congr (Filter.Eventually.of_forall hPoint)
  have he := physical_testMagnitude_memLp ν hν W.1 W.2
  have hSQ : Integrable (testNormSquare ν W.1) μ := by
    apply (he.integrable_mul he).congr
    exact Filter.Eventually.of_forall (fun x => by
      change physicalOriginalTestMagnitude ν W.1 x * physicalOriginalTestMagnitude ν W.1 x = _
      rw [← pow_two]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  apply (sq_le_sq₀ (show 0 ≤ actualPhysicalTestL2 ν W.1 from ENNReal.toReal_nonneg) (norm_nonneg _)).1
  change (actualPhysicalTestL2 ν W.1)^2 ≤ ‖actualCompactNativeL2Readout ν ell hν.ne' R W‖^2
  rw [the_same_original_physical_test_L2_square_is_its_native_integral K ν hν W.1 W.2, hRead]
  exact integral_mono hSQ hI'
    (fun x => the_actual_physical_self_trace_pairing_dominates_its_same_native_test_square K ν W.1 x)

private theorem physical_cutoff_coordinates_tendsto_L2 {K : Representative} (ν : ℕ)
    (f : Complement K → RealForm) (F : ℕ → Complement K → RealForm)
    (hf : MemLp f 2 (patchedConeMeasure K (ν : ℝ)))
    (hF : ∀ n, MemLp (F n) 2 (patchedConeMeasure K (ν : ℝ)))
    (χ : ℕ → Complement K → ℝ) (hχ : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hχOne : ∀ x, ∀ᶠ n in atTop, χ n x = 1)
    (hCoord : ∀ n x, F n x = χ n x • f x) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f)) := by
  let μ := patchedConeMeasure K (ν : ℝ)
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF f hf).2
  let e : ℕ → Complement K → ℝ≥0∞ := fun n x => ‖F n x - f x‖ₑ ^ (2 : ℝ)
  let b : Complement K → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ (2 : ℝ)
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n - f) μ :=
    (hF n).aestronglyMeasurable.sub hf.aestronglyMeasurable
  have he (n : ℕ) : AEMeasurable (e n) μ :=
    (ENNReal.continuous_rpow_const (y := 2)).measurable.comp_aemeasurable
      (continuous_enorm.measurable.comp_aemeasurable (hmeas n).aemeasurable)
  have hBound (n : ℕ) : e n ≤ᵐ[μ] b := Filter.Eventually.of_forall (fun x => by
    have hs : |χ n x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ n x).1],by linarith [(hχ n x).2]⟩
    have hz : ‖F n x - f x‖ ≤ ‖f x‖ := by
      have hSub : F n x - f x = (χ n x - 1) • f x := by
        rw [hCoord, sub_smul, one_smul]
      rw [hSub, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hs
    have hze : ‖F n x - f x‖ₑ ≤ ‖f x‖ₑ := by
      simpa only [ofReal_norm_eq_enorm] using (ENNReal.ofReal_le_ofReal hz)
    exact ENNReal.rpow_le_rpow hze (by norm_num))
  have hSq : eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, b x ∂μ := by
    unfold b
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
      ← ENNReal.rpow_mul]
    norm_num <;> rfl
  have hFin : (∫⁻ x, b x ∂μ) ≠ (⊤ : ℝ≥0∞) := by
    rw [← hSq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    exact ENNReal.pow_ne_top hf.eLpNorm_ne_top
  have hLim : ∀ᵐ x ∂μ, Tendsto (fun n => e n x) atTop (𝓝 0) :=
    Filter.Eventually.of_forall (fun x => by
      apply tendsto_const_nhds.congr'
      filter_upwards [hχOne x] with n hn
      simp only [e, hCoord, hn, one_smul, sub_self, enorm_zero]
      norm_num)
  have hE := tendsto_lintegral_of_dominated_convergence' (μ := μ)
    (f := fun _ => 0) b he hBound hFin hLim
  simp only [lintegral_zero] at hE
  have hEq (n : ℕ) : eLpNorm (F n - f) 2 μ =
      (∫⁻ x, e n x ∂μ) ^ (1/2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hmeas n)]
    simp only [e, Pi.sub_apply]
    norm_num
  have hPow := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).continuousAt.tendsto.comp hE
  simpa only [Function.comp_def, ← hEq, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)] using hPow

private theorem physical_core_zero_is_approached_by_its_own_compact_cutoffs {K : Representative}
    (ν ell : ℕ) (hn : (ν : ℝ) ≠ 0) (R : SmoothConnection K) (a : Core K ν ell hn R 0) :
    ∃ D : ℕ → NativeCompactDirection K ν,
      Tendsto (fun n => actualCompactNativeL2Readout ν ell hn R (D n)) atTop
        (𝓝 (physicalZeroJet K ν ell hn R 0 (coreToBanach K ν ell hn R 0 a))) := by
  letI : LocallyCompactSpace (Complement K) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) (Complement K)
  letI : SigmaCompactSpace (Complement K) := sigmaCompactSpace_of_locallyCompact_secondCountable
  let C := CompactExhaustion.choice (Complement K)
  have hB (n : ℕ) :
      ∃ χ : C^∞⟮𝓡 3, Complement K; 𝓘(ℝ, ℝ), ℝ⟯,
        (∀ x ∈ C n, χ x = 1) ∧ (∀ x ∉ C (n+1), χ x = 0) ∧ (∀ x, χ x ∈ Icc 0 1) := by
    obtain ⟨χ,hOne,hOff,hRange⟩ :=
      exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓡 3) (n := (⊤ : ℕ∞))
        (C.isCompact n).isClosed (C.subset_interior_succ n)
    exact ⟨χ, fun x hx => hOne.self_of_nhdsSet x hx,hOff,hRange⟩
  choose χ hOne hOff hRange using hB
  let D := fun n => compactNativeCutoff ν (nativeMatrixConnection a.val) (C (n+1))
    (C.isCompact (n+1)) (χ n) (χ n).contMDiff (hOff n)
  let F := fun n => fieldCoordinates K (ν : ℝ) 1 (nativePerturbationField K (compactCoreZero ν ell hn R (D n)).val)
  let f := fieldCoordinates K (ν : ℝ) 1 (nativePerturbationField K a.val)
  have hEval (n : ℕ) (x : Complement K) (u : TangentSpace (𝓡 3) x) :
      (compactCoreZero ν ell hn R (D n)).val x u = χ n x • a.val x u := by
    apply matrix_color_readout_injective
    rw [map_smul]
    change matrixOneForm (compactCoreZero ν ell hn R (D n)).val x u = χ n x • toMatrix (a.val x u)
    simp only [actual_compact_core_reads_matrix, D, compactNativeCutoff, scaleConnection_apply]
    rfl
  have hF (n : ℕ) (x : Complement K) : F n x = χ n x • f x := by
    simp only [F,f,native_field_zero_part_frame,hEval]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [PiLp.smul_apply]
  have hEv (x : Complement K) : ∀ᶠ n in atTop, χ n x = 1 := by
    obtain ⟨n,hn0⟩ := C.exists_mem x
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hOne m x (C.subset hm hn0)
  refine ⟨D,?_⟩
  have ht := physical_cutoff_coordinates_tendsto_L2 ν f F (coreField_memL2 a)
    (fun n => coreField_memL2 (compactCoreZero ν ell hn R (D n))) (fun n x => χ n x)
    hRange hEv hF
  simpa only [actualCompactNativeL2Readout, physicalZeroJet_core, toH, F, f] using ht

/-- On the actual order-zero boundary space, smooth compact one-form images really
are dense in the native closed span. There is no scalar slot or global H onto assertion. -/
theorem actual_compact_test_closure_is_same_original_physical_tangent_zero {K : Representative}
    (ν ell : ℕ) (hn : (ν : ℝ) ≠ 0) (R : SmoothConnection K) :
    (actualCompactNativeTestSubmodule ν ell hn R).topologicalClosure =
      l2TangentSubmodule K ν ell hn R 0 := by
  let S := actualCompactNativeTestSubmodule ν ell hn R
  let f : Core K ν ell hn R 0 → H K (ν : ℝ) :=
    fun a => physicalZeroJet K ν ell hn R 0 (coreToBanach K ν ell hn R 0 a)
  have hS : (S : Set (H K (ν : ℝ))) ⊆ (Submodule.span ℝ (Set.range f) : Set (H K (ν : ℝ))) := by
    rintro x ⟨W,rfl⟩
    exact Submodule.subset_span ⟨compactCoreZero ν ell hn R W,rfl⟩
  have hCore : (Set.range f) ⊆ (S.topologicalClosure : Set (H K (ν : ℝ))) := by
    rintro x ⟨a,rfl⟩
    obtain ⟨D,hD⟩ := physical_core_zero_is_approached_by_its_own_compact_cutoffs ν ell hn R a
    change f a ∈ closure (S : Set (H K (ν : ℝ)))
    exact isClosed_closure.mem_of_tendsto hD
      (Filter.Eventually.of_forall (fun n => subset_closure ⟨D n,rfl⟩))
  ext x
  change x ∈ closure (S : Set (H K (ν : ℝ))) ↔
    x ∈ closure (Submodule.span ℝ (Set.range f) : Set (H K (ν : ℝ)))
  constructor
  · intro hx
    exact closure_mono hS hx
  · intro hx
    exact closure_minimal (Submodule.span_le.mpr hCore) isClosed_closure hx

private theorem original_read_pair_add_compact_test {K : Representative} (ν : ℕ)
    (hn : (ν : ℝ) ≠ 0) {Q : WeightedFamily K} (VQ : SmoothGradientOutput ν Q)
    (p : Perturbation) (A H : SmoothConnection K) (W Z : NativeCompactDirection K ν) (t : ℝ) :
    originalMixedReadPair ν VQ p A H (compactNativeAdd ν hn W Z).1 t =
      originalMixedReadPair ν VQ p A H W.1 t + originalMixedReadPair ν VQ p A H Z.1 t := by
  let G := VQ.gradient p (affineLine A H t)
  have hE (x : Complement K) :
      tracePairingDensity ν G (compactNativeAdd ν hn W Z).1 x =
        tracePairingDensity ν G W.1 x + tracePairingDensity ν G Z.1 x := by
    simp only [tracePairingDensity,compactNativeAdd,affineLine_eval,one_smul,mul_add,
      Matrix.trace_add,Complex.add_re,Finset.sum_add_distrib]
  unfold originalMixedReadPair
  simp_rw [show VQ.gradient p (affineLine A H t) = G from rfl, hE]
  exact integral_add (VQ.integrable p _ W.1 W.2) (VQ.integrable p _ Z.1 Z.2)

private theorem original_read_pair_smul_compact_test {K : Representative} (ν : ℕ)
    (hn : (ν : ℝ) ≠ 0) {Q : WeightedFamily K} (VQ : SmoothGradientOutput ν Q)
    (p : Perturbation) (A H : SmoothConnection K) (c : ℝ) (W : NativeCompactDirection K ν)
    (t : ℝ) :
    originalMixedReadPair ν VQ p A H (compactNativeSmul ν hn c W).1 t =
      c * originalMixedReadPair ν VQ p A H W.1 t := by
  let G := VQ.gradient p (affineLine A H t)
  have he (x : Complement K) :
      tracePairingDensity ν G (compactNativeSmul ν hn c W).1 x =
        c * tracePairingDensity ν G W.1 x := by
    simp only [tracePairingDensity,compactNativeSmul,scaleConnection_apply,mul_smul_comm,
      Matrix.trace_smul,Complex.smul_re,smul_eq_mul,← Finset.mul_sum]
    ring
  unfold originalMixedReadPair
  simp_rw [show VQ.gradient p (affineLine A H t) = G from rfl, he, integral_const_mul]

private theorem dense_original_compact_inclusion {K : Representative} (ν ell : ℕ)
    (hn : (ν : ℝ) ≠ 0) (R : SmoothConnection K)
    (hSub : actualCompactNativeTestSubmodule ν ell hn R ≤ l2TangentSubmodule K ν ell hn R 0) :
    DenseRange (Submodule.inclusion hSub) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hx : (x : H K (ν : ℝ)) ∈ closure (actualCompactNativeTestSubmodule ν ell hn R : Set (H K (ν : ℝ))) := by
    change (x : H K (ν : ℝ)) ∈ (actualCompactNativeTestSubmodule ν ell hn R).topologicalClosure
    rw [actual_compact_test_closure_is_same_original_physical_tangent_zero ν ell hn R]
    exact x.property
  obtain ⟨y,hy,hyDist⟩ := Metric.mem_closure_iff.mp hx ε hε
  refine ⟨Submodule.inclusion hSub ⟨y,hy⟩,Set.mem_range_self _,?_⟩
  exact hyDist

/-- The derivative is represented in the same original closed physical Core 0
one-form tangent slot. Only scalar-tested derivatives are asserted. -/
def ActualNativeMixedRieszCatalogue {K : Representative} (ν : ℕ) (hν : 0 < (ν : ℝ))
    (Q : WeightedFamily K) (VQ : SmoothGradientOutput ν Q)
    (A H : ℕ → SmoothConnection K) (M : ℕ → ℝ) : Prop :=
  ∀ (ell : ℕ) (R : SmoothConnection K),
    (actualCompactNativeTestSubmodule ν ell hν.ne' R).topologicalClosure =
      l2TangentSubmodule K ν ell hν.ne' R 0 ∧
    ∀ (j : ℕ) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 → ∀ p : Perturbation,
      ∃ v : L2Tangent K ν ell hν.ne' R 0,
        ‖v‖ ≤ M j * actualPhysicalTestL2 ν (H j) * ‖p‖ ∧
        ∀ W : NativeCompactDirection K ν,
          let e := actualCompactNativeL2Readout ν ell hν.ne' R W
          let k := originalWeightedMixedEntry Q p (affineLine (A j) (H j) s) (H j) W.1
          ⟪(v : FixedCone.H K (ν : ℝ)),e⟫_ℝ = k ∧
          HasDerivAt (originalMixedReadPair ν VQ p (A j) (H j) W.1)
            ⟪(v : FixedCone.H K (ν : ℝ)),e⟫_ℝ s

private theorem actual_hessian_has_riesz_in_its_original_physical_tangent {K : Representative}
    (ν : ℕ) (hν : 0 < (ν : ℝ)) (Q : WeightedFamily K) (VQ : SmoothGradientOutput ν Q)
    (A H : ℕ → SmoothConnection K) (M : ℕ → ℝ) (hM : ∀ j, 1 ≤ M j)
    (hD : ActualInfiniteMixedCatalogue ν Q VQ A H M) :
    ActualNativeMixedRieszCatalogue ν hν Q VQ A H M := by
  classical
  intro ell R
  have hClosure := actual_compact_test_closure_is_same_original_physical_tangent_zero ν ell hν.ne' R
  refine ⟨hClosure,?_⟩
  intro j s hs p
  let S := actualCompactNativeTestSubmodule ν ell hν.ne' R
  let U := l2TangentSubmodule K ν ell hν.ne' R 0
  have hSU : S ≤ U := by
    change actualCompactNativeTestSubmodule ν ell hν.ne' R ≤ l2TangentSubmodule K ν ell hν.ne' R 0
    rw [← hClosure]
    exact Submodule.le_topologicalClosure _
  let embed : S →ₗ[ℝ] U := Submodule.inclusion hSU
  have hDense : DenseRange embed := dense_original_compact_inclusion ν ell hν.ne' R hSU
  letI : CompleteSpace U := (show IsClosed (U : Set (FixedCone.H K (ν : ℝ))) from isClosed_closure).completeSpace_coe
  let e := actualCompactNativeL2Readout ν ell hν.ne' R
  let δ (W : NativeCompactDirection K ν) :=
    originalWeightedMixedEntry Q p (affineLine (A j) (H j) s) (H j) W.1
  let B : ℝ := M j * actualPhysicalTestL2 ν (H j) * ‖p‖
  have hB : 0 ≤ B := mul_nonneg
    (mul_nonneg (zero_le_one.trans (hM j)) ENNReal.toReal_nonneg) (norm_nonneg _)
  have hx (W : NativeCompactDirection K ν) :
      HasDerivAt (originalMixedReadPair ν VQ p (A j) (H j) W.1) (δ W) s :=
    (hD.1 j s hs p W.1 W.2).1
  have hBound (W : NativeCompactDirection K ν) : ‖δ W‖ ≤ B * ‖e W‖ := by
    obtain ⟨_,hAbs,hAbsB,_⟩ := hD.1 j s hs p W.1 W.2
    let kk (i : ℕ) := coefficient Q p i * originalAtomMixedEntry Q i (affineLine (A j) (H j) s) (H j) W.1
    have hKn : Summable (fun i => ‖kk i‖) := by simpa only [kk,Real.norm_eq_abs] using hAbs
    apply (show ‖δ W‖ ≤ ∑' i : ℕ, |kk i| from by
      simpa only [δ, originalWeightedMixedEntry, Real.norm_eq_abs, kk] using norm_tsum_le_tsum_norm hKn).trans
    exact hAbsB.trans (mul_le_mul_of_nonneg_left
      (actual_compact_metric_dominates_physical_read_norm ν ell hν R W) hB)
  have hAdd (W Z : NativeCompactDirection K ν) :
      δ (compactNativeAdd ν hν.ne' W Z) = δ W + δ Z := by
    have ht : HasDerivAt (fun t => originalMixedReadPair ν VQ p (A j) (H j) W.1 t +
        originalMixedReadPair ν VQ p (A j) (H j) Z.1 t) (δ W + δ Z) s :=
      (hx W).add (hx Z)
    have he : originalMixedReadPair ν VQ p (A j) (H j) (compactNativeAdd ν hν.ne' W Z).1 =
        fun t => originalMixedReadPair ν VQ p (A j) (H j) W.1 t +
          originalMixedReadPair ν VQ p (A j) (H j) Z.1 t :=
      funext (original_read_pair_add_compact_test ν hν.ne' VQ p (A j) (H j) W Z)
    rw [← he] at ht
    exact (hx (compactNativeAdd ν hν.ne' W Z)).unique ht
  have hSmul (c : ℝ) (W : NativeCompactDirection K ν) :
      δ (compactNativeSmul ν hν.ne' c W) = c * δ W := by
    have ht := (hx W).const_mul c
    have he : originalMixedReadPair ν VQ p (A j) (H j) (compactNativeSmul ν hν.ne' c W).1 =
        fun t => c * originalMixedReadPair ν VQ p (A j) (H j) W.1 t :=
      funext (original_read_pair_smul_compact_test ν hν.ne' VQ p (A j) (H j) c W)
    rw [← he] at ht
    exact (hx (compactNativeSmul ν hν.ne' c W)).unique ht
  have hEq (W Z : NativeCompactDirection K ν) (h : e W = e Z) : δ W = δ Z := by
    let B0 := compactNativeAdd ν hν.ne' W (compactNativeSmul ν hν.ne' (-1) Z)
    have hZero : e B0 = 0 := by
      simp only [B0,e,compactNative_readout_add,compactNative_readout_smul,neg_smul,one_smul]
      change e W + -(e Z) = 0
      rw [h,add_neg_cancel]
    have hBZ := hBound B0
    rw [hZero,norm_zero,mul_zero,norm_le_zero_iff] at hBZ
    have hδ : δ B0 = δ W - δ Z := by
      simp only [B0,hAdd,hSmul,neg_mul,one_mul,sub_eq_add_neg]
    exact sub_eq_zero.mp (hδ.symm.trans hBZ)
  let lift' (x : S) : NativeCompactDirection K ν := Classical.choose x.property
  have hLift (x : S) : e (lift' x) = x.val := Classical.choose_spec x.property
  let L : S →ₗ[ℝ] ℝ :=
    { toFun := fun x => δ (lift' x)
      map_add' := by
        intro x y
        rw [← hAdd]
        apply hEq
        rw [hLift]
        change x.val + y.val = e (compactNativeAdd ν hν.ne' (lift' x) (lift' y))
        rw [show e (compactNativeAdd ν hν.ne' (lift' x) (lift' y)) = e (lift' x) + e (lift' y)
          from compactNative_readout_add ν ell hν.ne' R _ _, hLift,hLift]
      map_smul' := by
        intro c x
        change δ (lift' (c • x)) = c * δ (lift' x)
        rw [← hSmul]
        apply hEq
        rw [hLift]
        change c • x.val = e (compactNativeSmul ν hν.ne' c (lift' x))
        rw [show e (compactNativeSmul ν hν.ne' c (lift' x)) = c • e (lift' x)
          from compactNative_readout_smul ν ell hν.ne' R c _,hLift] }
  have hL (x : S) : ‖L x‖ ≤ B * ‖embed x‖ := by
    change ‖δ (lift' x)‖ ≤ B * ‖x.val‖
    rw [← hLift x]
    exact hBound (lift' x)
  let G : U →L[ℝ] ℝ := L.extendOfNorm embed
  let v : U := (InnerProductSpace.toDual ℝ U).symm G
  have hv : ‖v‖ ≤ B := by
    rw [show ‖v‖ = ‖G‖ from (InnerProductSpace.toDual ℝ U).symm.norm_map G]
    exact LinearMap.opNorm_extendOfNorm_le hDense hB hL
  refine ⟨v,hv,?_⟩
  intro W
  let x : S := ⟨e W,⟨W,rfl⟩⟩
  have hGX : G (embed x) = δ W := by
    rw [show G (embed x) = L x from LinearMap.extendOfNorm_eq hDense ⟨B,hL⟩ x]
    change δ (lift' x) = δ W
    apply hEq
    exact hLift x
  have hPair : ⟪(v : FixedCone.H K (ν : ℝ)), e W⟫_ℝ = δ W := by
    change ⟪v,embed x⟫_ℝ = δ W
    rw [show ⟪v,embed x⟫_ℝ = G (embed x) from InnerProductSpace.toDual_symm_apply, hGX]
  exact ⟨hPair,hPair.symm ▸ hx W⟩

/-- The chosen family is the actual B2830 dominating family, on the original
catalogue and physical measure. The weak Hilbert result is tested at Core 0. -/
def ExpectedWholeB2833 : Prop :=
  ∀ (K : Representative) (ν : ℕ) (hν : 0 < (ν : ℝ)),
    ∀ (P : WeightedFamily K), SeriesAnalyticGoal P →
    ∀ (V : SmoothGradientOutput ν P) (A H : ℕ → SmoothConnection K),
      (∀ j, HasCompactSupport (testNormSquare ν (H j))) →
      ∃ (Q : WeightedFamily K) (T : Perturbation →L[ℝ] Perturbation)
        (VQ : SmoothGradientOutput ν Q) (M : ℕ → ℝ),
        Q.generator = P.generator ∧ SeriesAnalyticGoal Q ∧
        (∀ i, P.weight i ≤ Q.weight i ∧ 1 ≤ Q.weight i) ∧
        ‖T‖ ≤ 1 ∧ (∀ p i, T p i = p i * (P.weight i / Q.weight i)) ∧
        (∀ p i, coefficient P (T p) i = coefficient Q p i) ∧
        (∀ p X, VQ.gradient p X = V.gradient (T p) X) ∧
        (∀ j, 1 ≤ M j) ∧
        ActualInfiniteMixedCatalogue ν Q VQ A H M ∧
        ActualNativeMixedRieszCatalogue ν hν Q VQ A H M

theorem the_same_original_l1_boundary_gradients_have_their_actual_physical_mixed_hessians :
    ExpectedWholeB2833 := by
  intro K ν hν P hP V A H hH
  obtain ⟨Q,T,VQ,L,M,hGen,hQ,hDom,hT,hCoord,hCoeff,hValue,hGrad,_,_,hM,_,hMain⟩ :=
    the_same_original_l1_boundary_gradients_have_their_strong_physical_secants_on_the_fixed_catalogue
      K ν hν P hP V A H hH
  have hPsec : NativeCatalogueSecantPairBound ν VQ A H M := by
    intro j q W hW s hs t ht
    have hTest := (hMain j q s hs t ht).2.2.1 W hW
    rw [original_read_secant_eq_difference ν VQ q (A j) (H j) W hW s t] at hTest
    exact hTest
  have hActual := actual_infinite_mixed_hessian_on_catalogue ν hν Q hQ VQ A H M hH hM hPsec
  refine ⟨Q,T,VQ,M,hGen,hQ,hDom,hT,hCoord,hCoeff,hGrad,hM,hActual,?_⟩
  exact actual_hessian_has_riesz_in_its_original_physical_tangent ν hν Q VQ A H M hM hActual

open private derivative_pairing from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySmoothGradientAgreesWithItsActualHilbertGradient

/-- Conditional on the existing real original Core0 model for this same family,
the normalized native return has the original 2π² factor in the forward direction. -/
def ExpectedCoreNormalizedB2833 : Prop :=
  ∀ (K : Representative) (ν ell : ℕ) (hν : 0 < (ν : ℝ)) (R : SmoothConnection K)
    (B : BoundaryRealizationData K ν ell hν.ne' R 0)
    (P : BoundaryGradientOutput K ν ell hν.ne' R 0 B)
    (N : NativePerturbationRealizationOutput K ν ell hν.ne' R 0 B P)
    (VQ : SmoothGradientOutput ν B.family)
    (A H : ℕ → SmoothConnection K) (M : ℕ → ℝ),
    ActualInfiniteMixedCatalogue ν B.family VQ A H M →
    ∀ (j : ℕ) (a : Core K ν ell hν.ne' R 0),
      coreConnection R a.val = A j →
      HasCompactSupport (testNormSquare ν (H j)) →
      ∃ line : ℝ → Core K ν ell hν.ne' R 0,
        (∀ t, coreConnection R (line t).val = affineLine (A j) (H j) t) ∧
        ∀ (s : ℝ), s ∈ Ioo (0 : ℝ) 1 → ∀ (p : Perturbation) (W : NativeCompactDirection K ν),
          let z := actualCompactNativeL2Readout ν ell hν.ne' R W
          let k := originalWeightedMixedEntry B.family p (affineLine (A j) (H j) s) (H j) W.1
          HasDerivAt (fun t =>
            ⟪(l2Gradient K ν ell hν.ne' R 0 B P.exists_unique p
              (coreToBanach K ν ell hν.ne' R 0 (line t))).val,z⟫_ℝ) k s ∧
          HasDerivAt (fun t =>
            ⟪toH K (ν : ℝ) 1 (nativePerturbationField K (N.value p (line t)))
              (N.mem_l2 p (line t)),z⟫_ℝ) ((2 * Real.pi ^ 2) * k) s

theorem the_actual_original_core_zero_line_uses_the_same_raw_and_normalized_mixed_hessian :
    ExpectedCoreNormalizedB2833 := by
  intro K ν ell hν R B P N VQ A H M hActual j a hA hH
  obtain ⟨b,_,hLine⟩ :=
    (OriginalBoundaryCompactTestsSupplyTheirActualCoreReadouts.actualCompactTestsSupplyTheirCoreReadouts
      K ν ell hν.ne' R (H j) hH).2.2.2.2
  obtain ⟨line, hl⟩ := hLine a
  have hc (t : ℝ) : coreConnection R (line t).val = affineLine (A j) (H j) t := by
    rw [(hl t).2, hA]
  refine ⟨line,hc,?_⟩
  intro s hs p W z k
  let S := 2 * Real.pi ^ 2
  have h₀ : HasDerivAt (originalMixedReadPair ν VQ p (A j) (H j) W.1) k s :=
    (hActual.1 j s hs p W.1 W.2).1
  have hPair (t : ℝ) :
      ⟪(l2Gradient K ν ell hν.ne' R 0 B P.exists_unique p
        (coreToBanach K ν ell hν.ne' R 0 (line t))).val,z⟫_ℝ =
      originalMixedReadPair ν VQ p (A j) (H j) W.1 t := by
    have hh := derivative_pairing B P VQ p (line t) (compactCoreZero ν ell hν.ne' R W)
      W.1 W.2 (actual_compact_core_reads_matrix ν ell hν.ne' R W)
    simpa only [z,actualCompactNativeL2Readout,originalMixedReadPair,hc t] using hh
  have hPairNorm (t : ℝ) :
      ⟪toH K (ν : ℝ) 1 (nativePerturbationField K (N.value p (line t)))
        (N.mem_l2 p (line t)),z⟫_ℝ =
      S * originalMixedReadPair ν VQ p (A j) (H j) W.1 t := by
    rw [N.agreement, normalizedPerturbationValue, real_inner_smul_left, hPair]
  refine ⟨?_,?_⟩
  · rw [funext hPair]
    exact h₀
  · rw [funext hPairNorm]
    exact h₀.const_mul S

/-- Independently literal B2833 exact original receiver 1. -/
example :
  ∀ (K : Representative) (ν : ℕ) (hν : 0 < (ν : ℝ)),
    ∀ (P : WeightedFamily K), SeriesAnalyticGoal P →
    ∀ (V : SmoothGradientOutput ν P) (A H : ℕ → SmoothConnection K),
      (∀ j, HasCompactSupport (testNormSquare ν (H j))) →
      ∃ (Q : WeightedFamily K) (T : Perturbation →L[ℝ] Perturbation)
        (VQ : SmoothGradientOutput ν Q) (M : ℕ → ℝ),
        Q.generator = P.generator ∧ SeriesAnalyticGoal Q ∧
        (∀ i, P.weight i ≤ Q.weight i ∧ 1 ≤ Q.weight i) ∧
        ‖T‖ ≤ 1 ∧ (∀ p i, T p i = p i * (P.weight i / Q.weight i)) ∧
        (∀ p i, coefficient P (T p) i = coefficient Q p i) ∧
        (∀ p X, VQ.gradient p X = V.gradient (T p) X) ∧
        (∀ j, 1 ≤ M j) ∧
        ActualInfiniteMixedCatalogue ν Q VQ A H M ∧
        ActualNativeMixedRieszCatalogue ν hν Q VQ A H M
    := the_same_original_l1_boundary_gradients_have_their_actual_physical_mixed_hessians

/-- Independently literal B2833 exact original receiver 2. -/
example :
  ∀ (K : Representative) (ν ell : ℕ) (hν : 0 < (ν : ℝ)) (R : SmoothConnection K)
    (B : BoundaryRealizationData K ν ell hν.ne' R 0)
    (P : BoundaryGradientOutput K ν ell hν.ne' R 0 B)
    (N : NativePerturbationRealizationOutput K ν ell hν.ne' R 0 B P)
    (VQ : SmoothGradientOutput ν B.family)
    (A H : ℕ → SmoothConnection K) (M : ℕ → ℝ),
    ActualInfiniteMixedCatalogue ν B.family VQ A H M →
    ∀ (j : ℕ) (a : Core K ν ell hν.ne' R 0),
      coreConnection R a.val = A j →
      HasCompactSupport (testNormSquare ν (H j)) →
      ∃ line : ℝ → Core K ν ell hν.ne' R 0,
        (∀ t, coreConnection R (line t).val = affineLine (A j) (H j) t) ∧
        ∀ (s : ℝ), s ∈ Ioo (0 : ℝ) 1 → ∀ (p : Perturbation) (W : NativeCompactDirection K ν),
          let z := actualCompactNativeL2Readout ν ell hν.ne' R W
          let k := originalWeightedMixedEntry B.family p (affineLine (A j) (H j) s) (H j) W.1
          HasDerivAt (fun t =>
            ⟪(l2Gradient K ν ell hν.ne' R 0 B P.exists_unique p
              (coreToBanach K ν ell hν.ne' R 0 (line t))).val,z⟫_ℝ) k s ∧
          HasDerivAt (fun t =>
            ⟪toH K (ν : ℝ) 1 (nativePerturbationField K (N.value p (line t)))
              (N.mem_l2 p (line t)),z⟫_ℝ) ((2 * Real.pi ^ 2) * k) s
    := the_actual_original_core_zero_line_uses_the_same_raw_and_normalized_mixed_hessian


-- Actual proof-body parent audits, separate from the two exact declaration types.
open Lean Elab Command in
run_cmd
  let env ← getEnv
  let rec syntacticPiArity : Expr → Nat
    | .forallE _ _ b _ => syntacticPiArity b + 1
    | .letE _ _ _ b _ => syntacticPiArity b
    | .mdata _ b => syntacticPiArity b
    | _ => 0
  let rows : List (String × Name × Name × Option Nat) := [
    ("ORIGINAL_B2830_SAME_Q_VQ_CATALOGUE", ``the_same_original_l1_boundary_gradients_have_their_actual_physical_mixed_hessians,
      ``the_same_original_l1_boundary_gradients_have_their_strong_physical_secants_on_the_fixed_catalogue, some 9),
    ("ORIGINAL_B2825_PHYSICAL_ATOM_MIXED_BOTH_ORDERS", ``original_atom_both_derivatives,
      ``the_same_original_physical_boundary_atom_has_its_actual_symmetric_L2_mixed_hessian, some 12),
    ("ORIGINAL_B2545_EXACT_TESTED_SERIES_VALUES", ``original_same_coefficient_pointwise_hasSum,
      ``OriginalBoundaryHolonomyGradientHasItsActualContinuousWeakPairing.actualGradientHasItsContinuousWeakPairing, some 9),
    ("ORIGINAL_B2542_ADMISSION_OF_THE_ACTUAL_COMPACT_CORE_ZERO", ``compactCoreZero,
      ``OriginalBoundaryCompactTestsSupplyTheirActualCoreReadouts.actualCompactTestsSupplyTheirCoreReadouts, some 7),
    ("ORIGINAL_B2542_SAME_COMPACT_CORE0_AFFINE_LINE", ``the_actual_original_core_zero_line_uses_the_same_raw_and_normalized_mixed_hessian,
      ``OriginalBoundaryCompactTestsSupplyTheirActualCoreReadouts.actualCompactTestsSupplyTheirCoreReadouts, some 7),
    ("ORIGINAL_B2543_SELF_TRACE_IN_THE_EXACT_NATIVE_METRIC", ``actual_compact_metric_dominates_physical_read_norm,
      ``native_tracePairing, none),
    ("ORIGINAL_B2543_RAW_HILBERT_TO_TRACE_SIGN", ``the_actual_original_core_zero_line_uses_the_same_raw_and_normalized_mixed_hessian,
      ``derivative_pairing, none),
    ("ORIGINAL_B2828_TRUE_ORIGINAL_TEST_NORM_IN_NATIVE_INTEGRAL", ``actual_compact_metric_dominates_physical_read_norm,
      ``the_same_original_physical_test_L2_square_is_its_native_integral, some 5),
    ("ORIGINAL_B2828_TRUE_NEG_HALF_TRACE_DOMINATES_PHYSICAL_ENTRY_TEST", ``actual_compact_metric_dominates_physical_read_norm,
      ``the_actual_physical_self_trace_pairing_dominates_its_same_native_test_square, some 4),
    ("ORIGINAL_B2537_SIGNED_PHYSICAL_SECANT_PAIRING", ``original_read_secant_eq_difference,
      ``tracePairingIntegral_affineLine, some 8),
    ("ACTUAL_NATIVE_PINNED_TANNERY_TERM_SLOPE", ``actual_infinite_mixed_hessian_on_catalogue,
      ``tendsto_tsum_of_dominated_convergence, none),
    ("ACTUAL_NATIVE_PINNED_CUTOFF", ``physical_core_zero_is_approached_by_its_own_compact_cutoffs,
      ``exists_contMDiffMap_one_nhds_of_subset_interior, none),
    ("ACTUAL_NATIVE_PINNED_CUTOFF_L2_DOMINATED_CONVERGENCE", ``physical_cutoff_coordinates_tendsto_L2,
      ``MeasureTheory.tendsto_lintegral_of_dominated_convergence', none),
    ("ACTUAL_PHYSICAL_RIESZ_EXTENSION_ON_DENSE_CORE0", ``actual_hessian_has_riesz_in_its_original_physical_tangent,
      ``LinearMap.extendOfNorm, none),
    ("ACTUAL_PHYSICAL_RIESZ_ORIGINAL_CLOSED_ZERO_SUBSPACE", ``actual_hessian_has_riesz_in_its_original_physical_tangent,
      ``InnerProductSpace.toDual, none)]
  let mut missing : Array String := #[]
  for (role, t, p, argc) in rows do
    let some ci := env.find? t | throwError m!"B2833 missing original declaration {t}"
    let v ← match ci with
      | .thmInfo q => pure q.value
      | .defnInfo q => pure q.value
      | _ => throwError m!"B2833 expected declaration with checked proof/value {t}"
    let some pc := env.find? p | throwError m!"B2833 absent actual parent {p}"
    let arity := argc.getD (syntacticPiArity pc.type)
    if arity = 0 then
      throwError m!"B2833 exact saturation not established for {role}: {p}"
    let checkUse := fun (e : Expr) => e.isApp && e.getAppFn.isConstOf p && e.getAppNumArgs == arity
    let direct := (v.find? checkUse).map (fun e => ([t],e))
    let res := if direct.isSome then direct else if t != ``compactCoreZero then none else Id.run do
      let rec valueBody : Expr → Expr
        | .lam _ _ b _ => valueBody b
        | .mdata _ b => valueBody b
        | b => b
      let body := valueBody v
      let some pr := (if body.getAppFn.isConstOf ``Subtype.mk then body.getAppArgs.back? else none)
        | return none
      let rec throughActualProof (fuel : Nat) (q : Expr) : Option (List Name × Expr) :=
        match fuel with
        | 0 => none
        | fuel+1 =>
          match q.find? checkUse with
          | some e => some ([],e)
          | none =>
            let follow (e : Expr) : Option (List Name × Expr) := do
              let .const h _ := e.getAppFn | none
              if t == h || !(t.isPrefixOf h) then none else
                let some (.thmInfo th) := env.find? h | none
                let (path,actual) ← throughActualProof fuel th.value
                some (h :: path, actual)
            (q.find? (fun e => e.isApp && (follow e).isSome)).bind follow
      return (throughActualProof 3 pr).map (fun (path,e) => (t :: path,e))
    if let some (path,use) := res then
      logInfo m!"B2833_ORIGINAL_NATIVE_L1_ACTUAL_CALL|{role}|{p}|argc={use.getAppNumArgs}"
      if path.length > 1 then
        logInfo m!"B2833_ORIGINAL_USED_PROOF_FIELD_PATH|{role}|{path}|parent={p}|argc={use.getAppNumArgs}"
    else
      let candidate := v.find? (fun e => e.isApp && e.getAppFn.isConstOf p)
      missing := missing.push s!"{role}: {t} to {p}; required={arity}; direct candidate argc={candidate.map Expr.getAppNumArgs}"
  unless missing.isEmpty do
    throwError m!"B2833 missing saturated checked native applications:\n{String.intercalate "\n" missing.toList}"
  logInfo "B2833_ORIGINAL_FIXED_WHOLE_AND_CORE0_LITERALS_WITH_ACTUAL_CALLS_CHECKED"

#print axioms the_same_original_l1_boundary_gradients_have_their_actual_physical_mixed_hessians
#print axioms the_actual_original_core_zero_line_uses_the_same_raw_and_normalized_mixed_hessian

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualMixedHessian
