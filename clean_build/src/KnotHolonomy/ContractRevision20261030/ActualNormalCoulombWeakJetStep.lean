import KnotHolonomy.ContractRevision20261029.ActualNormalCoulombCoefficients
import KnotHolonomy.ContractRevision20261029.ActualLocalWeakProductRule
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
SOURCE_ONLY: not elaborated or kernel checked.

One weak coordinate derivative of the SAME actual normal four-row
system, in the SAME frozen frame at z0. The weak partial witnesses
are full-cover data. The actual flux is tested only off the normal
axis; derivatives of a test have support inside the same test support.
The complete coefficient commutator is retained with its minus sign
in the differentiated source. No rough value is classically differentiated.

The full-cover weak partials and source below are intermediate analytic
data, not new final-contract Inputs. Their actual physical caller, the
finite order-m iteration, global end bounds and original high-core
closure admission remain separate obligations. No ordinary draft is
imported or modified; only its needed scalar product-rule proof is reused.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualNormalCoulombWeakJetStep
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029
open ActualNormalCoulombCoefficients ActualOffAxisCoulombLocalGain
open ActualLocalWeakProductRule

/-- This derivative is applied only to smooth coefficients and tests.
Actual derivatives of rough values remain the separate weak witnesses. -/
def normalCoordinatePartial (i : Fin 4) (f : Model 4 → ℝ) (z : Model 4) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)

theorem normalCoordinatePartial_contDiffOn
    (U : Set (Model 4)) (hU : IsOpen U) (f : Model 4 → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (normalCoordinatePartial i f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem normal_test_partial_contDiff
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test) (i : Fin 4) :
    ContDiff ℝ ∞ (normalCoordinatePartial i test) :=
  (htest.fderiv_right (by simp)).clm_apply contDiff_const

private theorem normal_test_partials_commute
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (i d : Fin 4) (z : Model 4) :
    normalCoordinatePartial i (normalCoordinatePartial d test) z =
      normalCoordinatePartial d (normalCoordinatePartial i test) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ test) z :=
    ((htest.contDiffAt).fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).differentiableAt (by simp)
  unfold normalCoordinatePartial
  rw [fderiv_clm_apply hD (differentiableAt_const _),
    fderiv_clm_apply hD (differentiableAt_const _)]
  simpa only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add,
    ContinuousLinearMap.flip_apply] using
    ((htest.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)).eq
      (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ d)

private theorem normal_local_test_integrable
    (U : Set (Model 4)) (f : Model 4 → ℝ) (hf : LocallyL2 U f)
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (hc : HasCompactSupport test) (hs : tsupport test ⊆ U) :
    Integrable (fun z => f z*test z) :=
  nativeLocalL2_testPairing_integrable U f hf (tsupport test) hc hs test
    htest.continuous.continuousOn (fun _ hz => image_eq_zero_of_notMem_tsupport hz)

/-- Only a smooth fixed coefficient is multiplied into the weak
partial. The existing rough-field product rule supplies the identity. -/
private theorem normal_weak_mul_test
    (U : Set (Model 4)) (hU : IsOpen U)
    (a f df : Model 4 → ℝ) (ha : ContDiffOn ℝ ∞ a U)
    (hf : LocallyL2 U f) (hdf : LocallyL2 U df) (i : Fin 4)
    (hw : ∀ test : Model 4 → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, df z*test z) =
        -(∫ z, f z*normalCoordinatePartial i test z))
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (hc : HasCompactSupport test) (hs : tsupport test ⊆ U) :
    (∫ z, (a z*df z+normalCoordinatePartial i a z*f z)*test z) =
      -(∫ z, (a z*f z)*normalCoordinatePartial i test z) := by
  have haL : LocallyL2 U a := fun P hP hPU =>
    nativeContinuousOn_compact_memLp P hP a (ha.continuousOn.mono hPU)
  have hdaL (d : Fin 4) : LocallyL2 U (normalCoordinatePartial d a) :=
    fun P hP hPU => nativeContinuousOn_compact_memLp P hP _
      ((normalCoordinatePartial_contDiffOn U hU a ha d).continuousOn.mono hPU)
  have hwa (d : Fin 4) (psi : Model 4 → ℝ) (hp : ContDiff ℝ ∞ psi)
      (hpc : HasCompactSupport psi) (hps : tsupport psi ⊆ U) :
      (∫ z, normalCoordinatePartial d a z*psi z) =
        -(∫ z, a z*normalCoordinatePartial d psi z) :=
    nativeLocalSmooth_partial_test_identity U hU a ha
      (EuclideanSpace.basisFun (Fin 4) ℝ d) psi hp hpc hps
  have h := (actualLocalWeak_product_rule U hU f df a
    (fun d => normalCoordinatePartial d a) i hf hdf haL hdaL hw hwa
    test htest hc hs).2.2
  change (∫ z, test z*(df z*a z+f z*normalCoordinatePartial i a z)) =
    -(∫ z, normalCoordinatePartial i test z*(f z*a z)) at h
  have hleft : (fun z => test z*(df z*a z+f z*normalCoordinatePartial i a z)) =
      (fun z => (a z*df z+normalCoordinatePartial i a z*f z)*test z) := by
    funext z
    ring
  have hright : (fun z => normalCoordinatePartial i test z*(f z*a z)) =
      (fun z => (a z*f z)*normalCoordinatePartial i test z) := by
    funext z
    ring
  simpa only [hleft,hright] using h

private theorem normal_weak_flux_pair
    (U : Set (Model 4)) (hU : IsOpen U)
    (a f dfi dfd : Model 4 → ℝ) (ha : ContDiffOn ℝ ∞ a U)
    (hf : LocallyL2 U f) (hfi : LocallyL2 U dfi) (hfd : LocallyL2 U dfd)
    (i d : Fin 4)
    (hwi : ∀ test : Model 4 → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, dfi z*test z) =
        -(∫ z, f z*normalCoordinatePartial i test z))
    (hwd : ∀ test : Model 4 → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, dfd z*test z) =
        -(∫ z, f z*normalCoordinatePartial d test z))
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (hc : HasCompactSupport test) (hs : tsupport test ⊆ U) :
    (∫ z, (a z*f z)*normalCoordinatePartial d (normalCoordinatePartial i test) z) =
      -(∫ z, (a z*dfi z)*normalCoordinatePartial d test z) +
        ∫ z, (normalCoordinatePartial i a z*dfd z+
          normalCoordinatePartial d (normalCoordinatePartial i a) z*f z)*test z := by
  have htestD := normal_test_partial_contDiff test htest d
  have hcD : HasCompactSupport (normalCoordinatePartial d test) :=
    hc.fderiv_apply (𝕜 := ℝ) _
  have hsD : tsupport (normalCoordinatePartial d test) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ _).trans hs
  have hai := normalCoordinatePartial_contDiffOn U hU a ha i
  have hA := normal_local_test_integrable U (fun z => a z*dfi z)
    (nativeLocallyL2_mul_continuousOn U dfi a hfi ha.continuousOn)
    _ htestD hcD hsD
  have hC := normal_local_test_integrable U (fun z => normalCoordinatePartial i a z*f z)
    (nativeLocallyL2_mul_continuousOn U f _ hf hai.continuousOn)
    _ htestD hcD hsD
  have h1 := normal_weak_mul_test U hU a f dfi ha hf hfi i hwi
    (normalCoordinatePartial d test) htestD hcD hsD
  have h2 := normal_weak_mul_test U hU (normalCoordinatePartial i a) f dfd
    hai hf hfd d hwd test htest hc hs
  have hleft :
      (fun z => (a z*dfi z+normalCoordinatePartial i a z*f z)*normalCoordinatePartial d test z) =
      (fun z => (a z*dfi z)*normalCoordinatePartial d test z+
        (normalCoordinatePartial i a z*f z)*normalCoordinatePartial d test z) := by
    funext z
    ring
  have hswap :
      (fun z => (a z*f z)*normalCoordinatePartial i (normalCoordinatePartial d test) z) =
      (fun z => (a z*f z)*normalCoordinatePartial d (normalCoordinatePartial i test) z) := by
    funext z
    rw [normal_test_partials_commute test htest i d z]
  rw [hleft,integral_add hA hC,hswap] at h1
  linarith only [h1,h2]

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

/-- The weak version of the same commutator: df j d is the actual
coordinate weak partial of the same f j. No derivative of rough f is
defined by a classical fderiv. -/
def actualNormalWeakFirstCommutator
    (s : Completion.Surface disk) (z0 : Model 4)
    (f : Fin 4 → Model 4 → ℝ) (df : Fin 4 → Fin 4 → Model 4 → ℝ)
    (i r : Fin 4) (z : Model 4) : ℝ :=
  ∑ p : Fin 4 × Fin 4,
    (normalCoordinatePartial i (actualNormalCoulombCoefficient S s z0 r p.1 p.2) z *
      df p.1 p.2 z +
    normalCoordinatePartial p.2
      (normalCoordinatePartial i (actualNormalCoulombCoefficient S s z0 r p.1 p.2)) z *
      f p.1 z)

include hS in
theorem actualNormalWeakFirstCommutator_locallyL2
    (s : Completion.Surface disk) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U) (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (f : Fin 4 → Model 4 → ℝ) (df : Fin 4 → Fin 4 → Model 4 → ℝ)
    (hf : ∀ j, LocallyL2 U (f j)) (hdf : ∀ j d, LocallyL2 U (df j d)) (i r : Fin 4) :
    LocallyL2 U (actualNormalWeakFirstCommutator S s z0 f df i r) := by
  have hai (p : Fin 4 × Fin 4) : ContDiffOn ℝ ∞
      (normalCoordinatePartial i (actualNormalCoulombCoefficient S s z0 r p.1 p.2)) U :=
    normalCoordinatePartial_contDiffOn U hU _
      ((actualNormalCoulombCoefficient_contDiffOn S hS s z0 r p.1 p.2).mono hUc) i
  intro P hP hPU
  unfold actualNormalWeakFirstCommutator
  apply memLp_finsetSum
  intro p _
  exact (nativeCompactContinuous_mul_memLp P hP _ _ (hdf p.1 p.2 P hP hPU)
    ((hai p).continuousOn.mono hPU)).add
      (nativeCompactContinuous_mul_memLp P hP _ _ (hf p.1 P hP hPU)
        ((normalCoordinatePartial_contDiffOn U hU _ (hai p) p.2).continuousOn.mono hPU))

include hS in
/-- Differentiate the same actual normal flux exactly once, using only
compact tests off the axis. The corrected source contains the FULL
coefficient commutator; no full-axis flux premise is substituted. -/
theorem actualNormalCoulomb_weak_one_step
    (s : Completion.Surface disk) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U) (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (f source : Fin 4 → Model 4 → ℝ)
    (df : Fin 4 → Fin 4 → Model 4 → ℝ) (dsource : Fin 4 → Model 4 → ℝ) (i : Fin 4)
    (hf : ∀ j, LocallyL2 U (f j)) (hdf : ∀ j d, LocallyL2 U (df j d))
    (hds : ∀ r, LocallyL2 U (dsource r))
    (hwf : ∀ j d (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, df j d z*test z) =
        -(∫ z, f j z*normalCoordinatePartial d test z))
    (hws : ∀ r (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, dsource r z*test z) =
        -(∫ z, source r z*normalCoordinatePartial i test z))
    (hflux : ∀ r (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U ∩ {z | ASDGeometry.normalProjection z ≠ 0} →
        (∫ z, source r z*test z) =
        -(∑ p : Fin 4 × Fin 4, ∫ z,
          actualCoulombLocalFlux (actualNormalCoulombCoefficient S s z0) f r p z*
            fderiv ℝ test z (actualCoulombFluxDirections p)))
    (r : Fin 4) (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (hc : HasCompactSupport test)
    (hs : tsupport test ⊆ U ∩ {z | ASDGeometry.normalProjection z ≠ 0}) :
    (∫ z, (dsource r z-actualNormalWeakFirstCommutator S s z0 f df i r z)*test z) =
      -(∑ p : Fin 4 × Fin 4, ∫ z,
        actualCoulombLocalFlux (actualNormalCoulombCoefficient S s z0)
          (fun j => df j i) r p z*fderiv ℝ test z (actualCoulombFluxDirections p)) := by
  have hsU : tsupport test ⊆ U := hs.trans inter_subset_left
  let a := actualNormalCoulombCoefficient S s z0 r
  have ha (p : Fin 4 × Fin 4) : ContDiffOn ℝ ∞ (a p.1 p.2) U :=
    (actualNormalCoulombCoefficient_contDiffOn S hS s z0 r p.1 p.2).mono hUc
  let c := fun (p : Fin 4 × Fin 4) z =>
    normalCoordinatePartial i (a p.1 p.2) z*df p.1 p.2 z+
      normalCoordinatePartial p.2 (normalCoordinatePartial i (a p.1 p.2)) z*f p.1 z
  have hpair (p : Fin 4 × Fin 4) := normal_weak_flux_pair U hU (a p.1 p.2)
    (f p.1) (df p.1 i) (df p.1 p.2) (ha p) (hf p.1) (hdf p.1 i) (hdf p.1 p.2)
    i p.2 (hwf p.1 i) (hwf p.1 p.2) test htest hc hsU
  have hci (p : Fin 4 × Fin 4) : Integrable (fun z => c p z*test z) := by
    have hai := normalCoordinatePartial_contDiffOn U hU _ (ha p) i
    apply normal_local_test_integrable U (c p) ?_ test htest hc hsU
    intro P hP hPU
    exact (nativeCompactContinuous_mul_memLp P hP _ _ (hdf p.1 p.2 P hP hPU)
      (hai.continuousOn.mono hPU)).add
        (nativeCompactContinuous_mul_memLp P hP _ _ (hf p.1 P hP hPU)
          ((normalCoordinatePartial_contDiffOn U hU _ hai p.2).continuousOn.mono hPU))
  have hCint :
      (∫ z, actualNormalWeakFirstCommutator S s z0 f df i r z*test z) =
      ∑ p : Fin 4 × Fin 4, ∫ z, c p z*test z := by
    change (∫ z, (∑ p : Fin 4 × Fin 4, c p z)*test z) = _
    simp_rw [Finset.sum_mul]
    exact integral_finsetSum _ (fun p _ => hci p)
  have htestI := normal_test_partial_contDiff test htest i
  have hcI : HasCompactSupport (normalCoordinatePartial i test) := hc.fderiv_apply (𝕜 := ℝ) _
  have hsI : tsupport (normalCoordinatePartial i test) ⊆
      U ∩ {z | ASDGeometry.normalProjection z ≠ 0} :=
    (tsupport_fderiv_apply_subset ℝ _).trans hs
  have hsder := hws r test htest hc hsU
  have hfluxI := hflux r (normalCoordinatePartial i test) htestI hcI hsI
  rw [hfluxI,neg_neg] at hsder
  change (∫ z, dsource r z*test z) =
    ∑ p : Fin 4 × Fin 4, ∫ z,
      (a p.1 p.2 z*f p.1 z)*normalCoordinatePartial p.2 (normalCoordinatePartial i test) z at hsder
  simp_rw [hpair,Finset.sum_add_distrib,Finset.sum_neg_distrib] at hsder
  change (∫ z, dsource r z*test z) =
    -(∑ p : Fin 4 × Fin 4, ∫ z, (a p.1 p.2 z*df p.1 i z)*normalCoordinatePartial p.2 test z) +
      ∑ p : Fin 4 × Fin 4, ∫ z, c p z*test z at hsder
  rw [← hCint] at hsder
  have hIs := normal_local_test_integrable U (dsource r) (hds r) test htest hc hsU
  have hIC := normal_local_test_integrable U _
    (actualNormalWeakFirstCommutator_locallyL2 S hS s z0 U hU hUc f df hf hdf i r)
    test htest hc hsU
  have he :
      (fun z => (dsource r z-actualNormalWeakFirstCommutator S s z0 f df i r z)*test z) =
      (fun z => dsource r z*test z-
        actualNormalWeakFirstCommutator S s z0 f df i r z*test z) := by
    funext z
    ring
  rw [he,integral_sub hIs hIC]
  change (∫ z, dsource r z*test z)-
    (∫ z, actualNormalWeakFirstCommutator S s z0 f df i r z*test z) =
      -(∑ p : Fin 4 × Fin 4, ∫ z,
        (a p.1 p.2 z*df p.1 i z)*normalCoordinatePartial p.2 test z)
  linarith only [hsder]

#print axioms normalCoordinatePartial_contDiffOn
#print axioms actualNormalWeakFirstCommutator_locallyL2
#print axioms actualNormalCoulomb_weak_one_step
end KnotHolonomy.ContractRevision20261030.ActualNormalCoulombWeakJetStep
end
