import KnotHolonomy.ContractRevision20261030.ActualOrdinaryCoordinatePartial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import KnotHolonomy.ContractRevision20261029.ActualLocalWeakProductRule

/-!
SOURCE_ONLY: not elaborated or kernel checked.

One weak coordinate derivative of the SAME actual ordinary four-row
flux. The unknown need only have its actual local L2 weak partials;
only the smooth original metric coefficients and compact tests are
classically differentiated. This is the step needed for a base H1
preimage, which the smooth-core-only commutation lemma cannot supply.

The weak partial and source premises below are intermediate analytic
data. They are not new inputs of the original contract. The actual
physical source identity, higher global norm estimate, and admission
of a high-regularity preimage to the original high core closure remain
separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryCoulombWeakJetStep
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryCoulombCoefficients ActualOffAxisCoulombLocalGain
open ActualLocalWeakProductRule
open KnotHolonomy.ContractRevision20261030.ActualOrdinaryCoulombJetCommutation

private theorem ordinary_test_partial_contDiff
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test) (i : Fin 4) :
    ContDiff ℝ ∞ (ordinaryCoordinatePartial i test) :=
  (htest.fderiv_right (by simp)).clm_apply contDiff_const

private theorem ordinary_test_partials_commute
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (i d : Fin 4) (z : Model 4) :
    ordinaryCoordinatePartial i (ordinaryCoordinatePartial d test) z =
      ordinaryCoordinatePartial d (ordinaryCoordinatePartial i test) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ test) z :=
    ((htest.contDiffAt).fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).differentiableAt (by simp)
  unfold ordinaryCoordinatePartial
  rw [fderiv_clm_apply hD (differentiableAt_const _),
    fderiv_clm_apply hD (differentiableAt_const _)]
  simpa only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add,
    ContinuousLinearMap.flip_apply] using
    ((htest.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)).eq
      (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ d)

private theorem ordinary_local_test_integrable
    (U : Set (Model 4)) (f : Model 4 → ℝ) (hf : LocallyL2 U f)
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (hc : HasCompactSupport test) (hs : tsupport test ⊆ U) :
    Integrable (fun z => f z*test z) :=
  nativeLocalL2_testPairing_integrable U f hf (tsupport test) hc hs test
    htest.continuous.continuousOn (fun _ hz => image_eq_zero_of_notMem_tsupport hz)

/-- Only a smooth fixed coefficient is multiplied into the weak
partial. The existing rough-field product rule supplies the identity. -/
private theorem ordinary_weak_mul_test
    (U : Set (Model 4)) (hU : IsOpen U)
    (a f df : Model 4 → ℝ) (ha : ContDiffOn ℝ ∞ a U)
    (hf : LocallyL2 U f) (hdf : LocallyL2 U df) (i : Fin 4)
    (hw : ∀ test : Model 4 → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, df z*test z) =
        -(∫ z, f z*ordinaryCoordinatePartial i test z))
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (hc : HasCompactSupport test) (hs : tsupport test ⊆ U) :
    (∫ z, (a z*df z+ordinaryCoordinatePartial i a z*f z)*test z) =
      -(∫ z, (a z*f z)*ordinaryCoordinatePartial i test z) := by
  have haL : LocallyL2 U a := fun P hP hPU =>
    nativeContinuousOn_compact_memLp P hP a (ha.continuousOn.mono hPU)
  have hdaL (d : Fin 4) : LocallyL2 U (ordinaryCoordinatePartial d a) :=
    fun P hP hPU => nativeContinuousOn_compact_memLp P hP _
      ((ordinaryCoordinatePartial_contDiffOn U hU a ha d).continuousOn.mono hPU)
  have hwa (d : Fin 4) (psi : Model 4 → ℝ) (hp : ContDiff ℝ ∞ psi)
      (hpc : HasCompactSupport psi) (hps : tsupport psi ⊆ U) :
      (∫ z, ordinaryCoordinatePartial d a z*psi z) =
        -(∫ z, a z*ordinaryCoordinatePartial d psi z) :=
    nativeLocalSmooth_partial_test_identity U hU a ha
      (EuclideanSpace.basisFun (Fin 4) ℝ d) psi hp hpc hps
  have h := (actualLocalWeak_product_rule U hU f df a
    (fun d => ordinaryCoordinatePartial d a) i hf hdf haL hdaL hw hwa
    test htest hc hs).2.2
  change (∫ z, test z*(df z*a z+f z*ordinaryCoordinatePartial i a z)) =
    -(∫ z, ordinaryCoordinatePartial i test z*(f z*a z)) at h
  have hleft : (fun z => test z*(df z*a z+f z*ordinaryCoordinatePartial i a z)) =
      (fun z => (a z*df z+ordinaryCoordinatePartial i a z*f z)*test z) := by
    funext z
    ring
  have hright : (fun z => ordinaryCoordinatePartial i test z*(f z*a z)) =
      (fun z => (a z*f z)*ordinaryCoordinatePartial i test z) := by
    funext z
    ring
  simpa only [hleft,hright] using h

private theorem ordinary_weak_flux_pair
    (U : Set (Model 4)) (hU : IsOpen U)
    (a f dfi dfd : Model 4 → ℝ) (ha : ContDiffOn ℝ ∞ a U)
    (hf : LocallyL2 U f) (hfi : LocallyL2 U dfi) (hfd : LocallyL2 U dfd)
    (i d : Fin 4)
    (hwi : ∀ test : Model 4 → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, dfi z*test z) =
        -(∫ z, f z*ordinaryCoordinatePartial i test z))
    (hwd : ∀ test : Model 4 → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, dfd z*test z) =
        -(∫ z, f z*ordinaryCoordinatePartial d test z))
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (hc : HasCompactSupport test) (hs : tsupport test ⊆ U) :
    (∫ z, (a z*f z)*ordinaryCoordinatePartial d (ordinaryCoordinatePartial i test) z) =
      -(∫ z, (a z*dfi z)*ordinaryCoordinatePartial d test z) +
        ∫ z, (ordinaryCoordinatePartial i a z*dfd z+
          ordinaryCoordinatePartial d (ordinaryCoordinatePartial i a) z*f z)*test z := by
  have htestD := ordinary_test_partial_contDiff test htest d
  have hcD : HasCompactSupport (ordinaryCoordinatePartial d test) :=
    hc.fderiv_apply (𝕜 := ℝ) _
  have hsD : tsupport (ordinaryCoordinatePartial d test) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ _).trans hs
  have hai := ordinaryCoordinatePartial_contDiffOn U hU a ha i
  have hA := ordinary_local_test_integrable U (fun z => a z*dfi z)
    (nativeLocallyL2_mul_continuousOn U dfi a hfi ha.continuousOn)
    _ htestD hcD hsD
  have hC := ordinary_local_test_integrable U (fun z => ordinaryCoordinatePartial i a z*f z)
    (nativeLocallyL2_mul_continuousOn U f _ hf hai.continuousOn)
    _ htestD hcD hsD
  have h1 := ordinary_weak_mul_test U hU a f dfi ha hf hfi i hwi
    (ordinaryCoordinatePartial d test) htestD hcD hsD
  have h2 := ordinary_weak_mul_test U hU (ordinaryCoordinatePartial i a) f dfd
    hai hf hfd d hwd test htest hc hs
  have hleft :
      (fun z => (a z*dfi z+ordinaryCoordinatePartial i a z*f z)*ordinaryCoordinatePartial d test z) =
      (fun z => (a z*dfi z)*ordinaryCoordinatePartial d test z+
        (ordinaryCoordinatePartial i a z*f z)*ordinaryCoordinatePartial d test z) := by
    funext z
    ring
  have hswap :
      (fun z => (a z*f z)*ordinaryCoordinatePartial i (ordinaryCoordinatePartial d test) z) =
      (fun z => (a z*f z)*ordinaryCoordinatePartial d (ordinaryCoordinatePartial i test) z) := by
    funext z
    rw [ordinary_test_partials_commute test htest i d z]
  rw [hleft,integral_add hA hC,hswap] at h1
  linarith only [h1,h2]

variable {K : Representative} {disk : ImmersedDisk K}
  (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)

/-- The weak version of the same commutator: df j d is the actual
coordinate weak partial of the same f j. No derivative of rough f is
defined by a classical fderiv. -/
def actualOrdinaryWeakFirstCommutator
    (q : ASDGeometry.Complement G) (z0 : Model 4)
    (f : Fin 4 → Model 4 → ℝ) (df : Fin 4 → Fin 4 → Model 4 → ℝ)
    (i r : Fin 4) (z : Model 4) : ℝ :=
  ∑ p : Fin 4 × Fin 4,
    (ordinaryCoordinatePartial i (actualOrdinaryCoulombCoefficient G g q z0 r p.1 p.2) z *
      df p.1 p.2 z +
    ordinaryCoordinatePartial p.2
      (ordinaryCoordinatePartial i (actualOrdinaryCoulombCoefficient G g q z0 r p.1 p.2)) z *
      f p.1 z)

theorem actualOrdinaryWeakFirstCommutator_locallyL2
    (q : ASDGeometry.Complement G) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U) (hUc : U ⊆ (extChartAt (𝓡 4) q).target)
    (f : Fin 4 → Model 4 → ℝ) (df : Fin 4 → Fin 4 → Model 4 → ℝ)
    (hf : ∀ j, LocallyL2 U (f j)) (hdf : ∀ j d, LocallyL2 U (df j d)) (i r : Fin 4) :
    LocallyL2 U (actualOrdinaryWeakFirstCommutator G g q z0 f df i r) := by
  have hai (p : Fin 4 × Fin 4) : ContDiffOn ℝ ∞
      (ordinaryCoordinatePartial i (actualOrdinaryCoulombCoefficient G g q z0 r p.1 p.2)) U :=
    ordinaryCoordinatePartial_contDiffOn U hU _
      ((actualOrdinaryCoulombCoefficient_contDiffOn G g q z0 r p.1 p.2).mono hUc) i
  intro P hP hPU
  unfold actualOrdinaryWeakFirstCommutator
  apply memLp_finsetSum
  intro p _
  exact (nativeCompactContinuous_mul_memLp P hP _ _ (hdf p.1 p.2 P hP hPU)
    ((hai p).continuousOn.mono hPU)).add
      (nativeCompactContinuous_mul_memLp P hP _ _ (hf p.1 P hP hPU)
        ((ordinaryCoordinatePartial_contDiffOn U hU _ (hai p) p.2).continuousOn.mono hPU))

/-- Differentiate the same actual four-row weak flux exactly once.
The corrected source contains the FULL coefficient commutator. -/
theorem actualOrdinaryCoulomb_weak_one_step
    (q : ASDGeometry.Complement G) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U) (hUc : U ⊆ (extChartAt (𝓡 4) q).target)
    (f source : Fin 4 → Model 4 → ℝ)
    (df : Fin 4 → Fin 4 → Model 4 → ℝ) (dsource : Fin 4 → Model 4 → ℝ) (i : Fin 4)
    (hf : ∀ j, LocallyL2 U (f j)) (hdf : ∀ j d, LocallyL2 U (df j d))
    (hds : ∀ r, LocallyL2 U (dsource r))
    (hwf : ∀ j d (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, df j d z*test z) =
        -(∫ z, f j z*ordinaryCoordinatePartial d test z))
    (hws : ∀ r (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, dsource r z*test z) =
        -(∫ z, source r z*ordinaryCoordinatePartial i test z))
    (hflux : ∀ r (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, source r z*test z) =
        -(∑ p : Fin 4 × Fin 4, ∫ z,
          actualCoulombLocalFlux (actualOrdinaryCoulombCoefficient G g q z0) f r p z*
            fderiv ℝ test z (actualCoulombFluxDirections p)))
    (r : Fin 4) (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test)
    (hc : HasCompactSupport test) (hs : tsupport test ⊆ U) :
    (∫ z, (dsource r z-actualOrdinaryWeakFirstCommutator G g q z0 f df i r z)*test z) =
      -(∑ p : Fin 4 × Fin 4, ∫ z,
        actualCoulombLocalFlux (actualOrdinaryCoulombCoefficient G g q z0)
          (fun j => df j i) r p z*fderiv ℝ test z (actualCoulombFluxDirections p)) := by
  let a := actualOrdinaryCoulombCoefficient G g q z0 r
  have ha (p : Fin 4 × Fin 4) : ContDiffOn ℝ ∞ (a p.1 p.2) U :=
    (actualOrdinaryCoulombCoefficient_contDiffOn G g q z0 r p.1 p.2).mono hUc
  let c := fun (p : Fin 4 × Fin 4) z =>
    ordinaryCoordinatePartial i (a p.1 p.2) z*df p.1 p.2 z+
      ordinaryCoordinatePartial p.2 (ordinaryCoordinatePartial i (a p.1 p.2)) z*f p.1 z
  have hpair (p : Fin 4 × Fin 4) := ordinary_weak_flux_pair U hU (a p.1 p.2)
    (f p.1) (df p.1 i) (df p.1 p.2) (ha p) (hf p.1) (hdf p.1 i) (hdf p.1 p.2)
    i p.2 (hwf p.1 i) (hwf p.1 p.2) test htest hc hs
  have hci (p : Fin 4 × Fin 4) : Integrable (fun z => c p z*test z) := by
    have hai := ordinaryCoordinatePartial_contDiffOn U hU _ (ha p) i
    apply ordinary_local_test_integrable U (c p) ?_ test htest hc hs
    intro P hP hPU
    exact (nativeCompactContinuous_mul_memLp P hP _ _ (hdf p.1 p.2 P hP hPU)
      (hai.continuousOn.mono hPU)).add
        (nativeCompactContinuous_mul_memLp P hP _ _ (hf p.1 P hP hPU)
          ((ordinaryCoordinatePartial_contDiffOn U hU _ hai p.2).continuousOn.mono hPU))
  have hCint :
      (∫ z, actualOrdinaryWeakFirstCommutator G g q z0 f df i r z*test z) =
      ∑ p : Fin 4 × Fin 4, ∫ z, c p z*test z := by
    change (∫ z, (∑ p : Fin 4 × Fin 4, c p z)*test z) = _
    simp_rw [Finset.sum_mul]
    exact integral_finsetSum _ (fun p _ => hci p)
  have htestI := ordinary_test_partial_contDiff test htest i
  have hcI : HasCompactSupport (ordinaryCoordinatePartial i test) := hc.fderiv_apply (𝕜 := ℝ) _
  have hsI : tsupport (ordinaryCoordinatePartial i test) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ _).trans hs
  have hsder := hws r test htest hc hs
  have hfluxI := hflux r (ordinaryCoordinatePartial i test) htestI hcI hsI
  rw [hfluxI,neg_neg] at hsder
  change (∫ z, dsource r z*test z) =
    ∑ p : Fin 4 × Fin 4, ∫ z,
      (a p.1 p.2 z*f p.1 z)*ordinaryCoordinatePartial p.2 (ordinaryCoordinatePartial i test) z at hsder
  simp_rw [hpair,Finset.sum_add_distrib,Finset.sum_neg_distrib] at hsder
  change (∫ z, dsource r z*test z) =
    -(∑ p : Fin 4 × Fin 4, ∫ z, (a p.1 p.2 z*df p.1 i z)*ordinaryCoordinatePartial p.2 test z) +
      ∑ p : Fin 4 × Fin 4, ∫ z, c p z*test z at hsder
  rw [← hCint] at hsder
  have hIs := ordinary_local_test_integrable U (dsource r) (hds r) test htest hc hs
  have hIC := ordinary_local_test_integrable U _
    (actualOrdinaryWeakFirstCommutator_locallyL2 G g q z0 U hU hUc f df hf hdf i r)
    test htest hc hs
  have he :
      (fun z => (dsource r z-actualOrdinaryWeakFirstCommutator G g q z0 f df i r z)*test z) =
      (fun z => dsource r z*test z-
        actualOrdinaryWeakFirstCommutator G g q z0 f df i r z*test z) := by
    funext z
    ring
  rw [he,integral_sub hIs hIC]
  change (∫ z, dsource r z*test z)-
    (∫ z, actualOrdinaryWeakFirstCommutator G g q z0 f df i r z*test z) =
      -(∑ p : Fin 4 × Fin 4, ∫ z,
        (a p.1 p.2 z*df p.1 i z)*ordinaryCoordinatePartial p.2 test z)
  linarith only [hsder]

#print axioms actualOrdinaryWeakFirstCommutator_locallyL2
#print axioms actualOrdinaryCoulomb_weak_one_step
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryCoulombWeakJetStep
end
