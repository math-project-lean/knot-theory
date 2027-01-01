import KnotHolonomy.ContractRevision20261030.LocalRealSobolevForcingSpace
import KnotHolonomy.ContractRevision20261030.SameValueFiniteSobolevClosedGraph
import KnotHolonomy.ContractRevision20261030.ActualReferencePairCoupledLowerMatrix
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
SOURCE_ONLY: no elaboration, native build or axiom check has been run.

A fixed local weak Coulomb system is the closed kernel of its literal
compact-test functionals. Its norm is the finite product of already
localized real L2 value rows, real L2 genuine forcing rows, and the SAME
forcing distributions in H^k. Completeness precedes all higher value
regularity. No high norm of the unknown is a premise.

The actual normal and ordinary wrappers insert the original principal
coefficient and the original -Log - B + div(A) lower matrix. They derive
the qualitative gain from ActualCoulombCoupledLowerGain, then use the
same-value closed graph theorem. The resulting finite-row cutoff map is
bounded by these local input norms. The normal tests have exactly the
existing off-axis support condition; the output neighborhood is in the
FULL normal cover and can meet the axis.

An actual translated pair still must be admitted with its true localized
rows and compact-test identities. In particular a caller must choose
outer zero extensions/cutoffs, retain their restricted norms, and prove
that the fixed translated coefficients are this same system. No global
original norm is substituted for the displayed local norms, and no
translated summability, physical jet gluing or original core admission
is asserted by this file.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace
  SchwartzMap InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualLocalCoulombWeakSystem
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev (LocallyL2)
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFourierRegularity
open KnotHolonomy.ContractRevision20261021.ASDDomains (coefficientDimension)
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261029
open ActualOffAxisCoulombLocalGain ActualNormalCoulombCoefficients ActualOrdinaryCoulombCoefficients
open KnotHolonomy.ContractRevision20261030
open ActualCoulombCoupledLowerGain ActualReferencePairCoupledLowerMatrix
open SameValueFiniteSobolevClosedGraph

abbrev LocalRealL2 := Lp ℝ 2 (volume : Measure (Model 4))
abbrev LocalValueRows := Fin 4 → Fin coefficientDimension → LocalRealL2
abbrev LocalForcingRows (k : ℕ) := Fin 4 → Fin coefficientDimension →
  LocalRealSobolevForcingSpace.LocalRealSobolevForcingSpace k
abbrev LocalWeakCarrier (k : ℕ) := LocalValueRows × LocalForcingRows k

/-- A whole-space zero extension has exactly the original restricted
L2 norm. Thus choosing localized rows does not charge an ambient global
norm once per translated patch. No high regularity is claimed here. -/
theorem localRealL2_zeroExtension_norm
    (P : Set (Model 4)) (hP : MeasurableSet P) (f : Model 4 → ℝ)
    (hf : MemLp f 2 (volume.restrict P)) :
    ‖((memLp_indicator_iff_restrict hP).mpr hf).toLp (P.indicator f)‖ =
      (eLpNorm f 2 (volume.restrict P)).toReal := by
  rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict hP]

/-- All coefficient data are fixed before the value/forcing arguments.
The smaller test domain permits the original normal off-axis tests. -/
structure LocalCoulombSystem where
  domain : Set (Model 4)
  domain_open : IsOpen domain
  testDomain : Set (Model 4)
  tests_subset : testDomain ⊆ domain
  principal : Fin 4 → Fin 4 → Fin 4 → Model 4 → ℝ
  principal_smooth : ∀ r j d, ContDiffOn ℝ ∞ (principal r j d) domain
  lower : Fin 4 → Fin coefficientDimension → Fin 4 → Fin coefficientDimension → Model 4 → ℝ
  lower_smooth : ∀ r out j input, ContDiffOn ℝ ∞ (lower r out j input) domain

structure LocalCoulombTest (T : Set (Model 4)) where
  fn : Model 4 → ℝ
  smooth : ContDiff ℝ ∞ fn
  compact : HasCompactSupport fn
  subset : tsupport fn ⊆ T

namespace LocalCoulombTest
variable {T : Set (Model 4)}

def derivative (psi : LocalCoulombTest T) (d : Fin 4) : LocalCoulombTest T where
  fn := fun z => fderiv ℝ psi.fn z (EuclideanSpace.basisFun (Fin 4) ℝ d)
  smooth := (psi.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  compact := psi.compact.fderiv_apply (𝕜 := ℝ) _
  subset := (tsupport_fderiv_apply_subset ℝ _).trans psi.subset

theorem memLp (psi : LocalCoulombTest T) : MemLp psi.fn 2 volume :=
  psi.smooth.continuous.memLp_of_hasCompactSupport psi.compact

end LocalCoulombTest

private theorem localTest_weight_memLp (D : LocalCoulombSystem)
    (psi : LocalCoulombTest D.testDomain) (c : Model 4 → ℝ)
    (hc : ContDiffOn ℝ ∞ c D.domain) :
    MemLp (fun z => psi.fn z*c z) 2 volume :=
  (nativeLocalCutoff_contDiff D.domain D.domain_open c hc psi.fn psi.smooth
    (psi.subset.trans D.tests_subset)).continuous.memLp_of_hasCompactSupport
      psi.compact.mul_right

private def localL2TestPairing (w : Model 4 → ℝ) (hw : MemLp w 2 volume) :
    LocalRealL2 →L[ℝ] ℝ :=
  innerSL ℝ (hw.toLp w)

private theorem localL2TestPairing_apply (w : Model 4 → ℝ)
    (hw : MemLp w 2 volume) (v : LocalRealL2) :
    localL2TestPairing w hw v = ∫ z, v z*w z := by
  change inner ℝ (hw.toLp w) v = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw.coeFn_toLp] with z hz
  simp only [hz,RCLike.inner_apply,RCLike.conj_to_real]

def localWeakValueRowMap (k : ℕ) (j : Fin 4) (out : Fin coefficientDimension) :
    LocalWeakCarrier k →L[ℝ] LocalRealL2 :=
  (ContinuousLinearMap.proj out :
    (Fin coefficientDimension → LocalRealL2) →L[ℝ] LocalRealL2).comp
    ((ContinuousLinearMap.proj j :
      LocalValueRows →L[ℝ] (Fin coefficientDimension → LocalRealL2)).comp
        (ContinuousLinearMap.fst ℝ LocalValueRows (LocalForcingRows k)))

def localWeakSourceRowMap (k : ℕ) (r : Fin 4) (out : Fin coefficientDimension) :
    LocalWeakCarrier k →L[ℝ] LocalRealL2 :=
  (LocalRealSobolevForcingSpace.valueMap k).comp
    ((ContinuousLinearMap.proj out :
      (Fin coefficientDimension → LocalRealSobolevForcingSpace.LocalRealSobolevForcingSpace k)
        →L[ℝ] LocalRealSobolevForcingSpace.LocalRealSobolevForcingSpace k).comp
      ((ContinuousLinearMap.proj r : LocalForcingRows k →L[ℝ]
        (Fin coefficientDimension → LocalRealSobolevForcingSpace.LocalRealSobolevForcingSpace k)).comp
          (ContinuousLinearMap.snd ℝ LocalValueRows (LocalForcingRows k))))

private theorem localWeakValueRowMap_apply (k : ℕ) (j : Fin 4)
    (out : Fin coefficientDimension) (x : LocalWeakCarrier k) :
    localWeakValueRowMap k j out x = x.1 j out := rfl

private theorem localWeakSourceRowMap_apply (k : ℕ) (r : Fin 4)
    (out : Fin coefficientDimension) (x : LocalWeakCarrier k) :
    localWeakSourceRowMap k r out x =
      LocalRealSobolevForcingSpace.valueMap k (x.2 r out) := rfl

def localWeakValues (k : ℕ) (x : LocalWeakCarrier k)
    (j : Fin 4) (out : Fin coefficientDimension) : Model 4 → ℝ := x.1 j out

def localWeakForcing (k : ℕ) (x : LocalWeakCarrier k)
    (r : Fin 4) (out : Fin coefficientDimension) : Model 4 → ℝ :=
  LocalRealSobolevForcingSpace.valueMap k (x.2 r out)

def localWeakForcingL2Rows (k : ℕ) (x : LocalWeakCarrier k) : LocalValueRows :=
  fun r out => LocalRealSobolevForcingSpace.valueMap k (x.2 r out)

def localWeakForcingSobolevRows (k : ℕ) (x : LocalWeakCarrier k) :
    Fin 4 → Fin coefficientDimension → H^{(k : ℝ)}(Model 4,ℂ) :=
  fun r out => LocalRealSobolevForcingSpace.sobolevMap k (x.2 r out)

/-- This is the actual divergence-form compact test: source + lower
pairing + principal derivative-test pairing. Its sign is not changed. -/
def localWeakConstraint (D : LocalCoulombSystem) (k : ℕ)
    (r : Fin 4) (out : Fin coefficientDimension) (psi : LocalCoulombTest D.testDomain) :
    LocalWeakCarrier k →L[ℝ] ℝ :=
  (localL2TestPairing psi.fn psi.memLp).comp (localWeakSourceRowMap k r out) +
    (∑ i : Fin 4 × Fin coefficientDimension,
      (localL2TestPairing (fun z => psi.fn z*D.lower r out i.1 i.2 z)
        (localTest_weight_memLp D psi _ (D.lower_smooth r out i.1 i.2))).comp
          (localWeakValueRowMap k i.1 i.2)) +
    ∑ p : Fin 4 × Fin 4,
      (localL2TestPairing
        (fun z => (psi.derivative p.2).fn z*D.principal r p.1 p.2 z)
        (localTest_weight_memLp D (psi.derivative p.2) _
          (D.principal_smooth r p.1 p.2))).comp (localWeakValueRowMap k p.1 out)

theorem localWeakConstraint_apply (D : LocalCoulombSystem) (k : ℕ)
    (r : Fin 4) (out : Fin coefficientDimension) (psi : LocalCoulombTest D.testDomain)
    (x : LocalWeakCarrier k) :
    localWeakConstraint D k r out psi x =
      (∫ z, coupledLowerSource D.lower (localWeakForcing k x) (localWeakValues k x)
        r out z*psi.fn z) +
      ∑ p : Fin 4 × Fin 4, ∫ z,
        actualCoulombLocalFlux D.principal (fun j => localWeakValues k x j out) r p z *
          fderiv ℝ psi.fn z (actualCoulombFluxDirections p) := by
  have hF : Integrable (fun z => localWeakForcing k x r out z*psi.fn z) :=
    (Lp.memLp (LocalRealSobolevForcingSpace.valueMap k (x.2 r out))).integrable_mul psi.memLp
  have hL (i : Fin 4 × Fin coefficientDimension) :
      Integrable (fun z => localWeakValues k x i.1 i.2 z*(psi.fn z*D.lower r out i.1 i.2 z)) :=
    (Lp.memLp (x.1 i.1 i.2)).integrable_mul
      (localTest_weight_memLp D psi _ (D.lower_smooth r out i.1 i.2))
  have hsource :
      (∫ z, coupledLowerSource D.lower (localWeakForcing k x) (localWeakValues k x)
        r out z*psi.fn z) =
      (∫ z, localWeakForcing k x r out z*psi.fn z) +
        ∑ i : Fin 4 × Fin coefficientDimension, ∫ z,
          localWeakValues k x i.1 i.2 z*(psi.fn z*D.lower r out i.1 i.2 z) := by
    calc
      _ = ∫ z, localWeakForcing k x r out z*psi.fn z +
          ∑ i : Fin 4 × Fin coefficientDimension,
            localWeakValues k x i.1 i.2 z*(psi.fn z*D.lower r out i.1 i.2 z) := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro z
        simp only [coupledLowerSource,add_mul,Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [integral_add hF (integrable_finsetSum Finset.univ (fun i _ => hL i)),
          integral_finsetSum Finset.univ (fun i _ => hL i)]
  have hprincipal (p : Fin 4 × Fin 4) :
      (∫ z, localWeakValues k x p.1 out z *
        ((psi.derivative p.2).fn z*D.principal r p.1 p.2 z)) =
      ∫ z, actualCoulombLocalFlux D.principal (fun j => localWeakValues k x j out) r p z *
        fderiv ℝ psi.fn z (actualCoulombFluxDirections p) := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    simp only [LocalCoulombTest.derivative,actualCoulombLocalFlux,actualCoulombFluxDirections]
    ring
  simp only [localWeakConstraint,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply,localL2TestPairing_apply,
    localWeakValueRowMap_apply,localWeakSourceRowMap_apply]
  change ((∫ z, localWeakForcing k x r out z*psi.fn z) +
    ∑ i : Fin 4 × Fin coefficientDimension, ∫ z,
      localWeakValues k x i.1 i.2 z*(psi.fn z*D.lower r out i.1 i.2 z)) +
    (∑ p : Fin 4 × Fin 4, ∫ z,
      localWeakValues k x p.1 out z*((psi.derivative p.2).fn z*D.principal r p.1 p.2 z)) = _
  rw [← hsource]
  congr 1
  exact Finset.sum_congr rfl (fun p _ => hprincipal p)

def localWeakConstraints (D : LocalCoulombSystem) (k : ℕ) :
    LocalWeakCarrier k →L[ℝ]
      (Fin 4 → Fin coefficientDimension → LocalCoulombTest D.testDomain → ℝ) :=
  ContinuousLinearMap.pi fun r => ContinuousLinearMap.pi fun out =>
    ContinuousLinearMap.pi fun psi => localWeakConstraint D k r out psi

def localWeakSystemSubmodule (D : LocalCoulombSystem) (k : ℕ) :
    Submodule ℝ (LocalWeakCarrier k) := (localWeakConstraints D k).ker

abbrev LocalWeakSystemSpace (D : LocalCoulombSystem) (k : ℕ) :=
  ↥(localWeakSystemSubmodule D k)

instance localWeakSystem_normedAddCommGroup (D : LocalCoulombSystem) (k : ℕ) :
    NormedAddCommGroup (LocalWeakSystemSpace D k) :=
  (localWeakSystemSubmodule D k).normedAddCommGroup

instance localWeakSystem_seminormedAddCommGroup (D : LocalCoulombSystem) (k : ℕ) :
    SeminormedAddCommGroup (LocalWeakSystemSpace D k) :=
  (localWeakSystem_normedAddCommGroup D k).toSeminormedAddCommGroup

instance localWeakSystem_normedSpace (D : LocalCoulombSystem) (k : ℕ) :
    NormedSpace ℝ (LocalWeakSystemSpace D k) :=
  Submodule.normedSpace (𝕜 := ℝ) (localWeakSystemSubmodule D k)

instance localWeakSystem_complete (D : LocalCoulombSystem) (k : ℕ) :
    CompleteSpace (LocalWeakSystemSpace D k) :=
  (localWeakConstraints D k).isClosed_ker.completeSpace_coe

/-- Admission is exactly the original weak flux equality, tested on its
stated compact supports. No extra solution regularity is in this kernel. -/
theorem localWeakSystem_mem_iff (D : LocalCoulombSystem) (k : ℕ)
    (x : LocalWeakCarrier k) :
    x ∈ localWeakSystemSubmodule D k ↔
      ∀ r out (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
        tsupport test ⊆ D.testDomain →
        (∫ z, coupledLowerSource D.lower (localWeakForcing k x) (localWeakValues k x)
          r out z*test z) =
        -(∑ p : Fin 4 × Fin 4, ∫ z,
          actualCoulombLocalFlux D.principal (fun j => localWeakValues k x j out) r p z *
            fderiv ℝ test z (actualCoulombFluxDirections p)) := by
  constructor
  · intro hx r out test ht hc hsub
    let psi : LocalCoulombTest D.testDomain := ⟨test,ht,hc,hsub⟩
    change localWeakConstraints D k x = 0 at hx
    have h := congrArg (fun q => q r out psi) hx
    change localWeakConstraint D k r out psi x = 0 at h
    rw [localWeakConstraint_apply] at h
    change (∫ z, coupledLowerSource D.lower (localWeakForcing k x) (localWeakValues k x)
      r out z*test z) +
      (∑ p : Fin 4 × Fin 4, ∫ z,
        actualCoulombLocalFlux D.principal (fun j => localWeakValues k x j out) r p z *
          fderiv ℝ test z (actualCoulombFluxDirections p)) = 0 at h
    linarith
  · intro h
    change localWeakConstraints D k x = 0
    funext r out psi
    change localWeakConstraint D k r out psi x = 0
    rw [localWeakConstraint_apply]
    have he := h r out psi.fn psi.smooth psi.compact psi.subset
    linarith

theorem localWeakSystem_weak_flux (D : LocalCoulombSystem) (k : ℕ)
    (x : LocalWeakSystemSpace D k) :
    ∀ r out (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ D.testDomain →
      (∫ z, coupledLowerSource D.lower (localWeakForcing k x.val) (localWeakValues k x.val)
        r out z*test z) =
      -(∑ p : Fin 4 × Fin 4, ∫ z,
        actualCoulombLocalFlux D.principal (fun j => localWeakValues k x.val j out) r p z *
          fderiv ℝ test z (actualCoulombFluxDirections p)) :=
  (localWeakSystem_mem_iff D k x.val).mp x.property

theorem localWeakSystem_norm_le_parts (D : LocalCoulombSystem) (k : ℕ)
    (x : LocalWeakSystemSpace D k) :
    ‖x‖ ≤ ‖x.val.1‖ + ‖localWeakForcingL2Rows k x.val‖ +
      ‖localWeakForcingSobolevRows k x.val‖ := by
  let g := localWeakForcingL2Rows k x.val
  let G := localWeakForcingSobolevRows k x.val
  have hF : ‖x.val.2‖ ≤ ‖g‖+‖G‖ := by
    apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    intro r
    apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    intro out
    have h := LocalRealSobolevForcingSpace.norm_le_parts k (x.val.2 r out)
    change ‖x.val.2 r out‖ ≤ ‖g r out‖+‖G r out‖ at h
    exact h.trans (add_le_add
      ((norm_le_pi_norm (g r) out).trans (norm_le_pi_norm g r))
      ((norm_le_pi_norm (G r) out).trans (norm_le_pi_norm G r)))
  change max ‖x.val.1‖ ‖x.val.2‖ ≤ ‖x.val.1‖+‖g‖+‖G‖
  apply max_le
  · linarith [norm_nonneg g,norm_nonneg G]
  · linarith [norm_nonneg x.val.1]

private def localRealCutoffMap (psi : Model 4 → ℝ)
    (hpsi : Continuous psi) (hc : HasCompactSupport psi) : LocalRealL2 →L[ℝ] LocalRealL2 :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ 2 2)
    ((hpsi.memLp_top_of_hasCompactSupport hc volume).toLp psi)

private theorem localRealCutoffMap_ae (psi : Model 4 → ℝ)
    (hpsi : Continuous psi) (hc : HasCompactSupport psi) (v : LocalRealL2) :
    (localRealCutoffMap psi hpsi hc v : Model 4 → ℝ) =ᵐ[volume]
      (fun z => psi z*v z) := by
  let hp := hpsi.memLp_top_of_hasCompactSupport hc volume
  change ((ContinuousLinearMap.mul ℝ ℝ).holder 2 (hp.toLp psi) v : Model 4 → ℝ) =ᵐ[volume] _
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hp.toLp psi) v,
    hp.coeFn_toLp] with z hz hpz
  simpa only [ContinuousLinearMap.mul_apply',hpz] using hz

def localWeakSystemCutoffRowMap (D : LocalCoulombSystem) (k : ℕ)
    (j : Fin 4) (out : Fin coefficientDimension)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hc : HasCompactSupport psi) :
    LocalWeakSystemSpace D k →L[ℝ] Lp ℂ 2 (volume : Measure (Model 4)) :=
  LocalRealSobolevForcingSpace.realL2ComplexMap.comp
    ((localRealCutoffMap psi hpsi.continuous hc).comp
      ((localWeakValueRowMap k j out).comp (localWeakSystemSubmodule D k).subtypeL))

theorem localWeakSystemCutoffRowMap_ae (D : LocalCoulombSystem) (k : ℕ)
    (j : Fin 4) (out : Fin coefficientDimension)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hc : HasCompactSupport psi)
    (x : LocalWeakSystemSpace D k) :
    (localWeakSystemCutoffRowMap D k j out psi hpsi hc x : Model 4 → ℂ) =ᵐ[volume]
      (fun z => ((psi z*localWeakValues k x.val j out z : ℝ) : ℂ)) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL
    (localRealCutoffMap psi hpsi.continuous hc (x.val.1 j out)),
    localRealCutoffMap_ae psi hpsi.continuous hc (x.val.1 j out)] with z hC hR
  exact hC.trans (congrArg (fun t : ℝ => (t : ℂ)) hR)

private theorem localWeakSystem_bounded_map_of_local_gain
    (D : LocalCoulombSystem) (k : ℕ) (Q : Set (Model 4))
    (hgain : ∀ x : LocalWeakSystemSpace D k, ∀ j out,
      nativeLocalFourierSobolev Q (localWeakValues k x.val j out) ((k : ℝ)+1))
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hc : HasCompactSupport psi)
    (hsub : tsupport psi ⊆ Q) :
    ∃ R : LocalWeakSystemSpace D k →L[ℝ]
        (Fin 4 → Fin coefficientDimension → H^{(k : ℝ)+1}(Model 4,ℂ)),
      (∀ x j out, (R x j out).toDistr =
        (localWeakSystemCutoffRowMap D k j out psi hpsi hc x : 𝓢'(Model 4,ℂ))) ∧
      ∀ x, ‖R x‖ ≤ ‖R‖ * (‖x.val.1‖ + ‖localWeakForcingL2Rows k x.val‖ +
        ‖localWeakForcingSobolevRows k x.val‖) := by
  have hex (j : Fin 4) (out : Fin coefficientDimension) :
      ∃ R : LocalWeakSystemSpace D k →L[ℝ] H^{(k : ℝ)+1}(Model 4,ℂ),
        (∀ x, (R x).toDistr =
          (localWeakSystemCutoffRowMap D k j out psi hpsi hc x : 𝓢'(Model 4,ℂ))) ∧
        ∀ x, ‖R x‖ ≤ ‖R‖*‖x‖ :=
    @exists_sameCutoffFiniteSobolevMap (LocalWeakSystemSpace D k)
      (localWeakSystem_normedAddCommGroup D k) (localWeakSystem_normedSpace D k)
      (localWeakSystem_complete D k) k
      (fun x => localWeakValues k x.val j out) Q (fun x => hgain x j out)
      psi hpsi hc hsub (localWeakSystemCutoffRowMap D k j out psi hpsi hc)
      (localWeakSystemCutoffRowMap_ae D k j out psi hpsi hc)
  choose R hR hbound using hex
  let A : LocalWeakSystemSpace D k →L[ℝ]
      (Fin 4 → Fin coefficientDimension → H^{(k : ℝ)+1}(Model 4,ℂ)) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun out => R j out
  refine ⟨A,?_,?_⟩
  · intro x j out
    exact hR j out x
  · intro x
    exact (A.le_opNorm x).trans (mul_le_mul_of_nonneg_left
      (localWeakSystem_norm_le_parts D k x) A.opNorm_nonneg)

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

variable {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

def actualReferenceNormalLocalSystem
    (s : Completion.Surface disk) (z0 : Model 4) (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    LocalCoulombSystem where
  domain := U
  domain_open := hU
  testDomain := U ∩ {z | ASDGeometry.normalProjection z ≠ 0}
  tests_subset := inter_subset_left
  principal := actualNormalCoulombCoefficient S s z0
  principal_smooth := fun r j d =>
    (actualNormalCoulombCoefficient_contDiffOn S hS s z0 r j d).mono hUc
  lower := actualReferencePairNormalCoupledLowerMatrix S hS hphi s z0
  lower_smooth := fun r out j input =>
    (actualReferencePairNormalCoupledLowerMatrix_contDiffOn S hS hphi s z0 r out j input).mono hUc

def actualReferenceOrdinaryLocalSystem
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q) : LocalCoulombSystem where
  domain := U
  domain_open := hU
  testDomain := U
  tests_subset := Subset.rfl
  principal := actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0
  principal_smooth := fun r j d =>
    (actualOrdinaryCoulombCoefficient_contDiffOn S.completion S.metricData.metric q z0 r j d).mono
      (fun z hz => (hUc hz).1)
  lower := actualReferencePairOrdinaryCoupledLowerMatrix S q z0
  lower_smooth := fun r out j input =>
    (actualReferencePairOrdinaryCoupledLowerMatrix_contDiffOn S hphi q z0 r out j input).mono hUc

/-- One fixed actual full normal system gives a local finite-row norm
bound. Q precedes all unknown/source rows; R precedes every argument.
Regularity is derived here, not left as a new analytic hypothesis. -/
theorem actualReferenceNormalLocalWeak_bounded_map
    (s : Completion.Surface disk) (z0 : Model 4) (k : ℕ)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hz0 : z0 ∈ U) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧ Q ⊆ U ∧
      ∀ (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hc : HasCompactSupport psi),
        tsupport psi ⊆ Q →
        ∃ R : LocalWeakSystemSpace
            (actualReferenceNormalLocalSystem S hS hphi s z0 U hU hUc) k →L[ℝ]
            (Fin 4 → Fin coefficientDimension → H^{(k : ℝ)+1}(Model 4,ℂ)),
          (∀ x j out, (R x j out).toDistr =
            (localWeakSystemCutoffRowMap
              (actualReferenceNormalLocalSystem S hS hphi s z0 U hU hUc)
              k j out psi hpsi hc x : 𝓢'(Model 4,ℂ))) ∧
          ∀ x, ‖R x‖ ≤ ‖R‖ * (‖x.val.1‖ + ‖localWeakForcingL2Rows k x.val‖ +
            ‖localWeakForcingSobolevRows k x.val‖) := by
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ :=
    actualNormalCoulomb_local_coupled_lower_gain S hS s z0 k U hU hUc hz0
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro psi hpsi hc hsub
  let D := actualReferenceNormalLocalSystem S hS hphi s z0 U hU hUc
  apply localWeakSystem_bounded_map_of_local_gain D k Q ?_ psi hpsi hc hsub
  intro x
  apply hgain D.lower (localWeakForcing k x.val) (localWeakValues k x.val)
    D.lower_smooth
    (fun r out => LocalRealSobolevForcingSpace.value_localFourier k (x.val.2 r out) U)
    (fun j out P _ _ => (Lp.memLp (x.val.1 j out)).mono_measure Measure.restrict_le_self)
  exact localWeakSystem_weak_flux D k x

/-- The same construction for the original ordinary system. Its compact
test domain is the original common chart, with no axis modification. -/
theorem actualReferenceOrdinaryLocalWeak_bounded_map
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4) (k : ℕ)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hz0 : z0 ∈ U) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧ Q ⊆ U ∧
      ∀ (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hc : HasCompactSupport psi),
        tsupport psi ⊆ Q →
        ∃ R : LocalWeakSystemSpace
            (actualReferenceOrdinaryLocalSystem S hphi q z0 U hU hUc) k →L[ℝ]
            (Fin 4 → Fin coefficientDimension → H^{(k : ℝ)+1}(Model 4,ℂ)),
          (∀ x j out, (R x j out).toDistr =
            (localWeakSystemCutoffRowMap
              (actualReferenceOrdinaryLocalSystem S hphi q z0 U hU hUc)
              k j out psi hpsi hc x : 𝓢'(Model 4,ℂ))) ∧
          ∀ x, ‖R x‖ ≤ ‖R‖ * (‖x.val.1‖ + ‖localWeakForcingL2Rows k x.val‖ +
            ‖localWeakForcingSobolevRows k x.val‖) := by
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actualOrdinaryCoulomb_local_coupled_lower_gain
    S.completion S.metricData.metric q z0 k U hU (fun z hz => (hUc hz).1) hz0
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro psi hpsi hc hsub
  let D := actualReferenceOrdinaryLocalSystem S hphi q z0 U hU hUc
  apply localWeakSystem_bounded_map_of_local_gain D k Q ?_ psi hpsi hc hsub
  intro x
  apply hgain D.lower (localWeakForcing k x.val) (localWeakValues k x.val)
    D.lower_smooth
    (fun r out => LocalRealSobolevForcingSpace.value_localFourier k (x.val.2 r out) U)
    (fun j out P _ _ => (Lp.memLp (x.val.1 j out)).mono_measure Measure.restrict_le_self)
  exact localWeakSystem_weak_flux D k x

#print axioms localRealL2_zeroExtension_norm
#print axioms localWeakSystem_complete
#print axioms localWeakSystem_mem_iff
#print axioms localWeakSystem_norm_le_parts
#print axioms localWeakSystemCutoffRowMap_ae
#print axioms actualReferenceNormalLocalWeak_bounded_map
#print axioms actualReferenceOrdinaryLocalWeak_bounded_map
end KnotHolonomy.ContractRevision20261030.ActualLocalCoulombWeakSystem
end
