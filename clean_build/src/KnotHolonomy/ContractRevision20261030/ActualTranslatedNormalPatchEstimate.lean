import KnotHolonomy.ContractRevision20261030.ActualBaselineFixedLocalPatches
import KnotHolonomy.ContractRevision20261030.ActualTranslatedReferencePairLogRows
import KnotHolonomy.ContractRevision20261030.ActualTranslatedTargetForcingEnergy

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: no elaboration, native build, or axiom execution.

Admit the SAME translated low pair and genuine target forcing to the
already fixed normal local weak-system carrier. The value is the literal
indicator-P zero extension; the forcing witness is the SAME chi-cutoff
witness supplied by the restricted target-energy theorem. Its Bessel
component is retained, including its norm, through actual admission.

The independent real L2 forcing slot is bounded using that same theorem
at order zero and the exact H0/L2 norm identity, not by adding an unknown
high-regularity hypothesis or proving a general Sobolev embedding.
The three localized carrier components are controlled by the SAME
translated outer-patch physical energies. The operator norm of the
already fixed readout then precedes every translation, pair and target.

No ordinary translated equation, global energy sum, finite global jet,
high-core admission, or original index conclusion is claimed here.
Imported SOURCE_ONLY modules retain their separate validation status.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace SchwartzMap

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedNormalPatchEstimate
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev ASDDomains
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeCovariantCalculus NativeFourierRegularity NativeEndPhysicalInverse
open NativeEndReferenceCalculus
open NativeTranslatedCoverPatch NativeTranslatedNormalMeasure
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.SobolevOrderRestrictionLinearMap
open KnotHolonomy.ContractRevision20261029
open ActualNormalJetGraphEstimate ActualNormalCoulombCoefficients ActualNormalFrozenScalarUnits
open ActualOffAxisCoulombLocalGain
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualCanonicalH0PhysicalReadout ActualTranslatedCanonicalH0Tests
open ActualTranslatedCanonicalRestrictedEnergy ActualTranslatedReferencePairNormalWeak
open ActualTranslatedReferencePairLogRows ActualReferencePairCoupledLowerMatrix
open ActualCoulombCoupledLowerGain LocalRealSobolevForcingSpace ActualLocalCoulombWeakSystem
open ActualBaselineFixedLocalPatches ActualTranslatedRestrictedBesselEnergy
open ActualTranslatedTargetForcingEnergy

private theorem realL2ComplexMap_norm (g : Lp ℝ 2 (volume : Measure (Model 4))) :
    ‖realL2ComplexMap g‖ = ‖g‖ := by
  simp only [Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.memLp _).aestronglyMeasurable
    (Lp.memLp g).aestronglyMeasurable
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL g] with z hz
  change ‖(Complex.ofRealCLM.compLpL 2 volume g : Model 4 → ℂ) z‖ = ‖g z‖
  rw [hz]
  simp

/-- Only order zero is used to control the separate real forcing slot.
This is equality of the actual same-distribution norms. -/
theorem localRealSobolevForcing_zero_norm (a : LocalRealSobolevForcingSpace 0) :
    ‖valueMap 0 a‖ = ‖sobolevMap 0 a‖ := by
  let g := valueMap 0 a
  let b : H^{((0 : ℕ) : ℝ)}(Model 4,ℂ) := sobolevMap 0 a
  have he : b = BesselPotentialSpace.ofLp ((0 : ℕ) : ℝ) (realL2ComplexMap g) := by
    apply BesselPotentialSpace.ext
    have hd := sameDistribution 0 a
    change b.toDistr = nativeRealL2Distribution g (Lp.memLp g) at hd
    rw [hd,BesselPotentialSpace.toDistr_ofLp]
    simp only [Nat.cast_zero,neg_zero,besselPotential_zero,ContinuousLinearMap.id_apply]
    exact (realL2DistributionMap_apply g).symm
  calc
    ‖valueMap 0 a‖ = ‖realL2ComplexMap g‖ := (realL2ComplexMap_norm g).symm
    _ = ‖BesselPotentialSpace.ofLp ((0 : ℕ) : ℝ) (realL2ComplexMap g)‖ := rfl
    _ = ‖sobolevMap 0 a‖ := congrArg norm he.symm

private theorem component_enorm_sq_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] (f : ι → E) (i : ι) :
    ‖f i‖ₑ ^ (2 : ℕ) ≤ ‖f‖ₑ ^ (2 : ℕ) := by
  apply pow_le_pow_left₀ bot_le _ 2
  simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (norm_le_pi_norm f i)

private theorem pi_enorm_sq_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] (f : ι → E) (B : ℝ≥0∞)
    (h : ∀ i, ‖f i‖ₑ ^ (2 : ℕ) ≤ B) : ‖f‖ₑ ^ (2 : ℕ) ≤ B := by
  classical
  rcases isEmpty_or_nonempty ι with hi | hi
  · letI := hi
    have he : f = 0 := Subsingleton.elim _ _
    rw [he,enorm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact bot_le
  · letI := hi
    obtain ⟨i,hi⟩ := (IsGreatest.pi_norm f).1
    simpa only [← ofReal_norm,hi] using h i

private theorem product_enorm_sq_le {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (a : E) (b : F) (B : ℝ≥0∞)
    (ha : ‖a‖ₑ ^ (2 : ℕ) ≤ B) (hb : ‖b‖ₑ ^ (2 : ℕ) ≤ B) :
    ‖(a,b)‖ₑ ^ (2 : ℕ) ≤ B := by
  rcases le_total ‖a‖ ‖b‖ with h | h
  · simpa only [← ofReal_norm,Prod.norm_def,max_eq_right h] using hb
  · simpa only [← ofReal_norm,Prod.norm_def,max_eq_left h] using ha

/-- The inherited closed-product norm is used literally. Its real L2
and Bessel components are separately controlled before applying R. -/
private theorem localWeakCarrier_enorm_sq_le (D : LocalCoulombSystem) (k : ℕ)
    (a : LocalWeakSystemSpace D k) (B : ℝ≥0∞)
    (hv : ‖a.val.1‖ₑ ^ (2 : ℕ) ≤ B)
    (hg : ‖localWeakForcingL2Rows k a.val‖ₑ ^ (2 : ℕ) ≤ B)
    (hH : ‖localWeakForcingSobolevRows k a.val‖ₑ ^ (2 : ℕ) ≤ B) :
    ‖a‖ₑ ^ (2 : ℕ) ≤ B := by
  have hforcing : ‖a.val.2‖ₑ ^ (2 : ℕ) ≤ B := by
    apply pi_enorm_sq_le _ B
    intro r
    apply pi_enorm_sq_le _ B
    intro out
    change ‖(valueMap k (a.val.2 r out),sobolevMap k (a.val.2 r out))‖ₑ ^ (2 : ℕ) ≤ B
    exact product_enorm_sq_le _ _ B
      (((component_enorm_sq_le (localWeakForcingL2Rows k a.val r) out).trans
        (component_enorm_sq_le (localWeakForcingL2Rows k a.val) r)).trans hg)
      (((component_enorm_sq_le (localWeakForcingSobolevRows k a.val r) out).trans
        (component_enorm_sq_le (localWeakForcingSobolevRows k a.val) r)).trans hH)
  change ‖(a.val.1,a.val.2)‖ₑ ^ (2 : ℕ) ≤ B
  exact product_enorm_sq_le _ _ B hv hforcing

/-- Retain a specified forcing witness through localization. The private
constructor is used below only with the actual translated weak equation.
It adds no analytic assumption to the final actual theorem. -/
private theorem exists_localWeakElement_with_forcing
    (D : LocalCoulombSystem) (ell : ℕ) (P : Set (Model 4)) (hUP : D.domain ⊆ P)
    (chi : Model 4 → ℝ) (hchiOne : ∀ z ∈ D.domain, chi z = 1)
    (f g : Fin 4 → Fin coefficientDimension → Model 4 → ℝ)
    (hf : ∀ j out, MemLp (P.indicator (f j out)) 2 volume)
    (b : LocalForcingRows ell)
    (hb : ∀ r out, (valueMap ell (b r out) : Model 4 → ℝ) =ᵐ[volume]
      (fun z => chi z*g r out z))
    (hweak : ∀ r out (test : Model 4 → ℝ), ContDiff ℝ ∞ test →
      HasCompactSupport test → tsupport test ⊆ D.testDomain →
        (∫ z, coupledLowerSource D.lower g f r out z*test z) =
          -(∑ p : Fin 4 × Fin 4, ∫ z,
            actualCoulombLocalFlux D.principal (fun j => f j out) r p z *
              fderiv ℝ test z (actualCoulombFluxDirections p))) :
    ∃ a : LocalWeakSystemSpace D ell, a.val.2 = b ∧
      ∀ j out, localWeakValues ell a.val j out =ᵐ[volume] P.indicator (f j out) := by
  let a0 : LocalWeakCarrier ell :=
    (fun j out => (hf j out).toLp (P.indicator (f j out)),b)
  have hv (j out) : localWeakValues ell a0 j out =ᵐ[volume] P.indicator (f j out) :=
    (hf j out).coeFn_toLp
  have hvAll : ∀ᵐ z ∂volume, ∀ j out,
      localWeakValues ell a0 j out z = P.indicator (f j out) z :=
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (hv j))
  have hm : a0 ∈ localWeakSystemSubmodule D ell := by
    apply (localWeakSystem_mem_iff D ell a0).mpr
    intro r out test ht hc hsub
    have hsource :
        (∫ z, coupledLowerSource D.lower (localWeakForcing ell a0)
          (localWeakValues ell a0) r out z*test z) =
        ∫ z, coupledLowerSource D.lower g f r out z*test z := by
      apply integral_congr_ae
      filter_upwards [hvAll,hb r out] with z hzv hzF
      by_cases hzT : z ∈ tsupport test
      · have hzU := D.tests_subset (hsub hzT)
        have hzP := hUP hzU
        have hzchi := hchiOne z hzU
        change valueMap ell (b r out) z = chi z*g r out z at hzF
        simp only [coupledLowerSource,localWeakForcing,a0,hzF,hzchi,one_mul]
        congr 1
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [hzv i.1 i.2,Set.indicator_of_mem hzP]
      · simp only [image_eq_zero_of_notMem_tsupport hzT,mul_zero]
    have hprincipal (p : Fin 4 × Fin 4) :
        (∫ z, actualCoulombLocalFlux D.principal
          (fun j => localWeakValues ell a0 j out) r p z *
            fderiv ℝ test z (actualCoulombFluxDirections p)) =
        ∫ z, actualCoulombLocalFlux D.principal (fun j => f j out) r p z *
          fderiv ℝ test z (actualCoulombFluxDirections p) := by
      apply integral_congr_ae
      filter_upwards [hvAll] with z hzv
      by_cases hzT : z ∈ tsupport test
      · have hzP := hUP (D.tests_subset (hsub hzT))
        simp only [actualCoulombLocalFlux,hzv p.1 out,Set.indicator_of_mem hzP]
      · simp only [fderiv_of_notMem_tsupport ℝ hzT,ContinuousLinearMap.zero_apply,mul_zero]
    rw [hsource,hweak r out test ht hc hsub]
    congr 1
    exact Finset.sum_congr rfl (fun p _ => (hprincipal p).symm)
  exact ⟨⟨a0,hm⟩,rfl,hv⟩

private theorem localizedCutoffRowMap_same
    (D : LocalCoulombSystem) (ell : ℕ) (a : LocalWeakSystemSpace D ell)
    (P : Set (Model 4)) (f : Fin 4 → Fin coefficientDimension → Model 4 → ℝ)
    (hv : ∀ j out, localWeakValues ell a.val j out =ᵐ[volume] P.indicator (f j out))
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hc : HasCompactSupport psi)
    (hpsiP : tsupport psi ⊆ P) (j : Fin 4) (out : Fin coefficientDimension)
    (hf : MemLp (fun z => psi z*f j out z) 2 volume) :
    (localWeakSystemCutoffRowMap D ell j out psi hpsi hc a : 𝓢'(Model 4,ℂ)) =
      nativeRealL2Distribution (fun z => psi z*f j out z) hf := by
  have he : (localWeakSystemCutoffRowMap D ell j out psi hpsi hc a : Model 4 → ℂ) =ᵐ[volume]
      (fun z => ((psi z*f j out z : ℝ) : ℂ)) := by
    filter_upwards [localWeakSystemCutoffRowMap_ae D ell j out psi hpsi hc a,
      hv j out] with z hz hzv
    by_cases hzP : z ∈ P
    · simpa only [hzv,Set.indicator_of_mem hzP] using hz
    · have hzpsi : z ∉ tsupport psi := fun h => hzP (hpsiP h)
      simpa only [image_eq_zero_of_notMem_tsupport hzpsi,zero_mul] using hz
  have heL : localWeakSystemCutoffRowMap D ell j out psi hpsi hc a =
      hf.ofReal.toLp (fun z => ((psi z*f j out z : ℝ) : ℂ)) :=
    Lp.ext (he.trans hf.ofReal.coeFn_toLp.symm)
  exact congrArg (fun w : Lp ℂ 2 (volume : Measure (Model 4)) =>
    (w : 𝓢'(Model 4,ℂ))) heL

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

private theorem actualTargetZeroJetEnergy_le
    (ell : ℕ) (hell : ell ≤ S.order-1) (y : actualGraphTarget S)
    (q : ASDGeometry.Complement S.completion) :
    actualTranslatedHighTargetJetEnergy S 0 (Nat.zero_le _) y q ≤
      actualTranslatedHighTargetJetEnergy S ell hell y q := by
  have h (p : ℕ) (v : OriginalTensorSobolevModule S p (S.order-1)) :
      actualOriginalFiniteJetEnergy S p 0
        (sobolevOrderRestrictionLinearMap S p 0 (S.order-1) (Nat.zero_le _) v) q ≤
      actualOriginalFiniteJetEnergy S p ell
        (sobolevOrderRestrictionLinearMap S p ell (S.order-1) hell v) q := by
    have he : (sobolevOrderRestrictionLinearMap S p 0 (S.order-1) (Nat.zero_le _) v).val 0 =
        (sobolevOrderRestrictionLinearMap S p ell (S.order-1) hell v).val 0 := rfl
    change (∑ j : Fin 1,
      ‖(sobolevOrderRestrictionLinearMap S p 0 (S.order-1) (Nat.zero_le _) v).val j q‖ₑ ^ (2 : ℕ)) ≤
        ∑ j : Fin (ell+1),
          ‖(sobolevOrderRestrictionLinearMap S p ell (S.order-1) hell v).val j q‖ₑ ^ (2 : ℕ)
    rw [Fin.sum_univ_one,he]
    exact (Finset.single_le_sum (f := fun j : Fin (ell+1) =>
          ‖(sobolevOrderRestrictionLinearMap S p ell (S.order-1) hell v).val j q‖ₑ ^ (2 : ℕ))
        (fun _ _ => bot_le)
        (Finset.mem_univ (0 : Fin (ell+1))) :
        ‖(sobolevOrderRestrictionLinearMap S p ell (S.order-1) hell v).val 0 q‖ₑ ^ (2 : ℕ) ≤
          ∑ j : Fin (ell+1),
            ‖(sobolevOrderRestrictionLinearMap S p ell (S.order-1) hell v).val j q‖ₑ ^ (2 : ℕ))
  exact add_le_add (h 0 (actualTargetScalarPart S y)) (h 2 (actualTargetTwoPart S y))

section Forcing
variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (z0 : Model 4)
  (Q : Set (Model 4)) (hQ : IsCompact Q)
  (hsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
  (U : Set (Model 4)) (hU : IsOpen U) (hUQ : U ⊆ Q)

include hS hQ hsub hend ht hU hUQ in
/-- The same H^ell witness also has its separate real L2 slot bounded.
The order-zero call uses the same chi and genuine physical forcing; its
zero-jet energy is contained in the original ell-jet density. -/
theorem actualTranslatedHighTarget_cutoff_forcing_full_norm_uniform
    (ell : ℕ) (hell : ell ≤ S.order-1) (chi : ActualNormalCompactTest U) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c) (y : actualGraphTarget S),
      ∃ b : LocalForcingRows ell,
        (∀ r out, (valueMap ell (b r out) : Model 4 → ℝ) =ᵐ[volume]
          fun z => chi.fn z*actualTranslatedHighTargetNormalForcing
            S hS side anchor q0 s z0 c hc y r out z) ∧
        (‖fun r out => valueMap ell (b r out)‖ₑ ^ (2 : ℕ) ≤
          C*∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q0 s ''
            nativeTranslatedCoverPatchSource S q0 s Q,
            actualTranslatedHighTargetJetEnergy S ell hell y q ∂S.measure) ∧
        (‖fun r out => sobolevMap ell (b r out)‖ₑ ^ (2 : ℕ) ≤
          C*∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q0 s ''
            nativeTranslatedCoverPatchSource S q0 s Q,
            actualTranslatedHighTargetJetEnergy S ell hell y q ∂S.measure) := by
  obtain ⟨CH,hCH,hH⟩ := actualTranslatedHighTarget_cutoff_forcing_restricted_energy_uniform
    S hS side anchor q0 s z0 Q hQ hsub hend ht U hU hUQ ell hell chi
  obtain ⟨C0,hC0,h0⟩ := actualTranslatedHighTarget_cutoff_forcing_restricted_energy_uniform
    S hS side anchor q0 s z0 Q hQ hsub hend ht U hU hUQ 0 (Nat.zero_le _) chi
  refine ⟨CH+C0,ENNReal.add_lt_top.mpr ⟨hCH,hC0⟩,?_⟩
  intro c hc y
  obtain ⟨b,hb,hbH⟩ := hH c hc y
  obtain ⟨b0,hb0,hb0H⟩ := h0 c hc y
  let V := nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q0 s ''
    nativeTranslatedCoverPatchSource S q0 s Q
  let E := ∫⁻ q in V, actualTranslatedHighTargetJetEnergy S ell hell y q ∂S.measure
  have hE0 : (∫⁻ q in V, actualTranslatedHighTargetJetEnergy S 0 (Nat.zero_le _) y q ∂S.measure) ≤ E :=
    lintegral_mono (actualTargetZeroJetEnergy_le S ell hell y)
  have hsame (r out) : valueMap ell (b r out) = valueMap 0 (b0 r out) :=
    Lp.ext ((hb r out).trans (hb0 r out).symm)
  have hLp : ‖fun r out => valueMap ell (b r out)‖ₑ ^ (2 : ℕ) ≤
      ‖fun r out => sobolevMap 0 (b0 r out)‖ₑ ^ (2 : ℕ) := by
    apply pi_enorm_sq_le _ _
    intro r
    apply pi_enorm_sq_le _ _
    intro out
    have hn : ‖valueMap ell (b r out)‖ = ‖sobolevMap 0 (b0 r out)‖ := by
      rw [hsame r out,localRealSobolevForcing_zero_norm]
    simpa only [← ofReal_norm,hn] using
      (component_enorm_sq_le (fun out => sobolevMap 0 (b0 r out)) out).trans
        (component_enorm_sq_le (fun r out => sobolevMap 0 (b0 r out)) r)
  refine ⟨b,hb,?_,?_⟩
  · calc
      _ ≤ ‖fun r out => sobolevMap 0 (b0 r out)‖ₑ ^ (2 : ℕ) := hLp
      _ ≤ C0*(∫⁻ q in V, actualTranslatedHighTargetJetEnergy S 0 (Nat.zero_le _) y q ∂S.measure) := hb0H
      _ ≤ C0*E := mul_le_mul le_rfl hE0 bot_le bot_le
      _ ≤ (CH+C0)*E := mul_le_mul (le_add_of_nonneg_left bot_le) le_rfl bot_le bot_le
  · exact hbH.trans (mul_le_mul (le_add_of_nonneg_right bot_le) le_rfl bot_le bot_le)

end Forcing

variable {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

/-- This abbreviation is the exact system already used by the packet's
readout. It changes neither its test domain nor any actual coefficient. -/
abbrev actualNormalPacketWeakSystem (side : Bool) (ell : ℕ)
    (p : ActualNormalBaselinePatch S hS hphi side ell) : LocalCoulombSystem :=
  actualReferenceNormalLocalSystem S hS hphi p.surface p.center
    (interior p.cutoffs.valueCompact) isOpen_interior
    (p.cutoffs.valueDomain_subset.trans inter_subset_left)

/-- The same physical translated outer patch used in both restricted
energy suppliers. No unrelated chart or global energy is substituted. -/
def actualNormalPacketTranslatedPhysicalPatch (side : Bool)
    (anchor : endSource (G := S.completion) side) (q0 : ASDGeometry.Complement S.completion)
    (ell : ℕ) (p : ActualNormalBaselinePatch S hS hphi side ell) (c : ℝ) (hc : 0 ≤ c) :
    Set (ASDGeometry.Complement S.completion) :=
  nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q0 p.surface ''
    nativeTranslatedCoverPatchSource S q0 p.surface p.cutoffs.outer

/-- Actual same-pair admission followed by the SAME fixed packet R.
The fixed finite constant precedes c,D0,x,y. Both right-hand energies
are restricted to the literal translated outer patch, including the
original rank-zero/rank-two genuine target jets through ell. -/
theorem actualTranslatedNormalPacket_localized_bound
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q0 : ASDGeometry.Complement S.completion) (ell : ℕ) (hell : ell ≤ S.order-1)
    (p : ActualNormalBaselinePatch S hS hphi side ell) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
      actualGraphRealizes S (fun _ => 0) D0 →
      ∀ (x : actualReferencePairSpace S D0) (y : actualGraphTarget S),
        actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
        ∃ a : LocalWeakSystemSpace (actualNormalPacketWeakSystem S hS hphi side ell p) ell,
          (∀ j out, localWeakValues ell a.val j out =ᵐ[volume]
            p.cutoffs.valueCompact.indicator
              (actualTranslatedReferencePairNormalValue S hS side anchor q0 p.surface p.center
                c hc D0 x j out)) ∧
          (∀ r out, localWeakForcing ell a.val r out =ᵐ[volume]
            fun z => p.cutoffs.chi.fn z*actualTranslatedHighTargetNormalForcing
              S hS side anchor q0 p.surface p.center c hc y r out z) ∧
          (∀ j out, ∃ hf : MemLp
              (fun z => p.cutoffs.psi.fn z*actualTranslatedReferencePairNormalValue
                S hS side anchor q0 p.surface p.center c hc D0 x j out z) 2 volume,
            (p.readout a j out).toDistr = nativeRealL2Distribution
              (fun z => p.cutoffs.psi.fn z*actualTranslatedReferencePairNormalValue
                S hS side anchor q0 p.surface p.center c hc D0 x j out z) hf) ∧
          ‖p.readout a‖ₑ ^ (2 : ℕ) ≤ C *
            ((∫⁻ q in actualNormalPacketTranslatedPhysicalPatch S hS hphi side anchor q0 ell p c hc,
                ‖(actualReferencePairValue S D0 x).val 0 q‖ₑ ^ (2 : ℕ) ∂S.measure) +
              ∫⁻ q in actualNormalPacketTranslatedPhysicalPatch S hS hphi side anchor q0 ell p c hc,
                actualTranslatedHighTargetJetEnergy S ell hell y q ∂S.measure) := by
  let Q := p.cutoffs.outer
  let P := p.cutoffs.valueCompact
  let U := interior P
  let V := interior Q
  let D := actualNormalPacketWeakSystem S hS hphi side ell p
  have hQSource : Q ⊆ ASDGeometry.uniformizingSource S.completion nu
      (S.atlas.charts p.surface).chart := p.cutoffs.outer_subset.trans inter_subset_left
  have hQEnd : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts p.surface).chart,
      z.val ∈ Q → (coverPoint nu (S.atlas.charts p.surface).chart z).val ∈
        actualEndOpen S.completion side := by
    intro z hz
    exact (p.cutoffs.outer_subset hz).2.1
  have hQTime : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts p.surface).chart,
      z.val ∈ Q → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts p.surface).chart z).val := by
    intro z hz
    exact (p.cutoffs.outer_subset hz).2.2.1
  have hPQ : P ⊆ Q := p.cutoffs.value_subset_outer.trans interior_subset
  have hUQ : U ⊆ Q := interior_subset.trans hPQ
  have hUSource : U ⊆ ASDGeometry.uniformizingSource S.completion nu
      (S.atlas.charts p.surface).chart := hUQ.trans hQSource
  have hVSource : V ⊆ ASDGeometry.uniformizingSource S.completion nu
      (S.atlas.charts p.surface).chart := interior_subset.trans hQSource
  obtain ⟨CX,hCX,hX⟩ := actualTranslatedReferencePairNormalValue_restricted_norm_uniform
    S hS side anchor q0 p.surface Q p.cutoffs.outer_compact hQSource hQEnd hQTime p.center
  obtain ⟨CF,hCF,hF⟩ := actualTranslatedHighTarget_cutoff_forcing_full_norm_uniform
    S hS side anchor q0 p.surface p.center Q p.cutoffs.outer_compact hQSource hQEnd hQTime
    V isOpen_interior interior_subset ell hell p.cutoffs.chi
  refine ⟨‖p.readout‖ₑ ^ (2 : ℕ)*(CX+CF),
    ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top)
      (ENNReal.add_lt_top.mpr ⟨hCX,hCF⟩),?_⟩
  intro c hc D0 hD0 x y hout
  let f := actualTranslatedReferencePairNormalValue S hS side anchor q0 p.surface p.center c hc D0 x
  let g := actualTranslatedHighTargetNormalForcing S hS side anchor q0 p.surface p.center c hc y
  obtain ⟨b,hb,hbL,hbH⟩ := hF c hc y
  have hf (j out) : MemLp (P.indicator (f j out)) 2 volume :=
    (memLp_indicator_iff_restrict p.cutoffs.value_compact.measurableSet).mpr
      (((hX c hc D0 x j out).1).mono_measure (Measure.restrict_mono hPQ le_rfl))
  have hPairTarget : actualTranslatedReferencePairNormalForcing S hS side anchor q0
      p.surface p.center c hc D0 x = g := by
    have h := actualTranslatedReferencePairNormalForcing_of_output
      S hS side anchor q0 p.surface p.center c hc D0 x y hout
    exact h.trans (by rfl)
  have hweak : ∀ r out (test : Model 4 → ℝ), ContDiff ℝ ∞ test →
      HasCompactSupport test → tsupport test ⊆ D.testDomain →
        (∫ z, coupledLowerSource D.lower g f r out z*test z) =
          -(∑ t : Fin 4 × Fin 4, ∫ z,
            actualCoulombLocalFlux D.principal (fun j => f j out) r t z *
              fderiv ℝ test z (actualCoulombFluxDirections t)) := by
    intro r out test hTest hcompact hsupport
    change (∫ z, coupledLowerSource
      (actualReferencePairNormalCoupledLowerMatrix S hS hphi p.surface p.center)
      g f r out z*test z) = _
    rw [← hPairTarget]
    exact actualTranslatedReferencePairNormal_coupled_weakFlux S hS hphi
      side anchor q0 p.surface p.center p.center_source U isOpen_interior hUSource
      (fun z hz => hQEnd z (hUQ hz)) (fun z hz => hQTime z (hUQ hz))
      c hc D0 hD0 x r out test hTest hcompact hsupport
  obtain ⟨a,haB,hav⟩ := exists_localWeakElement_with_forcing D ell P interior_subset
    p.cutoffs.chi.fn (fun z hz => p.cutoffs.chi_one z (interior_subset hz))
    f g hf b hb hweak
  have haF (r out) : localWeakForcing ell a.val r out =ᵐ[volume]
      (fun z => p.cutoffs.chi.fn z*g r out z) := by
    simpa only [localWeakForcing,haB] using hb r out
  let T := actualNormalPacketTranslatedPhysicalPatch S hS hphi side anchor q0 ell p c hc
  let EX := ∫⁻ q in T, ‖(actualReferencePairValue S D0 x).val 0 q‖ₑ ^ (2 : ℕ) ∂S.measure
  let EY := ∫⁻ q in T, actualTranslatedHighTargetJetEnergy S ell hell y q ∂S.measure
  have hvBound : ‖a.val.1‖ₑ ^ (2 : ℕ) ≤ CX*EX := by
    apply pi_enorm_sq_le _ _
    intro j
    apply pi_enorm_sq_le _ _
    intro out
    have he : ‖a.val.1 j out‖ₑ = eLpNorm (f j out) 2 (volume.restrict P) := by
      rw [Lp.enorm_def]
      change eLpNorm (localWeakValues ell a.val j out) 2 volume = _
      rw [eLpNorm_congr_ae (hav j out),
        eLpNorm_indicator_eq_eLpNorm_restrict p.cutoffs.value_compact.measurableSet]
    rw [he]
    exact (pow_le_pow_left₀ bot_le
      (eLpNorm_mono_measure _ (Measure.restrict_mono hPQ le_rfl)) 2).trans
        (hX c hc D0 x j out).2
  have hgBound : ‖localWeakForcingL2Rows ell a.val‖ₑ ^ (2 : ℕ) ≤ CF*EY := by
    change ‖fun r out => valueMap ell (a.val.2 r out)‖ₑ ^ (2 : ℕ) ≤ CF*EY
    rw [haB]
    exact hbL
  have hHBound : ‖localWeakForcingSobolevRows ell a.val‖ₑ ^ (2 : ℕ) ≤ CF*EY := by
    change ‖fun r out => sobolevMap ell (a.val.2 r out)‖ₑ ^ (2 : ℕ) ≤ CF*EY
    rw [haB]
    exact hbH
  let B := (CX+CF)*(EX+EY)
  have hXB : CX*EX ≤ B :=
    mul_le_mul (le_add_of_nonneg_right bot_le) (le_add_of_nonneg_right bot_le) bot_le bot_le
  have hYB : CF*EY ≤ B :=
    mul_le_mul (le_add_of_nonneg_left bot_le) (le_add_of_nonneg_left bot_le) bot_le bot_le
  have hcarrier : ‖a‖ₑ ^ (2 : ℕ) ≤ B := localWeakCarrier_enorm_sq_le D ell a B
    (hvBound.trans hXB) (hgBound.trans hYB) (hHBound.trans hYB)
  refine ⟨a,hav,haF,?_,?_⟩
  · intro j out
    have hfLocal := actualTranslatedReferencePairNormalValue_locallyL2 S hS
      side anchor q0 p.surface p.center V hVSource
      (fun z hz => hQEnd z (interior_subset hz))
      (fun z hz => hQTime z (interior_subset hz)) c hc D0 x j out
    have hpsiP : tsupport p.cutoffs.psi.fn ⊆ P :=
      p.cutoffs.psi.subset.trans (p.cutoffs.gain_subset.trans interior_subset)
    have hpsiV : tsupport p.cutoffs.psi.fn ⊆ V := hpsiP.trans p.cutoffs.value_subset_outer
    have hp := nativeLocalFourierSobolev_cutoff_memLp
      (nativeLocalFourierSobolev_order_zero V (f j out) hfLocal)
      p.cutoffs.psi.fn p.cutoffs.psi.smooth p.cutoffs.psi.compact hpsiV
    refine ⟨hp,?_⟩
    exact (p.readout_same a j out).trans (localizedCutoffRowMap_same D ell a P f hav
      p.cutoffs.psi.fn p.cutoffs.psi.smooth p.cutoffs.psi.compact hpsiP j out hp)
  · calc
      ‖p.readout a‖ₑ ^ (2 : ℕ) ≤ (‖p.readout‖ₑ*‖a‖ₑ) ^ (2 : ℕ) :=
        pow_le_pow_left₀ bot_le (p.readout.le_opENorm a) 2
      _ = ‖p.readout‖ₑ ^ (2 : ℕ)*‖a‖ₑ ^ (2 : ℕ) := mul_pow _ _ _
      _ ≤ ‖p.readout‖ₑ ^ (2 : ℕ)*B := mul_le_mul le_rfl hcarrier bot_le bot_le
      _ = _ := by dsimp only [B]; rw [mul_assoc]

#print axioms localRealSobolevForcing_zero_norm
#print axioms actualTranslatedHighTarget_cutoff_forcing_full_norm_uniform
#print axioms actualTranslatedNormalPacket_localized_bound
end KnotHolonomy.ContractRevision20261030.ActualTranslatedNormalPatchEstimate
end

