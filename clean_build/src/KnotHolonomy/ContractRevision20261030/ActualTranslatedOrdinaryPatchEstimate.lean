import KnotHolonomy.ContractRevision20261030.ActualBaselineFixedLocalPatches
import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryGenuineWeakFlux
import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryGenuineForcingEnergy
import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinarySmoothValueEnergy

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY. No elaboration, native build or recursive axiom inspection.

The SAME smooth physical representative of the actual pair value and the
SAME genuine target are admitted to the already fixed ordinary packet's
weak-system kernel. The actual coupled weak identity selects the original
scalar/SD core parts; their exact target classes feed the restricted
forcing estimate. The selected H^ell witness is kept in the carrier.

Only the value H0 energy and original genuine target finite-jet energy
are used on the literal translated outer Q image. C follows the fixed
side/anchor/packet/order and precedes every c,D0,x,y,T. The final weak
identity, LocalWeak admission and Sobolev norm bound are supplied in the
proof, not required as extra inputs. The assumed SAME smooth physical T
is exactly the representative furnished by the existing CanonicalSmooth
supplier; no finite global higher-jet norm is required here.

The narrow generic local-carrier proofs are the same necessary arguments
as the normal packet draft. Their reuse here is source provenance only;
neither that draft nor this file is promoted to native PASS.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace SchwartzMap

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryPatchEstimate
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.CovariantSobolev (SmoothTensor)
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev (LocallyL2 chartDomain)
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeCovariantCalculus NativeFourierRegularity NativeEndReferenceCalculus
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029
open ActualNormalJetGraphEstimate ActualOffAxisCoulombLocalGain
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualGenuineTargetRangeApproximation ActualReferencePairCoupledLowerMatrix
open ActualCoulombCoupledLowerGain LocalRealSobolevForcingSpace ActualLocalCoulombWeakSystem
open ActualBaselineFixedLocalPatches ActualTranslatedTargetForcingEnergy
open ActualTranslatedOrdinaryTensorReadout ActualRegularTranslatedOrdinaryLog ActualOrdinaryEndGeometry
open ActualTranslatedOrdinarySmoothWeak ActualTranslatedOrdinaryOutputRows
open ActualTranslatedOrdinaryGenuineWeakFlux ActualTranslatedOrdinaryGenuineForcingEnergy
open ActualTranslatedOrdinarySmoothValueEnergy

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
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle

variable {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

/-- Literal fixed system of the original ordinary packet. -/
abbrev actualOrdinaryPacketWeakSystem (side : Bool) (ell : ℕ)
    (p : ActualOrdinaryBaselinePatch S hphi side ell) : LocalCoulombSystem :=
  actualReferenceOrdinaryLocalSystem S hphi p.point (extChartAt (𝓡 4) p.point p.point)
    (interior p.cutoffs.valueCompact) isOpen_interior
    (p.cutoffs.valueDomain_subset.trans inter_subset_left)

/-- The same physical image used in both the value and forcing bounds. -/
def actualOrdinaryPacketTranslatedPhysicalPatch (side : Bool)
    (anchor : endSource (G := S.completion) side)
    (ell : ℕ) (p : ActualOrdinaryBaselinePatch S hphi side ell) (c : ℝ) (hc : 0 ≤ c) :
    Set (ASDGeometry.Complement S.completion) :=
  actualTranslatedOrdinaryBase S side anchor c hc p.point '' p.cutoffs.outer

include hS in
/-- Actual smooth pair/genuine target admission followed by the packet's
SAME readout. No extra weak flux, high jet, smooth target representative
or unrelated norm is passed in. The output distribution is exactly the
cutoff translated frozen value of the selected SAME physical tensor. -/
theorem actualTranslatedOrdinaryPacket_localized_bound
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (ell : ℕ) (hell : ell ≤ S.order-1)
    (p : ActualOrdinaryBaselinePatch S hphi side ell) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
      actualGraphRealizes S (fun _ => 0) D0 →
      ∀ (x : actualReferencePairSpace S D0) (y : actualGraphTarget S),
        y ∈ actualGenuineHighTargetCore S →
        actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
        ∀ (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T),
          PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T →
          ∃ a : LocalWeakSystemSpace (actualOrdinaryPacketWeakSystem S hphi side ell p) ell,
            (∀ j out, localWeakValues ell a.val j out =ᵐ[volume]
              p.cutoffs.valueCompact.indicator
                (actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc p.point
                  (extChartAt (𝓡 4) p.point p.point) T j out)) ∧
            (∀ j out, ∃ hf : MemLp
                (fun z => p.cutoffs.psi.fn z*actualTranslatedOrdinaryFrozenScalarValue
                  S side anchor c hc p.point (extChartAt (𝓡 4) p.point p.point) T j out z) 2 volume,
              (p.readout a j out).toDistr = nativeRealL2Distribution
                (fun z => p.cutoffs.psi.fn z*actualTranslatedOrdinaryFrozenScalarValue
                  S side anchor c hc p.point (extChartAt (𝓡 4) p.point p.point) T j out z) hf) ∧
            ‖p.readout a‖ₑ^(2 : ℕ) ≤ C *
              ((∫⁻ z in actualOrdinaryPacketTranslatedPhysicalPatch S hphi side anchor ell p c hc,
                  ‖(actualReferencePairValue S D0 x).val 0 z‖ₑ^(2 : ℕ) ∂S.measure) +
                ∫⁻ z in actualOrdinaryPacketTranslatedPhysicalPatch S hphi side anchor ell p c hc,
                  actualTranslatedHighTargetJetEnergy S ell hell y z ∂S.measure) := by
  trace "ordinary packet proof entered"
  let Q := p.cutoffs.outer
  let P := p.cutoffs.valueCompact
  let U := interior P
  let V := interior Q
  let z0 := extChartAt (𝓡 4) p.point p.point
  let D := actualOrdinaryPacketWeakSystem S hphi side ell p
  have hQChart : Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) p.point :=
    p.cutoffs.outer_subset.trans inter_subset_left
  have hQEnd : ∀ z ∈ Q, ((extChartAt (𝓡 4) p.point).symm z).val ∈
      actualEndOpen S.completion side := by
    intro z hz
    exact (p.cutoffs.outer_subset hz).2.1
  have hQTime : ∀ z ∈ Q, 1 < actualAttachedTime disk ((extChartAt (𝓡 4) p.point).symm z).val := by
    intro z hz
    exact (p.cutoffs.outer_subset hz).2.2.1
  have hPQ : P ⊆ Q := p.cutoffs.value_subset_outer.trans interior_subset
  have hUQ : U ⊆ Q := interior_subset.trans hPQ
  have hVChart : V ⊆ chartDomain AdjointModel (V := Fiber S.bundle) p.point :=
    interior_subset.trans hQChart
  have hz0 : z0 ∈ (extChartAt (𝓡 4) p.point).target :=
    (hQChart (hUQ p.cutoffs.center_value)).1
  trace "ordinary packet fixed geometry elaborated"
  obtain ⟨CX,hCX,hX⟩ := actualTranslatedOrdinaryFrozenValue_H0_restricted_energy
    S hS side anchor p.point z0 Q p.cutoffs.outer_compact hQChart hQEnd hQTime
  obtain ⟨CF,hCF,hF⟩ := actualTranslatedOrdinaryGenuine_cutoff_forcing_full_norm
    S hS side anchor p.point z0 Q p.cutoffs.outer_compact hQChart hQEnd hQTime
    V isOpen_interior interior_subset ell hell p.cutoffs.chi
  refine ⟨‖p.readout‖ₑ^(2 : ℕ)*(CX+CF),
    ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top)
      (ENNReal.add_lt_top.mpr ⟨hCX,hCF⟩),?_⟩
  trace "ordinary packet constants selected"
  intro c hc D0 hD0 x y hy hout T hT hphysical
  trace "ordinary packet original data introduced"
  obtain ⟨b0,b2,h0,h2,hSD,hcoreWeak⟩ :=
    actualReferencePairSmooth_genuine_translated_weakFlux S hS hphi side anchor p.point z0 hz0
      Q p.cutoffs.outer_compact hQChart hQEnd hQTime U isOpen_interior hUQ
      D0 hD0 x y hy hout T hT hphysical
  trace "ordinary packet genuine weak flux extracted"
  let f := actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc p.point z0 T
  let g := actualTranslatedOrdinaryScalarSourceRows S side anchor c hc p.point z0 b0.val.val b2.val.val
  trace "ordinary packet literal value and source functions defined"
  have hForcing := hF c hc y b0 b2 h0 h2
  trace "ordinary packet forcing supplier applied"
  let b : Fin 4 → Fin coefficientDimension → LocalRealSobolevForcingSpace ell := hForcing.choose
  have hb := hForcing.choose_spec.1
  have hbL := hForcing.choose_spec.2.1
  have hbH := hForcing.choose_spec.2.2
  trace "ordinary packet forcing carrier extracted"
  have hf (j out) : MemLp (P.indicator (f j out)) 2 volume :=
    (memLp_indicator_iff_restrict p.cutoffs.value_compact.measurableSet).mpr
      (((hX c hc (actualReferencePairValue S D0 x) T hT hphysical j out).1).mono_measure
        (Measure.restrict_mono hPQ le_rfl))
  trace "ordinary packet localized values L2 supplied"
  have hweak : ∀ r out (test : Model 4 → ℝ), ContDiff ℝ ∞ test →
      HasCompactSupport test → tsupport test ⊆ D.testDomain →
        (∫ z, coupledLowerSource D.lower g f r out z*test z) =
          -(∑ t : Fin 4 × Fin 4, ∫ z,
            actualCoulombLocalFlux D.principal (fun j => f j out) r t z *
              fderiv ℝ test z (actualCoulombFluxDirections t)) := by
    intro r out test hTest hcompact hsupport
    exact hcoreWeak c hc r out test hTest hcompact hsupport
  trace "ordinary packet literal weak flux typed"
  have hUP : D.domain ⊆ P := by
    change interior P ⊆ P
    exact interior_subset
  have hchiOne : ∀ z ∈ D.domain, p.cutoffs.chi.fn z = 1 := by
    intro z hz
    change z ∈ interior P at hz
    exact p.cutoffs.chi_one z (interior_subset hz)
  have hAdmission := exists_localWeakElement_with_forcing D ell P hUP
    p.cutoffs.chi.fn hchiOne f g hf b hb hweak
  trace "ordinary packet generic carrier admission applied"
  let a : LocalWeakSystemSpace D ell := hAdmission.choose
  have haB : a.val.2 = b := hAdmission.choose_spec.1
  have hav : ∀ j out, localWeakValues ell a.val j out =ᵐ[volume]
      P.indicator (f j out) := hAdmission.choose_spec.2
  trace "ordinary packet actual weak carrier admitted"
  let A := actualOrdinaryPacketTranslatedPhysicalPatch S hphi side anchor ell p c hc
  let EX := ∫⁻ z in A, ‖(actualReferencePairValue S D0 x).val 0 z‖ₑ^(2 : ℕ) ∂S.measure
  let EY := ∫⁻ z in A, actualTranslatedHighTargetJetEnergy S ell hell y z ∂S.measure
  have hvBound : ‖a.val.1‖ₑ^(2 : ℕ) ≤ CX*EX := by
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
        (hX c hc (actualReferencePairValue S D0 x) T hT hphysical j out).2
  have hgBound : ‖localWeakForcingL2Rows ell a.val‖ₑ^(2 : ℕ) ≤ CF*EY := by
    change ‖fun r out => valueMap ell (a.val.2 r out)‖ₑ^(2 : ℕ) ≤ CF*EY
    rw [haB]
    exact hbL
  have hHBound : ‖localWeakForcingSobolevRows ell a.val‖ₑ^(2 : ℕ) ≤ CF*EY := by
    change ‖fun r out => sobolevMap ell (a.val.2 r out)‖ₑ^(2 : ℕ) ≤ CF*EY
    rw [haB]
    exact hbH
  let B := (CX+CF)*(EX+EY)
  have hXB : CX*EX ≤ B :=
    mul_le_mul (le_add_of_nonneg_right bot_le) (le_add_of_nonneg_right bot_le) bot_le bot_le
  have hYB : CF*EY ≤ B :=
    mul_le_mul (le_add_of_nonneg_left bot_le) (le_add_of_nonneg_left bot_le) bot_le bot_le
  have hcarrier : ‖a‖ₑ^(2 : ℕ) ≤ B := localWeakCarrier_enorm_sq_le D ell a B
    (hvBound.trans hXB) (hgBound.trans hYB) (hHBound.trans hYB)
  trace "ordinary packet restricted carrier norm elaborated"
  refine ⟨a,hav,?_,?_⟩
  · intro j out
    have hfLocal : LocallyL2 V (f j out) := by
      intro K hK hKV
      exact nativeContinuousOn_compact_memLp K hK _
        ((actualTranslatedOrdinaryFrozenScalar_contDiffOn S side anchor c hc p.point z0 V hVChart
          (fun z hz => hQEnd z (interior_subset hz)) T hT j out).continuousOn.mono hKV)
    have hpsiP : tsupport p.cutoffs.psi.fn ⊆ P :=
      p.cutoffs.psi.subset.trans (p.cutoffs.gain_subset.trans interior_subset)
    have hpsiV : tsupport p.cutoffs.psi.fn ⊆ V := hpsiP.trans p.cutoffs.value_subset_outer
    have hp : MemLp (fun z => p.cutoffs.psi.fn z*f j out z) 2 volume :=
      nativeLocallyL2_compact_mul_memLp V _ p.cutoffs.psi.fn hfLocal
        (tsupport p.cutoffs.psi.fn) p.cutoffs.psi.compact hpsiV
        p.cutoffs.psi.smooth.continuous.continuousOn
        (fun z hz => image_eq_zero_of_notMem_tsupport hz)
    refine ⟨hp,?_⟩
    exact (p.readout_same a j out).trans (localizedCutoffRowMap_same D ell a P f hav
      p.cutoffs.psi.fn p.cutoffs.psi.smooth p.cutoffs.psi.compact hpsiP j out hp)
  · calc
      ‖p.readout a‖ₑ^(2 : ℕ) ≤ (‖p.readout‖ₑ*‖a‖ₑ)^(2 : ℕ) :=
        pow_le_pow_left₀ bot_le (p.readout.le_opENorm a) 2
      _ = ‖p.readout‖ₑ^(2 : ℕ)*‖a‖ₑ^(2 : ℕ) := mul_pow _ _ _
      _ ≤ ‖p.readout‖ₑ^(2 : ℕ)*B := mul_le_mul le_rfl hcarrier bot_le bot_le
      _ = _ := (mul_assoc (‖p.readout‖ₑ^(2 : ℕ)) (CX+CF) (EX+EY)).symm

#print axioms actualTranslatedOrdinaryPacket_localized_bound
end KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryPatchEstimate
end
