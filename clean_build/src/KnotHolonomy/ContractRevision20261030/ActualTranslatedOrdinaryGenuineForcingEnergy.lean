import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinarySmoothJetEnergy
import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryOutputRows
import KnotHolonomy.ContractRevision20261030.ActualTranslatedTargetForcingEnergy

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY. No Lean execution, native artifact or recursive axiom audit.

Only the original smooth genuine-target core witnesses are used. Their
complete scalar/rank-two target-class equalities identify every finite
physical jet in the right-hand energy with the SAME selected target y.
The fixed minus-scalar/SD2 row polynomial preserves the very Bessel
witnesses supplied by the restricted ordinary smooth-jet estimate.

The constant is selected after the fixed side/anchor/common chart,
outer compact Q, inner domain U, cutoff and finite order, but before
all shifts and all target/core data. The measure is S.measure and the
integration set is the literal actual translated Q image. No repeated
global norm, unknown pair high jet, arbitrary same-R input, or new final
contract input occurs. GenuineOutput supplies the core equalities to
the intended actual-pair consumer; this file does not assume an extra
self-dual representative or change the scalar-minus/SD2 factor.

The private finite-row and forcing-carrier algebra below is the needed
portion of the already kernel-checked ActualTranslatedTargetForcingEnergy,
with its index injection written in the exact ordinary-row form. Its
presence here does not constitute validation of this new source.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators ENNReal Matrix BesselPotentialSpace SchwartzMap

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryGenuineForcingEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev (chartDomain)
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFourierRegularity NativeMetricCoordinates NativeMetricTraceBasis
open PositiveWeightSupply NativeEndReferenceCalculus
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.SobolevOrderRestrictionLinearMap
open KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualBackgroundBracketInterior ActualOriginalLowerClosure
open ActualTranslatedOrdinaryTensorReadout ActualTranslatedOrdinaryOutputRows ActualOrdinaryEndGeometry
open ActualTranslatedOrdinarySmoothJetEnergy ActualTranslatedRestrictedBesselEnergy
open ActualTranslatedTargetForcingEnergy LocalRealSobolevForcingSpace

private abbrev ScalarArray (E : Type*) := (Fin 0 → Fin 4) → Fin coefficientDimension → E
private abbrev TwoArray (E : Type*) := (Fin 2 → Fin 4) → Fin coefficientDimension → E

/-- The only row polynomial used below. In the last three rows the
factor 2 is the original scalar/SD normalization. -/
private def fixedRows {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Matrix (Fin 4) (Fin 4) ℝ) (a : ScalarArray E) (b : TwoArray E)
    (r : Fin 4) (out : Fin coefficientDimension) : E :=
  Fin.cases (-a Fin.elim0 out)
    (fun k => ∑ i : Fin 4, ∑ j : Fin 4,
      (2 * (P i (ASDGeometry.pairFirst (Fin.castLE (by decide : 3 ≤ 6) k)) *
        P j (ASDGeometry.pairSecond (Fin.castLE (by decide : 3 ≤ 6) k)))) • b ![i,j] out) r

private def fixedRowsMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Matrix (Fin 4) (Fin 4) ℝ) :
    (ScalarArray E × TwoArray E) →L[ℝ] (Fin 4 → Fin coefficientDimension → E) :=
  ContinuousLinearMap.pi fun r => ContinuousLinearMap.pi fun out =>
    Fin.cases
      (-((ContinuousLinearMap.proj out).comp
        ((ContinuousLinearMap.proj Fin.elim0).comp
          (ContinuousLinearMap.fst ℝ (ScalarArray E) (TwoArray E)))))
      (fun k => ∑ i : Fin 4, ∑ j : Fin 4,
        (2 * (P i (ASDGeometry.pairFirst (Fin.castLE (by decide : 3 ≤ 6) k)) *
          P j (ASDGeometry.pairSecond (Fin.castLE (by decide : 3 ≤ 6) k)))) •
          ((ContinuousLinearMap.proj out).comp
            ((ContinuousLinearMap.proj ![i,j]).comp
              (ContinuousLinearMap.snd ℝ (ScalarArray E) (TwoArray E))))) r

private theorem fixedRowsMap_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Matrix (Fin 4) (Fin 4) ℝ) (a : ScalarArray E) (b : TwoArray E) :
    fixedRowsMap E P (a,b) = fixedRows P a b := by
  funext r out
  refine Fin.cases ?_ (fun k => ?_) r <;>
    simp [fixedRowsMap,fixedRows]

private theorem fixedRows_map {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (P : Matrix (Fin 4) (Fin 4) ℝ)
    (a : ScalarArray E) (b : TwoArray E) (r : Fin 4) (out : Fin coefficientDimension) :
    L (fixedRows P a b r out) =
      fixedRows P (fun i o => L (a i o)) (fun i o => L (b i o)) r out := by
  refine Fin.cases ?_ (fun k => ?_) r <;>
    simp only [fixedRows,Fin.cases_zero,Fin.cases_succ,map_neg,map_sum,map_smul]

private theorem fixedRows_mul (P : Matrix (Fin 4) (Fin 4) ℝ)
    (a : ScalarArray ℝ) (b : TwoArray ℝ) (t : ℝ)
    (r : Fin 4) (out : Fin coefficientDimension) :
    fixedRows P (fun i o => t*a i o) (fun i o => t*b i o) r out =
      t*fixedRows P a b r out := by
  refine Fin.cases ?_ (fun k => ?_) r
  · simp only [fixedRows,Fin.cases_zero]
    ring
  · simp only [fixedRows,Fin.cases_succ,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem product_enorm_sq_le {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] (a : E) (b : F) :
    ‖(a,b)‖ₑ ^ (2 : ℕ) ≤ ‖a‖ₑ ^ (2 : ℕ) + ‖b‖ₑ ^ (2 : ℕ) := by
  rcases le_total ‖a‖ ‖b‖ with h | h
  · have he : ‖(a,b)‖ₑ = ‖b‖ₑ := by
      rw [← ofReal_norm,Prod.norm_def,max_eq_right h,ofReal_norm]
    rw [he]
    exact le_add_of_nonneg_left bot_le
  · have he : ‖(a,b)‖ₑ = ‖a‖ₑ := by
      rw [← ofReal_norm,Prod.norm_def,max_eq_left h,ofReal_norm]
    rw [he]
    exact le_add_of_nonneg_right bot_le

private theorem fixedRows_enorm_sq_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Matrix (Fin 4) (Fin 4) ℝ) (a : ScalarArray E) (b : TwoArray E) :
    ‖fixedRows P a b‖ₑ ^ (2 : ℕ) ≤ ‖fixedRowsMap E P‖ₑ ^ (2 : ℕ) *
      (‖a‖ₑ ^ (2 : ℕ) + ‖b‖ₑ ^ (2 : ℕ)) := by
  have h : ‖fixedRowsMap E P (a,b)‖ₑ ≤ ‖fixedRowsMap E P‖ₑ*‖(a,b)‖ₑ := by
    simpa only [ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm] using
      ENNReal.ofReal_le_ofReal ((fixedRowsMap E P).le_opNorm (a,b))
  rw [fixedRowsMap_apply] at h
  calc
    _ ≤ (‖fixedRowsMap E P‖ₑ*‖(a,b)‖ₑ)^2 := pow_le_pow_left₀ bot_le h 2
    _ = ‖fixedRowsMap E P‖ₑ^2*‖(a,b)‖ₑ^2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul le_rfl (product_enorm_sq_le a b) bot_le bot_le

/-- Preserve the supplied Bessel witness itself, not a newly chosen
representative with a potentially unrelated norm. -/
private def forcingOfBessel (ell : ℕ) (f : Model 4 → ℝ) (hf : MemLp f 2 volume)
    (b : H^{(ell : ℝ)}(Model 4,ℂ))
    (hb : b.toDistr = nativeRealL2Distribution f hf) :
    LocalRealSobolevForcingSpace ell := by
  refine ⟨(hf.toLp f,b),?_⟩
  change realL2DistributionMap (hf.toLp f) - finiteSobolevDistributionMap ell b = 0
  rw [realL2DistributionMap_apply,finiteSobolevDistributionMap_apply,hb]
  rw [nativeRealL2Distribution_ae_congr (hf.toLp f) f (Lp.memLp _) hf hf.coeFn_toLp]
  exact sub_self _

private theorem forcingOfBessel_value_ae (ell : ℕ)
    (f : Model 4 → ℝ) (hf : MemLp f 2 volume)
    (b : H^{(ell : ℝ)}(Model 4,ℂ))
    (hb : b.toDistr = nativeRealL2Distribution f hf) :
    valueMap ell (forcingOfBessel ell f hf b hb) =ᵐ[volume] f :=
  hf.coeFn_toLp

private theorem fixedRowsLp_ae (P : Matrix (Fin 4) (Fin 4) ℝ)
    (a : ScalarArray (Lp ℝ 2 (volume : Measure (Model 4))))
    (b : TwoArray (Lp ℝ 2 (volume : Measure (Model 4))))
    (r : Fin 4) (out : Fin coefficientDimension) :
    (fixedRows (E := Lp ℝ 2 (volume : Measure (Model 4))) P a b r out : Model 4 → ℝ) =ᵐ[volume]
      fun z => fixedRows P (fun i o => a i o z) (fun i o => b i o z) r out := by
  refine Fin.cases ?_ (fun k => ?_) r
  · filter_upwards [Lp.coeFn_neg (a Fin.elim0 out)] with z hz
    simpa only [fixedRows,Fin.cases_zero,Pi.neg_apply] using hz
  · let c (i j : Fin 4) := 2*(P i (ASDGeometry.pairFirst (Fin.castLE (by decide : 3 ≤ 6) k))*
      P j (ASDGeometry.pairSecond (Fin.castLE (by decide : 3 ≤ 6) k)))
    have h := (Lp.coeFn_finsetSum Finset.univ
      (fun i : Fin 4 => ∑ j : Fin 4, c i j • b ![i,j] out)).trans
        (eventuallyEq_sum fun i _ =>
          (Lp.coeFn_finsetSum Finset.univ
            (fun j : Fin 4 => c i j • b ![i,j] out)).trans
              (eventuallyEq_sum fun j _ => Lp.coeFn_smul (c i j) (b ![i,j] out)))
    filter_upwards [h] with z hz
    simpa only [fixedRows,Fin.cases_succ,Finset.sum_apply,Pi.smul_apply,c] using hz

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
private theorem localRealSobolevForcing_zero_norm (a : LocalRealSobolevForcingSpace 0) :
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
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

/-- No reverse weak-to-core admission is used: these are the original
jetMap coordinates of an already given genuine smooth core witness. -/
private theorem core_jet_restriction_ae (p low high : ℕ) (h : low ≤ high)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p high) (j : Fin (low+1)) :
    ((sobolevOrderRestrictionLinearMap S p low high h
      (actualBracketCoreElement S p high b)).val j : ASDGeometry.Complement S.completion → _) =ᵐ[S.measure]
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
        (fun _ => 1) b.val.val j.val := by
  let j' : Fin (high+1) := ⟨j.val,lt_of_lt_of_le j.isLt (Nat.succ_le_succ h)⟩
  change ((actualBracketCoreElement S p high b).val j' :
    ASDGeometry.Complement S.completion → _) =ᵐ[S.measure] _
  exact (b.val.property.2 j').coeFn_toLp

private theorem core_finiteJetEnergy_ae (p low high : ℕ) (h : low ≤ high)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p high) :
    actualOrdinarySmoothFiniteJetEnergy S p low b.val.val =ᵐ[S.measure]
      actualOriginalFiniteJetEnergy S p low
        (sobolevOrderRestrictionLinearMap S p low high h (actualBracketCoreElement S p high b)) := by
  have hj := ae_all_iff.mpr (core_jet_restriction_ae S p low high h b)
  filter_upwards [hj] with a ha
  unfold actualOrdinarySmoothFiniteJetEnergy actualOriginalFiniteJetEnergy
  apply Finset.sum_congr rfl
  intro j _
  rw [ha j]

private theorem fixedRows_physical
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (A : CovariantTensor S.bundle 0) (B : CovariantTensor S.bundle 2)
    (r : Fin 4) (out : Fin coefficientDimension) (z : Model 4) :
    fixedRows (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0)
      (fun i o => actualTranslatedOrdinaryScalar S side anchor c hc q A i o z)
      (fun i o => actualTranslatedOrdinaryScalar S side anchor c hc q B i o z) r out =
        actualTranslatedOrdinaryScalarSourceRows S side anchor c hc q z0 A B r out z := by
  rw [actualTranslatedOrdinaryScalarSourceRows_formula]
  refine Fin.cases ?_ (fun k => ?_) r
  · rfl
  · simp only [fixedRows,Fin.cases_succ,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring


private theorem actualTargetZeroJetEnergy_le
    (ell : ℕ) (hell : ell ≤ S.order-1) (y : actualGraphTarget S)
    (a : ASDGeometry.Complement S.completion) :
    actualTranslatedHighTargetJetEnergy S 0 (Nat.zero_le _) y a ≤
      actualTranslatedHighTargetJetEnergy S ell hell y a := by
  have h (p : ℕ) (v : OriginalTensorSobolevModule S p (S.order-1)) :
      actualOriginalFiniteJetEnergy S p 0
        (sobolevOrderRestrictionLinearMap S p 0 (S.order-1) (Nat.zero_le _) v) a ≤
      actualOriginalFiniteJetEnergy S p ell
        (sobolevOrderRestrictionLinearMap S p ell (S.order-1) hell v) a := by
    have he : (sobolevOrderRestrictionLinearMap S p 0 (S.order-1) (Nat.zero_le _) v).val 0 =
        (sobolevOrderRestrictionLinearMap S p ell (S.order-1) hell v).val 0 := rfl
    change (∑ j : Fin 1,
      ‖(sobolevOrderRestrictionLinearMap S p 0 (S.order-1) (Nat.zero_le _) v).val j a‖ₑ ^ (2 : ℕ)) ≤
        ∑ j : Fin (ell+1),
          ‖(sobolevOrderRestrictionLinearMap S p ell (S.order-1) hell v).val j a‖ₑ ^ (2 : ℕ)
    rw [Fin.sum_univ_one,he]
    exact (Finset.single_le_sum (f := fun j : Fin (ell+1) =>
          ‖(sobolevOrderRestrictionLinearMap S p ell (S.order-1) hell v).val j a‖ₑ ^ (2 : ℕ))
        (fun _ _ => bot_le)
        (Finset.mem_univ (0 : Fin (ell+1))) :
        ‖(sobolevOrderRestrictionLinearMap S p ell (S.order-1) hell v).val 0 a‖ₑ^(2 : ℕ) ≤
          ∑ j : Fin (ell+1),
            ‖(sobolevOrderRestrictionLinearMap S p ell (S.order-1) hell v).val j a‖ₑ^(2 : ℕ))
  exact add_le_add (h 0 (actualTargetScalarPart S y)) (h 2 (actualTargetTwoPart S y))

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
  (Q : Set (Model 4)) (hQ : IsCompact Q)
  (hsub : Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
  (hend : ∀ z ∈ Q, ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z ∈ Q, 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)
  (U : Set (Model 4)) (hU : IsOpen U) (hUQ : U ⊆ Q)

include hS hQ hsub hend ht hU hUQ in
/-- The exact scalar-minus/SD2 forcing from the original genuine core
parts, in the same closed L2/H^ell carrier. The two full target-class
equalities are supplied by actualGenuineTarget_exists_same_core_parts;
they identify every jet in the local right side with the original y. -/
theorem actualTranslatedOrdinaryGenuine_cutoff_forcing_restricted_energy
    (ell : ℕ) (hell : ell ≤ S.order-1) (chi : ActualNormalCompactTest U) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c) (y : actualGraphTarget S)
      (b0 : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 (S.order-1))
      (b2 : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 (S.order-1)),
      actualTargetScalarPart S y = actualBracketCoreElement S 0 (S.order-1) b0 →
      actualTargetTwoPart S y = actualBracketCoreElement S 2 (S.order-1) b2 →
      ∃ a : Fin 4 → Fin coefficientDimension → LocalRealSobolevForcingSpace ell,
        (∀ r out, (valueMap ell (a r out) : Model 4 → ℝ) =ᵐ[volume]
          fun z => chi.fn z*actualTranslatedOrdinaryScalarSourceRows
            S side anchor c hc q z0 b0.val.val b2.val.val r out z) ∧
        ‖fun r out => sobolevMap ell (a r out)‖ₑ^(2 : ℕ) ≤
          C*∫⁻ a in actualTranslatedOrdinaryBase S side anchor c hc q '' Q,
            actualTranslatedHighTargetJetEnergy S ell hell y a ∂S.measure := by
  classical
  obtain ⟨C0,hC0,hb0⟩ := actualTranslatedOrdinarySmooth_cutoff_Bessel_energy
    S hS side anchor q Q hQ hsub hend ht U hU hUQ 0 ell chi
  obtain ⟨C2,hC2,hb2⟩ := actualTranslatedOrdinarySmooth_cutoff_Bessel_energy
    S hS side anchor q Q hQ hsub hend ht U hU hUQ 2 ell chi
  let P := nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0
  let M : ℝ≥0∞ := ‖fixedRowsMap (H^{(ell : ℝ)}(Model 4,ℂ)) P‖ₑ^(2 : ℕ)
  refine ⟨M*(C0+C2),ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top)
    (ENNReal.add_lt_top.mpr ⟨hC0,hC2⟩),?_⟩
  intro c hc y b0 b2 h0 h2
  let f0 (index : Fin 0 → Fin 4) (out : Fin coefficientDimension) := fun z =>
    chi.fn z*actualTranslatedOrdinaryScalar S side anchor c hc q b0.val.val index out z
  let f2 (index : Fin 2 → Fin 4) (out : Fin coefficientDimension) := fun z =>
    chi.fn z*actualTranslatedOrdinaryScalar S side anchor c hc q b2.val.val index out z
  obtain ⟨v0,hv0,hv0dist⟩ := hb0 c hc b0.val.val b0.val.property.1
  obtain ⟨v2,hv2,hv2dist⟩ := hb2 c hc b2.val.val b2.val.property.1
  choose hf0 hd0 using hv0dist
  choose hf2 hd2 using hv2dist
  let a0 : ScalarArray (LocalRealSobolevForcingSpace ell) := fun i o =>
    forcingOfBessel ell (f0 i o) (hf0 i o) (v0 i o) (hd0 i o)
  let a2 : TwoArray (LocalRealSobolevForcingSpace ell) := fun i o =>
    forcingOfBessel ell (f2 i o) (hf2 i o) (v2 i o) (hd2 i o)
  let a := fixedRows P a0 a2
  have hsob : (fun r out => sobolevMap ell (a r out)) = fixedRows P v0 v2 := by
    funext r out
    dsimp only [a]
    exact fixedRows_map (sobolevMap ell).toLinearMap P a0 a2 r out
  have ha0 (i : Fin 0 → Fin 4) (o : Fin coefficientDimension) :
      (valueMap ell (a0 i o) : Model 4 → ℝ) =ᵐ[volume] f0 i o :=
    forcingOfBessel_value_ae ell (f0 i o) (hf0 i o) (v0 i o) (hd0 i o)
  have ha2 (i : Fin 2 → Fin 4) (o : Fin coefficientDimension) :
      (valueMap ell (a2 i o) : Model 4 → ℝ) =ᵐ[volume] f2 i o :=
    forcingOfBessel_value_ae ell (f2 i o) (hf2 i o) (v2 i o) (hd2 i o)
  refine ⟨a,?_,?_⟩
  · intro r out
    have hv : valueMap ell (a r out) = fixedRows P
        (fun i o => valueMap ell (a0 i o)) (fun i o => valueMap ell (a2 i o)) r out :=
      fixedRows_map (valueMap ell).toLinearMap P a0 a2 r out
    rw [hv]
    have ha0all := ae_all_iff.mpr (fun i => ae_all_iff.mpr (ha0 i))
    have ha2all := ae_all_iff.mpr (fun i => ae_all_iff.mpr (ha2 i))
    filter_upwards [fixedRowsLp_ae P
      (fun i o => valueMap ell (a0 i o)) (fun i o => valueMap ell (a2 i o)) r out,
      ha0all,ha2all] with z hz h0z h2z
    rw [hz]
    have e0 : (fun i o => valueMap ell (a0 i o) z) = fun i o => f0 i o z :=
      funext fun i => funext fun o => h0z i o
    have e2 : (fun i o => valueMap ell (a2 i o) z) = fun i o => f2 i o z :=
      funext fun i => funext fun o => h2z i o
    rw [e0,e2]
    exact (fixedRows_mul P
      (fun i o => actualTranslatedOrdinaryScalar S side anchor c hc q b0.val.val i o z)
      (fun i o => actualTranslatedOrdinaryScalar S side anchor c hc q b2.val.val i o z)
      (chi.fn z) r out).trans
        (congrArg (fun t : ℝ => chi.fn z*t)
          (fixedRows_physical S side anchor c hc q z0 b0.val.val b2.val.val r out z))
  · rw [hsob]
    let V := actualTranslatedOrdinaryBase S side anchor c hc q '' Q
    let E := ∫⁻ a in V, actualTranslatedHighTargetJetEnergy S ell hell y a ∂S.measure
    have he0 : actualOrdinarySmoothFiniteJetEnergy S 0 ell b0.val.val =ᵐ[S.measure]
        actualOriginalFiniteJetEnergy S 0 ell
          (sobolevOrderRestrictionLinearMap S 0 ell (S.order-1) hell (actualTargetScalarPart S y)) := by
      rw [h0]
      exact core_finiteJetEnergy_ae S 0 ell (S.order-1) hell b0
    have he2 : actualOrdinarySmoothFiniteJetEnergy S 2 ell b2.val.val =ᵐ[S.measure]
        actualOriginalFiniteJetEnergy S 2 ell
          (sobolevOrderRestrictionLinearMap S 2 ell (S.order-1) hell (actualTargetTwoPart S y)) := by
      rw [h2]
      exact core_finiteJetEnergy_ae S 2 ell (S.order-1) hell b2
    have hE0 : (∫⁻ a in V, actualOrdinarySmoothFiniteJetEnergy S 0 ell b0.val.val a ∂S.measure) ≤ E := by
      rw [lintegral_congr_ae (he0.filter_mono ae_restrict_le)]
      apply lintegral_mono
      intro a
      exact le_add_of_nonneg_right bot_le
    have hE2 : (∫⁻ a in V, actualOrdinarySmoothFiniteJetEnergy S 2 ell b2.val.val a ∂S.measure) ≤ E := by
      rw [lintegral_congr_ae (he2.filter_mono ae_restrict_le)]
      apply lintegral_mono
      intro a
      exact le_add_of_nonneg_left bot_le
    have hv : ‖v0‖ₑ^2+‖v2‖ₑ^2 ≤ (C0+C2)*E := by
      calc
        _ ≤ C0*(∫⁻ a in V, actualOrdinarySmoothFiniteJetEnergy S 0 ell b0.val.val a ∂S.measure) +
            C2*(∫⁻ a in V, actualOrdinarySmoothFiniteJetEnergy S 2 ell b2.val.val a ∂S.measure) :=
          add_le_add hv0 hv2
        _ ≤ C0*E+C2*E := add_le_add
          (mul_le_mul le_rfl hE0 bot_le bot_le) (mul_le_mul le_rfl hE2 bot_le bot_le)
        _ = _ := (add_mul _ _ _).symm
    calc
      _ ≤ M*(‖v0‖ₑ^2+‖v2‖ₑ^2) := fixedRows_enorm_sq_le P v0 v2
      _ ≤ M*((C0+C2)*E) := mul_le_mul le_rfl hv bot_le bot_le
      _ = _ := by rw [mul_assoc]


include hS hQ hsub hend ht hU hUQ in
/-- The same H^ell forcing witness also has its real L2 component
controlled. Only the exact order-zero identity is needed, using the
SAME original core parts, cutoff and target y for the zero-order call. -/
theorem actualTranslatedOrdinaryGenuine_cutoff_forcing_full_norm
    (ell : ℕ) (hell : ell ≤ S.order-1) (chi : ActualNormalCompactTest U) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c) (y : actualGraphTarget S)
      (b0 : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 (S.order-1))
      (b2 : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 (S.order-1)),
      actualTargetScalarPart S y = actualBracketCoreElement S 0 (S.order-1) b0 →
      actualTargetTwoPart S y = actualBracketCoreElement S 2 (S.order-1) b2 →
      ∃ a : Fin 4 → Fin coefficientDimension → LocalRealSobolevForcingSpace ell,
        (∀ r out, (valueMap ell (a r out) : Model 4 → ℝ) =ᵐ[volume]
          fun z => chi.fn z*actualTranslatedOrdinaryScalarSourceRows
            S side anchor c hc q z0 b0.val.val b2.val.val r out z) ∧
        (‖fun r out => valueMap ell (a r out)‖ₑ^(2 : ℕ) ≤
          C*∫⁻ a in actualTranslatedOrdinaryBase S side anchor c hc q '' Q,
            actualTranslatedHighTargetJetEnergy S ell hell y a ∂S.measure) ∧
        (‖fun r out => sobolevMap ell (a r out)‖ₑ^(2 : ℕ) ≤
          C*∫⁻ a in actualTranslatedOrdinaryBase S side anchor c hc q '' Q,
            actualTranslatedHighTargetJetEnergy S ell hell y a ∂S.measure) := by
  obtain ⟨CH,hCH,hH⟩ := actualTranslatedOrdinaryGenuine_cutoff_forcing_restricted_energy
    S hS side anchor q z0 Q hQ hsub hend ht U hU hUQ ell hell chi
  obtain ⟨C0,hC0,hzero⟩ := actualTranslatedOrdinaryGenuine_cutoff_forcing_restricted_energy
    S hS side anchor q z0 Q hQ hsub hend ht U hU hUQ 0 (Nat.zero_le _) chi
  refine ⟨CH+C0,ENNReal.add_lt_top.mpr ⟨hCH,hC0⟩,?_⟩
  intro c hc y b0 b2 h0 h2
  obtain ⟨a,ha,haH⟩ := hH c hc y b0 b2 h0 h2
  obtain ⟨a0,ha0,ha0H⟩ := hzero c hc y b0 b2 h0 h2
  let V := actualTranslatedOrdinaryBase S side anchor c hc q '' Q
  let E := ∫⁻ t in V, actualTranslatedHighTargetJetEnergy S ell hell y t ∂S.measure
  have hE0 : (∫⁻ t in V, actualTranslatedHighTargetJetEnergy S 0 (Nat.zero_le _) y t ∂S.measure) ≤ E :=
    lintegral_mono (actualTargetZeroJetEnergy_le S ell hell y)
  have hsame (r out) : valueMap ell (a r out) = valueMap 0 (a0 r out) :=
    Lp.ext ((ha r out).trans (ha0 r out).symm)
  have hLp : ‖fun r out => valueMap ell (a r out)‖ₑ^(2 : ℕ) ≤
      ‖fun r out => sobolevMap 0 (a0 r out)‖ₑ^(2 : ℕ) := by
    apply pi_enorm_sq_le _ _
    intro r
    apply pi_enorm_sq_le _ _
    intro out
    have hn : ‖valueMap ell (a r out)‖ = ‖sobolevMap 0 (a0 r out)‖ := by
      rw [hsame r out,localRealSobolevForcing_zero_norm]
    simpa only [← ofReal_norm,hn] using
      (component_enorm_sq_le (fun out => sobolevMap 0 (a0 r out)) out).trans
        (component_enorm_sq_le (fun r out => sobolevMap 0 (a0 r out)) r)
  refine ⟨a,ha,?_,?_⟩
  · calc
      _ ≤ ‖fun r out => sobolevMap 0 (a0 r out)‖ₑ^(2 : ℕ) := hLp
      _ ≤ C0*(∫⁻ t in V, actualTranslatedHighTargetJetEnergy S 0 (Nat.zero_le _) y t ∂S.measure) := ha0H
      _ ≤ C0*E := mul_le_mul le_rfl hE0 bot_le bot_le
      _ ≤ (CH+C0)*E := mul_le_mul (le_add_of_nonneg_left bot_le) le_rfl bot_le bot_le
  · exact haH.trans (mul_le_mul (le_add_of_nonneg_right bot_le) le_rfl bot_le bot_le)

#print axioms actualTranslatedOrdinaryGenuine_cutoff_forcing_restricted_energy
#print axioms actualTranslatedOrdinaryGenuine_cutoff_forcing_full_norm
end KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryGenuineForcingEnergy
end
