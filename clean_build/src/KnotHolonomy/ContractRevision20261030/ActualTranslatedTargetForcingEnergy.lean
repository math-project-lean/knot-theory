import KnotHolonomy.ContractRevision20261030.ActualTranslatedRestrictedBesselEnergy
import KnotHolonomy.ContractRevision20261030.LocalRealSobolevForcingSpace
import KnotHolonomy.ContractRevision20261030.ActualHighZeroJetLocalForcing
import KnotHolonomy.ContractRevision20261030.ActualNormalScalarReadoutLinear

/-!
SOURCE_ONLY: no Lean execution or axiom inspection has been performed.

Compose only the fixed minus-scalar/doubled-self-dual rows of the SAME
genuine original high target. The two cutoff Bessel witnesses are kept
in the already defined closed real-L2/Sobolev forcing space. Finite
constant row operations preserve their literal distributions.

The row operator and both cutoff constants are selected before every
outward shift and every target. The right side is the sum of the actual
rank-zero and rank-two restricted finite-jet densities on the SAME
translated outer patch. It is not a repeated global target norm.

Only ell <= S.order-1 is used. No high jet of a low pair value, variable
multiplier estimate, new genuine-target condition or final Input is
introduced. The subsequent actual PDE admission, geometric overlap and
reconstruction of global physical higher jets remain separate work.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators ENNReal Matrix BesselPotentialSpace SchwartzMap

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedTargetForcingEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeModelScalarCoordinates NativeFourierRegularity
open NativeModelCovariantPartials
open NativeEndPhysicalInverse NativeTranslatedCoverPatch
open PositiveWeightSupply NativeEndReferenceCalculus NativeTranslatedNormalMeasure
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.SobolevOrderRestrictionLinearMap
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualFrozenTwoTensorTrace
open ActualTranslatedNormalTensorJet ActualTranslatedNormalWeakJets
open ActualTranslatedNormalWeakPartials ActualNormalJetGraphEstimate
open ActualNormalPhysicalFourRowDictionary ActualNormalDualRowTests ActualNormalFourSourceL2
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualAuxiliaryTargetH0Linear
open ActualCanonicalH0PhysicalReadout ActualHighZeroJetLocalForcing
open ActualTranslatedRestrictedBesselEnergy LocalRealSobolevForcingSpace

private abbrev ScalarArray (E : Type*) := (Fin 0 → Fin 4) → Fin coefficientDimension → E
private abbrev TwoArray (E : Type*) := (Fin 2 → Fin 4) → Fin coefficientDimension → E

/-- The only row polynomial used below. In the last three rows the
factor 2 is the original scalar/SD normalization. -/
private def fixedRows {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Matrix (Fin 4) (Fin 4) ℝ) (a : ScalarArray E) (b : TwoArray E)
    (r : Fin 4) (out : Fin coefficientDimension) : E :=
  Fin.cases (-a Fin.elim0 out)
    (fun k => ∑ i : Fin 4, ∑ j : Fin 4,
      (2 * (P i (ASDGeometry.pairFirst (fourRowLowIndex k)) *
        P j (ASDGeometry.pairSecond (fourRowLowIndex k)))) • b ![i,j] out) r

private def fixedRowsMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Matrix (Fin 4) (Fin 4) ℝ) :
    (ScalarArray E × TwoArray E) →L[ℝ] (Fin 4 → Fin coefficientDimension → E) :=
  ContinuousLinearMap.pi fun r => ContinuousLinearMap.pi fun out =>
    Fin.cases
      (-((ContinuousLinearMap.proj out).comp
        ((ContinuousLinearMap.proj Fin.elim0).comp
          (ContinuousLinearMap.fst ℝ (ScalarArray E) (TwoArray E)))))
      (fun k => ∑ i : Fin 4, ∑ j : Fin 4,
        (2 * (P i (ASDGeometry.pairFirst (fourRowLowIndex k)) *
          P j (ASDGeometry.pairSecond (fourRowLowIndex k)))) •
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
  · let c (i j : Fin 4) := 2*(P i (ASDGeometry.pairFirst (fourRowLowIndex k))*
      P j (ASDGeometry.pairSecond (fourRowLowIndex k)))
    have h := (Lp.coeFn_finsetSum Finset.univ
      (fun i : Fin 4 => ∑ j : Fin 4, c i j • b ![i,j] out)).trans
        (eventuallyEq_sum fun i _ =>
          (Lp.coeFn_finsetSum Finset.univ
            (fun j : Fin 4 => c i j • b ![i,j] out)).trans
              (eventuallyEq_sum fun j _ => Lp.coeFn_smul (c i j) (b ![i,j] out)))
    filter_upwards [h] with z hz
    simpa only [fixedRows,Fin.cases_succ,Finset.sum_apply,Pi.smul_apply,c] using hz

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

private theorem normalTwoCoefficient_fixedFrame
    (s : Completion.Surface d) (z0 : Model 4)
    (B : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (z : Model 4) (i j : Fin 4) (out : Fin coefficientDimension) :
    coefficientBasis.repr (B z ![normalFrozenCoverFrame S s z0 i,
      normalFrozenCoverFrame S s z0 j]) out =
      ∑ a : Fin 4, ∑ b : Fin 4,
        (nativeNormalFrozenFrameMatrix S s z0 a i*nativeNormalFrozenFrameMatrix S s z0 b j)*
          nativeModelScalarTensorCoefficient coefficientBasis B ![a,b] out z := by
  have he := twoTensor_fixed_coordinates (B z) (EuclideanSpace.basisFun (Fin 4) ℝ)
    (nativeNormalFrozenFrameMatrix S s z0) i j
  change B z ![normalFrozenCoverFrame S s z0 i,normalFrozenCoverFrame S s z0 j] = _ at he
  rw [he]
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have harg : (fun t : Fin 2 => EuclideanSpace.basisFun (Fin 4) ℝ (![a,b] t)) =
      ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] := by
    funext t
    fin_cases t <;> rfl
  simp only [nativeModelScalarTensorCoefficient,actualModelTensorCoefficient,harg]

private theorem fixedRows_physical (s : Completion.Surface d) (z0 : Model 4)
    (T0 : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (T2 : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (r : Fin 4) (out : Fin coefficientDimension) (z : Model 4) :
    fixedRows (nativeNormalFrozenFrameMatrix S s z0)
      (fun i o => nativeModelScalarTensorCoefficient coefficientBasis T0 i o z)
      (fun i o => nativeModelScalarTensorCoefficient coefficientBasis T2 i o z) r out =
        coefficientBasis.repr (actualNormalTensorSourceRows S s z0 T0 T2 r z) out := by
  refine Fin.cases ?_ (fun k => ?_) r
  · simp only [fixedRows,actualNormalTensorSourceRows,Fin.cases_zero,
      map_neg,Finsupp.neg_apply,nativeModelScalarTensorCoefficient,actualModelTensorCoefficient]
    exact congrArg (fun args : Fin 0 → Model 4 => -(coefficientBasis.repr (T0 z args)) out)
      (Subsingleton.elim _ _)
  · simp only [fixedRows,actualNormalTensorSourceRows,Fin.cases_succ,
      map_smul,Finsupp.smul_apply,smul_eq_mul]
    rw [normalTwoCoefficient_fixedFrame S s z0 T2 z
      (ASDGeometry.pairFirst (fourRowLowIndex k))
      (ASDGeometry.pairSecond (fourRowLowIndex k)) out]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Exactly the two original target jet restrictions. In particular the
rank-two input is extracted from the genuine target, not chosen afresh. -/
def actualTranslatedHighTargetJetEnergy (ell : ℕ) (hell : ell ≤ S.order-1)
    (y : actualGraphTarget S) (q : ASDGeometry.Complement S.completion) : ℝ≥0∞ :=
  actualOriginalFiniteJetEnergy S 0 ell
    (sobolevOrderRestrictionLinearMap S 0 ell (S.order-1) hell (actualTargetScalarPart S y)) q +
  actualOriginalFiniteJetEnergy S 2 ell
    (sobolevOrderRestrictionLinearMap S 2 ell (S.order-1) hell (actualTargetTwoPart S y)) q

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) (z0 : Model 4)

/-- Literal translated forcing of J y. Replacing J y by B x with an
actual equality B x = J y gives the pair forcing by ordinary rewriting. -/
def actualTranslatedHighTargetNormalForcing (c : ℝ) (hc : 0 ≤ c)
    (y : actualGraphTarget S) (r : Fin 4) (out : Fin coefficientDimension) (z : Model 4) : ℝ :=
  coefficientBasis.repr (actualNormalTensorSourceRows S s z0
    (actualTranslatedNormalTensor S side anchor c hc q0 s (actualCanonicalTensor S hS 0 0 0
      (actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y))))
    (actualTranslatedNormalTensor S side anchor c hc q0 s (actualCanonicalTensor S hS 2 0 0
      (actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y)))) r z) out

variable (Q : Set (Model 4)) (hQ : IsCompact Q)
  (hsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
  (U : Set (Model 4)) (hU : IsOpen U) (hUQ : U ⊆ Q)

include hS hQ hsub hend ht hUQ in
private theorem cutoffScalar_zeroJet_eq_H0
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (v0 : OriginalTensorSobolevModule S p 0) (v : OriginalTensorSobolevModule S p k)
    (he : v0.val 0 = v.val 0) (chi : ActualNormalCompactTest U)
    (index : Fin p → Fin 4) (out : Fin coefficientDimension) :
    (fun z => chi.fn z*actualTranslatedScalarJet S hS side anchor c hc q0 s p k v 0 index out z)
      =ᵐ[volume] fun z => chi.fn z*nativeModelScalarTensorCoefficient coefficientBasis
        (actualTranslatedNormalTensor S side anchor c hc q0 s
          (actualCanonicalTensor S hS p 0 0 v0)) index out z := by
  have hT : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (fun _ => 1) v
      (actualCanonicalTensor S hS p 0 0 v0) := by
    filter_upwards [actualCanonicalH0_physical S hS p v0] with q hq
    change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric coefficientBasis (fun _ => 1)
      (actualCanonicalTensor S hS p 0 0 v0) q = (1 : ℝ) • v.val 0 q
    rw [← he]
    exact hq
  have hlocal := actualTranslatedCanonicalWeakJet_zero_ae S hS side anchor q0 s Q hQ
    hsub hend ht c hc p k v (actualCanonicalTensor S hS p 0 0 v0) hT
  have hlocal' := (ae_restrict_iff' hQ.measurableSet).mp hlocal
  filter_upwards [hlocal'] with z hz
  by_cases hzQ : z ∈ Q
  · exact congrArg (fun T => chi.fn z*nativeModelScalarTensorProjection coefficientBasis index out T)
      (hz hzQ)
  · have hnot : z ∉ tsupport chi.fn := fun h => hzQ (hUQ (chi.subset h))
    rw [image_eq_zero_of_notMem_tsupport hnot,zero_mul,zero_mul]

include hS hQ hsub hend ht hU hUQ in
/-- The same actual target forcing, in the closed forcing carrier with
its quantitative H^ell bound. C precedes c and y; only genuine original
target jets through ell are integrated on the literal translated Q. -/
theorem actualTranslatedHighTarget_cutoff_forcing_restricted_energy_uniform
    (ell : ℕ) (hell : ell ≤ S.order-1) (chi : ActualNormalCompactTest U) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c) (y : actualGraphTarget S),
      ∃ a : Fin 4 → Fin coefficientDimension → LocalRealSobolevForcingSpace ell,
        (∀ r out, (valueMap ell (a r out) : Model 4 → ℝ) =ᵐ[volume]
          fun z => chi.fn z*actualTranslatedHighTargetNormalForcing
            S hS side anchor q0 s z0 c hc y r out z) ∧
        ‖fun r out => sobolevMap ell (a r out)‖ₑ ^ (2 : ℕ) ≤
          C*∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q0 s ''
            nativeTranslatedCoverPatchSource S q0 s Q,
            actualTranslatedHighTargetJetEnergy S ell hell y q ∂S.measure := by
  classical
  obtain ⟨C0,hC0,h0⟩ := actualTranslatedCanonical_cutoff_Bessel_restricted_energy_uniform
    S hS side anchor q0 s Q hQ hsub hend ht U hU hUQ 0 ell chi
  obtain ⟨C2,hC2,h2⟩ := actualTranslatedCanonical_cutoff_Bessel_restricted_energy_uniform
    S hS side anchor q0 s Q hQ hsub hend ht U hU hUQ 2 ell chi
  let P := nativeNormalFrozenFrameMatrix S s z0
  let M : ℝ≥0∞ := ‖fixedRowsMap (H^{(ell : ℝ)}(Model 4,ℂ)) P‖ₑ ^ (2 : ℕ)
  refine ⟨M*(C0+C2),ENNReal.mul_lt_top (ENNReal.pow_lt_top enorm_lt_top)
    (ENNReal.add_lt_top.mpr ⟨hC0,hC2⟩),?_⟩
  intro c hc y
  let v0 := sobolevOrderRestrictionLinearMap S 0 ell (S.order-1) hell (actualTargetScalarPart S y)
  let v2 := sobolevOrderRestrictionLinearMap S 2 ell (S.order-1) hell (actualTargetTwoPart S y)
  let f0 (index : Fin 0 → Fin 4) (out : Fin coefficientDimension) := fun z =>
    chi.fn z*actualTranslatedScalarJet S hS side anchor c hc q0 s 0 ell v0 0 index out z
  let f2 (index : Fin 2 → Fin 4) (out : Fin coefficientDimension) := fun z =>
    chi.fn z*actualTranslatedScalarJet S hS side anchor c hc q0 s 2 ell v2 0 index out z
  obtain ⟨b0,hb0,hb0dist⟩ := h0 c hc v0
  obtain ⟨b2,hb2,hb2dist⟩ := h2 c hc v2
  choose hf0 hd0 using hb0dist
  choose hf2 hd2 using hb2dist
  let a0 : ScalarArray (LocalRealSobolevForcingSpace ell) := fun i o =>
    forcingOfBessel ell (f0 i o) (hf0 i o) (b0 i o) (hd0 i o)
  let a2 : TwoArray (LocalRealSobolevForcingSpace ell) := fun i o =>
    forcingOfBessel ell (f2 i o) (hf2 i o) (b2 i o) (hd2 i o)
  let a := fixedRows P a0 a2
  have hsob : (fun r out => sobolevMap ell (a r out)) = fixedRows P b0 b2 := by
    funext r out
    dsimp only [a]
    exact fixedRows_map (sobolevMap ell).toLinearMap P a0 a2 r out
  have hzero := actualHighToBaseTarget_H0_zeroJets S y
  have he0 : (actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y)).val 0 = v0.val 0 := by
    exact hzero.1
  have he2 : (actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y)).val 0 = v2.val 0 := by
    exact hzero.2
  let T0 := actualTranslatedNormalTensor S side anchor c hc q0 s (actualCanonicalTensor S hS 0 0 0
    (actualLowerTargetScalarH0Map S (actualHighToBaseTarget S y)))
  let T2 := actualTranslatedNormalTensor S side anchor c hc q0 s (actualCanonicalTensor S hS 2 0 0
    (actualLowerTargetTwoH0Map S (actualHighToBaseTarget S y)))
  have ha0 (i : Fin 0 → Fin 4) (o : Fin coefficientDimension) :
      (valueMap ell (a0 i o) : Model 4 → ℝ) =ᵐ[volume]
        fun z => chi.fn z*nativeModelScalarTensorCoefficient coefficientBasis T0 i o z :=
    (forcingOfBessel_value_ae ell (f0 i o) (hf0 i o) (b0 i o) (hd0 i o)).trans
      (cutoffScalar_zeroJet_eq_H0 S hS side anchor q0 s Q hQ hsub hend ht U hUQ c hc 0 ell
        _ v0 he0 chi i o)
  have ha2 (i : Fin 2 → Fin 4) (o : Fin coefficientDimension) :
      (valueMap ell (a2 i o) : Model 4 → ℝ) =ᵐ[volume]
        fun z => chi.fn z*nativeModelScalarTensorCoefficient coefficientBasis T2 i o z :=
    (forcingOfBessel_value_ae ell (f2 i o) (hf2 i o) (b2 i o) (hd2 i o)).trans
      (cutoffScalar_zeroJet_eq_H0 S hS side anchor q0 s Q hQ hsub hend ht U hUQ c hc 2 ell
        _ v2 he2 chi i o)
  refine ⟨a,?_,?_⟩
  · intro r out
    have hv : valueMap ell (a r out) = fixedRows P
        (fun i o => valueMap ell (a0 i o)) (fun i o => valueMap ell (a2 i o)) r out :=
      fixedRows_map (valueMap ell).toLinearMap P a0 a2 r out
    rw [hv]
    have ha0all := (ae_all_iff.mpr (fun i => ae_all_iff.mpr (ha0 i)))
    have ha2all := (ae_all_iff.mpr (fun i => ae_all_iff.mpr (ha2 i)))
    filter_upwards [fixedRowsLp_ae P
      (fun i o => valueMap ell (a0 i o)) (fun i o => valueMap ell (a2 i o)) r out,
      ha0all,ha2all] with z hz h0z h2z
    rw [hz]
    have e0 : (fun i o => valueMap ell (a0 i o) z) =
        fun i o => chi.fn z*nativeModelScalarTensorCoefficient coefficientBasis T0 i o z :=
      funext fun i => funext fun o => h0z i o
    have e2 : (fun i o => valueMap ell (a2 i o) z) =
        fun i o => chi.fn z*nativeModelScalarTensorCoefficient coefficientBasis T2 i o z :=
      funext fun i => funext fun o => h2z i o
    rw [e0,e2]
    exact (fixedRows_mul P
      (fun i o => nativeModelScalarTensorCoefficient coefficientBasis T0 i o z)
      (fun i o => nativeModelScalarTensorCoefficient coefficientBasis T2 i o z)
      (chi.fn z) r out).trans
        (congrArg (fun t : ℝ => chi.fn z*t) (fixedRows_physical S s z0 T0 T2 r out z))
  · rw [hsob]
    let V := nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q0 s ''
      nativeTranslatedCoverPatchSource S q0 s Q
    let E := ∫⁻ q in V, actualTranslatedHighTargetJetEnergy S ell hell y q ∂S.measure
    have hE0 : (∫⁻ q in V, actualOriginalFiniteJetEnergy S 0 ell v0 q ∂S.measure) ≤ E := by
      apply lintegral_mono
      intro q
      exact le_add_of_nonneg_right bot_le
    have hE2 : (∫⁻ q in V, actualOriginalFiniteJetEnergy S 2 ell v2 q ∂S.measure) ≤ E := by
      apply lintegral_mono
      intro q
      exact le_add_of_nonneg_left bot_le
    have hb : ‖b0‖ₑ^2+‖b2‖ₑ^2 ≤ (C0+C2)*E := by
      calc
        _ ≤ C0*(∫⁻ q in V, actualOriginalFiniteJetEnergy S 0 ell v0 q ∂S.measure) +
            C2*(∫⁻ q in V, actualOriginalFiniteJetEnergy S 2 ell v2 q ∂S.measure) :=
          add_le_add hb0 hb2
        _ ≤ C0*E+C2*E := add_le_add
          (mul_le_mul le_rfl hE0 bot_le bot_le) (mul_le_mul le_rfl hE2 bot_le bot_le)
        _ = _ := (add_mul _ _ _).symm
    calc
      _ ≤ M*(‖b0‖ₑ^2+‖b2‖ₑ^2) := fixedRows_enorm_sq_le P b0 b2
      _ ≤ M*((C0+C2)*E) := mul_le_mul le_rfl hb bot_le bot_le
      _ = _ := by rw [mul_assoc]

#print axioms actualTranslatedHighTarget_cutoff_forcing_restricted_energy_uniform
end KnotHolonomy.ContractRevision20261030.ActualTranslatedTargetForcingEnergy
end
