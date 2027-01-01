import KnotHolonomy.ContractRevision20261029.ActualRegularBandBounds
import KnotHolonomy.ContractRevision20261021.ScalarAdjointScalarAction
import KnotHolonomy.ContractRevision20261021.ActualRawMetricAdmission
import KnotHolonomy.ContractRevision20261021.CoreSubtraction
import KnotHolonomy.ContractRevision20261020.NativePositiveScalarOrbifoldAlgebra
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeLeibnizLp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The constructed moving band acts on the SAME original unweighted
smooth core. Its output membership is proved from actual scalar Leibniz
jets. The quantitative bound uses only the original jets on the ACTUAL
band support, with one constant for every outward shift. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualRegularBandCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativePositiveScalarOrbifoldAlgebra
open KnotHolonomy.ContractRevision20261021
open ScalarNativeJets ScalarMetricCoordinates ScalarAdjointScalarAction
open ActualRawMetricAdmission CoreSubtraction
open KnotHolonomy.ContractRevision20261029.ActualRegularBandCutoff
open KnotHolonomy.ContractRevision20261029.ActualRegularBandBounds

private theorem supportedScalar_normProduct_L2 {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] (mu : Measure X) (a : X → ℝ) (b : X → Y)
    (ha : AEStronglyMeasurable a mu) (hb : AEStronglyMeasurable b mu)
    (U : Set X) (hU : MeasurableSet U)
    (B : ℝ) (hB : 0 ≤ B) (ha0 : ∀ x, 0 ≤ a x) (haB : ∀ x, a x ≤ B)
    (hsupp : ∀ x, x ∉ U → a x = 0) :
    eLpNorm (fun x => a x * ‖b x‖) 2 mu ≤
      ‖B‖ₑ * eLpNorm b 2 (mu.restrict U) := by
  have hmeas := ha.mul hb.norm
  calc
    _ ≤ eLpNorm (B • (U.indicator (fun x => ‖b x‖))) 2 mu := by
      apply eLpNorm_mono_ae_real hmeas
      apply Eventually.of_forall
      intro x
      change ‖a x * ‖b x‖‖ ≤ B * U.indicator (fun y => ‖b y‖) x
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ha0 x) (norm_nonneg _))]
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_right (haB x) (norm_nonneg _)
      · rw [hsupp x hx,indicator_of_notMem hx]
        simp
    _ = ‖B‖ₑ * eLpNorm b 2 (mu.restrict U) := by
      rw [eLpNorm_const_smul,eLpNorm_indicator_eq_eLpNorm_restrict hU,
        eLpNorm_norm b hb.restrict]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- Constants are selected from the proved geometric bounds, not supplied
as a new physical hypothesis. The starting shift precedes every order. -/
def actualBandStart : ℝ :=
  (actualRegularBand_allOrders_uniform_bound S hS hphi).choose

theorem actualBandStart_nonneg : 0 ≤ actualBandStart S hS hphi :=
  (actualRegularBand_allOrders_uniform_bound S hS hphi).choose_spec.1

def actualBandOrderBound (j : ℕ) : ℝ :=
  ((actualRegularBand_allOrders_uniform_bound S hS hphi).choose_spec.2 j).choose

theorem actualBandOrderBound_nonneg (j : ℕ) :
    0 ≤ actualBandOrderBound S hS hphi j :=
  ((actualRegularBand_allOrders_uniform_bound S hS hphi).choose_spec.2 j).choose_spec.1

def actualBandFiniteBound (k : ℕ) : ℝ :=
  ∑ j : Fin (k+1), actualBandOrderBound S hS hphi j.val

theorem actualBandFiniteBound_nonneg (k : ℕ) :
    0 ≤ actualBandFiniteBound S hS hphi k := by
  exact Finset.sum_nonneg (fun j _ => actualBandOrderBound_nonneg S hS hphi j.val)

theorem actualBand_scalarJet_bound (k j : ℕ) (hj : j ≤ k)
    (c : ℝ) (hc : actualBandStart S hS hphi ≤ c)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    scalarJetNorm S.metricData.metric
      (actualRegularBand S (phi := phi) (max (delta false) (delta true)) c)
      (actualRegularBand_contMDiff S hphi _ c) j q ≤
      actualBandFiniteBound S hS hphi k := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  apply (((actualRegularBand_allOrders_uniform_bound S hS hphi).choose_spec.2 j).choose_spec.2
    c hc q).trans
  exact Finset.single_le_sum (fun i _ => actualBandOrderBound_nonneg S hS hphi i.val)
    (Finset.mem_univ (⟨j,by omega⟩ : Fin (k+1)))

def actualBandRegion (c : ℝ) : Set (ASDGeometry.Complement S.completion) :=
  {q | Real.log (phi q)+c ∈ tsupport (bandBump (max (delta false) (delta true)))}

include hphi in
theorem actualBandRegion_measurable (c : ℝ) :
    MeasurableSet (actualBandRegion S (delta := delta) (phi := phi) c) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  exact ((isClosed_tsupport _).preimage
    (((RegularWeightLogJetBounds.actualRegularWeight_log_contMDiff S hphi).continuous).add
      continuous_const)).measurableSet

def actualBandTensor {p : ℕ} (c : ℝ)
    (b : ASDAdjoint.CovariantTensor S.bundle p) : ASDAdjoint.CovariantTensor S.bundle p :=
  fun q => actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q • b q

include hphi in
theorem actualBandTensor_smooth (p : ℕ) (c : ℝ)
    (b : ASDAdjoint.CovariantTensor S.bundle p) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    SmoothTensor ASDAdjoint.AdjointModel b →
      SmoothTensor ASDAdjoint.AdjointModel
        (actualBandTensor S (delta := delta) (phi := phi) c b) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hb
  exact smoothTensor_smul ASDAdjoint.AdjointModel b hb _
    (actualRegularBand_contMDiff S hphi _ c)

include hphi in
theorem actualBandTensor_orbifold (p : ℕ) (c : ℝ)
    (b : ASDAdjoint.CovariantTensor S.bundle p)
    (hb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p b) :
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p
      (actualBandTensor S (delta := delta) (phi := phi) c b) :=
  nativeOrbifoldSmoothTensor_scalar S.bundle S.atlas p _ b
    (actualRegularBand_orbifoldScalar S hphi _ c) hb

include hS hphi in
/-- Exact band-localized derivative bound. Each right-side jet is the
original unweighted jet restricted to the support of this SAME cutoff.
The finite constant is independent of c and the input core tensor. -/
theorem actualBand_coreJet_restricted_L2_bound (p k j : ℕ) (hj : j ≤ k)
    (c : ℝ) (hc : actualBandStart S hS hphi ≤ c)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
      (actualBandTensor S (delta := delta) (phi := phi) c b.val.val) j) 2 S.measure ≤
    (2 : ℝ≥0∞)^j * ‖actualBandFiniteBound S hS hphi k‖ₑ *
      ∑ l : Fin (k+1), eLpNorm
        (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
          b.val.val l.val) 2
        (S.measure.restrict (actualBandRegion S (delta := delta) (phi := phi) c)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  let M := max (delta false) (delta true)
  let A : ℕ → ASDGeometry.Complement S.completion → ℝ := fun i =>
    scalarJetNorm S.metricData.metric (actualRegularBand S (phi := phi) M c)
      (actualRegularBand_contMDiff S hphi M c) i
  let J (l : ℕ) := KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
    ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
    b.val.val l
  let R := actualBandRegion S (delta := delta) (phi := phi) c
  let Q := ∑ l : Fin (k+1), eLpNorm (J l.val) 2 (S.measure.restrict R)
  have hproducts : ∀ i l : ℕ, i+l=j →
      eLpNorm (fun q => A i q * ‖J l q‖) 2 S.measure ≤
        ‖actualBandFiniteBound S hS hphi k‖ₑ * Q := by
    intro i l hil
    have hl : l < k+1 := by omega
    have hbl := b.val.property.2 (⟨l,hl⟩ : Fin (k+1))
    have hA : AEStronglyMeasurable (A i) S.measure :=
      (scalarJetNorm_continuous S.metricData.metric (actualRegularBand S (phi := phi) M c)
        (actualRegularBand_contMDiff S hphi M c) i).measurable.aestronglyMeasurable
    have hp := supportedScalar_normProduct_L2 S.measure (A i) (J l) hA
      hbl.aestronglyMeasurable R (actualBandRegion_measurable S hphi c)
      (actualBandFiniteBound S hS hphi k) (actualBandFiniteBound_nonneg S hS hphi k)
      (fun q => scalarJetNorm_nonneg _ _ _ _ _)
      (actualBand_scalarJet_bound S hS hphi k i (by omega) c hc)
      (fun q hq => actualRegularBand_jetNorm_zero_of_notMem S hphi M c i q hq)
    have hterm : eLpNorm (J l) 2 (S.measure.restrict R) ≤ Q :=
      Finset.single_le_sum
        (f := fun i : Fin (k+1) => eLpNorm (J i.val) 2 (S.measure.restrict R))
        (fun _ _ => bot_le)
        (Finset.mem_univ (⟨l,hl⟩ : Fin (k+1)))
    exact hp.trans (_root_.mul_le_mul_right hterm _)
  have hmeas := (rawAdjoint_unweightedJet_measurable S p
    (actualBandTensor S (delta := delta) (phi := phi) c b.val.val)
    (actualBandTensor_smooth S hphi p c b.val.val b.val.property.1) j).aestronglyMeasurable
      (μ := S.measure)
  calc
    _ ≤ eLpNorm (fun q => nativeLeibnizConvolution j
        (fun i => A i q) (fun l => ‖J l q‖)) 2 S.measure := by
      apply eLpNorm_mono_ae_real hmeas
      exact Eventually.of_forall (fun q => nativeScalarAction_allJet_norm_bound
        S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint
        p j (actualRegularBand S (phi := phi) M c) b.val.val
        (actualRegularBand_contMDiff S hphi M c) b.val.property.1 (fun _ => 1) q)
    _ ≤ (2 : ℝ≥0∞)^j * (‖actualBandFiniteBound S hS hphi k‖ₑ * Q) :=
      nativeLeibnizConvolution_eLpNorm_two_bound S.measure j A (fun l q => ‖J l q‖)
        (‖actualBandFiniteBound S hS hphi k‖ₑ * Q) hproducts
    _ = _ := by rw [mul_assoc]

/-- Multiplication stays in the original smooth finite-norm orbifold
core. Compact support of the original tensor is never assumed. -/
def actualBandCore (p k : ℕ) (c : ℝ) (hc : actualBandStart S hS hphi ≤ c)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  refine ⟨⟨actualBandTensor S (delta := delta) (phi := phi) c b.val.val,
    actualBandTensor_smooth S hphi p c b.val.val b.val.property.1,?_⟩,
    actualBandTensor_orbifold S hphi p c b.val.val b.property⟩
  intro j
  apply (actualBand_coreJet_restricted_L2_bound S hS hphi p k j.val (by omega)
    c hc b).trans_lt
  apply ENNReal.mul_lt_top (by finiteness)
  apply ENNReal.sum_lt_top.mpr
  intro l hl
  exact ((b.val.property.2 l).restrict _).eLpNorm_lt_top

theorem actualBandCore_value (p k : ℕ) (c : ℝ) (hc : actualBandStart S hS hphi ≤ c)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) :
    (actualBandCore S hS hphi p k c hc b).val.val =
      actualBandTensor S (delta := delta) (phi := phi) c b.val.val := rfl

#print axioms actualBand_coreJet_restricted_L2_bound
#print axioms actualBandCore

end KnotHolonomy.ContractRevision20261029.ActualRegularBandCore
end
