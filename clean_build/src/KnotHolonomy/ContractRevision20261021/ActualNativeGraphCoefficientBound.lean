import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeOutputIdentification
import KnotHolonomy.ContractRevision20261021.ASDLinearization
import KnotHolonomy.ContractRevision20261021.CoreGraphSequence
import KnotHolonomy.ContractRevision20261021.TensorReconstruction

/-! UNVERIFIED SOURCE CANDIDATE. Same actual input core, target representatives,
native expression and positive regular phi. Physical pointwise conjugation
identities are unchanged. Only scalar norm identities transfer old estimates;
all vector coefficients and completion carriers below are the E21 Borel ones.
No global operator bound, Realizes, Fredholm or index premise is introduced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualNativeGraphCoefficientBound
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)
  (g : ASDGeometry.Metric G) (mu : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

local instance nativeGraphZeroMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

/-- Locality of the new actual coefficient map, with no vector Lp transfer. -/
theorem nativeOutputTensorCoefficient_congr_at {degree : ℕ}
    (a b : ASDAdjoint.CovariantTensor E degree) (q : ASDGeometry.Complement G)
    (hq : a q = b q) :
    KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient E J g a q =
      KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient E J g b q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  unfold KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedTensorCoefficients
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient
  rw [hq]

/-- Scalar multiplication at the SAME point; chi need not be constant. -/
theorem nativeTensorCoefficient_smul_variable {degree : ℕ}
    (chi : ASDGeometry.Complement G → ℝ) (a : ASDAdjoint.CovariantTensor E degree)
    (q : ASDGeometry.Complement G) :
    KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient E J g
        (fun x => chi x • a x) q =
      chi q • KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient E J g a q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  calc
    _ = KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient E J g
        ((chi q) • a) q :=
      nativeOutputTensorCoefficient_congr_at E J g _ _ q rfl
    _ = _ := congrFun
      (KnotHolonomy.ContractRevision20261021.TensorReconstruction.weightedTensor_smul
        ASDAdjoint.AdjointModel g KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (chi q) a) q

/-- Only scalar intrinsic norms cross the old/new coordinate boundary. -/
theorem nativeTensorCoefficient_norm_eq_original {degree : ℕ}
    (a : ASDAdjoint.CovariantTensor E degree) (q : ASDGeometry.Complement G) :
    ‖KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient E J g a q‖ =
      ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g a q‖ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original
    ASDAdjoint.AdjointModel g KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun _ => 1) a q

/-- Exact inverse physical coefficient identity for the same positive phi.
This is an a.e. equality to the actual chosen representative of the original
zeroJet Lp class; no pointwise quotient representative law is used. -/
theorem originalPhysicalRealization_inverse_coefficient
    (degree k : ℕ)
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (v : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g mu Aref.val.val Dref degree k)
    (r : ASDAdjoint.CovariantTensor E degree)
    (hr : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization E J atlas g mu Aref.val.val Dref degree k phi v r) :
    KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient E J g
      (fun q => (phi q)⁻¹ • r q) =ᵐ[mu]
      KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref degree k v := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  filter_upwards [hr] with q hq
  change KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient E J g r q =
    phi q • KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref degree k v q at hq
  rw [nativeTensorCoefficient_smul_variable E J g (fun x => (phi x)⁻¹) r q,
    hq, smul_smul, inv_mul_cancel₀ ((h.1.2.1 q).1.ne'), one_smul]

/-- Each original native core-graph point has its actual original input core
and completed target witnesses satisfying this native operator bound. Both
target components remain the very witnesses already present in CoreGraph. -/
theorem originalNativeCoreGraph_zeroJet_coefficient_bound
    (m : ℕ)
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (a : ASDAdjoint.CovariantTensor E 1)
    {v : KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m × KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m}
    (hv : v ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.CoreGraph E J atlas g mu Aref Dref m phi a) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∃ (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore E J atlas g mu Aref Dref m)
      (u0 : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g mu Aref.val.val Dref 0 (m-1))
      (u2 : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g mu Aref.val.val Dref 2 (m-1)),
      v.1 = KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g mu Aref.val.val Dref 1 m b ∧
      v.2 = WithLp.toLp 2 (u0.val, u2.val) ∧
      ∀ᵐ q ∂mu,
        ‖KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref 0 (m-1) u0 q‖^2 +
        ‖KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref 2 (m-1) u2 q‖^2 ≤
        24 * ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) b.val.val 1 q‖^2 +
        96 * ‖KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient E J g a q‖^2 *
          ‖KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient E J g b.val.val q‖^2 +
        24 * (∑ i : Fin 4, (mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q
          (KnotHolonomy.FullContracts20261013.CovariantSobolev.metricFrame g q i))^2) *
          ‖KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient E J g b.val.val q‖^2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  obtain ⟨b, u0, u2, r0, r2, F, hb, hu, ht, hr0, hr2, hF, htrace, hself⟩ := hv
  let B := nativeConjugatedFirstTensor E J g Aref Dref a b.val.val b.val.property.1 phi
  have hu0 := originalPhysicalRealization_inverse_coefficient E J atlas g mu Aref Dref
    0 (m-1) h u0 r0 hr0
  have hu2 := originalPhysicalRealization_inverse_coefficient E J atlas g mu Aref Dref
    2 (m-1) h u2 r2 hr2
  refine ⟨b, u0, u2, hb, hu, ?_⟩
  filter_upwards [hu0, hu2, hF, htrace, hself] with q hu0q hu2q hFq htq hsq
  have h0 := nativeConjugated_trace_output_unique E J g Aref Dref atlas a
    b.val.val b.val.property.1 h r0 q htq
  have h2 := nativeConjugated_selfDual_output_unique E J g Aref Dref atlas a
    b.val.val b.val.property.1 h r2 F q hFq hsq
  have hc0 := nativeOutputTensorCoefficient_congr_at E J g
    (fun r => (phi r)⁻¹ • r0 r) (nativeTensorTraceOutput E g B) q h0
  have hc2 := nativeOutputTensorCoefficient_congr_at E J g
    (fun r => (phi r)⁻¹ • r2 r) (nativeTensorSelfDualOutput E g B) q h2
  have hz0 : KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient E J g
      (nativeTensorTraceOutput E g B) q =
      KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref 0 (m-1) u0 q := hc0.symm.trans hu0q
  have hz2 : KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient E J g
      (nativeTensorSelfDualOutput E g B) q =
      KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref 2 (m-1) u2 q := hc2.symm.trans hu2q
  have hbound := nativeConjugatedOperatorPair_coefficient_sq_bound E J g Aref Dref a
    b.val.val b.val.property.1 phi q
  rw [← hz0, ← hz2]
  simp only [nativeTensorCoefficient_norm_eq_original,
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
      ASDAdjoint.AdjointModel g Dref.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      Dref.property.1 (fun _ => 1) b.val.val b.val.property.1 1 q]
  exact hbound

#print axioms nativeOutputTensorCoefficient_congr_at
#print axioms nativeTensorCoefficient_smul_variable
#print axioms nativeTensorCoefficient_norm_eq_original
#print axioms originalPhysicalRealization_inverse_coefficient
#print axioms originalNativeCoreGraph_zeroJet_coefficient_bound


end KnotHolonomy.ContractRevision20261021.ActualNativeGraphCoefficientBound
