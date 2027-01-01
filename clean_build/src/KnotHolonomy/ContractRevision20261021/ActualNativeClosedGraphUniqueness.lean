import KnotHolonomy.ContractRevision20261021.ActualNativeGraphCoefficientBound
import KnotHolonomy.ContractRevision20261021.OriginalCoreWeakAdmission
import KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
import KnotHolonomy.ContractRevision20261021.GraphSubmodules
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeGraphPointwiseLimit
import Mathlib.Topology.Sequences

/-! UNVERIFIED SOURCE CANDIDATE. The literal E21 canonical graph closure is
single-valued by ONE common subsequence of its SAME input and two target
coefficient sequences. The rough background stays fixed. The generic old
subsequence theorem is used on the new vector functions; no old vector Lp
admission is reused. This proves closability, not full-domain realization or
Fredholmness. Original geometry, weights and all witnesses are preserved. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualNativeClosedGraphUniqueness
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.OriginalCoreWeakAdmission
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.GraphSubmodules
open KnotHolonomy.ContractRevision20261021.ActualNativeGraphCoefficientBound
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)
  (g : ASDGeometry.Metric G) (mu : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

local instance nativeClosedGraphUniqueMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

/-- Every included literal original jet tends to the zero function when the
full original core jet tends to zero. Quotient representatives are handled a.e. -/
theorem originalCore_weightedJet_zero_tendsto
    (degree k : ℕ)
    (a : ℕ → KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore E J atlas g mu Aref.val.val Dref degree k)
    (h : Tendsto (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g mu Aref.val.val Dref
      degree k (a N)) atTop (𝓝 0)) (j : Fin (k+1)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    Tendsto (fun N => eLpNorm
      (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (a N).val.val j.val - 0) 2 mu) atTop (𝓝 0) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hc := originalCoreJet_coefficient_tendsto E J atlas g mu Aref Dref degree k a 0 h j
  apply hc.congr
  intro N
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_zero
    (E := JetValue (n := 4) (r := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) degree j.val)
    (p := (2 : ℝ≥0∞)) (μ := mu)] with q hq
  change KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun _ => 1) (a N).val.val j.val q -
      (0 : Lp (JetValue (n := 4) (r := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) degree j.val) 2 mu) q =
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (fun _ => 1) (a N).val.val j.val q - 0
  rw [hq]
  simp only [Pi.zero_apply]

/-- Genuine vertical uniqueness for the entire actual canonical graph closure.
The background a is the same arbitrary actual tensor at every stage; no
background smoothness, independent representative or L4 premise is introduced. -/
theorem originalNativeClosedGraph_vertical_unique
    (hmu : ASDGeometry.MetricVolumeCondition G g mu)
    (m : ℕ) (hm : 1 ≤ m)
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (a : ASDAdjoint.CovariantTensor E 1)
    {v : KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m × KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m}
    (hv : v ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.ClosedGraph E J atlas g mu Aref Dref m phi a)
    (hx : v.1 = 0) : v.2 = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  obtain ⟨s,hs,hconv⟩ := mem_closure_iff_seq_limit.mp hv
  have hsame := fun N => originalNativeCoreGraph_zeroJet_coefficient_bound
    E J atlas g mu Aref Dref m h a (hs N)
  choose b u0 u2 hb hu hbound using hsame
  have hinput : Tendsto
      (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g mu Aref.val.val Dref 1 m (b N))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,hb,hx] using (continuous_fst.tendsto v).comp hconv
  have htarget : Tendsto
      (fun N => WithLp.toLp 2 ((u0 N).val,(u2 N).val)) atTop (𝓝 v.2) := by
    simpa only [Function.comp_def,hu] using (continuous_snd.tendsto v).comp hconv
  have htarget0 : Tendsto (fun N => (u0 N).val) atTop (𝓝 (WithLp.ofLp v.2).1) :=
    ((continuous_fst.comp (WithLp.homeomorphProd 2 _ _).continuous).tendsto v.2).comp htarget
  have htarget2 : Tendsto (fun N => (u2 N).val) atTop (𝓝 (WithLp.ofLp v.2).2) :=
    ((continuous_snd.comp (WithLp.homeomorphProd 2 _ _).continuous).tendsto v.2).comp htarget
  have hy0 : (WithLp.ofLp v.2).1 ∈
      KnotHolonomy.ContractRevision20261021.ASDDomains.SobolevJetSet E J atlas g mu Aref.val.val Dref 0 (m-1) :=
    (revisedSobolevSubmodule_isClosed E atlas J g mu Aref.val.val Dref 0 (m-1)).mem_of_tendsto
      htarget0 (Eventually.of_forall (fun N => (u0 N).property))
  have hy2 : (WithLp.ofLp v.2).2 ∈
      KnotHolonomy.ContractRevision20261021.ASDDomains.SobolevJetSet E J atlas g mu Aref.val.val Dref 2 (m-1) :=
    (revisedSobolevSubmodule_isClosed E atlas J g mu Aref.val.val Dref 2 (m-1)).mem_of_tendsto
      htarget2 (Eventually.of_forall (fun N => (u2 N).property))
  let y0 : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g mu Aref.val.val Dref 0 (m-1) :=
    ⟨(WithLp.ofLp v.2).1,hy0⟩
  let y2 : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g mu Aref.val.val Dref 2 (m-1) :=
    ⟨(WithLp.ofLp v.2).2,hy2⟩
  have hb0 : Tendsto (fun N => eLpNorm
      (KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient E J g
        (b N).val.val - 0) 2 mu) atTop (𝓝 0) := by
    have hh := originalCore_zero_target_tendsto E J atlas g mu Aref Dref 1 m b hinput
    simpa only [sub_zero] using hh
  have hb1 := originalCore_weightedJet_zero_tendsto E J atlas g mu Aref Dref 1 m b hinput
    ⟨1,Nat.lt_succ_of_le hm⟩
  have hzero0 : Tendsto
      (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref 0 (m-1) (u0 N))
      atTop (𝓝 (KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref 0 (m-1) y0)) :=
    ((PiLp.continuous_apply 2 _ 0).tendsto y0.val).comp htarget0
  have hzero2 : Tendsto
      (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref 2 (m-1) (u2 N))
      atTop (𝓝 (KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref 2 (m-1) y2)) :=
    ((PiLp.continuous_apply 2 _ 0).tendsto y2.val).comp htarget2
  have hLp0 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref 0 (m-1) (u0 N))
    (KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref 0 (m-1) y0)).mp hzero0
  have hLp2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun N => KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref 2 (m-1) (u2 N))
    (KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref 2 (m-1) y2)).mp hzero2
  have hout := nativeGraph_squared_bound_zero_of_L2_limits mu
    (fun N => KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient E J g
      (b N).val.val)
    (fun N => KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (fun _ => 1) (b N).val.val 1)
    (fun N => (KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref 0 (m-1) (u0 N) :
      ASDGeometry.Complement G → _))
    (fun N => (KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref 2 (m-1) (u2 N) :
      ASDGeometry.Complement G → _))
    (KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref 0 (m-1) y0)
    (KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref 2 (m-1) y2)
    (fun q => ‖KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient E J g a q‖)
    (fun q => ∑ i : Fin 4, (mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q
      (metricFrame g q i))^2)
    hb0 hb1 hLp0 hLp2 hbound
  have hz0 : KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref 0 (m-1) y0 = 0 := by
    apply Lp.ext
    filter_upwards [hout,Lp.coeFn_zero
      (JetValue (n := 4) (r := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) 0 0) 2 mu] with q hq hzq
    exact hq.1.trans hzq.symm
  have hz2 : KnotHolonomy.ContractRevision20261021.ASDDomains.zeroJet E J atlas g mu Aref.val.val Dref 2 (m-1) y2 = 0 := by
    apply Lp.ext
    filter_upwards [hout,Lp.coeFn_zero
      (JetValue (n := 4) (r := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) 2 0) 2 mu] with q hq hzq
    exact hq.2.trans hzq.symm
  have hy0zero : y0 = revisedSobolevZero E atlas J g mu Aref.val.val Dref 0 (m-1) := by
    apply originalZeroJetFaithfulGoal E J atlas g mu Aref.val.val Dref hmu 0 (m-1)
    exact hz0
  have hy2zero : y2 = revisedSobolevZero E atlas J g mu Aref.val.val Dref 2 (m-1) := by
    apply originalZeroJetFaithfulGoal E J atlas g mu Aref.val.val Dref hmu 2 (m-1)
    exact hz2
  have hval0 : (WithLp.ofLp v.2).1 = 0 := congrArg Subtype.val hy0zero
  have hval2 : (WithLp.ofLp v.2).2 = 0 := congrArg Subtype.val hy2zero
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext hval0 hval2

/-- The actual canonical native closure has one output per input. This is
derived from genuine closure convergence, not from core uniqueness alone. -/
theorem originalNativeClosedGraph_output_unique
    (hmu : ASDGeometry.MetricVolumeCondition G g mu)
    (m : ℕ) (hm : 1 ≤ m)
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (a : ASDAdjoint.CovariantTensor E 1)
    {v w : KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m × KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m}
    (hv : v ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.ClosedGraph E J atlas g mu Aref Dref m phi a)
    (hw : w ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.ClosedGraph E J atlas g mu Aref Dref m phi a)
    (hx : v.1 = w.1) : v.2 = w.2 := by
  have hsub := (revisedNativeClosedGraphSubmodule E J atlas g mu Aref Dref m phi h.1.1 a).sub_mem hv hw
  have hfirst : (v-w).1 = 0 := by
    change v.1-w.1 = 0
    rw [hx,sub_self]
  have hsecond := originalNativeClosedGraph_vertical_unique E J atlas g mu Aref Dref
    hmu m hm h a hsub hfirst
  exact sub_eq_zero.mp hsecond

#print axioms originalCore_weightedJet_zero_tendsto
#print axioms originalNativeClosedGraph_vertical_unique
#print axioms originalNativeClosedGraph_output_unique

end KnotHolonomy.ContractRevision20261021.ActualNativeClosedGraphUniqueness
