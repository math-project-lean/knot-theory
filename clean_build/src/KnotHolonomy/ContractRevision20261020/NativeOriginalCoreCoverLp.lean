import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreCoverJets
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorDifferenceLp
import KnotHolonomy.ContractRevision20261020.NativeSmoothCoreWeakAdmission
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Actual compact full-cover L2 membership and Cauchy estimates for
the ONE jet family of each original orbifold-core member. The limiting
assumption is exactly convergence of the original jetMap in its original
finite L2 product; every cover estimate is derived from that same map. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCoreCoverLp
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open NativeOriginalCoreCoverJets NativeNormalCoverTensorLp NativeNormalCoverTensorDifferenceLp
open NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
theorem originalCoreCoverTensorJet_memLp
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (degree k : ℕ)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (j : Fin (k+1)) :
    letI : NormedAddCommGroup
        (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
      ContinuousMultilinearMap.normedAddCommGroup
    MemLp (originalCoreCoverTensorJet S hS s degree k a j.val) 2 (volume.restrict P) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let T := nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
    S.nativeAdjoint.val S.nativeAdjoint.property.1 a.val.val a.val.property.1 j.val
  have hjet := originalCoreCoverTensorJet_spec S hS s degree k a j.val
  have hN : MemLp (fun q => ‖weightedTensor AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) T.val q‖) 2 S.measure := by
    dsimp only [T]
    rw [nativeSmoothTensorJet_weighted_eq]
    exact (a.val.property.2 j).norm
  obtain ⟨C,hC,hbound⟩ := actualNormalCoverTensor_compact_L2_bound S hS q₀ s P hP hsub
    (tensorRank degree j.val)
  have h := hbound T.val (originalCoreCoverTensorJet S hS s degree k a j.val) hjet.1 hjet.2
    (hN.mono_measure Measure.restrict_le_self).aestronglyMeasurable
  have hglobal := h.trans (mul_le_mul' le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self))
  exact hglobal.trans_lt (ENNReal.mul_lt_top hC hN.eLpNorm_lt_top)

include hS in
theorem originalCoreCoverTensorJet_difference_bound
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (degree k : ℕ) (j : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    letI : NormedAddCommGroup
        (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j) => Model 4) AdjointModel) :=
      ContinuousMultilinearMap.normedAddCommGroup
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ a b :
      ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k,
      eLpNorm (originalCoreCoverTensorJet S hS s degree k a j -
        originalCoreCoverTensorJet S hS s degree k b j) 2 (volume.restrict P) ≤ C *
          eLpNorm (fun q => ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
            ASDDomains.coefficientBasis (fun _ => 1) a.val.val j q -
            weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
              ASDDomains.coefficientBasis (fun _ => 1) b.val.val j q‖) 2 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  obtain ⟨C,hC,hbound⟩ := actualNormalCoverTensor_compact_difference_L2_bound S hS q₀ s P hP hsub
    (tensorRank degree j)
  refine ⟨C,hC,?_⟩
  intro a b
  let A := nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
    S.nativeAdjoint.val S.nativeAdjoint.property.1 a.val.val a.val.property.1 j
  let B := nativeSmoothTensorJet AdjointModel ASDDomains.coefficientBasis S.metricData.metric
    S.nativeAdjoint.val S.nativeAdjoint.property.1 b.val.val b.val.property.1 j
  have ha := originalCoreCoverTensorJet_spec S hS s degree k a j
  have hb := originalCoreCoverTensorJet_spec S hS s degree k b j
  have h := hbound A.val B.val A.property B.property
    (originalCoreCoverTensorJet S hS s degree k a j) (originalCoreCoverTensorJet S hS s degree k b j)
    ha.1 hb.1 ha.2 hb.2
  simpa only [A,B,nativeSmoothTensorJet_weighted_eq] using h

include hS in
theorem originalCoreCoverTensorJet_cauchy_L2
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (degree k : ℕ)
    (sequence : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    (u : ASDDomains.JetSpace S.measure degree k)
    (hconv : Tendsto (fun N => ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k (sequence N)) atTop (𝓝 u)) (j : Fin (k+1)) :
    letI : NormedAddCommGroup
        (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
      ContinuousMultilinearMap.normedAddCommGroup
    Tendsto (fun N : ℕ × ℕ => eLpNorm
      (originalCoreCoverTensorJet S hS s degree k (sequence N.1) j.val -
        originalCoreCoverTensorJet S hS s degree k (sequence N.2) j.val) 2 (volume.restrict P)) atTop (𝓝 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (tensorRank degree j.val) => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  have hcoordinate : Tendsto (fun N => ASDDomains.jetMap S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k (sequence N) j) atTop (𝓝 (u j)) :=
    ((PiLp.continuous_apply 2
      (fun l : Fin (k+1) => Lp (JetValue (n := 4) (r := ASDDomains.coefficientDimension) degree l.val)
        2 S.measure) j).tendsto u).comp hconv
  let v := fun N => ASDDomains.jetMap S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k (sequence N) j
  have hpair := (Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm v).mp hcoordinate.cauchySeq
  have hcoerce (N : ℕ) : (fun q => v N q) =ᵐ[S.measure]
      weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (sequence N).val.val j.val :=
    ((sequence N).val.property.2 j).coeFn_toLp
  have hscalar : Tendsto (fun N : ℕ × ℕ => eLpNorm
      (fun q => ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (sequence N.1).val.val j.val q -
        weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) (sequence N.2).val.val j.val q‖) 2 S.measure)
        atTop (𝓝 0) := by
    apply hpair.congr'
    apply Eventually.of_forall
    intro N
    have hnorm : (fun q => ‖v N.1 q - v N.2 q‖) =ᵐ[S.measure]
        (fun q => ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) (sequence N.1).val.val j.val q -
          weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
            ASDDomains.coefficientBasis (fun _ => 1) (sequence N.2).val.val j.val q‖) := by
      filter_upwards [hcoerce N.1,hcoerce N.2] with q hq₁ hq₂
      simp only [hq₁,hq₂]
    exact (eLpNorm_norm _ ((Lp.aestronglyMeasurable (v N.1)).sub
      (Lp.aestronglyMeasurable (v N.2)))).symm.trans (eLpNorm_congr_ae hnorm)
  obtain ⟨C,hC,hbound⟩ := originalCoreCoverTensorJet_difference_bound S hS q₀ s P hP hsub degree k j.val
  have hupper := ENNReal.Tendsto.const_mul hscalar (Or.inr hC.ne)
  simp only [mul_zero] at hupper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => bot_le) (fun N => hbound (sequence N.1) (sequence N.2))

#print axioms originalCoreCoverTensorJet_memLp
#print axioms originalCoreCoverTensorJet_difference_bound
#print axioms originalCoreCoverTensorJet_cauchy_L2

end KnotHolonomy.ContractRevision20261020.NativeOriginalCoreCoverLp
