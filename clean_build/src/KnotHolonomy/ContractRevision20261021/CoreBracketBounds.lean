import KnotHolonomy.ContractRevision20261021.CoreJetNormBounds
import KnotHolonomy.ContractRevision20261020.NativeNormProductBounds
import KnotHolonomy.ContractRevision20261021.ActualTensorCommutatorJets


/-!
E21 UNVERIFIED DRAFT. The same physical native tensor and its full covariant
jet family are used. All global vector coefficient norms and core carriers
are the E21 Borel versions. Only pointwise scalar bounds are reused across
the old/new representation boundary. No new Raw assumption, old/new MemLp
equivalence, boundedness conclusion as input, or index conclusion is added.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261021.CoreBracketBounds
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus KnotHolonomy.ContractRevision20261021.CoreJetNormBounds KnotHolonomy.ContractRevision20261020.NativeNormProductBounds

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalCoreBracketBoundsMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

include hS in
theorem originalCoreJet_product_norm_bound (p r k : ℕ) (hk : 2 ≤ k)
    (j : ℕ) (hj : j ≤ k) (i : Fin (j+1)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k)
        (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint r (k+1)),
      eLpNorm (fun q =>
        ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val i.val q‖ *
        ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) b.val.val (j-i.val) q‖) 2 S.measure ≤
      C * ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k a‖ₑ *
      ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint r (k+1) b‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  by_cases hi : i.val < k
  · obtain ⟨La,hLa,hLaBound⟩ := KnotHolonomy.ContractRevision20261021.CoreJetNormBounds.originalCoreJet_global_L4_jet_norm_bound S hS p k i.val hi
    obtain ⟨Lb,hLb,hLbBound⟩ := KnotHolonomy.ContractRevision20261021.CoreJetNormBounds.originalCoreJet_global_L4_jet_norm_bound S hS r (k+1)
      (j-i.val) (by omega)
    refine ⟨La*Lb,ENNReal.mul_lt_top hLa hLb,?_⟩
    intro a b
    let aa := KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val i.val
    let bb := KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) b.val.val (j-i.val)
    have ha : AEStronglyMeasurable aa S.measure :=
      (a.val.property.2 ⟨i.val,by omega⟩).aestronglyMeasurable
    have hb : AEStronglyMeasurable bb S.measure :=
      (b.val.property.2 ⟨j-i.val,by omega⟩).aestronglyMeasurable
    calc
      _ ≤ eLpNorm aa 4 S.measure * eLpNorm bb 4 S.measure :=
        nativeNormProduct_eLpNorm_two_le_four S.measure aa bb ha hb
      _ ≤ (La * ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k a‖ₑ) * eLpNorm bb 4 S.measure :=
        _root_.mul_le_mul_left (hLaBound a) _
      _ ≤ (La * ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k a‖ₑ) *
          (Lb * ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint r (k+1) b‖ₑ) :=
        _root_.mul_le_mul_right (hLbBound b) _
      _ = _ := by ac_rfl
  · have hik : i.val = k := by omega
    have hi0 : j-i.val = 0 := by omega
    obtain ⟨Lb,hLb,hLbBound⟩ := KnotHolonomy.ContractRevision20261021.CoreJetNormBounds.originalCoreJet_global_Linfty_jet_norm_bound S hS r (k+1)
      0 (by omega)
    refine ⟨Lb,hLb,?_⟩
    intro a b
    let aa := KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val i.val
    let bb := KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) b.val.val (j-i.val)
    have ha : AEStronglyMeasurable aa S.measure :=
      (a.val.property.2 ⟨i.val,by omega⟩).aestronglyMeasurable
    have hb : AEStronglyMeasurable bb S.measure :=
      (b.val.property.2 ⟨j-i.val,by omega⟩).aestronglyMeasurable
    have hbtop : eLpNorm bb ⊤ S.measure ≤
        Lb * ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint r (k+1) b‖ₑ := by
      dsimp only [bb]
      rw [hi0]
      exact hLbBound b
    calc
      _ ≤ eLpNorm aa 2 S.measure * eLpNorm bb ⊤ S.measure :=
        nativeNormProduct_eLpNorm_two_le_top S.measure aa bb ha hb
      _ ≤ ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k a‖ₑ * eLpNorm bb ⊤ S.measure :=
        _root_.mul_le_mul_left (KnotHolonomy.ContractRevision20261021.CoreJetNormBounds.originalCoreJet_L2_le_jet_norm S p k ⟨i.val,by omega⟩ a) _
      _ ≤ ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k a‖ₑ *
          (Lb * ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint r (k+1) b‖ₑ) :=
        _root_.mul_le_mul_right hbtop _
      _ = _ := by ac_rfl

include hS in
theorem originalCoreBracket_global_jet_norm_bound (p r k : ℕ) (hk : 2 ≤ k)
    (j : ℕ) (hj : j ≤ k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k)
        (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint r (k+1)),
      eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (nativeTensorCommutator S.bundle a.val.val b.val.val) j)
        2 S.measure ≤
      C * ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k a‖ₑ *
      ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint r (k+1) b‖ₑ := by
  classical
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  choose C hC hbound using KnotHolonomy.ContractRevision20261021.CoreBracketBounds.originalCoreJet_product_norm_bound S hS p r k hk j hj
  let Csum := ∑ i : Fin (j+1), C i
  have hCsum : Csum < ⊤ := ENNReal.sum_lt_top.mpr (fun i _ => hC i)
  refine ⟨(2 : ℝ≥0∞)^(j+1)*Csum,ENNReal.mul_lt_top (by finiteness) hCsum,?_⟩
  intro a b
  let N := ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k a‖ₑ
  let M := ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint r (k+1) b‖ₑ
  have hprod (i l : ℕ) (hil : i+l=j) :
      eLpNorm (fun q =>
        ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val i q‖ *
        ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) b.val.val l q‖) 2 S.measure ≤ Csum*N*M := by
    let ii : Fin (j+1) := ⟨i,by omega⟩
    have hh :
        eLpNorm (fun q =>
          ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
            KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val i q‖ *
          ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
            KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) b.val.val l q‖) 2 S.measure ≤ C ii*N*M := by
      have ht := hbound ii a b
      dsimp only [ii] at ht
      rw [show j-i=l by omega] at ht
      exact ht
    have hCi : C ii ≤ Csum := Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ ii)
    exact hh.trans (_root_.mul_le_mul_left (_root_.mul_le_mul_left hCi N) M)
  have h := KnotHolonomy.ContractRevision20261021.ActualTensorCommutatorJets.actualTensorCommutator_allJet_eLpNorm_two_bound S.bundle S.adjoint S.metricData.metric
    S.reference S.nativeAdjoint S.measure j a.val.val b.val.val a.val.property.1 b.val.property.1
    (Csum*N*M) hprod
  simpa only [mul_assoc] using h

include hS in
theorem originalCoreBracket_global_jet_memLp_two (p r k : ℕ) (hk : 2 ≤ k)
    (j : ℕ) (hj : j ≤ k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k)
      (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint r (k+1)),
    MemLp (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (nativeTensorCommutator S.bundle a.val.val b.val.val) j)
      2 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,hbound⟩ := KnotHolonomy.ContractRevision20261021.CoreBracketBounds.originalCoreBracket_global_jet_norm_bound S hS p r k hk j hj
  intro a b
  exact (hbound a b).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top hC (by finiteness)) (by finiteness))

#print axioms originalCoreJet_product_norm_bound
#print axioms originalCoreBracket_global_jet_norm_bound
#print axioms originalCoreBracket_global_jet_memLp_two

end KnotHolonomy.ContractRevision20261021.CoreBracketBounds
