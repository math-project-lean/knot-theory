import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreBracketBounds
import KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorCommutator
import KnotHolonomy.ContractRevision20261020.NativeFiniteJetNorm

/-! The actual bracket is now an element of the original target-degree
orbifold core, with its original whole-jet Hilbert norm controlled by the
two unchanged input core norms. Its tensor value is the literal bracket. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCoreBracket
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeCovariantCalculus NativeOriginalCoreBracketBounds NativeOrbifoldTensorCommutator
open NativeFiniteJetNorm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalCoreBracketMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

def originalCoreTensorCommutator (p r k : ℕ) (hk : 2 ≤ k)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1)) :
    ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint (p+r) k := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  refine ⟨⟨nativeTensorCommutator S.bundle a.val.val b.val.val,
    nativeTensorCommutator_smooth S.bundle S.adjoint a.val.val b.val.val
      a.val.property.1 b.val.property.1,?_⟩,
    nativeTensorCommutator_orbifold S.bundle S.atlas a.val.val b.val.val a.property b.property⟩
  intro j
  exact originalCoreBracket_global_jet_memLp_two S hS p r k hk j.val (by omega) a b

theorem originalCoreTensorCommutator_value (p r k : ℕ) (hk : 2 ≤ k)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k)
    (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint r (k+1)) :
    (originalCoreTensorCommutator S hS p r k hk a b).val.val =
      nativeTensorCommutator S.bundle a.val.val b.val.val := rfl

include hS in
theorem originalCoreTensorCommutator_jetMap_norm_bound (p r k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k)
        (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint r (k+1)),
      ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint (p+r) k
          (originalCoreTensorCommutator S hS p r k hk a b)‖ₑ ≤
      C * ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k a‖ₑ *
      ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint r (k+1) b‖ₑ := by
  classical
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hcoordinate (j : Fin (k+1)) := originalCoreBracket_global_jet_norm_bound
    S hS p r k hk j.val (by omega)
  choose C hC hbound using hcoordinate
  refine ⟨∑ j, C j,ENNReal.sum_lt_top.mpr (fun j _ => hC j),?_⟩
  intro a b
  let c := originalCoreTensorCommutator S hS p r k hk a b
  have heq (j : Fin (k+1)) :
      ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint (p+r) k c j‖ₑ =
      eLpNorm (weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) (nativeTensorCommutator S.bundle a.val.val b.val.val)
          j.val) 2 S.measure := Lp.enorm_toLp (c.val.property.2 j)
  calc
    _ ≤ ∑ j : Fin (k+1), ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint (p+r) k c j‖ₑ := nativeFiniteJet_enorm_le_sum _
    _ ≤ ∑ j : Fin (k+1), C j *
        ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k a‖ₑ *
        ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint r (k+1) b‖ₑ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [heq]
      exact hbound j a b
    _ = _ := by simp only [Finset.sum_mul]

end KnotHolonomy.ContractRevision20261020.NativeOriginalCoreBracket
