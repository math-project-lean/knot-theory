import KnotHolonomy.ContractRevision20261021.CompletedHodgePhysical
import KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
import KnotHolonomy.ContractRevision20261021.ScalarTarget

/-!
The original inverse-Gram Hodge formula is an involution, and its literal
self-dual projection on the completed alternating core lands in the EXACT
prescribed scalar-plus-self-dual target closure.  Membership is witnessed by
one sequence of genuine self-dual cores.  This does not replace that target
by a maximal weak space or assume that an arbitrary rank-two jet is a form.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualSelfDualTarget
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261021.ActualTwoFormCore
open KnotHolonomy.ContractRevision20261021.ActualHodgeCoreAlgebra
open KnotHolonomy.ContractRevision20261021.CompletedHodge
open KnotHolonomy.ContractRevision20261021.CompletedHodgePhysical
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra

section HodgeInvolution
variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (g : ASDGeometry.Metric G)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The original six oriented coefficients determine the actual two-form. -/
theorem actualTwoForm_eq_of_metricCoefficients (q : ASDGeometry.Complement G)
    (A B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F)
    (h : actualTwoFormFrameCoefficient A (CovariantSobolev.metricFrame g q) =
      actualTwoFormFrameCoefficient B (CovariantSobolev.metricFrame g q)) : A = B := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let e := CovariantSobolev.metricFrame g q
  have hall (i j : Fin 4) : A ![e i, e j] = B ![e i, e j] := by
    rw [KnotHolonomy.ContractRevision20261021.ActualHodgeSmoothTensor.actualTwoForm_pairExpansion A e i j,
      KnotHolonomy.ContractRevision20261021.ActualHodgeSmoothTensor.actualTwoForm_pairExpansion B e i j]
    apply Finset.sum_congr rfl
    intro l hl
    exact congrArg (fun t : F =>
      KnotHolonomy.ContractRevision20261021.ActualHodgeSmoothTensor.pairEntryWeight i j l • t)
      (congrFun h l)
  apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  apply tensor_eq_of_metricFrame_eq (V := fun _ => F) g q
  intro index
  have hi : (fun j : Fin 2 => CovariantSobolev.metricFrame g q (index j)) =
      ![e (index 0), e (index 1)] := by
    funext j
    fin_cases j <;> rfl
  change A (fun j => CovariantSobolev.metricFrame g q (index j)) =
    B (fun j => CovariantSobolev.metricFrame g q (index j))
  rw [hi]
  exact hall (index 0) (index 1)

/-- Involution is proved from the ORIGINAL metric formula and its actual
orientation sign, rather than introduced as an operator certificate. -/
theorem actualHodgeAt_twice (q : ASDGeometry.Complement G)
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) :
    ASDGeometry.hodgeAt G g q (ASDGeometry.hodgeAt G g q A) = A := by
  apply actualTwoForm_eq_of_metricCoefficients G g q
  rw [nativeHodgeAt_metricCoefficients, nativeHodgeAt_metricCoefficients]
  funext k
  change nativeOrientationSign G q •
    (nativeOrientationSign G q •
      actualTwoFormCoefficientHodge
        (actualTwoFormCoefficientHodge
          (actualTwoFormFrameCoefficient A (CovariantSobolev.metricFrame g q))) k) = _
  rw [smul_smul, ← pow_two, nativeOrientationSign_sq, one_smul,
    actualTwoFormCoefficientHodge_twice]

end HodgeInvolution

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance actualSelfDualMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

def actualSelfDualCore (k : ℕ) (a : TwoFormCore S k) : TwoFormCore S k :=
  twoFormCoreSmul S k (1 / 2 : ℝ)
    (twoFormCoreAdd S k a (hodgeTwoFormCore S hS k a))

theorem actualSelfDualCore_jet (k : ℕ) (a : TwoFormCore S k) :
    twoFormCoreJet S k (actualSelfDualCore S hS k a) =
      (1 / 2 : ℝ) • (twoFormCoreJet S k a +
        twoFormCoreJet S k (hodgeTwoFormCore S hS k a)) := by
  rw [actualSelfDualCore, twoFormCoreJet_smul, twoFormCoreJet_add]

theorem actualSelfDualCore_isSelfDual (k : ℕ) (a : TwoFormCore S k)
    (q : ASDGeometry.Complement S.completion) :
    ASDGeometry.hodgeAt S.completion S.metricData.metric q
      ((actualSelfDualCore S hS k a).form q) =
      (actualSelfDualCore S hS k a).form q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  change ASDGeometry.hodgeAt S.completion S.metricData.metric q
    ((1 / 2 : ℝ) • (a.form q +
      ASDGeometry.hodgeAt S.completion S.metricData.metric q (a.form q))) =
    (1 / 2 : ℝ) • (a.form q +
      ASDGeometry.hodgeAt S.completion S.metricData.metric q (a.form q))
  rw [nativeHodgeAt_smul, nativeHodgeAt_add, actualHodgeAt_twice, add_comm]

/-- The bounded projection retains the original complete finite-jet array. -/
def actualSelfDualCompletion (k : ℕ) : TwoFormSobolev S k →L[ℝ] TwoFormSobolev S k :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (TwoFormSobolev S k) + completedHodge S hS k)

theorem actualSelfDualCompletion_value (k : ℕ) (u : TwoFormSobolev S k) :
    actualSelfDualCompletion S hS k u =
      (1 / 2 : ℝ) • (u + completedHodge S hS k u) := rfl

theorem actualSelfDualCompletion_norm_bound (k : ℕ) (u : TwoFormSobolev S k) :
    ‖actualSelfDualCompletion S hS k u‖ ≤
      ((1 + ((k + 1 : ℕ) : ℝ)) / 2) * ‖u‖ := by
  rw [actualSelfDualCompletion_value, norm_smul]
  have hn : ‖completedHodge S hS k u‖ ≤ ((k + 1 : ℕ) : ℝ) * ‖u‖ :=
    completedHodgeValue_norm_bound S hS k u
  calc
    _ ≤ ‖(1 / 2 : ℝ)‖ * (‖u‖ + ‖completedHodge S hS k u‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ ≤ ‖(1 / 2 : ℝ)‖ * (‖u‖ + ((k + 1 : ℕ) : ℝ) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hn) (norm_nonneg _)
    _ = _ := by norm_num; ring

theorem actualSelfDualCore_in_targetCore (m : ℕ) (a : TwoFormCore S (m - 1)) :
    WithLp.toLp 2
      ((0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace S.measure 0 (m - 1)),
        twoFormCoreJet S (m - 1) (actualSelfDualCore S hS (m - 1) a)) ∈
      KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetCoreSet
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint m := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let p := actualSelfDualCore S hS (m - 1) a
  refine ⟨revisedOrbifoldCoreZero S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 0 (m - 1), p.core, p.form, ?_, ?_⟩
  · rw [revisedJetMap_zero]
  · intro q
    exact ⟨congrFun p.tensor_eq q, actualSelfDualCore_isSelfDual S hS (m - 1) a q⟩

/-- The exact self-dual target closure is reached by projecting the SAME
alternating core sequence, with simultaneous convergence of every finite jet. -/
theorem actualSelfDualCompletion_in_target (m : ℕ) (u : TwoFormSobolev S (m - 1)) :
    WithLp.toLp 2
      ((0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace S.measure 0 (m - 1)),
        (actualSelfDualCompletion S hS (m - 1) u).val) ∈
      KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSet
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint m := by
  obtain ⟨a, ha⟩ := twoFormSobolev_core_sequence S (m - 1) u
  have hh := completedHodge_of_core_sequence S hS (m - 1) u a ha
  have hp : Tendsto
      (fun n => twoFormCoreJet S (m - 1) (actualSelfDualCore S hS (m - 1) (a n)))
      atTop (𝓝 (actualSelfDualCompletion S hS (m - 1) u).val) := by
    simp only [actualSelfDualCore_jet]
    exact (ha.add hh).const_smul (1 / 2 : ℝ)
  have hi : Continuous (fun x : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace
      S.measure 2 (m - 1) => WithLp.toLp 2
        ((0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace S.measure 0 (m - 1)), x)) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk continuous_id)
  apply isClosed_closure.mem_of_tendsto ((hi.tendsto _).comp hp)
  exact Eventually.of_forall (fun n => subset_closure
    (actualSelfDualCore_in_targetCore S hS m (a n)))

/-- The completed output represents the self-dual part of the SAME physical
form, including the Lp almost-everywhere identities for addition and scaling. -/
theorem actualSelfDualCompletion_physical (k : ℕ) (u : TwoFormSobolev S k)
    (F : KnotHolonomy.FullContracts20261013.ASDClosedGraph.TwoForm S.bundle)
    (hF : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val
      S.nativeAdjoint 2 k (fun _ => 1) (twoFormSobolevOriginal S k u)
      (fun q => (F q).toContinuousMultilinearMap)) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val
      S.nativeAdjoint 2 k (fun _ => 1)
      (twoFormSobolevOriginal S k (actualSelfDualCompletion S hS k u))
      (fun q => (KnotHolonomy.FullContracts20261013.ASDClosedGraph.selfDualPart
        S.bundle S.metricData.metric F q).toContinuousMultilinearMap) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hh := completedHodge_physicalRealization S hS k u F hF
  have hadd := revisedPhysicalRealization_add S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 2 k (fun _ => 1)
    (twoFormSobolevOriginal S k u)
    (twoFormSobolevOriginal S k (completedHodge S hS k u))
    (fun q => (F q).toContinuousMultilinearMap)
    (fun q => (ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)).toContinuousMultilinearMap) hF hh
  have hhalf := revisedPhysicalRealization_smul S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 2 k (fun _ => 1) (1 / 2 : ℝ)
    _ _ hadd
  exact hhalf

#print axioms actualHodgeAt_twice
#print axioms actualSelfDualCore_isSelfDual
#print axioms actualSelfDualCompletion_norm_bound
#print axioms actualSelfDualCompletion_in_target
#print axioms actualSelfDualCompletion_physical

end KnotHolonomy.ContractRevision20261029.ActualSelfDualTarget
