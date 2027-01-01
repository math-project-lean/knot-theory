import KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualPairing
import KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalSelfDualRows

/-! The original full first jet pairs with the metric-dual selfdual test
as exactly the doubled selfdual exterior row. The complete ordered sum,
original antisymmetric derivative and original half-Hodge projection are
retained; no differentiability of the tested tensor is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualJet
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261029.ActualSelfDualTarget
open KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualPairing

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem orderedTwoPairing_half_add_left
    (A B C : V [⋀^Fin 2]→L[ℝ] W) (e : Fin 4 → V) :
    orderedTwoPairing ((1/2 : ℝ) • (A+B)) C e =
      (orderedTwoPairing A C e + orderedTwoPairing B C e)/2 := by
  simp only [orderedTwoPairing,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.add_apply,
    real_inner_smul_left,inner_add_left,mul_add,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem orderedTensor_alternation_pairing {n : ℕ}
    (M F : Fin n → Fin n → W) (hF : ∀ i j, F j i = -F i j) :
    2 * (∑ i : Fin n, ∑ j : Fin n, inner ℝ (M i j) (F i j)) =
      ∑ i : Fin n, ∑ j : Fin n, inner ℝ (M i j-M j i) (F i j) := by
  have hs : (∑ i : Fin n, ∑ j : Fin n, inner ℝ (M j i) (F i j)) =
      -(∑ i : Fin n, ∑ j : Fin n, inner ℝ (M i j) (F i j)) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, -(inner ℝ (M i j) (F i j)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hF i j,inner_neg_right]
      _ = _ := by simp only [Finset.sum_neg_distrib]
  simp only [inner_sub_left,Finset.sum_sub_distrib]
  rw [hs]
  ring

variable {K : Representative} {disk : ImmersedDisk K}
  (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)

theorem actualSelfDualProjection_pairing_move
    (q : ASDGeometry.Complement G)
    (A B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W) :
    orderedTwoPairing A ((1/2 : ℝ) • (B+ASDGeometry.hodgeAt G g q B)) (metricFrame g q) =
      orderedTwoPairing ((1/2 : ℝ) • (A+ASDGeometry.hodgeAt G g q A)) B (metricFrame g q) := by
  rw [orderedTwoPairing_half_add,orderedTwoPairing_half_add_left,
    actualHodgeAt_orderedPairing_selfAdjoint]

theorem actualSelfDualMetricDualWedge_isSelfDual
    (q : ASDGeometry.Complement G) (v w : TangentSpace (𝓡 4) q) (xi : W) :
    ASDGeometry.hodgeAt G g q (actualSelfDualMetricDualWedge G g q v w xi) =
      actualSelfDualMetricDualWedge G g q v w xi := by
  rw [actualSelfDualMetricDualWedge,nativeHodgeAt_smul,nativeHodgeAt_add,
    actualHodgeAt_twice,add_comm]

universe u
variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk nu omega)

/-- This is the original arbitrary tensor, with the original physical
antisymmetric derivative. In particular it applies to the actual first
jet without a new equation or a replacement differential operator. -/
theorem actualPhysicalJet_metricDualWedge_pairing
    (T : CovariantTensor S.bundle 2) (q : ASDGeometry.Complement S.completion)
    (v w : TangentSpace (𝓡 4) q) (xi : Fiber S.bundle q) :
    2 * (∑ i : Fin 4, ∑ j : Fin 4,
      inner ℝ (T q ![metricFrame S.metricData.metric q i,metricFrame S.metricData.metric q j])
        (actualSelfDualMetricDualWedge S.completion S.metricData.metric q v w xi
          ![metricFrame S.metricData.metric q i,metricFrame S.metricData.metric q j])) =
      inner ℝ
        (((2 : ℝ) • ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          (fun x => antisymmetricDerivative (S.bundle.Fiber x) (T x)) q) ![v,w]) xi := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let A := antisymmetricDerivative (S.bundle.Fiber q) (T q)
  let F := actualSelfDualMetricDualWedge S.completion S.metricData.metric q v w xi
  let e := metricFrame S.metricData.metric q
  have ha := orderedTensor_alternation_pairing (fun i j => T q ![e i,e j])
    (fun i j => F ![e i,e j]) (fun i j => actualTwoForm_swap F (e i) (e j))
  have hae : (∑ i : Fin 4, ∑ j : Fin 4,
      inner ℝ (T q ![e i,e j]-T q ![e j,e i]) (F ![e i,e j])) =
      orderedTwoPairing A F e := by
    simp only [orderedTwoPairing,A,antisymmetricDerivative_apply]
  change 2 * (∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (T q ![e i,e j]) (F ![e i,e j])) = _
  rw [ha,hae]
  dsimp only [F,actualSelfDualMetricDualWedge,e]
  rw [actualSelfDualProjection_pairing_move,actualMetricDualWedge_pairing]
  simp only [ASDClosedGraph.selfDualPart,ContinuousAlternatingMap.smul_apply,real_inner_smul_left]
  rfl

#print axioms orderedTensor_alternation_pairing
#print axioms actualSelfDualProjection_pairing_move
#print axioms actualSelfDualMetricDualWedge_isSelfDual
#print axioms actualPhysicalJet_metricDualWedge_pairing
end KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualJet
end
