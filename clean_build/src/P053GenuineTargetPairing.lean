import P053DeckPhysicalAdjoint
import GeometryNativeHodge

/-! Literal genuine target point pairing, retaining scalar plus one half
of the original ordered two-form pairing in every actual metric chart. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
open Set Function
open scoped Topology BigOperators InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
namespace P053.GenuineTargetPairing
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (g : NativeMetricData A) (H : NativeHodgeTwoData A V)
  (i : A.Chart) (z : A.domain i)

abbrev Fibre := NativeChartLocalization.genuineTargetFibre H g B i z

def read : Fibre A V B g H i z →ₗ[ℝ]
    (NativeOrdered A.dimension 0 (V i) × NativeAlternating A.dimension 2 (V i)) where
  toFun p := ((continuousMultilinearCurryFin0 ℝ A.Model (V i)).symm p.1,p.2.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

 theorem scalar_pair (p q : V i) :
    nativeOrderedPairing (V := V) g i z
      ((continuousMultilinearCurryFin0 ℝ A.Model (V i)).symm p)
      ((continuousMultilinearCurryFin0 ℝ A.Model (V i)).symm q) = inner ℝ p q := by
  simp [nativeOrderedPairing]

 theorem pair_self (p : Fibre A V B g H i z) :
    DeckPhysicalPairing.genuineTargetPairingCLM A V g i z (read A V B g H i z p)
      (read A V B g H i z p) = ‖p‖^2 := by
  rw [DeckPhysicalPairing.genuineTargetPairingCLM_eq A V g i z z.property]
  change nativeOrderedPairing (V := V) g i z
    ((continuousMultilinearCurryFin0 ℝ A.Model (V i)).symm p.1)
    ((continuousMultilinearCurryFin0 ℝ A.Model (V i)).symm p.1) +
    (1/2 : ℝ) * nativeOrderedPairing (V := V) g i z
      p.2.val.toContinuousMultilinearMap p.2.val.toContinuousMultilinearMap = _
  rw [scalar_pair A V g i z,real_inner_self_eq_norm_sq]
  have hN := Geometry.GG37.actualGenuineMetric_norm_sq A V H g B i z z.property p.2
  change ‖p.2‖^2 = orderedCoefficientEnergy
    (Geometry.GG37.nativeMetricFrame A g i z) p.2.val.toContinuousMultilinearMap at hN
  rw [nativeOrderedEnergy_eq_intrinsic g i z z.property] at hN
  rw [← hN]
  rw [KnotHolonomy.ContractRevision20261114.NormalizedTarget058.exterior_norm_sq]
  ring

 theorem pairing (p q : Fibre A V B g H i z) :
    DeckPhysicalPairing.genuineTargetPairingCLM A V g i z (read A V B g H i z p)
      (read A V B g H i z q) = inner ℝ p q := by
  let P := DeckPhysicalPairing.genuineTargetPairingCLM A V g i z
  let R := read A V B g H i z
  have hp := pair_self A V B g H i z p
  have hq := pair_self A V B g H i z q
  have hpq := pair_self A V B g H i z (p+q)
  change P (R (p+q)) (R (p+q)) = ‖p+q‖^2 at hpq
  simp only [map_add,ContinuousLinearMap.add_apply,norm_add_sq_real] at hpq
  have hc : P (R q) (R p) = P (R p) (R q) := by
    dsimp [P]
    rw [DeckPhysicalPairing.genuineTargetPairingCLM_eq A V g i z z.property,
      DeckPhysicalPairing.genuineTargetPairingCLM_eq A V g i z z.property,
      nativeOrderedPairing_comm g i z z.property (R q).1 (R p).1,
      nativeOrderedPairing_comm g i z z.property
        (R q).2.toContinuousMultilinearMap (R p).2.toContinuousMultilinearMap]
  change P (R p) (R p) = _ at hp
  change P (R q) (R q) = _ at hq
  change P (R p) (R q) = _
  linarith

#print axioms pair_self
#print axioms pairing
end P053.GenuineTargetPairing
