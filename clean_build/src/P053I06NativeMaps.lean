import I07I06FibreMaps
import P053DeckAdjointAverage

/-! Exact I06 inverse maps used by native reconstruction. The source is
the same sqrt-density map and the target stays in its genuine Hodge-fixed
fibre. The scalar packet lift is unnormalised: the -1 and sqrt(2) factors
are inserted once, inside nativeNormalizedAdjoint itself. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Function
open scoped ContDiff Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeChartLocalization

namespace P053.I06NativeMaps
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {H : NativeHodgeTwoData A V} {g : NativeMetricData A}
  (D : I06Data A V B H g)

def sourceInverse (i : A.Chart) (z : A.Model) :
    I07I06FibreMaps.SourceCoordinates D i →L[ℝ] NativeOrdered A.dimension 1 (V i) := by
  classical
  exact if hz : z ∈ A.domain i then I07I06FibreMaps.sourceInverseAt D i ⟨z,hz⟩ else 0

theorem source_inverse (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (v : NativeOrdered A.dimension 1 (V i)) :
    sourceInverse D i z (I07I06FibreMaps.source D i z v) = v := by
  classical
  simp only [sourceInverse,I07I06FibreMaps.source,dif_pos hz]
  exact I07I06FibreMaps.sourceInverseAt_sourceAt D i ⟨z,hz⟩ v

def pairLift (i : A.Chart) :
    (V i × NativeAlternating A.dimension 2 (V i)) →L[ℝ]
      P038.TargetCoefficientEnergy.Fibre A.dimension (V i) :=
  (((continuousMultilinearCurryFin0 ℝ A.Model (V i)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousLinearMap.fst ℝ (V i) (NativeAlternating A.dimension 2 (V i)))).prod
      (ContinuousLinearMap.snd ℝ (V i) (NativeAlternating A.dimension 2 (V i)))

@[simp] theorem pairRead_pairLift (i : A.Chart)
    (v : V i × NativeAlternating A.dimension 2 (V i)) :
    P053.DeckReconstruction.pairRead A V i (pairLift (A:=A) (V:=V) i v) = v := by
  apply Prod.ext
  · exact (continuousMultilinearCurryFin0 ℝ A.Model (V i)).apply_symm_apply v.1
  · rfl

def packetInverse (i : A.Chart) (z : A.Model) :
    I07I06FibreMaps.TargetCoordinates D i →L[ℝ]
      P038.TargetCoefficientEnergy.Fibre A.dimension (V i) :=
  (pairLift (A:=A) (V:=V) i).comp (I07I06FibreMaps.targetInverse D i z)

theorem packet_inverse (i : A.Chart) (z : A.Model)
    (v : I07I06FibreMaps.TargetCoordinates D i) :
    P053.DeckReconstruction.pairRead A V i (packetInverse D i z v) =
      I07I06FibreMaps.targetInverse D i z v :=
  pairRead_pairLift i _

theorem packet_smooth (i : A.Chart)
    (hT : ContDiffOn ℝ ∞ (I07I06FibreMaps.targetInverse D i) (A.domain i)) :
    ContDiffOn ℝ ∞ (packetInverse D i) (A.domain i) :=
  contDiffOn_const.clm_comp hT

/-- Every inverse packet still satisfies the original genuine SD equation. -/
theorem packet_selfDual (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (v : I07I06FibreMaps.TargetCoordinates D i) :
    H.star i z (packetInverse D i z v).2 = (packetInverse D i z v).2 := by
  change H.star i z (I07I06FibreMaps.targetInverse D i z v).2 =
    (I07I06FibreMaps.targetInverse D i z v).2
  rw [show I07I06FibreMaps.targetInverse D i z =
    I07I06FibreMaps.targetInverseAt D i ⟨z,hz⟩ from
      I07I06FibreMaps.targetInverse_on_chart D i ⟨z,hz⟩]
  exact I07I06FibreMaps.targetInverseAt_selfDual D i ⟨z,hz⟩ v

#print axioms source_inverse
#print axioms packet_inverse
#print axioms packet_selfDual
end P053.I06NativeMaps
