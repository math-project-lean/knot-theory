import P053RetainedTargetInverse
import P053RetainedTargetPacketStage
import P053E29RetainedI13
import GeometryTargetChartNorms
import GeometryChartMatrixTransport
/-! Actual retained full-axis packet construction. Original native compact
stages and genuine self-duality are retained, with all raw packet laws
constructed from the literal original geometry. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeCompactTestStages NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion
open P038Geometry P038.Cutoffs
namespace P053.RetainedTargetLocalized
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
private def ambientBlocks {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : (V × (Fin 6 → V)) ≃L[ℝ] (Fin 7 → V) :=
  ({ toFun := fun p => Fin.cons p.1 p.2
     invFun := fun v => (v 0,Fin.tail v)
     left_inv := by intro p; rfl
     right_inv := by intro v; exact Fin.cons_self_tail v
     map_add' := by intro p q; funext j; refine Fin.cases ?_ (fun k => ?_) j <;> rfl
     map_smul' := by intro c p; funext j; refine Fin.cases ?_ (fun k => ?_) j <;> rfl } :
    (V × (Fin 6 → V)) ≃ₗ[ℝ] (Fin 7 → V)).toContinuousLinearEquiv

/-- Fixed rank-21 coordinates on the ambient scalar/two-form fibre. These
are independent of z; the true SD subspace is imposed by the actual Hodge map. -/
def ambientCoordinates (i : ((originalNativeAtlas S)).Chart) :
    ((OriginalNativeColour S) i × NativeAlternating 4 2 ((OriginalNativeColour S) i)) ≃L[ℝ] EuclideanSpace ℝ (Fin 21) := by
  letI : FiniteDimensional ℝ ((OriginalNativeColour S) i) := ((originalNativeAdjoint S)).finiteDimensional i
  exact (((ContinuousLinearEquiv.refl ℝ ((OriginalNativeColour S) i)).prodCongr
    (RetainedFrame.originalTwoFormFrame S hS i 0)).trans
      ambientBlocks).trans
    ((ContinuousLinearEquiv.piCongrRight fun _ : Fin 7 =>
      (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i).toContinuousLinearEquiv).trans
      (flattenEuclidean 7 3))

def fixedCoordinates (i : ((originalNativeAtlas S)).Chart) :
    P038.TargetCoefficientEnergy.Fibre 4 ((OriginalNativeColour S) i) ≃L[ℝ] NativeE 21 :=
  (((continuousMultilinearCurryFin0 ℝ (NativeE 4) ((OriginalNativeColour S) i)).toContinuousLinearEquiv).prodCongr
    (ContinuousLinearEquiv.refl ℝ (NativeAlternating 4 2 ((OriginalNativeColour S) i)))).trans
      (ambientCoordinates S hS i)

abbrev Stage (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4)) := P038.TargetChartCore.Stage (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i K


theorem targetCutoff_compact {i : ((originalNativeAtlas S)).Chart} {K : Set (NativeE 4)}
    (c : NativeCutoff (originalNativeAtlas S) i K) : HasCompactSupport c.value :=
  HasCompactSupport.intro c.compact_carrier (fun z hz => P038.Cutoffs.cutoff_zero_of_out c.support_subset hz)

/-- The actual original global genuine target completion. -/
def physicalInsertion (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4)) (m : ℕ) :
    Stage S hS i K →ₗ[ℝ]
      completedCore (E29RetainedI13.targetForm S hS m) :=
  (coreInsertion (E29RetainedI13.targetForm S hS m)).comp
    (Stage S hS i K).subtype

def rawChart (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4)) (hK : IsCompact K)
    (hKU : K ⊆ ((originalNativeAtlas S)).domain i) (m : ℕ) : Stage S hS i K →ₗ[ℝ]
      SchwartzGraphCompletion 4 21 m :=
  P038.TargetChartCore.graph (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i K hK hKU
    (fixedCoordinates S hS i) m

def matrix (i : ((originalNativeAtlas S)).Chart) (z : (NativeE 4)) : NativeE 21 →L[ℝ] NativeE 12 :=
  (RetainedFrame.originalPhysicalTarget S hS i z).comp
    (ambientCoordinates S hS i).symm.toContinuousLinearMap

def inverseMatrix (i : ((originalNativeAtlas S)).Chart) (z : (NativeE 4)) : NativeE 12 →L[ℝ] NativeE 21 :=
  (ambientCoordinates S hS i).toContinuousLinearMap.comp
    (RetainedFrame.originalPhysicalTargetInverse S hS i z)

theorem matrix_smooth (i : ((originalNativeAtlas S)).Chart) :
    ContDiffOn ℝ ∞ (matrix S hS i) (((originalNativeAtlas S)).domain i) :=
  (RetainedFrame.originalPhysicalTarget_smooth S hS i).clm_comp contDiffOn_const

theorem inverseMatrix_smooth (i : ((originalNativeAtlas S)).Chart) :
    ContDiffOn ℝ ∞ (inverseMatrix S hS i) (((originalNativeAtlas S)).domain i) :=
  contDiffOn_const.clm_comp
    (RetainedFrame.originalPhysicalTargetInverse_smooth S hS i)

/-- The inverse identity is proved on the actual original SD value. -/
theorem matrix_inverse_on_core (i : ((originalNativeAtlas S)).Chart) (K : Set (NativeE 4))
    (s : Stage S hS i K)
    (z : (NativeE 4)) (hz : z ∈ ((originalNativeAtlas S)).domain i) :
    inverseMatrix S hS i z
      (matrix S hS i z
        (fixedCoordinates S hS i
          (P038.TargetChartCore.nativeField (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i K s z))) =
      fixedCoordinates S hS i
        (P038.TargetChartCore.nativeField (RetainedPacket.ordered S 0) (RetainedPacket.alternating S) (RetainedPacket.ordered S 2) (RetainedHodge.hodgeTwo S hS) i K s z) := by
  let p : NativeChartLocalization.genuineTargetFibre (RetainedHodge.hodgeTwo S hS) (originalNativeMetric S hS) (originalNativeAdjoint S) i ⟨z,hz⟩ :=
    (s.val.1.val i z 0,⟨s.val.2.val.val i z,s.val.2.property i z hz⟩)
  have hp := RetainedFrame.originalPhysicalTarget_inverse_target S hS i ⟨z,hz⟩ p
  change ambientCoordinates S hS i
    (RetainedFrame.originalPhysicalTargetInverse S hS i z
      (RetainedFrame.originalPhysicalTarget S hS i z
        ((ambientCoordinates S hS i).symm
          (ambientCoordinates S hS i (p.1,p.2.val))))) =
    ambientCoordinates S hS i (p.1,p.2.val)
  rw [ContinuousLinearEquiv.symm_apply_apply,hp]

#print axioms matrix_inverse_on_core
end P053.RetainedTargetLocalized
