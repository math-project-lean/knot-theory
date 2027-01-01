import KnotHolonomy.ContractRevision20261109.SourceActualCapOriginalCollar
import KnotHolonomy.ContractRevision20261109.SourceActualClosedEndBand

/-!
The same actual ordinary collar, with its actual divisor removed.  The
image is an explicitly defined open band in the unchanged original
complement.  The two inverse maps are proved smooth in the inherited
atlases, so tangent invertibility is supplied, not postulated.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapPuncturedCollar
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapSphereCoordinates SourceActualCapInteriorCollar SourceActualCapOriginalCollar
open SourceActualCollarIdentification

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def capPuncturedCollarOpen : TopologicalSpace.Opens E4 :=
  ⟨(capInteriorCollarOpen x d : Set E4) ∩ (sourceCapDivisor x d)ᶜ,
    (capInteriorCollarOpen x d).isOpen.inter (sourceCapDivisor_closed x d).isOpen_compl⟩

def capOriginalComplementBand : TopologicalSpace.Opens (ASDGeometry.Complement G) :=
  ⟨{q | q.val∈actualEndOpen G true ∧ actualAttachedTime d.disk q.val∈
      Ioo (2 : ℝ) (2+capFlowWidth x d)},
    ((actualEndOpen G true).isOpen.preimage continuous_subtype_val).inter
      (isOpen_Ioo.preimage ((actualAttachedTime_continuous d.disk).comp continuous_subtype_val))⟩

def capPuncturedToInterior (y : capPuncturedCollarOpen x d) : capInteriorCollarOpen x d :=
  ⟨y.val,y.property.1⟩

theorem capPuncturedToInterior_smooth :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (capPuncturedToInterior x d) := by
  apply (ContMDiff.subtypeVal_comp_iff (capInteriorCollarOpen x d) _).mp
  exact contMDiff_subtype_val

def capOriginalComplementToBand (y : capOriginalComplementBand x d G) : capOriginalEndBand x d G := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let q : actualEndOpen G true := ⟨y.val.val,y.property.1⟩
  refine ⟨q,?_⟩
  have he := congrArg (fun z : actualEndOpen G true => actualAttachedTime d.disk z.val)
    ((actualEndDiffeomorph G true).apply_symm_apply q)
  rw [actualEndDiffeomorph_apply_val,actualAttachedTime_openEnd_all] at he
  change (((actualEndDiffeomorph G true).symm q).2 : ℝ)∈Ioo (2 : ℝ) (2+capFlowWidth x d)
  rw [he]
  exact y.property.2

theorem capOriginalComplementToBand_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 4) (𝓡 4) ∞ (capOriginalComplementToBand x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff (capOriginalEndBand x d G) _).mp
  apply (ContMDiff.subtypeVal_comp_iff (actualEndOpen G true) _).mp
  exact (contMDiff_subtype_val (U := G.complementOpen)).comp
    (contMDiff_subtype_val (U := capOriginalComplementBand x d G))

def capPuncturedOriginalMap (y : capPuncturedCollarOpen x d) : capOriginalComplementBand x d G := by
  let z := capOriginalCollarDiffeomorph x d G (capPuncturedToInterior x d y)
  have hz : z.val.val∉range (Completion.surfaceMap d.disk) := by
    exact (capOriginalCollar_divisor_iff x d G (capPuncturedToInterior x d y)).not.mpr y.property.2
  refine ⟨(⟨z.val.val,hz⟩ : ASDGeometry.Complement G),z.val.property,?_⟩
  rw [capOriginalCollar_time]
  have ht := ((capInteriorCollarDiffeomorph x d).symm (capPuncturedToInterior x d y)).property
  change (((capInteriorCollarDiffeomorph x d).symm (capPuncturedToInterior x d y)).val).2∈
    Ioo (0 : ℝ) (capFlowWidth x d) at ht
  rw [capInteriorCollar_time] at ht
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

def capPuncturedOriginalInverse (y : capOriginalComplementBand x d G) : capPuncturedCollarOpen x d := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let z := (capOriginalCollarDiffeomorph x d G).symm (capOriginalComplementToBand x d G y)
  refine ⟨z.val,z.property,?_⟩
  have hiff := capOriginalCollar_divisor_iff x d G z
  change ((capOriginalCollarDiffeomorph x d G)
    ((capOriginalCollarDiffeomorph x d G).symm (capOriginalComplementToBand x d G y))).val.val
      ∈range (Completion.surfaceMap d.disk) ↔ z.val∈sourceCapDivisor x d at hiff
  rw [Diffeomorph.apply_symm_apply] at hiff
  exact hiff.not.mp y.val.property

theorem capPuncturedOriginalMap_smooth :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (capPuncturedOriginalMap x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff (capOriginalComplementBand x d G) _).mp
  apply (ContMDiff.subtypeVal_comp_iff G.complementOpen _).mp
  exact (contMDiff_subtype_val (U := actualEndOpen G true)).comp
    ((contMDiff_subtype_val (U := capOriginalEndBand x d G)).comp
      ((capOriginalCollarDiffeomorph x d G).contMDiff.comp (capPuncturedToInterior_smooth x d)))

theorem capPuncturedOriginalInverse_smooth :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (capPuncturedOriginalInverse x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff (capPuncturedCollarOpen x d) _).mp
  exact (contMDiff_subtype_val (U := capInteriorCollarOpen x d)).comp
    ((capOriginalCollarDiffeomorph x d G).symm.contMDiff.comp
      (capOriginalComplementToBand_smooth x d G))

@[simp] theorem capOriginalComplementToBand_map (y : capPuncturedCollarOpen x d) :
    capOriginalComplementToBand x d G (capPuncturedOriginalMap x d G y)=
      capOriginalCollarDiffeomorph x d G (capPuncturedToInterior x d y) := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

/-- The actual local analytic underlying manifolds, not a genus-one Raw. -/
def capPuncturedOriginalDiffeomorph :
    Diffeomorph (𝓡 4) (𝓡 4)
      (capPuncturedCollarOpen x d) (capOriginalComplementBand x d G) ∞ where
  toEquiv :=
    { toFun := capPuncturedOriginalMap x d G
      invFun := capPuncturedOriginalInverse x d G
      left_inv := by
        letI := G.ambientCharts; letI := G.ambientManifold
        intro y
        apply Subtype.ext
        change ((capOriginalCollarDiffeomorph x d G).symm
          (capOriginalComplementToBand x d G (capPuncturedOriginalMap x d G y))).val=y.val
        rw [capOriginalComplementToBand_map,Diffeomorph.symm_apply_apply]
        rfl
      right_inv := by
        letI := G.ambientCharts; letI := G.ambientManifold
        intro y
        apply Subtype.ext
        apply Subtype.ext
        change (capOriginalCollarDiffeomorph x d G
          (capPuncturedToInterior x d (capPuncturedOriginalInverse x d G y))).val.val=y.val.val
        change (capOriginalCollarDiffeomorph x d G
          ((capOriginalCollarDiffeomorph x d G).symm
            (capOriginalComplementToBand x d G y))).val.val=y.val.val
        rw [Diffeomorph.apply_symm_apply]
        rfl }
  contMDiff_toFun := capPuncturedOriginalMap_smooth x d G
  contMDiff_invFun := capPuncturedOriginalInverse_smooth x d G

theorem capPuncturedOriginalDiffeomorph_time (y : capPuncturedCollarOpen x d) :
    actualAttachedTime d.disk (capPuncturedOriginalDiffeomorph x d G y).val.val=
      2+SeifertRadialPushIn.ballDefiner y.val :=
  capOriginalCollar_time x d G (capPuncturedToInterior x d y)

theorem capPuncturedOriginalDiffeomorph_mfderiv (y : capPuncturedCollarOpen x d) :
    (mfderiv (𝓡 4) (𝓡 4) (capPuncturedOriginalDiffeomorph x d G) y).IsInvertible :=
  (capPuncturedOriginalDiffeomorph x d G).isInvertible_mfderiv (by simp)

#print axioms capPuncturedOriginalDiffeomorph
#print axioms capPuncturedOriginalDiffeomorph_time
#print axioms capPuncturedOriginalDiffeomorph_mfderiv
end KnotHolonomy.ContractRevision20261109.SourceActualCapPuncturedCollar
