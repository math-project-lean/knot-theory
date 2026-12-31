import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisFirstJetCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets

noncomputable section
open Set Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open scoped Topology ContDiff BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots

/-- Every tensor slot is changed by the literal fixed L. These are the same
full ordered coordinates used by the original bounded native reads. -/
def fullTensorCoefficients (p : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) : FullRead p :=
  WithLp.toLp 2 (fun a : TensorHSReadout.Index 4 Colors p =>
    (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
      (T (fun j => EuclideanSpace.single (a.1 j) (1 : ℝ))) a.2)

def affineTensorSlotRead (p : ℕ) (L : Model 4 →L[ℝ] Model 4) : FullRead p →L[ℝ] FullRead p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (fun a : TensorHSReadout.Index 4 Colors p =>
        ∑ beta : Fin p → Fin 4,
          (∏ j : Fin p, (L (EuclideanSpace.single (a.1 j) (1 : ℝ))).ofLp (beta j)) *
            u.ofLp (beta,a.2))
      map_add' := by
        intro u v
        apply PiLp.ext
        intro a
        simp only [PiLp.add_apply,mul_add,Finset.sum_add_distrib,WithLp.ofLp_toLp]
      map_smul' := by
        intro t u
        apply PiLp.ext
        intro a
        simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,WithLp.ofLp_toLp,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro beta _
        ring }

/-- This finite matrix acts on the actual tensor by L in every argument,
including rank zero, rank one and all rank-two target slots. -/
theorem same_affine_tensor_read_is_the_literal_change_in_every_slot
    (p : ℕ) (L : Model 4 →L[ℝ] Model 4)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :
    affineTensorSlotRead p L (fullTensorCoefficients p T) =
      fullTensorCoefficients p (T.compContinuousLinearMap (fun _ => L)) := by
  classical
  apply PiLp.ext
  intro a
  have hExpand : T (fun j => L (EuclideanSpace.single (a.1 j) (1 : ℝ))) =
      ∑ beta : Fin p → Fin 4,
        (∏ j : Fin p, (L (EuclideanSpace.single (a.1 j) (1 : ℝ))).ofLp (beta j)) •
          T (fun j => EuclideanSpace.single (beta j) (1 : ℝ)) := by
    have h := congrArg (fun Q : ContinuousMultilinearMap ℝ
        (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel =>
        Q (fun j => L (EuclideanSpace.single (a.1 j) (1 : ℝ))))
      (full_cover_tensor_reconstruct_exact p T)
    rw [full_cover_tensor_reconstruct_coefficient_sum] at h
    simpa [fullCoverCoordinateMonomial,EuclideanSpace.basisFun_apply] using h.symm
  change (∑ beta : Fin p → Fin 4,
      (∏ j : Fin p, (L (EuclideanSpace.single (a.1 j) (1 : ℝ))).ofLp (beta j)) *
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
          (T (fun j => EuclideanSpace.single (beta j) (1 : ℝ))) a.2) =
    (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
      (T (fun j => L (EuclideanSpace.single (a.1 j) (1 : ℝ)))) a.2
  let readColor : ASDAdjoint.AdjointModel →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin Colors => ℝ) a.2).comp
      (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr.toContinuousLinearEquiv.toContinuousLinearMap
  change (∑ beta : Fin p → Fin 4,
    (∏ j : Fin p, (L (EuclideanSpace.single (a.1 j) (1 : ℝ))).ofLp (beta j)) *
      readColor (T (fun j => EuclideanSpace.single (beta j) (1 : ℝ)))) =
    readColor (T (fun j => L (EuclideanSpace.single (a.1 j) (1 : ℝ))))
  rw [hExpand,map_sum]
  simp only [map_smul,smul_eq_mul]

/-- The fixed same-L tensor-slot map preserves every ordered compact-test
weak identity. Coordinate precomposition by the affine map is supplied by
the separate actual affine transport; tensor slots are not omitted. -/
theorem same_affine_tensor_slots_keep_every_ordered_weak_identity
    (p : ℕ) (L : Model 4 →L[ℝ] Model 4) (W : Set (Model 4)) (k : ℕ)
    (jets : List (Fin 4) → Lp (FullRead p) 2 ((volume : Measure (Model 4)).restrict W))
    (hJets : OrderedWeakJets W k jets) :
    OrderedWeakJets W k (fun word =>
      (affineTensorSlotRead p L).compLpL 2 ((volume : Measure (Model 4)).restrict W) (jets word)) :=
  same_fixed_linear_read_preserves_every_actual_ordered_weak_jet
    (affineTensorSlotRead p L) W k jets hJets

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots
