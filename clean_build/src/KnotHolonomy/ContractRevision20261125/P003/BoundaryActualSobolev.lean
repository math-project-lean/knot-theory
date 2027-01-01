import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetCoefficients
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetBounds
import KnotHolonomy.ContractRevision20261125.P003.BoundaryFiniteHilbertJets

/-! Every finite H^m on the SAME actual full-axis invariant I01 scalar-plus-
covector core, using literal original ordered jets and the unchanged original
patched-cone measure. MemLp is proved, not an input field. The completion and
insertion are exactly adopted I03 on the computed finite original L2 form.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function MeasureTheory Filter
open scoped Topology InnerProductSpace BigOperators
namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualSobolev
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open BoundaryActualCore BoundaryActualJetCoefficients BoundaryActualJetEnergy
open BoundaryActualJetBounds BoundaryFiniteHilbertJets
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}

def scalarCoefficientMap (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (k : ℕ) : Core S hS side →ₗ[ℝ]
      (Complement (ASDGeometry.endKnot (K := K) side) → ScalarCoefficients k) :=
  LinearMap.pi (fun q => scalarCoefficientsLinear S hS side circle0 k q)

def covectorCoefficientMap (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (k : ℕ) : Core S hS side →ₗ[ℝ]
      (Complement (ASDGeometry.endKnot (K := K) side) → CovectorCoefficients k) :=
  LinearMap.pi (fun q => covectorCoefficientsLinear S hS side circle0 k q)

theorem scalar_memLp (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ) :
    MemLp (scalarCoefficients S hS side circle0 u k) 2
      (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (n : ℝ)) := by
  let := patchedConeMeasure_isFinite (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1 : 0 < (n : ℝ))
  exact memLp_of_bounded_energy _ _ (scalarEnergy S hS side circle0 u k)
    (scalarCoefficients_continuous S hS side circle0 u k).aestronglyMeasurable
    (scalarCoefficients_norm_sq S hS side circle0 u k)
    (scalarEnergy_bounded S hS side circle0 u k)

theorem covector_memLp (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ) :
    MemLp (covectorCoefficients S hS side circle0 u k) 2
      (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (n : ℝ)) := by
  let := patchedConeMeasure_isFinite (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1 : 0 < (n : ℝ))
  exact memLp_of_bounded_energy _ _ (covectorEnergy S hS side circle0 u k)
    (covectorCoefficients_continuous S hS side circle0 u k).aestronglyMeasurable
    (covectorCoefficients_norm_sq S hS side circle0 u k)
    (covectorEnergy_bounded S hS side circle0 u k)

def scalarLpMap (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (k : ℕ) : Core S hS side →ₗ[ℝ]
      Lp (ScalarCoefficients k) 2
        (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (n : ℝ)) :=
  nativeLinearL2Realization (D := Core S hS side)
    (X := Complement (ASDGeometry.endKnot (K := K) side)) (F := ScalarCoefficients k)
    (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (n : ℝ))
    (scalarCoefficientMap S hS side circle0 k)
    (fun u => scalar_memLp S hS side circle0 u k)

def covectorLpMap (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (k : ℕ) : Core S hS side →ₗ[ℝ]
      Lp (CovectorCoefficients k) 2
        (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (n : ℝ)) :=
  nativeLinearL2Realization (D := Core S hS side)
    (X := Complement (ASDGeometry.endKnot (K := K) side)) (F := CovectorCoefficients k)
    (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (n : ℝ))
    (covectorCoefficientMap S hS side circle0 k)
    (fun u => covector_memLp S hS side circle0 u k)

theorem scalarLpMap_norm_sq (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ) :
    ‖scalarLpMap S hS side circle0 k u‖ ^ 2 =
      ∫ q,scalarEnergy S hS side circle0 u k q
        ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (n : ℝ) := by
  rw [scalarLpMap,realization_norm_sq]
  apply integral_congr_ae
  exact Eventually.of_forall (scalarCoefficients_norm_sq S hS side circle0 u k)

theorem covectorLpMap_norm_sq (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ) :
    ‖covectorLpMap S hS side circle0 k u‖ ^ 2 =
      ∫ q,covectorEnergy S hS side circle0 u k q
        ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (n : ℝ) := by
  rw [covectorLpMap,realization_norm_sq]
  apply integral_congr_ae
  exact Eventually.of_forall (covectorCoefficients_norm_sq S hS side circle0 u k)

theorem scalarEnergy_integrable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ) :
    Integrable (scalarEnergy S hS side circle0 u k)
      (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (n : ℝ)) := by
  apply (realization_energy_integrable _ (scalarCoefficientMap S hS side circle0 k)
    (fun u => scalar_memLp S hS side circle0 u k) u).congr
  exact Eventually.of_forall (scalarCoefficients_norm_sq S hS side circle0 u k)

theorem covectorEnergy_integrable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ) :
    Integrable (covectorEnergy S hS side circle0 u k)
      (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (n : ℝ)) := by
  apply (realization_energy_integrable _ (covectorCoefficientMap S hS side circle0 k)
    (fun u => covector_memLp S hS side circle0 u k) u).congr
  exact Eventually.of_forall (covectorCoefficients_norm_sq S hS side circle0 u k)

@[instance_reducible] def hmPreInner (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool) (circle0 : Circle) (m : ℕ) :
    PreInnerProductSpace.Core ℝ (Core S hS side) where
  inner u v := ∑ j : Fin (m+1),
    (⟪scalarLpMap S hS side circle0 j.val u,scalarLpMap S hS side circle0 j.val v⟫_ℝ +
      ⟪covectorLpMap S hS side circle0 j.val u,covectorLpMap S hS side circle0 j.val v⟫_ℝ)
  conj_inner_symm u v := by
    simp only [starRingEnd_apply,star_trivial]
    apply Finset.sum_congr rfl
    intro j hj
    rw [real_inner_comm (scalarLpMap S hS side circle0 j.val v),
      real_inner_comm (covectorLpMap S hS side circle0 j.val v)]
  re_inner_nonneg u := by
    change 0 ≤ ∑ j : Fin (m+1), _
    exact Finset.sum_nonneg (fun j hj => add_nonneg real_inner_self_nonneg real_inner_self_nonneg)
  add_left u v w := by
    simp only [map_add,inner_add_left]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  smul_left u v r := by
    simp only [map_smul,inner_smul_left]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring

abbrev Hm (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (m : ℕ) :=
  NativeSobolevCompletion.completedCore (hmPreInner S hS side circle0 m)

def hmInsertion (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (m : ℕ) : Core S hS side →ₗ[ℝ] Hm S hS side circle0 m :=
  NativeSobolevCompletion.coreInsertion (hmPreInner S hS side circle0 m)

theorem hmInsertion_norm_sq (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (m : ℕ) :
    ‖hmInsertion S hS side circle0 m u‖ ^ 2 =
      ∑ j : Fin (m+1),
        ((∫ q,scalarEnergy S hS side circle0 u j.val q
          ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (n : ℝ)) +
        (∫ q,covectorEnergy S hS side circle0 u j.val q
          ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (n : ℝ))) := by
  rw [hmInsertion,NativeSobolevCompletion.coreInsertion_norm_sq]
  change (∑ j : Fin (m+1),
    (⟪scalarLpMap S hS side circle0 j.val u,scalarLpMap S hS side circle0 j.val u⟫_ℝ +
      ⟪covectorLpMap S hS side circle0 j.val u,covectorLpMap S hS side circle0 j.val u⟫_ℝ)) = _
  apply Finset.sum_congr rfl
  intro j hj
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    scalarLpMap_norm_sq,covectorLpMap_norm_sq]

theorem hmInsertion_norm_sq_integral (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (m : ℕ) :
    ‖hmInsertion S hS side circle0 m u‖ ^ 2 =
      ∫ q,(∑ j : Fin (m+1), (scalarEnergy S hS side circle0 u j.val q +
        covectorEnergy S hS side circle0 u j.val q))
          ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (n : ℝ) := by
  rw [hmInsertion_norm_sq,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    exact (integral_add (scalarEnergy_integrable S hS side circle0 u j.val)
      (covectorEnergy_integrable S hS side circle0 u j.val)).symm
  · intro j hj
    exact (scalarEnergy_integrable S hS side circle0 u j.val).add
      (covectorEnergy_integrable S hS side circle0 u j.val)

theorem hmInsertion_denseRange (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (m : ℕ) : DenseRange (hmInsertion S hS side circle0 m) :=
  NativeSobolevCompletion.coreInsertion_denseRange _

#print axioms scalar_memLp
#print axioms covector_memLp
#print axioms hmInsertion_norm_sq_integral
#print axioms hmInsertion_denseRange
end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualSobolev
