import TE06OriginalFactorProjectionReadback

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped TensorProduct
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE03.OriginalSurface TE04.NormalizedProduct
open KnotHolonomy.Topology.SingularLoopClass

theorem originalFactorProjected_on_cycle (X : TopCat.{0}) (m : ℕ)
    (a : RationalFunctional X (m+1)) (ha : OriginalRationalCocycle X (m+1) a)
    (u : (chainComplexQ X).X (m+1)) (hu : (chainComplexQ X).d (m+1) m u = 0) :
    a ((originalAD07P X).f (m+1) u) = a u := by
  have h := congrArg (fun F : RationalFunctional X (m+1) => F u)
    (originalFactor_projection_diff_boundary X m a ha)
  change a u - a ((originalAD07P X).f (m+1) u) =
    a (AD07.Normalization.H (TopCat.toSSet.obj X) m (m+1) ((chainComplexQ X).d (m+1) m u)) at h
  rw [hu, map_zero, map_zero] at h
  exact (sub_eq_zero.mp h).symm

def original22ShuffleCycleChain (X Y : TopCat.{0})
    (u : (chainComplexQ X).X 2) (v : (chainComplexQ Y).X 2) :
    (chainComplexQ (actualProduct X Y)).X 4 :=
  (actualShuffleChainMap X Y).f 4 (awTotalInclusion X Y 4 ⟨(2,2),rfl⟩ (u ⊗ₜ[ℚ] v))

theorem original22Shuffle_is_cycle (X Y : TopCat.{0})
    (u : (chainComplexQ X).X 2) (v : (chainComplexQ Y).X 2)
    (hu : (chainComplexQ X).d 2 1 u = 0) (hv : (chainComplexQ Y).d 2 1 v = 0) :
    (chainComplexQ (actualProduct X Y)).d 4 3 (original22ShuffleCycleChain X Y u v) = 0 := by
  let z : awTotal X Y 4 := awTotalInclusion X Y 4 ⟨(2,2),rfl⟩ (u ⊗ₜ[ℚ] v)
  have hz : (awTotalComplex X Y).d 4 3 z = 0 := by
    rw [awTotalComplex_d]
    change awTotalBoundary X Y 3 (tensorPureAt X Y 4 2 2 rfl u v) = 0
    rw [originalTensor_d_pure_both X Y 1 1 u v]
    simp [tensorPureAt, hu, hv]
  have h := congrArg (fun F : awTotal X Y 4 ⟶ (chainComplexQ (actualProduct X Y)).X 3 =>
    F z) ((actualShuffleChainMap X Y).comm 4 3)
  change (chainComplexQ (actualProduct X Y)).d 4 3 (original22ShuffleCycleChain X Y u v) =
    (actualShuffleChainMap X Y).f 3 ((awTotalComplex X Y).d 4 3 z) at h
  rw [hz, map_zero] at h
  exact h

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S

theorem actual_original_22_shuffle_cycle_and_cross_eval (T : TopologyData d.disk)
    (hT : T.Conditions) (hn : 0 < n) (D7 : GG07Data x d n S hn)
    (a b : RationalFunctional Σ₀ 2) (ha : OriginalRationalCocycle Σ₀ 2 a)
    (hb : OriginalRationalCocycle Σ₀ 2 b)
    (u v : (chainComplexQ Σ₀).X 2)
    (hu : (chainComplexQ Σ₀).d 2 1 u = 0) (hv : (chainComplexQ Σ₀).d 2 1 v = 0) :
    let K := TE04.actualTE05_original_late_input x d n S T hT hn D7
    let c := (TE03.actual x d n S hn D7).shuffle.f 4
      (awTotalInclusion Σ₀ Σ₀ 4 ⟨(2,2),rfl⟩ (u ⊗ₜ[ℚ] v))
    (chainComplexQ (actualProduct Σ₀ Σ₀)).d 4 3 c = 0 ∧
      originalCrossAWFunctional Σ₀ Σ₀ 2 2 K.chainData.AW a b c = a u * b v := by
  refine ⟨original22Shuffle_is_cycle Σ₀ Σ₀ u v hu hv, ?_⟩
  have h := actual_original_crossAW_shuffle_eval x d n S T hT hn D7 2 2 a b u v
  rw [originalFactorProjected_on_cycle Σ₀ 1 a ha u hu,
    originalFactorProjected_on_cycle Σ₀ 1 b hb v hv] at h
  exact h

#print axioms originalFactorProjected_on_cycle
#print axioms original22Shuffle_is_cycle
#print axioms actual_original_22_shuffle_cycle_and_cross_eval

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
