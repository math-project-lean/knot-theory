import KnotHolonomy.ContractRevision20261020.NativeUniformCommutatorBound

/-! The actual orbifold fiber isometry preserves the literal commutator,
as forced by its original unitary-frame conjugation condition. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeOrbifoldCommutator
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeWeakCurvatureConstruction NativeUniformCommutatorBound
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omega : ℝ}
  (C : OrbifoldChart E ν omega)

theorem orbifold_toEnd_conjugation (z : OffAxisSource (G := G) ν C.chart)
    (A : Fiber E (coverPoint ν C.chart z)) :
    (AdjointFiber.toEnd SU2Model (C.fiberIsometry z A)).toLinearMap =
      (C.unitaryFrame z).toLinearEquiv.conj (AdjointFiber.toEnd _ A).toLinearMap := by
  apply LinearMap.ext
  intro v
  exact congrArg (fun L : SU2Model →L[ℂ] SU2Model => L v) (C.frame_conjugation z A)

theorem orbifold_actualCommutator (z : OffAxisSource (G := G) ν C.chart)
    (A B : Fiber E (coverPoint ν C.chart z)) :
    C.fiberIsometry z (actualCommutator (E.Fiber (coverPoint ν C.chart z)) A B) =
      actualCommutator SU2Model (C.fiberIsometry z A) (C.fiberIsometry z B) := by
  have h := commutator_conjugation (E.Fiber (coverPoint ν C.chart z)) SU2Model
    (C.unitaryFrame z).toLinearEquiv A B _ _
    (orbifold_toEnd_conjugation E C z A) (orbifold_toEnd_conjugation E C z B)
  have ht := orbifold_toEnd_conjugation E C z
    (actualCommutator (E.Fiber (coverPoint ν C.chart z)) A B)
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun L : SU2Model →ₗ[ℂ] SU2Model => L v) (ht.trans h.symm)

#print axioms orbifold_actualCommutator

end KnotHolonomy.ContractRevision20261020.NativeOrbifoldCommutator
