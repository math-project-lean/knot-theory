import P040MP07RationalMembranes

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
open CategoryTheory Function
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel
open DG08 CurrentSphereGeometry CurrentCoefficients MP01Port

theorem complex_one_tensor_injective (V : Type) [AddCommGroup V] [Module ℚ V] :
    Injective (fun v : V => (1:ℂ) ⊗ₜ[ℚ] v) := by
  obtain ⟨ell,hell⟩ := Module.Projective.exists_dual_eq_one ℚ (show (1:ℂ) ≠ 0 from one_ne_zero)
  intro v w h
  have he := congrArg (fun z : ℂ ⊗[ℚ] V =>
    TensorProduct.lid ℚ V (TensorProduct.map ell (LinearMap.id : V →ₗ[ℚ] V) z)) h
  simpa only [TensorProduct.map_tmul,LinearMap.id_apply,TensorProduct.lid_tmul,hell,one_smul] using he

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)

/-- The canonical pair's native complex-class certificate determines its
literal original rational membrane, before applying the PD11 cap inverse. -/
theorem actualRationalMembrane_eq_named
    (f : C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p)))
    (j : Fin (p+1)) (i : Fin 2)
    (h : DG08961.smoothPhysicalClass x d p f = actualAdjacentMembrane x d p j i) :
    actualRationalMembrane x d (p+1) (Nat.zero_lt_succ p) f =
      currentFilledRationalMembrane x d (p+1) (Nat.zero_lt_succ p) j i := by
  apply complex_one_tensor_injective
  apply (SC20Actual.filledH2CoefficientExtension x d (p+1)).toLinearEquiv.injective
  exact (actualRationalMembrane_coefficient x d p f).trans h

/-- The exact original E-coordinate relation is applied to the very
same rational class used by the signed-count theorem. -/
theorem actualRationalMembrane_original_coordinates
    (f : C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p)))
    (j : Fin (p+1)) (hj : 0<j.val) (i : Fin 2)
    (h : DG08961.smoothPhysicalClass x d p f = actualAdjacentMembrane x d p j i) :
    (actualComplexAdjacentCoordinates x d p
      ((SC20Actual.filledH2CoefficientExtension x d (p+1)).hom
        ((1:ℂ) ⊗ₜ[ℚ] actualRationalMembrane x d (p+1) (Nat.zero_lt_succ p) f))).val =
      adjacentUnit j (Pi.single i 1) := by
  rw [actualRationalMembrane_coefficient,h]
  exact actualAdjacentMembrane_coordinates x d p j hj i

#print axioms actualRationalMembrane_eq_named
#print axioms actualRationalMembrane_original_coordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
