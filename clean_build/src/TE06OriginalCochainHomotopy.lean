import TE06OriginalExternalCocycle

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE03.OriginalSurface TE04.NormalizedProduct
open KnotHolonomy.Topology.SingularLoopClass

def rationalBoundaryFunctional (C : RationalChains) (m : ℕ)
    (b : C.X m →ₗ[ℚ] ℚ) : C.X (m+1) →ₗ[ℚ] ℚ :=
  b.comp (C.d (m+1) m).hom

theorem rationalCochain_difference_of_actual_homotopy {C D : RationalChains}
    {f g : C ⟶ D} (H : Homotopy f g) (m : ℕ)
    (a : D.X (m+1) →ₗ[ℚ] ℚ)
    (ha : ∀ z : D.X (m+2), a (D.d (m+2) (m+1) z) = 0) :
    a.comp (f.f (m+1)).hom - a.comp (g.f (m+1)).hom =
      rationalBoundaryFunctional C m (a.comp (H.hom m (m+1)).hom) := by
  apply LinearMap.ext
  intro z
  change a (f.f (m+1) z) - a (g.f (m+1) z) =
    a (H.hom m (m+1) (C.d (m+1) m z))
  have h := H.comm_succ_apply m z
  rw [h, map_add, map_add, ha (H.hom (m+1) (m+2) z)]
  abel

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "C₀" => chainComplexQ (actualProduct (SigmaTop x d n S) (SigmaTop x d n S))

theorem actual_original_cocycle_shAW_difference (T : TopologyData d.disk) (hT : T.Conditions)
    (hn : 0 < n) (D7 : GG07Data x d n S hn) (m : ℕ)
    (a : (C₀).X (m+1) →ₗ[ℚ] ℚ)
    (ha : ∀ z : (C₀).X (m+2), a ((C₀).d (m+2) (m+1) z) = 0) :
    let K := TE04.actualTE05_original_late_input x d n S T hT hn D7
    a - a.comp ((K.chainData.AW ≫ K.chainData.shuffle).f (m+1)).hom =
      rationalBoundaryFunctional C₀ m (a.comp (K.chainData.productHomotopy.hom m (m+1)).hom) := by
  let K := TE04.actualTE05_original_late_input x d n S T hT hn D7
  have h := rationalCochain_difference_of_actual_homotopy K.chainData.productHomotopy m a ha
  change a.comp (LinearMap.id) - a.comp ((K.chainData.AW ≫ K.chainData.shuffle).f (m+1)).hom =
    rationalBoundaryFunctional C₀ m (a.comp (K.chainData.productHomotopy.hom m (m+1)).hom) at h
  simpa only [LinearMap.comp_id] using h

#print axioms rationalCochain_difference_of_actual_homotopy
#print axioms actual_original_cocycle_shAW_difference

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
