import P029SC28FixedAxisGeometry
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD06
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The original rational relative top homology has dimension one.
This follows from original PD10, all-degree PD11 collar excision, connected
H0, and rational UCT. Finiteness is proved from the finite dual; it is not
assumed for the chain spaces or for arbitrary complex cohomology. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open DG01 DG01.RationalCap

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

include hn in
theorem filled_pathConnected : PathConnectedSpace (CapFilledCarrier x d n) := by
  letI := capFilledChartedSpace x d n hn
  letI := P029SC28.DoubleDeck.filled_preconnected x d n
  letI : ConnectedSpace (CapFilledCarrier x d n) :=
    ⟨⟨P029SC28.DoubleDeck.fixedCapPoint x d n⟩⟩
  letI : LocallyPathConnectedSpace (CapFilledCarrier x d n) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n)
  exact pathConnectedSpace_iff_connectedSpace.mpr inferInstance

def filledH0Equiv : (awQChains (capTop x d n)).homology 0 ≃ₗ[ℚ] ℚ := by
  letI := filled_pathConnected x d n hn
  exact (asIso (TopCat.singularHomology₀ε (capTop x d n) coeff)).toLinearEquiv.trans
    PD09.rationalCoefficientEquiv

abbrev RationalTopCohomology :=
  ((AD06.relativeOrdinary x d n hn).linearYonedaObj ℚ coeff).homology 4
abbrev RationalTopHomology := (AD06.relativeOrdinary x d n hn).homology 4

def rationalTopCohomologyEquiv : RationalTopCohomology x d n hn ≃ₗ[ℚ] ℚ :=
  (((PD11.originalCollarExcision x d n hn 4).symm.trans
    (PD10.originalInteriorD4 x d n hn)).trans
    (PD11.originalInteriorHomologyIso x d n hn 0).toLinearEquiv).trans
    (filledH0Equiv x d n hn)

def rationalTopDualEquiv : Module.Dual ℚ (RationalTopHomology x d n hn) ≃ₗ[ℚ] ℚ :=
  (PD09.rationalUCT (AD06.relativeOrdinary x d n hn) 4).symm.trans
    (rationalTopCohomologyEquiv x d n hn)

theorem rationalTopHomology_finite : Module.Finite ℚ (RationalTopHomology x d n hn) := by
  haveI : Module.Finite ℚ (Module.Dual ℚ (RationalTopHomology x d n hn)) :=
    Module.Finite.equiv (rationalTopDualEquiv x d n hn).symm
  exact (Module.finite_dual_iff ℚ).mp inferInstance

theorem rationalTopHomology_finrank : Module.finrank ℚ (RationalTopHomology x d n hn) = 1 := by
  letI := rationalTopHomology_finite x d n hn
  have hd : Module.finrank ℚ (Module.Dual ℚ (RationalTopHomology x d n hn)) =
      Module.finrank ℚ (RationalTopHomology x d n hn) := by
    unfold Module.finrank
    rw [Module.dual_rank_eq, Cardinal.lift_id]
  exact hd.symm.trans ((rationalTopDualEquiv x d n hn).finrank_eq.trans (Module.finrank_self ℚ))

/-- In particular the same original fundamental class spans as soon as its
positive local readback establishes that it is nonzero. -/
theorem rationalTopHomology_spanned (v : RationalTopHomology x d n hn) (hv : v ≠ 0)
    (w : RationalTopHomology x d n hn) : ∃ c : ℚ, c • v = w :=
  exists_smul_eq_of_finrank_eq_one (rationalTopHomology_finrank x d n hn) hv w

theorem rationalTopHomology_eval_injective (v : RationalTopHomology x d n hn) (hv : v ≠ 0)
    {W : Type} [AddCommGroup W] [Module ℚ W] :
    Function.Injective (fun f : RationalTopHomology x d n hn →ₗ[ℚ] W => f v) := by
  intro f g h
  change f v = g v at h
  apply LinearMap.ext
  intro w
  obtain ⟨c, rfl⟩ := rationalTopHomology_spanned x d n hn v hv w
  rw [map_smul, map_smul, h]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
