import KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
import KnotHolonomy.Handoff20261011.ActualTargetBirthMeridional
import KnotHolonomy.Handoff20261011.BirthMeridionalCohomology
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

/-! UNREGISTERED / NATIVE-UNCHECKED draft. Pointwise real adjoint cohomology
transport for the unchanged native SOURCE framed pullback. No de Rham
naturality, source kernel Phi, or family regularity is asserted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.BirthMeridionalCohomology
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
namespace KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport
attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
local instance nativeAdjointSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceAdjointH1Transport.LAST.txt" "ADJOINT_H1_START")
  Lean.logInfo "ADJOINT_H1_START"

/-- Complete pointwise inputs. Both groups are Type 0 because the actual
Mathlib cohomology coefficient field is Real : Type 0. -/
structure Transport (Gs Gt : Type) [Group Gs] [Group Gt] where
  e : Gs ≃* Gt
  rhoS : Gs →* SU2
  rhoT : Gt →* SU2
  kappa : SU2
  conjugacy : ∀ gamma, rhoS gamma = kappa * rhoT (e gamma) * kappa⁻¹
  muS : Gs
  muT : Gt
  meridian_eq : e muS = muT⁻¹

variable {Gs Gt : Type} [Group Gs] [Group Gt]

private theorem adjoint_cancel_left (U : SU2) (X : su2) :
    adjointLinear U⁻¹ (adjointLinear U X) = X := by
  change (adjointLinear U⁻¹ * adjointLinear U) X = X
  rw [← adjointLinear_mul, inv_mul_cancel, adjointLinear_one]
  rfl

private theorem adjoint_cancel_right (U : SU2) (X : su2) :
    adjointLinear U (adjointLinear U⁻¹ X) = X := by
  simpa only [inv_inv] using adjoint_cancel_left U⁻¹ X

/-- Literal Ad(kappa), with literal Ad(kappa^-1) inverse. -/
def adjointEquiv (U : SU2) : su2 ≃ₗ[ℝ] su2 where
  __ := adjointLinear U
  invFun := adjointLinear U⁻¹
  left_inv := adjoint_cancel_left U
  right_inv := adjoint_cancel_right U

variable (D : Transport Gs Gt)

/-- Only the existing representation equality is used. -/
theorem intertwining (gamma : Gs) (X : su2) :
    adjointEquiv D.kappa (adjointLinear (D.rhoT (D.e gamma)) X) =
      adjointLinear (D.rhoS gamma) (adjointEquiv D.kappa X) := by
  change adjointLinear D.kappa (adjointLinear (D.rhoT (D.e gamma)) X) = _
  rw [D.conjugacy, adjointLinear_mul, adjointLinear_mul]
  change _ = adjointLinear D.kappa
    (adjointLinear (D.rhoT (D.e gamma))
      (adjointLinear D.kappa⁻¹ (adjointLinear D.kappa X)))
  rw [adjoint_cancel_left]

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (intertwining)
end Transport

private def reverse : Transport Gt Gs where
  e := D.e.symm
  rhoS := D.rhoT
  rhoT := D.rhoS
  kappa := D.kappa⁻¹
  conjugacy gamma := by
    have h := D.conjugacy (D.e.symm gamma)
    rw [D.e.apply_symm_apply] at h
    rw [h]
    group
  muS := D.muT
  muT := D.muS
  meridian_eq := by
    apply D.e.injective
    simp only [D.e.apply_symm_apply, map_inv, D.meridian_eq, inv_inv]

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (reverse)
end Transport

private def cocycleMap :
    groupCohomology.cocycles₁ (adjointRep D.rhoT) →ₗ[ℝ]
      groupCohomology.cocycles₁ (adjointRep D.rhoS) where
  toFun zeta := ⟨fun gamma => adjointEquiv D.kappa (zeta (D.e gamma)), by
    apply (groupCohomology.mem_cocycles₁_iff _).mpr
    intro g h
    change adjointEquiv D.kappa (zeta (D.e (g * h))) =
      adjointLinear (D.rhoS g) (adjointEquiv D.kappa (zeta (D.e h))) +
        adjointEquiv D.kappa (zeta (D.e g))
    rw [map_mul, cocycle_mul, map_add, D.intertwining]
    abel⟩
  map_add' zeta eta := by
    apply Subtype.ext
    funext gamma
    exact map_add (adjointEquiv D.kappa) _ _
  map_smul' r zeta := by
    apply Subtype.ext
    funext gamma
    exact map_smul (adjointEquiv D.kappa) _ _

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (cocycleMap)
end Transport

/-- P zeta(gamma) = Ad(kappa)(zeta(e gamma)) on actual Mathlib cocycles. -/
def cocycleEquiv :
    groupCohomology.cocycles₁ (adjointRep D.rhoT) ≃ₗ[ℝ]
      groupCohomology.cocycles₁ (adjointRep D.rhoS) where
  __ := D.cocycleMap
  invFun := D.reverse.cocycleMap
  left_inv zeta := by
    apply Subtype.ext
    funext gamma
    change adjointLinear D.kappa⁻¹
      (adjointLinear D.kappa (zeta (D.e (D.e.symm gamma)))) = zeta gamma
    rw [D.e.apply_symm_apply, adjoint_cancel_left]
  right_inv zeta := by
    apply Subtype.ext
    funext gamma
    change adjointLinear D.kappa
      (adjointLinear D.kappa⁻¹ (zeta (D.e.symm (D.e gamma)))) = zeta gamma
    rw [D.e.symm_apply_apply, adjoint_cancel_right]

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (cocycleEquiv)
end Transport

@[simp] theorem cocycleEquiv_apply
    (zeta : groupCohomology.cocycles₁ (adjointRep D.rhoT)) (gamma : Gs) :
    D.cocycleEquiv zeta gamma = adjointEquiv D.kappa (zeta (D.e gamma)) := rfl

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (cocycleEquiv_apply)
end Transport

@[simp] theorem cocycleEquiv_symm_apply
    (zeta : groupCohomology.cocycles₁ (adjointRep D.rhoS)) (gamma : Gt) :
    D.cocycleEquiv.symm zeta gamma =
      (adjointEquiv D.kappa).symm (zeta (D.e.symm gamma)) := rfl

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (cocycleEquiv_symm_apply)
end Transport

theorem difference_intertwining (gamma : Gs) (X : su2) :
    adjointEquiv D.kappa (adjointDifference (D.rhoT (D.e gamma)) X) =
      adjointDifference (D.rhoS gamma) (adjointEquiv D.kappa X) := by
  change adjointEquiv D.kappa (adjointLinear _ X - X) =
    adjointLinear _ (adjointEquiv D.kappa X) - adjointEquiv D.kappa X
  rw [map_sub, D.intertwining]

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (difference_intertwining)
end Transport

theorem cocycleEquiv_coboundary (X : su2) :
    D.cocycleEquiv (coboundaryCocycle D.rhoT X) =
      coboundaryCocycle D.rhoS (adjointEquiv D.kappa X) := by
  apply Subtype.ext
  funext gamma
  exact D.difference_intertwining gamma X

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (cocycleEquiv_coboundary)
end Transport

private theorem h1_zero_iff {G : Type} [Group G] (rho : G →* SU2)
    (zeta : groupCohomology.cocycles₁ (adjointRep rho)) :
    groupCohomology.H1π (adjointRep rho) zeta = 0 ↔
      ∃ X : su2, zeta = coboundaryCocycle rho X := by
  rw [groupCohomology.H1π_eq_zero_iff]
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨X, Subtype.ext hX.symm⟩
  · rintro ⟨X, rfl⟩
    exact ⟨X, rfl⟩

private theorem cocycleEquiv_h1_zero_iff
    (zeta : groupCohomology.cocycles₁ (adjointRep D.rhoT)) :
    groupCohomology.H1π (adjointRep D.rhoS) (D.cocycleEquiv zeta) = 0 ↔
      groupCohomology.H1π (adjointRep D.rhoT) zeta = 0 := by
  rw [h1_zero_iff, h1_zero_iff]
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨(adjointEquiv D.kappa).symm X, ?_⟩
    apply D.cocycleEquiv.injective
    rw [D.cocycleEquiv_coboundary, LinearEquiv.apply_symm_apply, hX]
  · rintro ⟨X, rfl⟩
    exact ⟨adjointEquiv D.kappa X, D.cocycleEquiv_coboundary X⟩

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (cocycleEquiv_h1_zero_iff)
end Transport

private theorem h1pi_surjective {G : Type} [Group G] (rho : G →* SU2) :
    Function.Surjective (groupCohomology.H1π (adjointRep rho)).hom := by
  intro x
  induction x using groupCohomology.H1_induction_on with
  | h zeta => exact ⟨zeta, rfl⟩

private theorem h1_kernel_map :
    (LinearMap.ker (groupCohomology.H1π (adjointRep D.rhoT)).hom).map
      D.cocycleEquiv.toLinearMap =
        LinearMap.ker (groupCohomology.H1π (adjointRep D.rhoS)).hom := by
  ext zeta
  constructor
  · rintro ⟨eta, heta, rfl⟩
    exact (D.cocycleEquiv_h1_zero_iff eta).mpr heta
  · intro hzeta
    refine ⟨D.cocycleEquiv.symm zeta, ?_, D.cocycleEquiv.apply_symm_apply zeta⟩
    apply (D.cocycleEquiv_h1_zero_iff _).mp
    simpa using hzeta

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (h1_kernel_map)
end Transport

/-- Actual H1, using the kernel quotient of the actual public H1 projection. -/
def h1Equiv : groupCohomology.H1 (adjointRep D.rhoT) ≃ₗ[ℝ]
    groupCohomology.H1 (adjointRep D.rhoS) :=
  ((groupCohomology.H1π (adjointRep D.rhoT)).hom.quotKerEquivOfSurjective
      (h1pi_surjective D.rhoT)).symm |>.trans
    ((Submodule.Quotient.equiv _ _ D.cocycleEquiv D.h1_kernel_map).trans
      ((groupCohomology.H1π (adjointRep D.rhoS)).hom.quotKerEquivOfSurjective
        (h1pi_surjective D.rhoS)))

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (h1Equiv)
end Transport

@[simp] theorem h1Equiv_projection
    (zeta : groupCohomology.cocycles₁ (adjointRep D.rhoT)) :
    D.h1Equiv (groupCohomology.H1π (adjointRep D.rhoT) zeta) =
      groupCohomology.H1π (adjointRep D.rhoS) (D.cocycleEquiv zeta) := by
  simp [h1Equiv, Submodule.Quotient.equiv, Submodule.mapQ]

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (h1Equiv_projection)
end Transport

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceAdjointH1Transport.LAST.txt" "ADJOINT_H1_QUOTIENT_DECLARED")
  Lean.logInfo "ADJOINT_H1_QUOTIENT_DECLARED"

/-- The actual invariant submodules, before converting back to Mathlib H0. -/
def invariantEquiv : (adjointRep D.rhoT).ρ.invariants ≃ₗ[ℝ]
    (adjointRep D.rhoS).ρ.invariants where
  toFun X := ⟨adjointEquiv D.kappa X, by
    intro gamma
    change adjointLinear (D.rhoS gamma) (adjointEquiv D.kappa X) = _
    rw [← D.intertwining]
    exact congrArg (adjointEquiv D.kappa) (X.property (D.e gamma))⟩
  invFun X := ⟨(adjointEquiv D.kappa).symm X, by
    intro gamma
    apply (adjointEquiv D.kappa).injective
    change adjointEquiv D.kappa
      (adjointLinear (D.rhoT gamma) ((adjointEquiv D.kappa).symm X)) =
      adjointEquiv D.kappa ((adjointEquiv D.kappa).symm X)
    have h := D.intertwining (D.e.symm gamma) ((adjointEquiv D.kappa).symm X)
    simp only [D.e.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
    rw [h, LinearEquiv.apply_symm_apply]
    exact X.property (D.e.symm gamma)⟩
  left_inv X := by apply Subtype.ext; exact (adjointEquiv D.kappa).symm_apply_apply X.val
  right_inv X := by apply Subtype.ext; exact (adjointEquiv D.kappa).apply_symm_apply X.val
  map_add' X Y := by apply Subtype.ext; exact map_add (adjointEquiv D.kappa) X.val Y.val
  map_smul' r X := by apply Subtype.ext; exact map_smul (adjointEquiv D.kappa) r X.val

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (invariantEquiv)
end Transport

/-- Actual H0, using the existing Mathlib invariant-space isomorphism. -/
def h0Equiv : groupCohomology.H0 (adjointRep D.rhoT) ≃ₗ[ℝ]
    groupCohomology.H0 (adjointRep D.rhoS) :=
  (groupCohomology.H0Iso (adjointRep D.rhoT)).toLinearEquiv.trans
    (D.invariantEquiv.trans (groupCohomology.H0Iso (adjointRep D.rhoS)).toLinearEquiv.symm)

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (h0Equiv)
end Transport

/-- Public cocycle_inv preserves the exact image(Ad(rho(mu))-1), also at
central holonomy. The same vector X is a witness after inversion. -/
theorem meridian_inverse_iff {G : Type} [Group G] (rho : G →* SU2)
    (mu : G) (zeta : groupCohomology.cocycles₁ (adjointRep rho)) :
    zeta mu⁻¹ ∈ LinearMap.range (adjointDifference (rho mu⁻¹)) ↔
      zeta mu ∈ LinearMap.range (adjointDifference (rho mu)) := by
  have forward (g : G) (hg : zeta g ∈ LinearMap.range (adjointDifference (rho g))) :
      zeta g⁻¹ ∈ LinearMap.range (adjointDifference (rho g⁻¹)) := by
    obtain ⟨X, hX⟩ := hg
    refine ⟨X, ?_⟩
    rw [cocycle_inv, ← hX, map_inv]
    change adjointLinear (rho g)⁻¹ X - X =
      -adjointLinear (rho g)⁻¹ (adjointLinear (rho g) X - X)
    rw [map_sub, adjoint_cancel_left]
    abel
  constructor
  · intro h
    simpa only [inv_inv] using forward mu⁻¹ h
  · exact forward mu

private theorem range_intertwining_iff (gamma : Gs) (Y : su2) :
    adjointEquiv D.kappa Y ∈ LinearMap.range (adjointDifference (D.rhoS gamma)) ↔
      Y ∈ LinearMap.range (adjointDifference (D.rhoT (D.e gamma))) := by
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨(adjointEquiv D.kappa).symm X, ?_⟩
    apply (adjointEquiv D.kappa).injective
    rw [D.difference_intertwining, LinearEquiv.apply_symm_apply]
    exact hX
  · rintro ⟨X, hX⟩
    exact ⟨adjointEquiv D.kappa X, (D.difference_intertwining gamma X).symm.trans
      (congrArg (adjointEquiv D.kappa) hX)⟩

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (range_intertwining_iff)
end Transport

theorem meridionalCocycle_iff
    (zeta : groupCohomology.cocycles₁ (adjointRep D.rhoT)) :
    D.cocycleEquiv zeta ∈ meridionalCocycles D.rhoS D.muS ↔
      zeta ∈ meridionalCocycles D.rhoT D.muT := by
  change adjointEquiv D.kappa (zeta (D.e D.muS)) ∈
    LinearMap.range (adjointDifference (D.rhoS D.muS)) ↔ _
  rw [D.range_intertwining_iff, D.meridian_eq]
  exact meridian_inverse_iff D.rhoT D.muT zeta

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (meridionalCocycle_iff)
end Transport

private theorem meridional_cocycle_map :
    (meridionalCocycles D.rhoT D.muT).map D.cocycleEquiv.toLinearMap =
      meridionalCocycles D.rhoS D.muS := by
  ext zeta
  constructor
  · rintro ⟨eta, heta, rfl⟩
    exact (D.meridionalCocycle_iff eta).mpr heta
  · intro hzeta
    refine ⟨D.cocycleEquiv.symm zeta, ?_, D.cocycleEquiv.apply_symm_apply zeta⟩
    apply (D.meridionalCocycle_iff _).mp
    simpa using hzeta

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (meridional_cocycle_map)
end Transport

def meridionalCocycleEquiv : meridionalCocycles D.rhoT D.muT ≃ₗ[ℝ]
    meridionalCocycles D.rhoS D.muS :=
  D.cocycleEquiv.ofSubmodules _ _ D.meridional_cocycle_map

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (meridionalCocycleEquiv)
end Transport

/-- The restriction is to the original range of meridionalProjection in actual H1. -/
theorem meridionalH1_map :
    (meridionalH1Image D.rhoT D.muT).map D.h1Equiv.toLinearMap =
      meridionalH1Image D.rhoS D.muS := by
  ext x
  constructor
  · rintro ⟨y, ⟨zeta, hzeta⟩, rfl⟩
    refine ⟨D.meridionalCocycleEquiv zeta, ?_⟩
    change groupCohomology.H1π (adjointRep D.rhoS)
      (D.cocycleEquiv zeta.val) = D.h1Equiv y
    rw [← D.h1Equiv_projection]
    exact congrArg D.h1Equiv hzeta
  · rintro ⟨zeta, rfl⟩
    let eta := D.meridionalCocycleEquiv.symm zeta
    refine ⟨meridionalProjection D.rhoT D.muT eta, ⟨eta, rfl⟩, ?_⟩
    change D.h1Equiv (groupCohomology.H1π (adjointRep D.rhoT) eta.val) =
      groupCohomology.H1π (adjointRep D.rhoS) zeta.val
    rw [D.h1Equiv_projection]
    have he : D.cocycleEquiv eta.val = zeta.val := by
      exact congrArg Subtype.val (D.meridionalCocycleEquiv.apply_symm_apply zeta)
    rw [he]

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (meridionalH1_map)
end Transport

def meridionalH1Equiv : meridionalH1Image D.rhoT D.muT ≃ₗ[ℝ]
    meridionalH1Image D.rhoS D.muS :=
  D.h1Equiv.ofSubmodules _ _ D.meridionalH1_map

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (meridionalH1Equiv)
end Transport

abbrev targetCohomology (D : Transport Gs Gt) :=
  groupCohomology.H0 (adjointRep D.rhoT) × meridionalH1Image D.rhoT D.muT
namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (targetCohomology)
end Transport

abbrev sourceCohomology (D : Transport Gs Gt) :=
  groupCohomology.H0 (adjointRep D.rhoS) × meridionalH1Image D.rhoS D.muS

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (sourceCohomology)
end Transport

def cohomologyProductEquiv : D.targetCohomology ≃ₗ[ℝ] D.sourceCohomology :=
  D.h0Equiv.prodCongr D.meridionalH1Equiv

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (cohomologyProductEquiv)
end Transport

theorem cohomology_finrank_eq :
    Module.finrank ℝ D.targetCohomology = Module.finrank ℝ D.sourceCohomology :=
  D.cohomologyProductEquiv.finrank_eq

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (cohomology_finrank_eq)
end Transport

theorem cohomology_finiteDimensional_iff :
    FiniteDimensional ℝ D.targetCohomology ↔ FiniteDimensional ℝ D.sourceCohomology := by
  constructor
  · intro h
    letI := h
    exact D.cohomologyProductEquiv.finiteDimensional
  · intro h
    letI := h
    exact D.cohomologyProductEquiv.symm.finiteDimensional

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (cohomology_finiteDimensional_iff)
end Transport

/-- The exact rank/finite-dimension pair consumed by a kernel-Phi rank receiver.
This does not produce either analytical kernel-Phi isomorphism. -/
theorem rank_receiver (n : ℕ) :
    (FiniteDimensional ℝ D.targetCohomology ∧ Module.finrank ℝ D.targetCohomology = n) ↔
      (FiniteDimensional ℝ D.sourceCohomology ∧ Module.finrank ℝ D.sourceCohomology = n) := by
  rw [D.cohomology_finiteDimensional_iff, D.cohomology_finrank_eq]

namespace Transport
export KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport (rank_receiver)
end Transport

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceAdjointH1Transport.LAST.txt" "ADJOINT_H1_MERIDIONAL_RANK_DECLARED")
  Lean.logInfo "ADJOINT_H1_MERIDIONAL_RANK_DECLARED"

/-- Literal native target versus native SOURCE comparison. In particular kappa
is q_A * W, not q_A * C_A from the different old SOURCE full model. -/
def nativeTransport (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0) :
    Transport (KnotExteriorPeripheralLoops.ComplementGroup (sourceRep m))
      (KnotExteriorPeripheralLoops.ComplementGroup (targetRep m)) where
  e := SourceMarkedFamilyAlignment.fixedBasedGroupEquiv m hm
  rhoS := nativeSourceRepresentation m hm A hflat
  rhoT := nativeTargetRepresentation m hm A hflat
  kappa := canonicalReadbackFrame m hm A hflat * SourceExistingFamilyTransport.sourceWeyl
  conjugacy gamma := by
    have h := congrArg (fun rho : KnotExteriorPeripheralLoops.ComplementGroup (sourceRep m) →* SU2 =>
      rho gamma) (nativeSource_canonical_readback m hm A hflat)
    change nativeSourceRepresentation m hm A hflat gamma =
      canonicalReadbackFrame m hm A hflat *
        (SourceExistingFamilyTransport.sourceWeyl * nativeTargetRepresentation m hm A hflat
          (SourceMarkedFamilyAlignment.fixedBasedGroupEquiv m hm gamma) *
            SourceExistingFamilyTransport.sourceWeyl⁻¹) * (canonicalReadbackFrame m hm A hflat)⁻¹ at h
    rw [h]
    group
  muS := KnotExteriorPeripheralLoops.complementMeridian (sourceRep m)
  muT := targetBasedMeridian m
  meridian_eq := by
    have ht : targetBasedMeridian m = KnotExteriorPeripheralLoops.complementMeridian (targetRep m) :=
      CanonicalCollarMeridian.canonicalCollarMeridian_eq_complementMeridian (targetRep m)
    rw [ht]
    exact SourceMarkedFamilyAlignment.fixedBasedGroupEquiv_meridian m hm

/-- Literal whole-value readback of the same actual e, representations,
q_A*W, and both original based meridians. -/
theorem nativeTransport_fields (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0) :
    (nativeTransport m hm A hflat).e = SourceMarkedFamilyAlignment.fixedBasedGroupEquiv m hm ∧
    (nativeTransport m hm A hflat).rhoS = nativeSourceRepresentation m hm A hflat ∧
    (nativeTransport m hm A hflat).rhoT = nativeTargetRepresentation m hm A hflat ∧
    (nativeTransport m hm A hflat).kappa =
      canonicalReadbackFrame m hm A hflat * SourceExistingFamilyTransport.sourceWeyl ∧
    (nativeTransport m hm A hflat).muS =
      KnotExteriorPeripheralLoops.complementMeridian (sourceRep m) ∧
    (nativeTransport m hm A hflat).muT = targetBasedMeridian m :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def nativeH0Equiv (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0) :
    groupCohomology.H0 (adjointRep (nativeTargetRepresentation m hm A hflat)) ≃ₗ[ℝ]
      groupCohomology.H0 (adjointRep (nativeSourceRepresentation m hm A hflat)) :=
  (nativeTransport m hm A hflat).h0Equiv

def nativeH1Equiv (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0) :
    groupCohomology.H1 (adjointRep (nativeTargetRepresentation m hm A hflat)) ≃ₗ[ℝ]
      groupCohomology.H1 (adjointRep (nativeSourceRepresentation m hm A hflat)) :=
  (nativeTransport m hm A hflat).h1Equiv

def nativeMeridionalH1Equiv (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0) :
    meridionalH1Image (nativeTargetRepresentation m hm A hflat) (targetBasedMeridian m) ≃ₗ[ℝ]
      meridionalH1Image (nativeSourceRepresentation m hm A hflat)
        (KnotExteriorPeripheralLoops.complementMeridian (sourceRep m)) :=
  (nativeTransport m hm A hflat).meridionalH1Equiv

/-- Fully supplied actual product equivalence, for every native flat target A. -/
def nativeCohomologyProductEquiv (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0) :
    (groupCohomology.H0 (adjointRep (nativeTargetRepresentation m hm A hflat)) ×
      meridionalH1Image (nativeTargetRepresentation m hm A hflat) (targetBasedMeridian m)) ≃ₗ[ℝ]
    (groupCohomology.H0 (adjointRep (nativeSourceRepresentation m hm A hflat)) ×
      meridionalH1Image (nativeSourceRepresentation m hm A hflat)
        (KnotExteriorPeripheralLoops.complementMeridian (sourceRep m))) :=
  (nativeTransport m hm A hflat).cohomologyProductEquiv

theorem native_rank_receiver (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0) (n : ℕ) :
    (FiniteDimensional ℝ
      (groupCohomology.H0 (adjointRep (nativeTargetRepresentation m hm A hflat)) ×
        meridionalH1Image (nativeTargetRepresentation m hm A hflat) (targetBasedMeridian m)) ∧
      Module.finrank ℝ
        (groupCohomology.H0 (adjointRep (nativeTargetRepresentation m hm A hflat)) ×
          meridionalH1Image (nativeTargetRepresentation m hm A hflat) (targetBasedMeridian m)) = n) ↔
    (FiniteDimensional ℝ
      (groupCohomology.H0 (adjointRep (nativeSourceRepresentation m hm A hflat)) ×
        meridionalH1Image (nativeSourceRepresentation m hm A hflat)
          (KnotExteriorPeripheralLoops.complementMeridian (sourceRep m))) ∧
      Module.finrank ℝ
        (groupCohomology.H0 (adjointRep (nativeSourceRepresentation m hm A hflat)) ×
          meridionalH1Image (nativeSourceRepresentation m hm A hflat)
            (KnotExteriorPeripheralLoops.complementMeridian (sourceRep m))) = n) :=
  (nativeTransport m hm A hflat).rank_receiver n


-- Typed Data boundaries; these are compiletime Data checks, never Prop expecteds.
#check (@KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport.Transport : ∀ (Gs Gt : Type) [Group Gs] [Group Gt], Type)

#check (@KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport.adjointEquiv : ∀ (U : SU2),
su2 ≃ₗ[ℝ] su2)

#check (@KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport.cocycleEquiv : ∀ {Gs Gt : Type} [Group Gs] [Group Gt] (D : Transport Gs Gt),
groupCohomology.cocycles₁ (adjointRep D.rhoT) ≃ₗ[ℝ]
      groupCohomology.cocycles₁ (adjointRep D.rhoS))

#check (@KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport.h1Equiv : ∀ {Gs Gt : Type} [Group Gs] [Group Gt] (D : Transport Gs Gt),
groupCohomology.H1 (adjointRep D.rhoT) ≃ₗ[ℝ]
    groupCohomology.H1 (adjointRep D.rhoS))

#check (@KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport.invariantEquiv : ∀ {Gs Gt : Type} [Group Gs] [Group Gt] (D : Transport Gs Gt),
(adjointRep D.rhoT).ρ.invariants ≃ₗ[ℝ]
    (adjointRep D.rhoS).ρ.invariants)

#check (@KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport.h0Equiv : ∀ {Gs Gt : Type} [Group Gs] [Group Gt] (D : Transport Gs Gt),
groupCohomology.H0 (adjointRep D.rhoT) ≃ₗ[ℝ]
    groupCohomology.H0 (adjointRep D.rhoS))

#check (@KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport.meridionalCocycleEquiv : ∀ {Gs Gt : Type} [Group Gs] [Group Gt] (D : Transport Gs Gt),
meridionalCocycles D.rhoT D.muT ≃ₗ[ℝ]
    meridionalCocycles D.rhoS D.muS)

#check (@KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport.meridionalH1Equiv : ∀ {Gs Gt : Type} [Group Gs] [Group Gt] (D : Transport Gs Gt),
meridionalH1Image D.rhoT D.muT ≃ₗ[ℝ]
    meridionalH1Image D.rhoS D.muS)

#check (@KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport.targetCohomology : ∀ {Gs Gt : Type} [Group Gs] [Group Gt],
∀ (D : Transport Gs Gt), Type)

#check (@KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport.sourceCohomology : ∀ {Gs Gt : Type} [Group Gs] [Group Gt],
∀ (D : Transport Gs Gt), Type)

#check (@KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport.cohomologyProductEquiv : ∀ {Gs Gt : Type} [Group Gs] [Group Gt] (D : Transport Gs Gt),
D.targetCohomology ≃ₗ[ℝ] D.sourceCohomology)

#check (@KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport.nativeTransport : ∀ (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0),
Transport (KnotExteriorPeripheralLoops.ComplementGroup (sourceRep m))
      (KnotExteriorPeripheralLoops.ComplementGroup (targetRep m)))

#check (@KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport.nativeH0Equiv : ∀ (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0),
groupCohomology.H0 (adjointRep (nativeTargetRepresentation m hm A hflat)) ≃ₗ[ℝ]
      groupCohomology.H0 (adjointRep (nativeSourceRepresentation m hm A hflat)))

#check (@KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport.nativeH1Equiv : ∀ (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0),
groupCohomology.H1 (adjointRep (nativeTargetRepresentation m hm A hflat)) ≃ₗ[ℝ]
      groupCohomology.H1 (adjointRep (nativeSourceRepresentation m hm A hflat)))

#check (@KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport.nativeMeridionalH1Equiv : ∀ (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0),
meridionalH1Image (nativeTargetRepresentation m hm A hflat) (targetBasedMeridian m) ≃ₗ[ℝ]
      meridionalH1Image (nativeSourceRepresentation m hm A hflat)
        (KnotExteriorPeripheralLoops.complementMeridian (sourceRep m)))

#check (@KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport.nativeCohomologyProductEquiv : ∀ (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0),
(groupCohomology.H0 (adjointRep (nativeTargetRepresentation m hm A hflat)) ×
      meridionalH1Image (nativeTargetRepresentation m hm A hflat) (targetBasedMeridian m)) ≃ₗ[ℝ]
    (groupCohomology.H0 (adjointRep (nativeSourceRepresentation m hm A hflat)) ×
      meridionalH1Image (nativeSourceRepresentation m hm A hflat)
        (KnotExteriorPeripheralLoops.complementMeridian (sourceRep m))))

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceAdjointH1Transport.LAST.txt" "ADJOINT_H1_SOURCE_EOF")
  Lean.logInfo "ADJOINT_H1_SOURCE_EOF"

end KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport

-- Same matrix and native real su2 instances for appended whole-contract checks.
attribute [local instance] KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
  KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport.nativeAdjointSU2Module
