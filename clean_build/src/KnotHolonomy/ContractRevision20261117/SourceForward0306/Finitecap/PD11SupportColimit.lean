import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11CofinalExcision

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Function CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
open PD07Reentry1056

variable (Y : TopCat.{0}) (M : ModuleCat.{0} ℚ) (q : ℕ)
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable (f : ∀ K : CompactSupportIndex Y, SupportStage Y M q K →ₗ[ℚ] V)
variable (hf : ∀ K L (h : K ≤ L) a, f L (supportStageMap Y M q K L h a) = f K a)

def supportColimitMap : compactSupportCohomology Y M q →ₗ[ℚ] V :=
  Module.DirectLimit.lift ℚ (CompactSupportIndex Y) (SupportStage Y M q)
    (supportStageMap Y M q) f hf

theorem supportColimitMap_of (K : CompactSupportIndex Y) (a : SupportStage Y M q K) :
    supportColimitMap Y M q f hf (compactSupportOf Y M q K a) = f K a :=
  Module.DirectLimit.lift_of f hf a

theorem supportColimitMap_bijective
    (hcofinal : ∀ K : CompactSupportIndex Y, ∃ L : CompactSupportIndex Y,
      K ≤ L ∧ Bijective (f L)) : Bijective (supportColimitMap Y M q f hf) := by
  have zero (z : compactSupportCohomology Y M q)
      (hz : supportColimitMap Y M q f hf z = 0) : z = 0 := by
    obtain ⟨K,a,rfl⟩ := PD07Data.actual.representative Y M q z
    rw [supportColimitMap_of] at hz
    obtain ⟨L,hKL,hL⟩ := hcofinal K
    have hs : supportStageMap Y M q K L hKL a = 0 := hL.1 (by rw [hf,hz,map_zero])
    have he : compactSupportOf Y M q K a = compactSupportOf Y M q L 0 := by
      apply (PD07Data.actual.equality_witness Y M q K L a 0).mpr
      exact ⟨L,hKL,le_rfl,by rw [hs,map_zero]⟩
    exact he.trans (map_zero _)
  constructor
  · intro z w hzw
    apply sub_eq_zero.mp
    apply zero
    rw [map_sub,hzw,sub_self]
  · intro v
    obtain ⟨L,_,hL⟩ := hcofinal ⟨∅,isCompact_empty⟩
    obtain ⟨a,ha⟩ := hL.2 v
    exact ⟨compactSupportOf Y M q L a,(supportColimitMap_of Y M q f hf L a).trans ha⟩

def supportColimitEquiv
    (hcofinal : ∀ K : CompactSupportIndex Y, ∃ L : CompactSupportIndex Y,
      K ≤ L ∧ Bijective (f L)) : compactSupportCohomology Y M q ≃ₗ[ℚ] V :=
  LinearEquiv.ofBijective (supportColimitMap Y M q f hf)
    (supportColimitMap_bijective Y M q f hf hcofinal)

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The actual singular collar-excision isomorphism. It uses the accepted
compact-support direct limit and the unchanged quotient of the physical
pair, and is valid in every degree. -/
def originalCollarExcision (q : ℕ) :
    compactSupportCohomology (TopCat.of (OriginalInterior x d n hn)) coeff q ≃ₗ[ℚ]
      (actualCapPair x d n hn).singularCohomology coeff ℚ coeff q :=
  supportColimitEquiv (TopCat.of (OriginalInterior x d n hn)) coeff q
    (originalBoundaryStageMap x d n hn q)
    (originalBoundaryStageMap_natural x d n hn q)
    (originalBoundaryStageMap_cofinal x d n hn q)

theorem originalCollarExcision_stage (q : ℕ)
    (K : CompactSupportIndex (TopCat.of (OriginalInterior x d n hn)))
    (a : SupportStage (TopCat.of (OriginalInterior x d n hn)) coeff q K) :
    originalCollarExcision x d n hn q
        (compactSupportOf (TopCat.of (OriginalInterior x d n hn)) coeff q K a) =
      originalBoundaryStageMap x d n hn q K a :=
  supportColimitMap_of (TopCat.of (OriginalInterior x d n hn)) coeff q
    (originalBoundaryStageMap x d n hn q)
    (originalBoundaryStageMap_natural x d n hn q) K a

theorem originalCollarExcision_left (q : ℕ)
    (a : compactSupportCohomology (TopCat.of (OriginalInterior x d n hn)) coeff q) :
    (originalCollarExcision x d n hn q).symm (originalCollarExcision x d n hn q a) = a :=
  (originalCollarExcision x d n hn q).symm_apply_apply a

theorem originalCollarExcision_right (q : ℕ)
    (a : (actualCapPair x d n hn).singularCohomology coeff ℚ coeff q) :
    originalCollarExcision x d n hn q ((originalCollarExcision x d n hn q).symm a) = a :=
  (originalCollarExcision x d n hn q).apply_symm_apply a

#print axioms supportColimitMap_bijective
#print axioms originalCollarExcision
#print axioms originalCollarExcision_stage

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
