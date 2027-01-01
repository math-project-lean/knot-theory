import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12Coefficients
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
open CurrentCoefficients DG01 DG01.RationalCap

/-- Degreewise splitting witnesses for the actual cycles inclusion and
homology quotient, before changing coefficients. -/
structure RationalDegreeSplitData (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (q : ℕ) where
  cyclesRetraction : K.X q →ₗ[ℚ] K.cycles q
  homologySection : K.homology q →ₗ[ℚ] K.cycles q
  cycles_left : cyclesRetraction.comp (K.iCycles q).hom = LinearMap.id
  homology_right : (K.homologyπ q).hom.comp homologySection = LinearMap.id

def rationalDegreeSplit (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (q : ℕ) :
    RationalDegreeSplitData K q := by
  letI : Module.Free ℚ (K.homology q) := Module.Free.of_divisionRing ℚ _
  letI : Module.Projective ℚ (K.homology q) := Module.Projective.of_free
  have hi := (ModuleCat.mono_iff_injective (K.iCycles q)).mp inferInstance
  have hp := (ModuleCat.epi_iff_surjective (K.homologyπ q)).mp inferInstance
  have hr := LinearMap.exists_leftInverse_of_injective (K.iCycles q).hom
    (LinearMap.ker_eq_bot.mpr hi)
  have hs := LinearMap.exists_rightInverse_of_surjective (K.homologyπ q).hom
    (LinearMap.range_eq_top.mpr hp)
  exact ⟨hr.choose,hs.choose,hr.choose_spec,hs.choose_spec⟩

theorem rationalDegreeSplit_cycles (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (q : ℕ) :
    K.iCycles q ≫ ModuleCat.ofHom (rationalDegreeSplit K q).cyclesRetraction = 𝟙 _ := by
  ext z
  exact LinearMap.congr_fun (rationalDegreeSplit K q).cycles_left z

theorem rationalDegreeSplit_homology (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (q : ℕ) :
    ModuleCat.ofHom (rationalDegreeSplit K q).homologySection ≫ K.homologyπ q = 𝟙 _ := by
  ext z
  exact LinearMap.congr_fun (rationalDegreeSplit K q).homology_right z

theorem complexifiedDegreeSplit (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (q : ℕ) :
    complexify.map (K.iCycles q) ≫ complexify.map (ModuleCat.ofHom (rationalDegreeSplit K q).cyclesRetraction) = 𝟙 _ ∧
    complexify.map (ModuleCat.ofHom (rationalDegreeSplit K q).homologySection) ≫
      complexify.map (K.homologyπ q) = 𝟙 _ := by
  constructor
  · rw [←complexify.map_comp,rationalDegreeSplit_cycles,complexify.map_id]
  · rw [←complexify.map_comp,rationalDegreeSplit_homology,complexify.map_id]

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def originalRelativeDegreeSplit (q : ℕ) := rationalDegreeSplit (SC20Actual.filledRelativeQChains x d n hn) q
def originalOrdinaryDegreeSplit (q : ℕ) := rationalDegreeSplit (awQChains (capTop x d n)) q

#print axioms originalRelativeDegreeSplit
#print axioms originalOrdinaryDegreeSplit
#print axioms complexifiedDegreeSplit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
