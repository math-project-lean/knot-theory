import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05NativePairLES
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentRelativeCokernel
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open DG01 CurrentCoefficients
variable (P : SSetPair.{0}) (n : ℕ)
local notation "f" => SSet.chainComplexMap P.hom coeff
local notation "e" => pairChainQuotient P coeff
local notation "π" => (P.chainComplexπ coeff).f n

theorem pairDegreeProjection_then_cokernel :
    (π) ≫ ((e).hom.f n) = (cokernel.π f).f n := by
  exact congrArg (fun t => HomologicalComplex.Hom.f t n) (pairChainQuotient_π P coeff)

theorem pairDegreeProjection_surjective : Surjective (π).hom := by
  intro q
  let t := ((e).hom.f n).hom q
  obtain ⟨a,ha⟩ := chainCokernelπ_surjective f n t
  refine ⟨a,?_⟩
  have E : ((e).hom.f n).hom ((π).hom a) = ((e).hom.f n).hom q :=
    (ConcreteCategory.congr_hom (pairDegreeProjection_then_cokernel P n) a).trans ha
  apply (ModuleCat.mono_iff_injective ((e).hom.f n)).mp inferInstance
  exact E

theorem pairDegreeProjection_zero_iff (w : ↑((QF.obj P.right).X n)) :
    (π).hom w = 0 ↔ ∃ v, ((f).f n).hom v = w := by
  rw [← chainCokernelπ_eq_zero_iff f n w]
  have eπ := ConcreteCategory.congr_hom (pairDegreeProjection_then_cokernel P n) w
  change ((e).hom.f n).hom ((π).hom w) = _ at eπ
  constructor
  · intro hz
    exact eπ.symm.trans ((congrArg ((e).hom.f n).hom hz).trans (map_zero _))
  · intro hz
    apply (ModuleCat.mono_iff_injective ((e).hom.f n)).mp inferInstance
    exact (eπ.trans hz).trans (map_zero _).symm

#print axioms pairDegreeProjection_surjective
#print axioms pairDegreeProjection_zero_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
