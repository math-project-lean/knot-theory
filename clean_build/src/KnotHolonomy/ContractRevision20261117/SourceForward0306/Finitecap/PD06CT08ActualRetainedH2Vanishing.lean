import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualRetainedSeamHomologyIso
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualAbsoluteRationalKernel
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01 DG01.RationalCap PD04

/-- Denominator clearing on the literal absolute chain comparison is
enough to transfer vanishing of its genuine integral H_n to its true Q H_n. -/
theorem ct08_actual_rational_higher_of_integral_zero (X : Type) [TopologicalSpace X] (n : ℕ)
    [Subsingleton ((integralSingularChains X).homology n)] :
    IsZero ((awQChains (TopCat.of X)).homology n) := by
  haveI : Subsingleton ((awQChains (TopCat.of X)).homology n) := by
    refine ⟨fun u v => sub_eq_zero.mp ?_⟩
    obtain ⟨m,hm,b,hb⟩ := ct08_actual_absolute_coefficient_clears (X:=X) n (u-v)
    have eb : b = 0 := Subsingleton.elim _ _
    rw [eb,map_zero] at hb
    change m • (u-v) = 0 at hb
    have mQ : (m:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    exact (smul_eq_zero.mp ((Nat.cast_smul_eq_nsmul ℚ m (u-v)).trans hb)).resolve_left mQ
  exact ModuleCat.isZero_of_subsingleton _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceEuler
open DG01 DG01.RationalCap PD06
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

/-- Higher absolute homology of the actual retained Completion region
vanishes through its exact original annulus deformation, not a rank claim. -/
theorem actual_CT08_retained_higher_HQ_isZero (n : ℕ) (hn : 2 ≤ n) :
    IsZero ((awQChains (TopCat.of (originalSurfacePortion x d G))).homology n) := by
  let e := actual_CT08_retained_homotopy_equiv x d G
  letI : Subsingleton ((integralSingularChains (PuncturedSource d.disk)).homology n) :=
    originalSourceHigherHomology_subsingleton d.disk n hn
  have q := ct08_actual_rational_higher_of_integral_zero (PuncturedSource d.disk) n
  let f := SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom e.toFun)) coeff n
  letI : IsIso f := absoluteSupportEquiv e n
  exact q.of_iso (asIso f)

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06.ct08_actual_rational_higher_of_integral_zero
#print axioms actual_CT08_retained_higher_HQ_isZero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
