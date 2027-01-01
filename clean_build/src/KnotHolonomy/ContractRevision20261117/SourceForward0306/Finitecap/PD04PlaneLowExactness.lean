import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ContractiblePairOne
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeZero
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04PlaneRelativeCircleCoordinates
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
theorem connected_relative_one_vanishes {X : Type} [TopologicalSpace X] [ContractibleSpace X] (A : Set X) [PathConnectedSpace A] :
    Subsingleton (integralRelativeHomology 1 A) := by
  let M := HomologicalComplex.homologyMap (integralSingularChainMap (singularSubspaceInclusion A)) 0
  letI : IsIso M := integralSingularHomologyZeroMap_isIso _
  have inj : Injective M.hom := (ModuleCat.mono_iff_injective M).1 (by infer_instance)
  have eq := integralRelativeChainSequence_shortExact A
  have hz := (eq.homology_exact₁ 1 0 rfl)
  have zero (v : integralRelativeHomology 1 A) : M.hom ((integralRelativeConnecting 0 A) v) = 0 :=
    ConcreteCategory.congr_hom (show (eq.δ 1 0 rfl) ≫ M = 0 from eq.δ_comp 1 0 rfl) v
  exact ⟨fun v w => (integralRelativeConnecting_zero_injective A) (inj ((zero v).trans (zero w).symm))⟩
theorem actual_plane_low_exactness : Subsingleton (integralRelativeHomology 0 ({(0:OrderedPlane)}ᶜ)) ∧ Subsingleton (integralRelativeHomology 1 ({(0:OrderedPlane)}ᶜ)) := by
  have hd : 1 < Module.rank ℝ OrderedPlane := by rw [←Module.finrank_eq_rank]; norm_num [OrderedPlane]
  haveI : PathConnectedSpace ({(0:OrderedPlane)}ᶜ : Set OrderedPlane) := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_compl_singleton_of_one_lt_rank hd 0)
  exact ⟨integralRelativeZero_subsingleton _,connected_relative_one_vanishes _⟩
#print axioms actual_plane_low_exactness
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
