import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ActualInteriorChartPrism
import Mathlib.Algebra.Category.ModuleCat.Limits

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set CategoryTheory AlgebraicTopology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel GC01

abbrev ActualCapInterior (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :=
  ↥((actualBoundary x d n hn)ᶜ)

def interiorEndpoint {M : Type} [TopologicalSpace M]
    {x : TargetSpectralPoint} {d : SourceEndpointContracts.SourceWorkingDisk x}
    {n : ℕ} {hn : 0 < n} (f : C(M,CapFilledCarrier x d n))
    (hf : ∀ a, f a ∉ actualBoundary x d n hn) :
    C(M,ActualCapInterior x d n hn) :=
  ⟨fun a => ⟨f a,hf a⟩,f.continuous.subtype_mk _⟩

/-- Turn interior avoidance at every time into a prism valued in the exact
interior subtype, retaining compactness of the full image on compact domains. -/
theorem toActualInteriorPrism {M : Type} [TopologicalSpace M] [CompactSpace M]
    {x : TargetSpectralPoint} {d : SourceEndpointContracts.SourceWorkingDisk x}
    {n : ℕ} {hn : 0 < n} {f g : C(M,CapFilledCarrier x d n)}
    (P : f.Homotopy g) (hP : ∀ z, P z ∉ actualBoundary x d n hn)
    (hf : ∀ a, f a ∉ actualBoundary x d n hn) (hg : ∀ a, g a ∉ actualBoundary x d n hn) :
    ∃ Q : (interiorEndpoint f hf).Homotopy (interiorEndpoint g hg),
      (∀ z, (Q z).val = P z) ∧ IsCompact (range Q) := by
  let Q : (interiorEndpoint f hf).Homotopy (interiorEndpoint g hg) :=
    { toFun := fun z => ⟨P z,hP z⟩
      continuous_toFun := P.continuous.subtype_mk _
      map_zero_left := fun a => Subtype.ext (P.map_zero_left a)
      map_one_left := fun a => Subtype.ext (P.map_one_left a) }
  exact ⟨Q,fun _ => rfl,isCompact_range Q.continuous⟩

/-- Any such prism preserves the degree-two rational singular homology map
already on the actual interior, before pushing forward to a cap or double. -/
theorem actualInteriorPrism_preserves_rational_H2 {M : Type} [TopologicalSpace M]
    {x : TargetSpectralPoint} {d : SourceEndpointContracts.SourceWorkingDisk x}
    {n : ℕ} {hn : 0 < n}
    {f g : C(M,ActualCapInterior x d n hn)} (Q : f.Homotopy g) :
    let F := (singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)
    HomologicalComplex.homologyMap (F.map (TopCat.ofHom f)) 2 =
    HomologicalComplex.homologyMap (F.map (TopCat.ofHom g)) 2 := by
  let P : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := Q
  exact P.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℚ ℚ) 2

#print axioms toActualInteriorPrism
#print axioms actualInteriorPrism_preserves_rational_H2
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
