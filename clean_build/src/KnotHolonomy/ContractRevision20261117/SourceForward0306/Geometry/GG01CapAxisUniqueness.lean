import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01CapPunctureDensity
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
/-- Internal continuation law on the actual filled cap. Punctured agreement must
be supplied by the actual seam maps; it is not asserted here. -/
theorem actualFullCapExtensions_unique {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (n : ℕ) (f g : CapFilledCarrier x d n → Y)
    (hf : Continuous f) (hg : Continuous g)
    (he : ∀ a, f (capCoverInclusion x d n a)=g (capCoverInclusion x d n a)) : f=g := by
  have hfg : EqOn f g (range (capCoverInclusion x d n)) := by
    rintro z ⟨a,rfl⟩
    exact he a
  have hall : EqOn f g Set.univ := hfg.of_subset_closure
    hf.continuousOn hg.continuousOn (subset_univ _)
    (fun z _ => actualCapPuncture_denseRange x d n z)
  funext z
  exact hall (mem_univ z)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualFullCapExtensions_unique
