import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22Data
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22ConsumerGG24
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian
open SourceActualCapCyclicCover SourceCapCyclicMonodromy
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
open KnotHolonomy.Family KnotComplement
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem originalBoundaryCapInteger_base_surjective :
    Surjective (originalBoundaryCapInteger x d (actualBoundaryBase x d)) := by
  intro z
  refine ⟨(actualBoundaryPositiveClass x d)^Multiplicative.toAdd z,?_⟩
  rw [map_zpow,actualBoundaryPositiveClass_linking]
  change Multiplicative.ofAdd ((Multiplicative.toAdd z) • (1:ℤ))=z
  simp

theorem originalBoundaryCapInteger_surjective (b : Complement d.representative) :
    Surjective (originalBoundaryCapInteger x d b) := by
  intro z
  obtain ⟨g,hg⟩ := originalBoundaryCapInteger_base_surjective x d z
  let p := KnotComplementPathConnected.path d.representative (actualBoundaryBase x d) b
  refine ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath p g,?_⟩
  rw [originalBoundaryCapInteger_basechange]
  exact hg

/-- Lift an actual boundary path to the SAME original cap pullback,
retaining its actual endpoint rather than asserting a closed lift. -/
theorem actualBoundaryPath_endpoint (n : ℕ) (a : ActualBoundaryCover x d n)
    (b : Complement d.representative)
    (gamma : Path (actualBoundaryCoverProjection x d n a) b) :
    ∃ c : ActualBoundaryCover x d n, actualBoundaryCoverProjection x d n c=b ∧
      Nonempty (Path a c) := by
  let hp := capCyclicCoverProjection_isCovering x d n
  let inc := sourceCapBoundaryInclusion x d
  let cg := gamma.map inc.continuous
  have h0 : cg.toContinuousMap 0=capCyclicCoverProjection x d n a.val.1 :=
    (congrArg inc gamma.source).trans a.property.symm
  let L := hp.liftPath cg.toContinuousMap a.val.1 h0
  have hL0 : L 0=a.val.1 := hp.liftPath_zero cg.toContinuousMap a.val.1 h0
  have hproj (t : unitInterval) : capCyclicCoverProjection x d n (L t)=inc (gamma t) :=
    congrFun (hp.liftPath_lifts cg.toContinuousMap a.val.1 h0) t
  let c : ActualBoundaryCover x d n :=
    ⟨(L 1,b),(hproj 1).trans (congrArg inc gamma.target)⟩
  let Gamma : Path a c :=
    { toFun := fun t => ⟨(L t,gamma t),hproj t⟩
      continuous_toFun := (L.continuous.prodMk gamma.continuous).subtype_mk _
      source' := Subtype.ext (Prod.ext hL0 gamma.source)
      target' := Subtype.ext (Prod.ext rfl gamma.target) }
  exact ⟨c,rfl,⟨Gamma⟩⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.originalBoundaryCapInteger_surjective
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualBoundaryPath_endpoint
