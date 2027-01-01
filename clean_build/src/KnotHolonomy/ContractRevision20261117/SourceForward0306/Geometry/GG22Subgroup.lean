import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22ActualLoopLift
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapPositiveMeridian
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.Topology.CircleFundamentalGroup
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem actualBoundary_subgroup_iff (n : ℕ) (a : ActualBoundaryCover x d n)
    (g : FundamentalGroup (KnotHolonomy.Family.KnotComplement.Complement d.representative)
      (actualBoundaryCoverProjection x d n a)) :
    g ∈ (FundamentalGroup.map (actualBoundaryCoverProjection x d n) a).range ↔
    (((Multiplicative.toAdd (originalBoundaryCapInteger x d
      (actualBoundaryCoverProjection x d n a) g) : ℤ) : ZMod n)=0) := by
  constructor
  · rintro ⟨h,rfl⟩
    refine Quotient.inductionOn h ?_
    intro gamma
    exact projectedBoundaryLinking_mod_zero x d n a gamma
  · intro hz
    obtain ⟨gamma,hgamma⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    have hg : FundamentalGroup.fromPath ⟦gamma⟧=g :=
      congrArg FundamentalGroup.fromPath hgamma
    have hz' : ((Multiplicative.toAdd (originalBoundaryCapInteger x d
      (actualBoundaryCoverProjection x d n a) (FundamentalGroup.fromPath ⟦gamma⟧)) : ℤ) : ZMod n)=0 := by
      rw [hg]
      exact hz
    obtain ⟨Gamma,hGamma⟩ := actualBoundaryLoop_lift x d n a gamma hz'
    refine ⟨FundamentalGroup.fromPath ⟦Gamma⟧,?_⟩
    change FundamentalGroup.fromPath ⟦Gamma.map (actualBoundaryCoverProjection x d n).continuous⟧=g
    rw [hGamma]
    exact hg

def actualBoundaryModuloCharacter (n : ℕ) (a : ActualBoundaryCover x d n) :
    FundamentalGroup (KnotHolonomy.Family.KnotComplement.Complement d.representative)
      (actualBoundaryCoverProjection x d n a) →* Multiplicative (ZMod n) :=
  (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
    (originalBoundaryCapInteger x d (actualBoundaryCoverProjection x d n a))

theorem actualBoundary_subgroup_eq_kernel (n : ℕ) (a : ActualBoundaryCover x d n) :
    (FundamentalGroup.map (actualBoundaryCoverProjection x d n) a).range =
      (actualBoundaryModuloCharacter x d n a).ker := by
  ext g
  exact actualBoundary_subgroup_iff x d n a g

def actualBoundaryPositiveClass : FundamentalGroup
    (KnotHolonomy.Family.KnotComplement.Complement d.representative) (actualBoundaryBase x d) :=
  FundamentalGroup.map (capNativeMeridian x d 1) 1 positiveClass

theorem actualBoundaryPositiveClass_linking :
    originalBoundaryCapInteger x d (actualBoundaryBase x d) (actualBoundaryPositiveClass x d)=
      Multiplicative.ofAdd (1:ℤ) := originalBoundaryCapInteger_positive x d

theorem actualBoundaryPositive_power_lifts (n : ℕ) :
    (actualBoundaryPositiveClass x d)^n ∈
      (FundamentalGroup.map (actualBoundaryCoverProjection x d n) (actualBoundaryCoverBasepoint x d n)).range := by
  apply (actualBoundary_subgroup_iff x d n (actualBoundaryCoverBasepoint x d n) _).mpr
  change (((Multiplicative.toAdd (originalBoundaryCapInteger x d (actualBoundaryBase x d)
    ((actualBoundaryPositiveClass x d)^n)) : ℤ) : ZMod n)=0)
  rw [map_pow,actualBoundaryPositiveClass_linking]
  simp

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.actualBoundary_subgroup_eq_kernel
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.actualBoundaryPositive_power_lifts
