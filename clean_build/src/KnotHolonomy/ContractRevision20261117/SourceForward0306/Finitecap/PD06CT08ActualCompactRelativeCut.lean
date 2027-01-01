import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08NativeSourcePrimitive
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualRetainedSourceRay
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GP03

/-- A finite native integral singular chain has compact geometric
support in its own original carrier, not only in an outer completion. -/
theorem integral_chain_has_literal_compact_support {X : Type} [TopologicalSpace X]
    (n : ℕ) (z : Chain n X) : ∃ L : Set X, IsCompact L ∧ SupportedIn n L z := by
  classical
  let B := integralSingularChainBasis n X
  let T := (B.repr z).support
  let L := ⋃ σ ∈ T, range (integralSingularSimplexEquiv n X σ)
  have finite (s : Finset (integralSingularSimplex n X)) :
      IsCompact (⋃ σ ∈ s, range (integralSingularSimplexEquiv n X σ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert σ s _ ih =>
      have eq : (⋃ τ ∈ insert σ s, range (integralSingularSimplexEquiv n X τ)) =
          range (integralSingularSimplexEquiv n X σ) ∪
          (⋃ τ ∈ s, range (integralSingularSimplexEquiv n X τ)) := by
        ext y
        simp [Finset.mem_insert]
      rw [eq]
      exact (isCompact_range (integralSingularSimplexEquiv n X σ).continuous).union ih
  have lc : IsCompact L := finite T
  refine ⟨L,lc,?_⟩
  change z ∈ LinearMap.range ((integralSingularChainMap (singularSubspaceInclusion L)).f n).hom
  rw [←integralSingularChainsIn_eq_range,integralSingularChainsIn_eq_span_basis]
  have eq : Finsupp.linearCombination ℤ (fun σ => B σ) (B.repr z) = z :=
    B.linearCombination_repr z
  rw [←eq,Finsupp.linearCombination_apply]
  unfold Finsupp.sum
  apply Submodule.sum_mem
  intro σ hσ
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨σ,?_,rfl⟩
  intro q hq
  exact mem_iUnion₂.mpr ⟨σ,hσ,hq⟩

/-- A specific class of the actual relative singular quotient has a
representative in its original unnormalized integral chain complex.
The boundary is lifted as a literal denominator one-chain. -/
theorem original_relative_twoClass_literal_representative {X : Type} [TopologicalSpace X]
    (A : Set X) (c : integralRelativeHomology 2 A) :
    ∃ z : Chain 2 X, ∃ b : Chain 1 A,
      ∃ hb : ((integralSingularChainMap (singularSubspaceInclusion A)).f 1).hom b =
        (integralSingularChains X).d 2 1 z,
      originalRelativeTwoClass A z ⟨b,hb⟩ = c := by
  let Q := integralSingularChainMap (singularSubspaceInclusion A)
  let P : integralSingularChains X ⟶ integralRelativeChains A := cokernel.π Q
  obtain ⟨u,rfl⟩ := moduleHomologyClass_surjective ((integralRelativeChains A).sc 2) c
  obtain ⟨z,hz⟩ := chainCokernelπ_surjective Q 2 u.val
  have hz' : (P.f 2).hom z = u.val := hz
  have hdu : (integralRelativeChains A).d 2 1 u.val = 0 := by
    have hu := u.property
    change (integralRelativeChains A).d 2 ((ComplexShape.down ℕ).next 2) u.val = 0 at hu
    rw [ChainComplex.next_nat_succ 1] at hu
    exact hu
  have hzero : (P.f 1).hom ((integralSingularChains X).d 2 1 z) = 0 := by
    have eq := ConcreteCategory.congr_hom (P.comm 2 1) z
    change (integralRelativeChains A).d 2 1 ((P.f 2).hom z) =
      (P.f 1).hom ((integralSingularChains X).d 2 1 z) at eq
    rw [hz',hdu] at eq
    exact eq.symm
  obtain ⟨b,hb⟩ := (chainCokernelπ_eq_zero_iff Q 1 _).mp hzero
  refine ⟨z,b,hb,?_⟩
  unfold originalRelativeTwoClass
  apply congrArg (moduleHomologyClass ((integralRelativeChains A).sc 2))
  apply Subtype.ext
  exact hz'

/-- The chosen compact physical test lies inside the retained source.
Its complement is the actual denominator, not a replacement chain model.
The given original source class is preserved under the literal inclusion. -/
theorem original_CT08_source_relative_compact_cut
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
    (z : Chain 2 (PuncturedSource d.disk)) (orig : SourceFundamentalCycle d.disk z)
    (K : Set (PuncturedSource d.disk)) (ck : IsCompact K)
    (tk : K ⊆ sigmaCT08RetainedSourceOpen x d G)
    (kb : Disjoint K ((modelWithCornersEuclideanHalfSpace 2).boundary (PuncturedSource d.disk))) :
    let U : Set (PuncturedSource d.disk) := sigmaCT08RetainedSourceOpen x d G
    let A := subspaceIntersection Kᶜ U
    let i := singularSubspaceInclusion U
    ∃ h : SupportedIn 1 Kᶜ ((integralSingularChains (PuncturedSource d.disk)).d 2 1 z),
    ∃ c : Chain 2 U, ∃ L : Set U, IsCompact L ∧ SupportedIn 2 L c ∧ ∃ b : Chain 1 A,
    ∃ hb : ((integralSingularChainMap (singularSubspaceInclusion A)).f 1).hom b =
      (integralSingularChains U).d 2 1 c,
      integralRelativeHomologyMap 2 i (subspaceIntersection_mapsTo Kᶜ U)
        (originalRelativeTwoClass A c ⟨b,hb⟩) = originalRelativeTwoClass Kᶜ z h := by
  classical
  let U : Set (PuncturedSource d.disk) := sigmaCT08RetainedSourceOpen x d G
  let A := subspaceIntersection Kᶜ U
  have hd : ((modelWithCornersEuclideanHalfSpace 2).boundary (PuncturedSource d.disk)) ⊆ Kᶜ :=
    fun q hq hqK => (Set.disjoint_left.mp kb) hqK hq
  have h : SupportedIn 1 Kᶜ ((integralSingularChains (PuncturedSource d.disk)).d 2 1 z) := by
    have H := orig.1
    change _ ∈ LinearMap.range ((integralSingularChainMap (singularSubspaceInclusion _)).f 1).hom at H ⊢
    rw [←integralSingularChainsIn_eq_range] at H ⊢
    exact integralSingularChainsIn_mono 1 hd H
  have ou : IsOpen U := (sigmaCT08RetainedSourceOpen x d G).isOpen
  have co : Kᶜ ∪ U = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hp : p ∈ K
    · exact Or.inr (tk hp)
    · exact Or.inl hp
  let E := integralRelativeOpenExcisionIso 2 Kᶜ U ck.isClosed.isOpen_compl ou co
  let t := E.toLinearEquiv.symm (originalRelativeTwoClass Kᶜ z h)
  obtain ⟨c,b,hb,hc⟩ := original_relative_twoClass_literal_representative A t
  obtain ⟨L,hL,hcL⟩ := integral_chain_has_literal_compact_support 2 c
  refine ⟨h,c,L,hL,hcL,b,hb,?_⟩
  rw [hc]
  exact E.toLinearEquiv.apply_symm_apply _
#print axioms integral_chain_has_literal_compact_support
#print axioms original_relative_twoClass_literal_representative
#print axioms original_CT08_source_relative_compact_cut
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
