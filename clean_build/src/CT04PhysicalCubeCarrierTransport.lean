import CT04PhysicalAffineCubeSeed
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04PhysicalCubeCarrierTransport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01ActualIntegralWToClosedH2 CT09ActualPositiveCapEndpoint
open CategoryTheory.Limits
attribute [local instance] quotientTopology

open CT09SamePrismNaturality
open CT09ActualCapResidualBounds CT01LiteralRetainedW
open CT09SignedActualResidualPrism CT09ActualThetaClip CT09RetainedCappingBoundary
open CT09ActualPositiveCapEndpoint CT09ActualSignedSeamReadback CT09ActualBoundaryCancel
open CT09ExactHsCoreReadback CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open EndpointIndexContracts

open CT09ActualPrismAbsoluteChain CT04ActualPositiveCapFilling
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

open CT04OriginalSignedCubeCallsite
open KnotHolonomy.Geometry.SurfaceLocalGeometry

open KnotHolonomy.ContractRevision20261029.ActualAmbientCoreTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open CT01CurrentFixedClockSeamHomeomorph



section Chart
variable {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E]
    [T1Space Y] [T1Space E]

/-- Compute the actual point coordinate using the full carrier of an
original chart extended to Euclidean space, even when only its interior
is an open Euclidean chart. The given continuous full-source coordinate
is compared on the unchanged interior chart germ, not on a replacement
of the original chain's carrier. -/
theorem whole_chart_source_relative_coordinate (n : ℕ)
    (e : OpenPartialHomeomorph Y E) {S : Set Y} (hS : IsOpen S) (se : e.source ⊆ S)
    (q : Y) (hq : q ∈ e.source) (F : C(↥S,E))
    (hF : ∀ y (hy : y ∈ e.source), F ⟨y,se hy⟩ = e y)
    (hP : MapsTo F ({(⟨q,se hq⟩:S)}:Set ↥S)ᶜ ({e q}:Set E)ᶜ) :
    (integralLocalHomologyOpenPartialHomeomorphIso n e q hq).hom.hom.comp
      (integralLocalHomologyNeighborhoodIso n q S hS (se hq)).hom.hom =
      integralRelativeHomologyMap n F hP := by
  let U := e.source
  let iU : C(U,Y) := singularSubspaceInclusion U
  let iS : C(S,Y) := singularSubspaceInclusion S
  let g : C(U,S) := ContinuousMap.inclusion se
  let a := integralLocalHomologyNeighborhoodIso n q U e.open_source hq
  let b := integralLocalHomologyNeighborhoodIso n q S hS (se hq)
  let c := integralLocalHomologyOpenPartialHomeomorphIso n e q hq
  have hg : MapsTo g ({(⟨q,hq⟩:U)}:Set ↥U)ᶜ ({(⟨q,se hq⟩:S)}:Set ↥S)ᶜ := by
    intro u hu eq
    exact hu (Subtype.ext (congrArg (fun z : S => z.val) eq))
  let G := integralRelativeHomologyMap n g hg
  have agr : b.hom.hom.comp G = a.hom.hom := by
    change (integralLocalHomologyNeighborhoodIso n q S hS (se hq)).hom.hom.comp
      (integralRelativeHomologyMap n g hg) =
      (integralLocalHomologyNeighborhoodIso n q U e.open_source hq).hom.hom
    rw [integralLocalHomologyNeighborhoodIso_hom,integralLocalHomologyNeighborhoodIso_hom]
    exact (integralRelativeHomologyMap_comp n g iS hg
      (neighborhoodPointComplement_mapsTo q S (se hq))).symm
  have sG : Surjective G := by
    intro w
    obtain ⟨v,hv⟩ := a.toLinearEquiv.surjective (b.toLinearEquiv w)
    have h : b.toLinearEquiv (G v) = b.toLinearEquiv w :=
      (DFunLike.congr_fun agr v).trans hv
    exact ⟨v,b.toLinearEquiv.injective h⟩
  let eU : C(U,E) := ⟨fun p => e p.val,e.continuousOn.domRestrict⟩
  have eUF : eU = F.comp g := ContinuousMap.ext (fun p => (hF p.val p.property).symm)
  have rd := integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
    n e q U e.open_source hq (subset_refl U)
  have eqMap (v : integralLocalHomology n (⟨q,hq⟩:U)) :
      c.hom.hom (a.hom.hom v) = integralRelativeHomologyMap n F hP (G v) := by
    refine (DFunLike.congr_fun rd v).trans ?_
    have changeMap {j k : C(U,E)}
        (hj : MapsTo j ({(⟨q,hq⟩:U)}:Set ↥U)ᶜ ({e q}:Set E)ᶜ)
        (hk : MapsTo k ({(⟨q,hq⟩:U)}:Set ↥U)ᶜ ({e q}:Set E)ᶜ)
        (eq : j=k) : integralRelativeHomologyMap n j hj v =
          integralRelativeHomologyMap n k hk v := by
      subst k
      rfl
    exact (changeMap _ _ eUF).trans (DFunLike.congr_fun
      (integralRelativeHomologyMap_comp n g F hg hP) v)
  ext w
  obtain ⟨v,ev⟩ := sG w
  rw [←ev]
  exact (congrArg c.hom.hom (DFunLike.congr_fun agr v)).trans (eqMap v)
end Chart

section NativeChain
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Native projected cube comparison before passing to homology, with
the unchanged singular map and both literal quotient projections. -/
theorem relative_cycle_class_literal_push (f : C(Y,Z)) {A : Set Y} {B : Set Z}
    (hf : MapsTo f A B) (m : (chains Y).X 4) (u : LinearMap.ker ((integralRelativeChains A).sc 4).g.hom)
    (v : LinearMap.ker ((integralRelativeChains B).sc 4).g.hom)
    (hu : u.val = ((integralRelativeChainSequence A).g.f 4).hom m)
    (hv : v.val = ((integralRelativeChainSequence B).g.f 4).hom ((push f).f 4 m)) :
    integralRelativeHomologyMap 4 f hf (moduleHomologyClass ((integralRelativeChains A).sc 4) u) =
      moduleHomologyClass ((integralRelativeChains B).sc 4) v := by
  let S := HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 4
  let g := integralRelativeChainMap f hf
  have nat : (integralRelativeChainSequence A).g ≫ g =
      integralSingularChainMap f ≫ (integralRelativeChainSequence B).g := by
    simp only [integralRelativeChainSequence,integralRelativeChainMap,g,cokernel.map]
    exact cokernel.π_desc _ _ _
  have eq : moduleCycleMap (S.map g) u = v := by
    apply Subtype.ext
    change (g.f 4).hom u.val = v.val
    rw [hu,hv]
    exact ConcreteCategory.congr_hom (congrArg (fun F => F.f 4) nat) m
  have hm := moduleHomologyClass_map (S.map g) u
  change integralRelativeHomologyMap 4 f hf _ =
    moduleHomologyClass ((integralRelativeChains B).sc 4) (moduleCycleMap (S.map g) u) at hm
  rwa [eq] at hm
end NativeChain

section Support
variable {Y : Type} [TopologicalSpace Y]

theorem native_supportedIn_mono {A B : Set Y} (h : A ⊆ B)
    (n : ℕ) {z : (chains Y).X n} (hz : SupportedIn n A z) :
    SupportedIn n B z := by
  obtain ⟨a,ea⟩ := hz
  let f : C(↥A,↥B) := ContinuousMap.inclusion h
  refine ⟨(push f).f n a,?_⟩
  have e : (singularSubspaceInclusion B).comp f = singularSubspaceInclusion A := rfl
  have comp := integralSingularChainMap_comp f (singularSubspaceInclusion B)
  rw [e] at comp
  have pair := ConcreteCategory.congr_hom (congrArg (fun k => k.f n) comp) a
  exact pair.symm.trans ea

/-- Reflect support across the genuine chart-carrier inclusion. -/
theorem native_reflect_punctured_support {S : Set Y} (q : Y) (hq : q ∈ S)
    (n : ℕ) (z : (chains ↥S).X n)
    (h : SupportedIn n ({q}:Set Y)ᶜ ((push (singularSubspaceInclusion S)).f n z)) :
    SupportedIn n ({(⟨q,hq⟩:S)}:Set ↥S)ᶜ z := by
  let A : Set Y := ({q}:Set Y)ᶜ
  let B : Set ↥S := ({(⟨q,hq⟩:S)}:Set ↥S)ᶜ
  have sim : subspaceIntersection A S = B := by
    ext p
    change p.val ≠ q ↔ p ≠ (⟨q,hq⟩:S)
    exact ⟨fun h e => h (congrArg Subtype.val e),fun h e => h (Subtype.ext e)⟩
  have hs : (push (singularSubspaceInclusion S)).f n z ∈ integralSingularChainsIn n A := by
    rw [integralSingularChainsIn_eq_range]
    exact h
  have ht := (integralSingularChainsIn_subspace_iff n A S z).2 hs
  rw [sim,integralSingularChainsIn_eq_range] at ht
  exact ht

/-- A literal relative chain comparison preserves projected closure,
without assuming an absolute cycle on the manifold with boundary. -/
theorem native_homologousModulo_four_boundary_support {A : Set Y}
    (z m : (chains Y).X 4) (hz : SupportedIn 3 A ((chains Y).d 4 3 z))
    (h : HomologousModulo 4 A z m) :
    SupportedIn 3 A ((chains Y).d 4 3 m) := by
  obtain ⟨w,hw⟩ := hz
  obtain ⟨b,v,hv⟩ := h
  let j := push (singularSubspaceInclusion A)
  change j.f 4 v = z - m - (chains Y).d 5 4 b at hv
  have e := congrArg ((chains Y).d 4 3).hom hv
  have comm : (chains Y).d 4 3 (j.f 4 v) = j.f 3 ((chains ↥A).d 4 3 v) :=
    ConcreteCategory.congr_hom (j.comm 4 3) v
  have zero : (chains Y).d 4 3 ((chains Y).d 5 4 b) = 0 :=
    ConcreteCategory.congr_hom ((chains Y).d_comp_d 5 4 3) b
  change ((chains Y).d 4 3).hom (j.f 4 v) =
    ((chains Y).d 4 3).hom (z-m-(chains Y).d 5 4 b) at e
  rw [map_sub,map_sub] at e
  change (chains Y).d 4 3 (j.f 4 v) = (chains Y).d 4 3 z -
    (chains Y).d 4 3 m - (chains Y).d 4 3 ((chains Y).d 5 4 b) at e
  rw [comm,zero,sub_zero] at e
  have hw₁ : j.f 3 w = (chains Y).d 4 3 z := hw
  refine ⟨w - (chains ↥A).d 4 3 v,?_⟩
  change (j.f 3).hom (w - (chains ↥A).d 4 3 v) = _
  rw [map_sub,hw₁,e]
  abel
end Support

#print axioms whole_chart_source_relative_coordinate
#print axioms relative_cycle_class_literal_push
#print axioms native_reflect_punctured_support
#print axioms native_homologousModulo_four_boundary_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04PhysicalCubeCarrierTransport
