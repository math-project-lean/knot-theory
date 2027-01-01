import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualOriginalChainTwoSeamsSupported
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualOriginalCoreSeed
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualOutgoingRationalSeamNull
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualOutgoingRationalNullGivesIntegralFill
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualSeamFillTransport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08IncomingDiskFill
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Manifold CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapAttachment SourceActualTwoCapGluing001
open PD06 PD05 DG01 DG01.RationalCap Geometry.GP02
attribute [local instance] quotientTopology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

private theorem ct08_chain_map_apply_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (j : ℕ) (a : Chain j X) :
    (integralSingularChainMap (g.comp f)).f j a =
      (integralSingularChainMap g).f j ((integralSingularChainMap f).f j a) :=
  ConcreteCategory.congr_hom (congrArg (fun m => HomologicalComplex.Hom.f m j)
    (integralSingularChainMap_comp f g)) a

private theorem original_projection_kills_map_into_set
    {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
    (A : Set X) (f : C(V,X)) (inside : ∀ y, f y ∈ A) (j : ℕ)
    (u : (integralSingularChains V).X j) :
    ((cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))).f j).hom
      ((integralSingularChainMap f).f j u) = 0 := by
  let F : C(V,A) := ⟨fun y => ⟨f y,inside y⟩,f.continuous.subtype_mk _⟩
  let i := singularSubspaceInclusion A
  have h : i.comp F = f := by ext y; rfl
  let a := integralSingularChainMap F
  let b := integralSingularChainMap i
  have e : a ≫ b = integralSingularChainMap f := (integralSingularChainMap_comp F i).symm.trans
    (congrArg (fun g : C(V,X) => integralSingularChainMap g) h)
  have fe := ConcreteCategory.congr_hom (congrArg (fun q => HomologicalComplex.Hom.f q j) e) u
  change (b.f j).hom ((a.f j).hom u) = (integralSingularChainMap f).f j u at fe
  rw [←fe]
  exact ConcreteCategory.congr_hom
    (congrArg (fun q => HomologicalComplex.Hom.f q j) (cokernel.condition b)) ((a.f j).hom u)

private theorem ct08_clock_term_projects_zero {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) (L : Set X) (A : Set Y)
    (h : ∀ q : L, f q ∈ A) (u : Chain 2 X) (hs : SupportedIn 2 L u) :
    ((cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))).f 2).hom
      ((integralSingularChainMap f).f 2 u) = 0 := by
  obtain ⟨w,e⟩ := hs
  rw [←e,←ct08_chain_map_apply_comp]
  exact original_projection_kills_map_into_set A (f.comp (singularSubspaceInclusion L)) h 2 w

/-- The arbitrary exact original integral source cycle has the actual
compact retained construction and literal incoming plus / outgoing minus
signed closure in the SAME original Sigma. Both fills occur in the actual
two-dimensional cap carriers, not a four-dimensional enclosing cap. -/
theorem ct08_actual_original_source_signed_cycle_pointed_chain
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
    (z : Chain 2 (PuncturedSource d.disk)) (orig : SourceFundamentalCycle d.disk z) :
    let G := S.completion
    let Y := OriginalSigma x d G
    let R := originalSurfacePortion x d G
    ∃ p₀ p₁ : Chain 2 R, ∃ i : Chain 2 physicalIncomingDisk, ∃ o : Chain 2 (outgoingParameterOpen x d),
      let z' : Chain 2 R := (integralSingularChainMap (ct08OriginalCoreLift x d G)).f 2 z + p₀ + p₁
      (∃ L : Set R, IsCompact L ∧ SupportedIn 2 L z') ∧
      (integralSingularChains Y).d 2 1 (sigmaCT08ClosedChain x d G z' i o) = 0 ∧
      ∀ p : PuncturedSource d.disk, (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p →
        let q := actual_CT08_whole_original_source_to_Sigma x d G p
        let proj := (sigmaCT08IntegralProjection x d G ({q}ᶜ)).f 2
        proj.hom (sigmaCT08ClosedChain x d G z' i o) =
        proj.hom ((integralSingularChainMap (actual_CT08_whole_original_source_to_Sigma x d G)).f 2 z) := by
  dsimp only
  let G := S.completion
  let R := originalSurfacePortion x d G
  let Y := OriginalSigma x d G
  let O := outgoingParameterOpen x d
  let X := (sourceCapSurface x).core.carrier
  obtain ⟨t,shrink⟩ := actual_CT08_outgoing_full_to_trim_exact_filling x d G
  obtain ⟨a,b,da,db,p₀,p₁,s₀,s₁,cs,cut⟩ := actual_CT08_exact_given_chain_at_both_physical_seams_with_prism_support x d G z orig t t
  let z' : Chain 2 R := (integralSingularChainMap (ct08OriginalCoreLift x d G)).f 2 z + p₀ + p₁
  let ai := ct08IncomingAttachingCircle x d G t
  let bo := ct08OutgoingAttachingCircle x d G t
  let jq := singularSubspaceInclusion (O : Set X)
  let F := TopCat.toSSet ⋙ QF ⋙ HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 1
  have bQ : F.map (TopCat.ofHom bo) = 0 := ct08_actual_outgoing_seam_H1Q_zero x d n S t
  have null : HomologicalComplex.homologyMap
      (qPush (TopCat.ofHom (ct08_outgoing_seam_into_full x d G t))) 1 = 0 := by
    change F.map (TopCat.ofHom bo ≫ TopCat.ofHom jq) = 0
    rw [F.map_comp,bQ,zero_comp]
  obtain ⟨o,ho⟩ := shrink b (ct08_actual_outgoing_fill_from_rational_seam_null x d G t null b db)
  let aiMap := integralSingularChainMap ai
  have di : (integralSingularChains physicalIncomingDisk).d 1 0 (-(aiMap.f 1 a)) = 0 := by
    have e := ConcreteCategory.congr_hom (aiMap.comm 1 0) a
    change (integralSingularChains physicalIncomingDisk).d 1 0 (aiMap.f 1 a) =
      (aiMap.f 0).hom ((integralSingularChains Circle).d 1 0 a) at e
    change ((integralSingularChains physicalIncomingDisk).d 1 0).hom (-(aiMap.f 1 a)) = 0
    rw [map_neg,e,da,map_zero,neg_zero]
  obtain ⟨i,hi⟩ := original_CT08_incoming_disk_fill (-(aiMap.f 1 a)) di
  refine ⟨p₀,p₁,i,o,cs,?_,?_⟩
  ·
    apply sigmaCT08ClosedChain_cycle
    let Mr := integralSingularChainMap (sigmaCT08RetainedMap x d G)
    have commute := ConcreteCategory.congr_hom (Mr.comm 2 1) z'
    change (integralSingularChains Y).d 2 1 (Mr.f 2 z') =
      (Mr.f 1).hom ((integralSingularChains R).d 2 1 z') at commute
    change (Mr.f 1).hom ((integralSingularChains R).d 2 1 z') = _
    rw [←commute,cut,ho,hi,ct08_chain_map_apply_comp ai,ct08_chain_map_apply_comp bo]
    let fi := (integralSingularChainMap (sigmaCT08IncomingMap x d G)).f 1
    let fo := (integralSingularChainMap (sigmaCT08OutgoingMap x d G)).f 1
    change fi.hom (aiMap.f 1 a) + fo.hom ((integralSingularChainMap bo).f 1 b) =
      fo.hom ((integralSingularChainMap bo).f 1 b) - fi.hom (-(aiMap.f 1 a))
    rw [map_neg,sub_neg_eq_add,add_comm]
  · intro p hp
    let q := actual_CT08_whole_original_source_to_Sigma x d G p
    let f := sigmaCT08RetainedMap x d G
    have hs := ct08_original_seed_misses_physical_cap_ranges x d G p hp
    have hi' : ∀ y, sigmaCT08IncomingMap x d G y ≠ q := by
      intro y eq
      exact hs.1 ⟨y,eq⟩
    have ho' : ∀ y, sigmaCT08OutgoingMap x d G y ≠ q := by
      intro y eq
      exact hs.2 ⟨y,eq⟩
    rw [sigmaCT08RetainedProjection x d G q hi' ho']
    let A : Set Y := {q}ᶜ
    have e (side : Bool) (v : Chain 2 R)
        (hv : SupportedIn 2 (range (actual_CT08_retained_clock_homotopy x d G side t)) v) :
        ((sigmaCT08IntegralProjection x d G A).f 2).hom ((integralSingularChainMap f).f 2 v) = 0 := by
      apply ct08_clock_term_projects_zero f _ A _ v hv
      rintro ⟨y,⟨w,rfl⟩⟩ he
      exact ct08_original_seed_misses_literal_clock_images x d G side t p hp ⟨w,he⟩
    change ((sigmaCT08IntegralProjection x d G A).f 2).hom
      (((integralSingularChainMap f).f 2).hom
        ((integralSingularChainMap (ct08OriginalCoreLift x d G)).f 2 z + p₀ + p₁)) = _
    rw [map_add,map_add,map_add,map_add,e false p₀ s₀,e true p₁ s₁,add_zero,add_zero]
    rw [←ct08_chain_map_apply_comp]
    have heq : f.comp (ct08OriginalCoreLift x d G) = actual_CT08_whole_original_source_to_Sigma x d G :=
      ContinuousMap.ext (fun _ => rfl)
    rw [heq]

#print axioms ct08_actual_original_source_signed_cycle_pointed_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
