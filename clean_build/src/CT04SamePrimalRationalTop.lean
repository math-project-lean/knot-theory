import CT04SharedLocalAndRelativePrimal
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04SamePrimalRationalTop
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

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)




open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

open CT04ActualAmbientChainClosure

open CT05Packet CT06OriginalCapNaturality CT06NativeCapHomology
open CT06OriginalFrontCap24 CT06OriginalAbsoluteForgetSquare CT06LiteralGlobalPaddingHomotopy
open CT05OriginalWPositiveSeam CT05OriginalInwardPadding CT01CurrentFixedClockSeamHomeomorph

open CT05CompactCutPair CT04ActualTopRelativeTransport CT04ActualPaddingPrismSupport
open CT04ActualInteriorPunctureAvoidance CT04ActualNamedIntegralHTop

open CT04SharedLocalAndRelativePrimal CT01LiteralIntegralRationalAbsolute

section Change
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
private abbrev pair (S : Set A) := TopPair.ofSubset (X := TopCat.of A) S
private abbrev π (k : Type) [CommRing k] (S : Set A) :=
  (pair S).singularChainComplexπ (coef k)
private abbrev basis (A : Type) [TopologicalSpace A] := basisCoefficientChain A

private theorem basis_top_natural (f : TopCat.of A ⟶ TopCat.of B) :
    SSet.chainComplexMap (TopCat.toSSet.map f) (coef ℤ) ≫ basis B =
      basis A ≫ asIntegerComplex.map (SSet.chainComplexMap (TopCat.toSSet.map f) (coef ℚ)) :=
  basisCoefficientChain_natural f.hom

/-- Coefficient change on the literal native pair quotient, fixing the map on
each integral simplex before quotienting. -/
def rationalizeNative (S : Set A) :
    (pair S).singularChainComplex (coef ℤ) ⟶
      asIntegerComplex.obj ((pair S).singularChainComplex (coef ℚ)) :=
  ((pair S).isColimitCokernelCoforkSingularChainComplex (coef ℤ)).desc
    (CokernelCofork.ofπ (basis A ≫ asIntegerComplex.map (π ℚ S)) (by
      change (push (singularSubspaceInclusion S)) ≫ _ = 0
      rw [← Category.assoc, basisCoefficientChain_natural, Category.assoc, ← Functor.map_comp]
      have h : qPush (TopCat.ofHom (singularSubspaceInclusion S)) ≫ π ℚ S = 0 :=
        ((pair S).cokernelCoforkSingularChainComplex (coef ℚ)).condition
      rw [h, Functor.map_zero, comp_zero]))

theorem rationalizeNative_proj (S : Set A) :
    π ℤ S ≫ rationalizeNative S = basis A ≫ asIntegerComplex.map (π ℚ S) :=
  ((pair S).isColimitCokernelCoforkSingularChainComplex (coef ℤ)).fac _ WalkingParallelPair.one

theorem rationalizeNative_natural (S : Set A) (T : Set B) (F : pair S ⟶ pair T) :
    TopPair.singularChainComplexMap F (coef ℤ) ≫ rationalizeNative T =
      rationalizeNative S ≫ asIntegerComplex.map (TopPair.singularChainComplexMap F (coef ℚ)) := by
  apply Cofork.IsColimit.hom_ext ((pair S).isColimitCokernelCoforkSingularChainComplex (coef ℤ))
  change π ℤ S ≫ (TopPair.singularChainComplexMap F (coef ℤ) ≫ rationalizeNative T) =
    π ℤ S ≫ (rationalizeNative S ≫
      asIntegerComplex.map (TopPair.singularChainComplexMap F (coef ℚ)))
  rw [← Category.assoc, ← TopPair.singularChainComplexπ_pair_naturality,
    Category.assoc, rationalizeNative_proj, ← Category.assoc, basis_top_natural,
    Category.assoc, ← Functor.map_comp, TopPair.singularChainComplexπ_pair_naturality,
    Functor.map_comp, ← Category.assoc, ← rationalizeNative_proj, Category.assoc]

def rationalizeTopRep (S : Set A) (w : TopRep ℤ (pair S)) : TopRep ℚ (pair S) :=
  ⟨(rationalizeNative S).f 4 w.val, by
    change ((pair S).singularChainComplex (coef ℚ)).d 4 ((ComplexShape.down ℕ).next 4)
      ((rationalizeNative S).f 4 w.val) = 0
    rw [ChainComplex.next_nat_succ 3]
    have h := ConcreteCategory.congr_hom ((rationalizeNative S).comm 4 3) w.val
    change ((pair S).singularChainComplex (coef ℚ)).d 4 3 ((rationalizeNative S).f 4 w.val) =
      (rationalizeNative S).f 3 (((pair S).singularChainComplex (coef ℤ)).d 4 3 w.val) at h
    rw [h, topRep_closed ℤ (pair S) w, map_zero]⟩

private theorem topRep_val_of_proj (S : Set A) (w : TopRep ℤ (pair S))
    (z : (chains A).X 4) (hw : w.val = (π ℤ S).f 4 z) :
    (rationalizeTopRep S w).val = (π ℚ S).f 4 ((basis A).f 4 z) := by
  have h := ConcreteCategory.congr_hom (congrArg (fun k => k.f 4) (rationalizeNative_proj S)) z
  change (rationalizeNative S).f 4 w.val = _
  rw [hw]
  exact h

theorem rationalizeTopRep_transport (S : Set A) (T : Set B) (F : pair S ⟶ pair T)
    (w : TopRep ℤ (pair S)) (u : TopRep ℤ (pair T))
    (hTop : (topPush ℤ F).hom (moduleHomologyClass (SCtop ℤ (pair S)) w) =
      moduleHomologyClass (SCtop ℤ (pair T)) u) :
    (topPush ℚ F).hom (moduleHomologyClass (SCtop ℚ (pair S)) (rationalizeTopRep S w)) =
      moduleHomologyClass (SCtop ℚ (pair T)) (rationalizeTopRep T u) := by
  let f := TopPair.singularChainComplexMap F (coef ℤ)
  let g := TopPair.singularChainComplexMap F (coef ℚ)
  let fm := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 4).map f
  let gm := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 4).map g
  let w' := rationalizeTopRep S w
  let u' := rationalizeTopRep T u
  have hmap := moduleHomologyClass_map fm w
  change (topPush ℤ F).hom (moduleHomologyClass (SCtop ℤ (pair S)) w) =
      moduleHomologyClass (SCtop ℤ (pair T)) (moduleCycleMap fm w) at hmap
  rw [hmap] at hTop
  obtain ⟨v,hv⟩ := (moduleHomologyClass_eq_iff _ _ _).1 hTop
  have hmapQ := moduleHomologyClass_map gm w'
  change (topPush ℚ F).hom (moduleHomologyClass (SCtop ℚ (pair S)) w') =
      moduleHomologyClass (SCtop ℚ (pair T)) (moduleCycleMap gm w') at hmapQ
  change _ = moduleHomologyClass (SCtop ℚ (pair T)) u'
  rw [hmapQ]
  apply (moduleHomologyClass_eq_iff _ _ _).2
  let i := (ComplexShape.down ℕ).prev 4
  change ((pair T).singularChainComplex (coef ℤ)).d i 4 v = f.f 4 (topRep ℤ (pair S) w) - topRep ℤ (pair T) u at hv
  refine ⟨(rationalizeNative T).f i v,?_⟩
  change ((pair T).singularChainComplex (coef ℚ)).d i 4 ((rationalizeNative T).f i v) =
    g.f 4 (topRep ℚ (pair S) w') - topRep ℚ (pair T) u'
  have hd := ConcreteCategory.congr_hom ((rationalizeNative T).comm i 4) v
  change ((pair T).singularChainComplex (coef ℚ)).d i 4 ((rationalizeNative T).f i v) =
    (rationalizeNative T).f 4 (((pair T).singularChainComplex (coef ℤ)).d i 4 v) at hd
  have hn := ConcreteCategory.congr_hom
    (congrArg (fun k => k.f 4) (rationalizeNative_natural S T F)) w.val
  change (rationalizeNative T).f 4 (f.f 4 w.val) =
    g.f 4 ((rationalizeNative S).f 4 w.val) at hn
  rw [hd,hv]
  have hsub := ((rationalizeNative T).f 4).hom.map_sub
    (f.f 4 (topRep ℤ (pair S) w)) (topRep ℤ (pair T) u)
  rw [hsub]
  exact congrArg (fun t : ((pair T).singularChainComplex (coef ℚ)).X 4 =>
    t - topRep ℚ (pair T) u') hn
end Change

local notation "X" => ActualTwoCapAttachment x d G
local notation "Y" => OriginalSigma x d G
local notation "V" => ambientCapsOpen x d G
local notation "U" => ambientRetainedOpen x d G
local notation "J" => AmbientBoundary d.disk
local notation "R" => originalSurfacePortion x d G
local notation "T" => capAttachmentTimeOpen x d
local notation "W" => GlobalBlowup d.disk
local notation "Out" => outgoingParameterOpen x d
local notation "E" => ct01CurrentRetainedOpenChart x d G
local notation "M" => capAttachmentOriginalPiece x d G

theorem actual_CT04_same_primal_positive_cube_and_both_hTop
    (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle) (K : CT01Data x d G)
    (q : W) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    let := actualAmbientTopology x d G
    let jW := actualCT09WInX x d G
    let WP := originalWPair x d
    let XP := originalXCapsPair x d G
    let πW := WP.singularChainComplexπ (coef ℤ)
    let πX := XP.singularChainComplexπ (coef ℤ)
    ∃ a r g, q ∈ (globalPieceChart d.disk a).source ∧
      (0 : ℝ) < r ∧
      (∀ (π : Equiv.Perm (Fin 4)) (s : Convexity.StdSimplex ℝ (Fin 5)),
        ((globalPieceChart d.disk a).extend (𝓡∂ 4)) q + r • cubeSimplexValue 4 π s ∈
          ((globalPieceChart d.disk a).extend (𝓡∂ 4)).target) ∧
      (∀ (π : Equiv.Perm (Fin 4)) (s : Convexity.StdSimplex ℝ (Fin 5)),
        (g π) s = ((globalPieceChart d.disk a).extend (𝓡∂ 4)).symm
          (((globalPieceChart d.disk a).extend (𝓡∂ 4)) q + r • cubeSimplexValue 4 π s)) ∧
      ∃ (Z : (chains X).X 4) (w : TopRep ℤ WP) (u : TopRep ℤ XP),
        (chains X).d 4 3 Z = 0 ∧
        w.val = πW.f 4 D.ambientCycle ∧ u.val = πX.f 4 Z ∧
        (topPush ℤ (actualF x d G K)).hom (moduleHomologyClass (SCtop ℤ WP) w) =
          moduleHomologyClass (SCtop ℤ XP) u ∧
        let wQ := rationalizeTopRep (J : Set W) w
        let uQ := rationalizeTopRep V u
        wQ.val = (WP.singularChainComplexπ (coef ℚ)).f 4 ((basis W).f 4 D.ambientCycle) ∧
        uQ.val = (XP.singularChainComplexπ (coef ℚ)).f 4 ((basis X).f 4 Z) ∧
        (topPush ℚ (actualF x d G K)).hom (moduleHomologyClass (SCtop ℚ WP) wQ) =
          moduleHomologyClass (SCtop ℚ XP) uQ ∧
        HomologousModulo 4 ({jW q} : Set X)ᶜ Z
          ((push jW).f 4
            ((if 0 < globalOrientationCoefficient d.disk a
              (((globalPieceChart d.disk a).extend (𝓡∂ 4)) q) then 1 else -1) •
              cubeChain 4 g)) := by
  let := actualAmbientTopology x d G
  obtain ⟨a,r,g,ha,hr,ht,hg,Z,w,u,hZ,hw,hu,hTop,hlocal⟩ :=
    actual_CT04_same_primal_positive_cube_and_integral_hTop x d G D hz K q hq
  exact ⟨a,r,g,ha,hr,ht,hg,Z,w,u,hZ,hw,hu,hTop,
    topRep_val_of_proj (J : Set W) w _ hw,
    topRep_val_of_proj V u _ hu,
    rationalizeTopRep_transport (J : Set W) V (actualF x d G K) w u hTop,hlocal⟩

#print axioms rationalizeNative_proj
#print axioms rationalizeNative_natural
#print axioms rationalizeTopRep_transport
#print axioms actual_CT04_same_primal_positive_cube_and_both_hTop
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04SamePrimalRationalTop
