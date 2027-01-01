import CT04ActualPaddingPrismSupport
import CT04ActualInteriorPunctureAvoidance
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04SharedLocalAndRelativePrimal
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
local notation "X" => ActualTwoCapAttachment x d G
local notation "Y" => OriginalSigma x d G
local notation "V" => ambientCapsOpen x d G
local notation "U" => ambientRetainedOpen x d G
local notation "J" => AmbientBoundary d.disk
local notation "R" => originalSurfacePortion x d G
local notation "T" => capAttachmentTimeOpen x d
local notation "W" => GlobalBlowup d.disk
local notation "Out" => outgoingParameterOpen x d




open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
local notation "E" => ct01CurrentRetainedOpenChart x d G
local notation "M" => capAttachmentOriginalPiece x d G

open CT04ActualAmbientChainClosure

open CT05Packet CT06OriginalCapNaturality CT06NativeCapHomology
open CT06OriginalFrontCap24 CT06OriginalAbsoluteForgetSquare CT06LiteralGlobalPaddingHomotopy
open CT05OriginalWPositiveSeam CT05OriginalInwardPadding CT01CurrentFixedClockSeamHomeomorph

open CT05CompactCutPair CT04ActualTopRelativeTransport CT04ActualPaddingPrismSupport
open CT04ActualInteriorPunctureAvoidance CT04ActualNamedIntegralHTop

private theorem push_comp {A B Q : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Q] (f : C(A,B)) (g : C(B,Q)) (i : ℕ) (z : (chains A).X i) :
    (push (g.comp f)).f i z = (push g).f i ((push f).f i z) :=
  ConcreteCategory.congr_hom (congrArg (fun k => k.f i) (integralSingularChainMap_comp f g)) z

private theorem mapped_d {A B : ChainComplex (ModuleCat ℤ) ℕ}
    (f : A ⟶ B) (i j : ℕ) (z : A.X i) :
    B.d i j (f.f i z) = f.f j (A.d i j z) :=
  ConcreteCategory.congr_hom (f.comm i j) z

/-- Form one shared signed CT04 closure and compare its projection with the
literal native CT05 top chain push. This gives the integral hTop input once
the relative cycles are passed to homology; no preselected positive [X]. -/
theorem actual_CT04_one_primal_relative_and_puncture
    (K : CT01Data x d G) (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle) (q : W) (hq : q ∉ (J : Set W)) :
    let := actualAmbientTopology x d G
    let WP := originalWPair x d
    let XP := originalXCapsPair x d G
    let F := (actualCT05Data x d G K).relativeExcision
    let πW := WP.singularChainComplexπ (coef ℤ)
    let πX := XP.singularChainComplexπ (coef ℤ)
    let f := TopPair.singularChainComplexMap F (coef ℤ)
    ∃ (e : (chains J).X 3) (c : C(J,↥V)) (B : (chains ↥V).X 4)
      (P Z : (chains X).X 4),
      (push (singularSubspaceInclusion (J : Set W))).f 3 e = (chains W).d 4 3 D.ambientCycle ∧
      (singularSubspaceInclusion V).comp c = actualCT09PositiveBoundaryInX x d G K.clock ∧
      (chains ↥V).d 4 3 B = (push c).f 3 e ∧
      (chains X).d 4 3 P =
        (push (actualCT09PositiveBoundaryInX x d G K.clock)).f 3 e -
          (push ((actualCT09WInX x d G).comp (singularSubspaceInclusion (J : Set W)))).f 3 e ∧
      Z = (push (actualCT09WInX x d G)).f 4 D.ambientCycle + P -
        (push (singularSubspaceInclusion V)).f 4 B ∧
      (chains X).d 4 3 Z = 0 ∧
      (WP.singularChainComplex (coef ℤ)).d 4 3 (πW.f 4 D.ambientCycle) = 0 ∧
      SupportedIn 4 ({actualCT09WInX x d G q} : Set X)ᶜ
        (Z - (push (actualCT09WInX x d G)).f 4 D.ambientCycle) ∧
      ∃ A : (XP.singularChainComplex (coef ℤ)).X 5,
        πX.f 4 Z = f.f 4 (πW.f 4 D.ambientCycle) +
          (XP.singularChainComplex (coef ℤ)).d 5 4 A := by
  let := actualAmbientTopology x d G
  intro _ WP XP F πW πX f
  let j := singularSubspaceInclusion (J : Set W)
  let jV := singularSubspaceInclusion V
  let jW := actualCT09WInX x d G
  let k := paddedOriginalWToX x d G K.clock
  let z := D.ambientCycle
  let dz := (chains W).d 4 3 z
  let H : TopCat.Homotopy (TopCat.ofHom jW) (TopCat.ofHom k) :=
    actual_CT06_same_CT01_clock_absolute_homotopy x d G K
  let L := H.singularChainComplexFunctorObjMap (coef ℤ)
  obtain ⟨e,c,B,_,_,he,_,hc,hB,_,_,_⟩ :=
    actual_CT04_original_ambient_four_chain_closes x d G D hz K.clock
  change (push j).f 3 e = dz at he
  let P := -((L.hom 3 4) dz)
  let Z := (push jW).f 4 z + P - (push jV).f 4 B
  have dz0 : (chains W).d 3 2 dz = 0 :=
    ConcreteCategory.congr_hom ((chains W).d_comp_d 4 3 2) z
  have hh := L.comm 3
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 3 2 from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel 4 3 from rfl)] at hh
  have hp := ConcreteCategory.congr_hom hh dz
  change (push jW).f 3 dz = (L.hom 2 3) ((chains W).d 3 2 dz) +
    (chains X).d 4 3 ((L.hom 3 4) dz) + (push k).f 3 dz at hp
  rw [dz0,map_zero,zero_add] at hp
  have dp : (chains X).d 4 3 P = (push k).f 3 dz - (push jW).f 3 dz := by
    change ((chains X).d 4 3).hom (-((L.hom 3 4) dz)) = _
    rw [map_neg,hp]
    abel
  have ps : (chains X).d 4 3 P =
      (push (actualCT09PositiveBoundaryInX x d G K.clock)).f 3 e -
        (push (jW.comp j)).f 3 e := by
    rw [dp,← he,← push_comp j k,← push_comp j jW,actual_CT04_CT05_positive_padding_boundary]
  have zclosed : (chains X).d 4 3 Z = 0 := by
    change ((chains X).d 4 3).hom (_ + _ - _) = 0
    rw [map_sub,map_add]
    change (chains X).d 4 3 ((push jW).f 4 z) + (chains X).d 4 3 P -
      (chains X).d 4 3 ((push jV).f 4 B) = 0
    rw [mapped_d,mapped_d,ps,hB]
    change (push jW).f 3 dz + (_ - _) - (push jV).f 3 ((push c).f 3 e) = 0
    rw [← he,← push_comp j jW,← push_comp c jV]
    change _ + (_ - _) - (push ((singularSubspaceInclusion V).comp c)).f 3 e = 0
    rw [hc]
    abel
  refine ⟨e,c,B,P,Z,he,hc,hB,ps,rfl,zclosed,?_,?_,?_⟩
  · rw [mapped_d πW 4 3]
    change πW.f 3 dz = 0
    rw [← he]
    change (((push j).f 3 ≫ πW.f 3) e) = 0
    rw [← HomologicalComplex.comp_f]
    have ev : push j ≫ πW = 0 := (WP.cokernelCoforkSingularChainComplex (coef ℤ)).condition
    rw [ev]
    rfl
  · let Q := ({jW q} : Set X)ᶜ
    let jQ := singularSubspaceInclusion Q
    have vv : V ⊆ Q := by
      intro y hy eq
      apply actual_CT04_caps_avoid_literal_interior_core x d G q hq
      exact (show y = jW q from eq) ▸ hy
    let g : C(↥V,↥Q) := ContinuousMap.inclusion vv
    have ss := actual_CT04_exact_padding_prism_is_puncture_supported x d G K q hq e
    change SupportedIn 4 Q (-((L.hom 3 4) ((push j).f 3 e))) at ss
    rw [he] at ss
    obtain ⟨p,hp₀⟩ := ss
    change (push jQ).f 4 p = P at hp₀
    refine ⟨p - (push g).f 4 B,?_⟩
    change ((push jQ).f 4).hom (_ - _) = _
    rw [map_sub]
    change (push jQ).f 4 p - (push jQ).f 4 ((push g).f 4 B) =
      Z - (push jW).f 4 D.ambientCycle
    rw [hp₀,← push_comp g jQ]
    have h : jQ.comp g = jV := rfl
    rw [h]
    dsimp only [Z]
    abel
  · let A := (L.hom 4 5) z
    have hh4 := L.comm 4
    rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 4 3 from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel 5 4 from rfl)] at hh4
    have jz := ConcreteCategory.congr_hom hh4 z
    change (push jW).f 4 z = (L.hom 3 4) dz + (chains X).d 5 4 A + (push k).f 4 z at jz
    have zz : Z = (push k).f 4 z + (chains X).d 5 4 A - (push jV).f 4 B := by
      dsimp only [Z,P]
      rw [jz]
      abel
    refine ⟨πX.f 5 A,?_⟩
    have ni := TopPair.singularChainComplexπ_pair_naturality F (coef ℤ)
    rw [canonicalCT05_absolute_fst x d G K] at ni
    have ni4 := (ConcreteCategory.congr_hom (congrArg (fun r => r.f 4) ni) z).symm
    simp only [HomologicalComplex.comp_f] at ni4
    change f.f 4 (πW.f 4 z) = πX.f 4 ((push k).f 4 z) at ni4
    have capzero : πX.f 4 ((push jV).f 4 B) = 0 := by
      change (((push jV).f 4 ≫ πX.f 4) B) = 0
      rw [← HomologicalComplex.comp_f]
      have ev : push jV ≫ πX = 0 := (XP.cokernelCoforkSingularChainComplex (coef ℤ)).condition
      rw [ev]
      rfl
    rw [zz]
    change (πX.f 4).hom (_ + _ - _) = _
    rw [map_sub,map_add,← ni4,capzero,sub_zero,mapped_d πX 5 4]
    rfl


private def exactTopRep (pair : TopPair.{0})
    (z : (pair.singularChainComplex (coef ℤ)).X 4)
    (hz : (pair.singularChainComplex (coef ℤ)).d 4 3 z = 0) : TopRep ℤ pair :=
  ⟨z,by
    change (pair.singularChainComplex (coef ℤ)).d 4 ((ComplexShape.down ℕ).next 4) z = 0
    rw [ChainComplex.next_nat_succ 3]
    exact hz⟩

/-- The integral hTop input for the literal CT06 receiver. Both named
relative classes come from the same corrected original ambient cycle,
not a reselected abstract generator of a cyclic group. -/
theorem actual_CT04_one_primal_named_integral_hTop_and_local
    (K : CT01Data x d G) (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle) (q : W) (hq : q ∉ (J : Set W))
    (m : (chains W).X 4)
    (hLocal : HomologousModulo 4 ({q} : Set W)ᶜ D.ambientCycle m) :
    let := actualAmbientTopology x d G
    let WP := originalWPair x d
    let XP := originalXCapsPair x d G
    let πW := WP.singularChainComplexπ (coef ℤ)
    let πX := XP.singularChainComplexπ (coef ℤ)
    ∃ (e : (chains J).X 3) (c : C(J,↥V)) (B : (chains ↥V).X 4)
      (P Z : (chains X).X 4) (w : TopRep ℤ WP) (u : TopRep ℤ XP),
      (push (singularSubspaceInclusion (J : Set W))).f 3 e = (chains W).d 4 3 D.ambientCycle ∧
      (singularSubspaceInclusion V).comp c = actualCT09PositiveBoundaryInX x d G K.clock ∧
      (chains ↥V).d 4 3 B = (push c).f 3 e ∧
      (chains X).d 4 3 P =
        (push (actualCT09PositiveBoundaryInX x d G K.clock)).f 3 e -
          (push ((actualCT09WInX x d G).comp (singularSubspaceInclusion (J : Set W)))).f 3 e ∧
      Z = (push (actualCT09WInX x d G)).f 4 D.ambientCycle + P -
        (push (singularSubspaceInclusion V)).f 4 B ∧
      (chains X).d 4 3 Z = 0 ∧
      w.val = πW.f 4 D.ambientCycle ∧ u.val = πX.f 4 Z ∧
      HomologousModulo 4 ({actualCT09WInX x d G q} : Set X)ᶜ Z
        ((push (actualCT09WInX x d G)).f 4 m) ∧
      (topPush ℤ (actualF x d G K)).hom (moduleHomologyClass (SCtop ℤ WP) w) =
        moduleHomologyClass (SCtop ℤ XP) u := by
  let := actualAmbientTopology x d G
  intro _ WP XP πW πX
  obtain ⟨e,c,B,P,Z,he,hc,hB,hP,hZ,hclose,hw,sup,A,hA⟩ :=
    actual_CT04_one_primal_relative_and_puncture x d G K D hz q hq
  have hu : (XP.singularChainComplex (coef ℤ)).d 4 3 (πX.f 4 Z) = 0 := by
    have h := ConcreteCategory.congr_hom (πX.comm 4 3) Z
    change (XP.singularChainComplex (coef ℤ)).d 4 3 (πX.f 4 Z) =
      πX.f 3 ((chains X).d 4 3 Z) at h
    rw [h,hclose,map_zero]
  let w := exactTopRep WP (πW.f 4 D.ambientCycle) hw
  let u := exactTopRep XP (πX.f 4 Z) hu
  let f := TopPair.singularChainComplexMap (actualF x d G K) (coef ℤ)
  let fm := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 4).map f
  let p := moduleCycleMap fm w
  have localPair : HomologousModulo 4 ({actualCT09WInX x d G q} : Set X)ᶜ Z
      ((push (actualCT09WInX x d G)).f 4 m) := by
    let jW := actualCT09WInX x d G
    let Q := ({jW q} : Set X)ᶜ
    let QW := ({q} : Set W)ᶜ
    let jQ := singularSubspaceInclusion Q
    let jQW := singularSubspaceInclusion QW
    let i := actual_CT01_retained_W_inclusion x d G
    let k := actual_CT01_retained_W_collapse x d G
    have kl (p : W) : k (i p) = p := by
      change actual_CT01_retained_W_collapse x d G (E ⟨ambientCore d.disk p,_⟩) = p
      simp only [actual_CT01_retained_W_collapse,ContinuousMap.comp_apply,
        ContinuousMap.coe_mk,Homeomorph.symm_apply_apply]
      rfl
    have inj : Function.Injective jW := by
      intro p p' hp
      have h : i p = i p' := Subtype.ext hp
      exact (kl p).symm.trans ((congrArg k h).trans (kl p'))
    have hx (p : ↥QW) : jW p.val ∈ Q := by
      intro eq
      exact p.property (inj eq)
    let g : C(↥QW,↥Q) := ⟨fun p => ⟨jW p.val,hx p⟩,
      (jW.continuous.comp continuous_subtype_val).subtype_mk hx⟩
    obtain ⟨b,shift⟩ := hLocal
    obtain ⟨r,hr⟩ := shift
    obtain ⟨v,hv⟩ := sup
    refine ⟨(push jW).f 5 b,v + (push g).f 4 r,?_⟩
    change (push jQW).f 4 r = D.ambientCycle - m - (chains W).d 5 4 b at hr
    change (push jQ).f 4 v = Z - (push jW).f 4 D.ambientCycle at hv
    change ((push jQ).f 4).hom (_ + _) = _
    rw [map_add]
    change (push jQ).f 4 v + (push jQ).f 4 ((push g).f 4 r) =
      Z - (push jW).f 4 m - (chains X).d 5 4 ((push jW).f 5 b)
    have hm : jQ.comp g = jW.comp jQW := rfl
    rw [hv,← push_comp g jQ,hm,push_comp jQW jW,hr,mapped_d (push jW) 5 4]
    change _ + ((push jW).f 4).hom (_ - _ - _) = _
    rw [map_sub,map_sub]
    abel
  refine ⟨e,c,B,P,Z,w,u,he,hc,hB,hP,hZ,hclose,rfl,rfl,localPair,?_⟩
  have hmap := moduleHomologyClass_map fm w
  change (topPush ℤ (actualF x d G K)).hom (moduleHomologyClass (SCtop ℤ WP) w) =
    moduleHomologyClass (SCtop ℤ XP) p at hmap
  rw [hmap]
  apply (moduleHomologyClass_eq_iff _ _ _).2
  change ∃ v : (XP.singularChainComplex (coef ℤ)).X ((ComplexShape.down ℕ).prev 4),
    (XP.singularChainComplex (coef ℤ)).d ((ComplexShape.down ℕ).prev 4) 4 v =
      f.f 4 (πW.f 4 D.ambientCycle) - πX.f 4 Z
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 5 4 from rfl)]
  refine ⟨-A,?_⟩
  change ((XP.singularChainComplex (coef ℤ)).d 5 4).hom (-A) = _
  rw [map_neg,hA]
  abel


/-- Use precisely the chart, radius, simplices, and orientation sign supplied
by the frozen original ambient cycle at the given genuine interior point.
The signs are not recomputed in independent charts on X. -/
theorem actual_CT04_same_primal_positive_cube_and_integral_hTop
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
        HomologousModulo 4 ({jW q} : Set X)ᶜ Z
          ((push jW).f 4
            ((if 0 < globalOrientationCoefficient d.disk a
              (((globalPieceChart d.disk a).extend (𝓡∂ 4)) q) then 1 else -1) •
              cubeChain 4 g)) := by
  let := actualAmbientTopology x d G
  have b : q ∉ (J : Set W) :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint q).mp hq
  obtain ⟨a,r,g,ha,hr,ht,hg,he⟩ := hz.2 q hq
  obtain ⟨_,_,_,_,Z,w,u,_,_,_,_,_,hZ,hw,hu,hlocal,hTop⟩ :=
    actual_CT04_one_primal_named_integral_hTop_and_local x d G K D hz q b _ he
  exact ⟨a,r,g,ha,hr,ht,hg,Z,w,u,hZ,hw,hu,hTop,hlocal⟩


#print axioms actual_CT04_one_primal_relative_and_puncture
#print axioms actual_CT04_one_primal_named_integral_hTop_and_local
#print axioms actual_CT04_same_primal_positive_cube_and_integral_hTop
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04SharedLocalAndRelativePrimal
