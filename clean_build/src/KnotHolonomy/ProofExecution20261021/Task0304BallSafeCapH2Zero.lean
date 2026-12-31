import KnotHolonomy.ProofExecution20261021.Task0304RationalAbsoluteMVBoundary
import KnotHolonomy.ProofExecution20261021.Task0304BallSafeOpenCapRetractions
import KnotHolonomy.ProofExecution20261021.Task0304BallSafeCapNullhomotopy
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceRetainedHomotopyEquivalence
import KnotHolonomy.Family.DoubleTwistSeifertPositiveSurfaceSpine
import KnotHolonomy.Topology.FiniteMultigraphTreeCover
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Batteries.Tactic.OpenPrivate

/-! The SAME original packet's literal open caps have zero actual rational H2.
The F cap uses its actual retained/spatial graph homotopy equivalences and the
lifted literal graph cut/middle cover.  The S cap uses its actual retraction and
the original genus-zero hypothesis.  All homology spaces and coefficients stay
in Type u; no higher-degree homology universe comparison is used. -/
noncomputable section
open scoped Manifold ContDiff _root_.Topology unitInterval
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafeCapH2Zero
open Set Function CategoryTheory AlgebraicTopology _root_.Topology
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceHomology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.SphereChart
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304ActualH2BoundaryFilling Task0304RationalAbsoluteMVBoundary
open Task0304BallSafeDependentPacket Task0304BallSafePacketTopology
open Task0304BallSafeOpenCapRetractions Task0304BallSafeCapNullhomotopy
open Task0304OriginalSurfaceRetainedHomotopyEquivalence

open private intervalContraction from
  KnotHolonomy.Topology.FiniteMultigraphTreeCover

private abbrev capHnFunctor (n : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} ℚ :=
  ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n

private abbrev capHnQ (n : ℕ) (X : Type u) [TopologicalSpace X] : Type u :=
  (capHnFunctor n).obj (TopCat.of X)

private theorem capHn_homotopy_invariant
    {n : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (H : f.Homotopy g) :
    (capHnFunctor n).map (TopCat.ofHom f) =
      (capHnFunctor n).map (TopCat.ofHom g) := by
  change HomologicalComplex.homologyMap
      (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
        (TopCat.ofHom f)) n =
    HomologicalComplex.homologyMap
      (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
        (TopCat.ofHom g)) n
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (C := ModuleCat.{u} ℚ) (X := TopCat.of X) (Y := TopCat.of Y)
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H rationalCoefficient.{u} n

private theorem capHn_map_comp
    {n : ℕ} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) :
    ((capHnFunctor n).map (TopCat.ofHom (g.comp f))).hom =
      ((capHnFunctor n).map (TopCat.ofHom g)).hom.comp
        ((capHnFunctor n).map (TopCat.ofHom f)).hom := by
  change ((capHnFunctor n).map (TopCat.ofHom f ≫ TopCat.ofHom g)).hom = _
  rw [(capHnFunctor n).map_comp]
  rfl

private theorem capHn_map_id
    {n : ℕ} {X : Type u} [TopologicalSpace X] :
    ((capHnFunctor n).map (TopCat.ofHom (ContinuousMap.id X))).hom =
      LinearMap.id := by
  change ((capHnFunctor n).map (𝟙 (TopCat.of X))).hom = _
  rw [(capHnFunctor n).map_id]
  rfl

private theorem capHn_subsingleton_of_totallyDisconnected
    (n : ℕ) (hn : n ≠ 0) (D : Type u)
    [TopologicalSpace D] [TotallyDisconnectedSpace D] :
    Subsingleton (capHnQ n D) := by
  have hz : CategoryTheory.Limits.IsZero ((capHnFunctor n).obj (TopCat.of D)) := by
    change CategoryTheory.Limits.IsZero
      (((singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj rationalCoefficient.{u}).obj
        (TopCat.of D))
    exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (C := ModuleCat.{u} ℚ) (n := n) rationalCoefficient.{u} (TopCat.of D) hn
  exact ModuleCat.subsingleton_of_isZero hz

private theorem capHn_subsingleton_of_retract
    (n : ℕ) {X D : Type u} [TopologicalSpace X] [TopologicalSpace D]
    [Subsingleton (capHnQ n D)]
    (p : C(X,D)) (s : C(D,X))
    (h : (s.comp p).Homotopic (ContinuousMap.id X)) :
    Subsingleton (capHnQ n X) := by
  have hleft (z : capHnQ n X) :
      ((capHnFunctor n).map (TopCat.ofHom s)).hom
        (((capHnFunctor n).map (TopCat.ofHom p)).hom z) = z := by
    have hz := congrArg (fun f => f.hom z)
      (capHn_homotopy_invariant (n := n) h.some)
    rw [capHn_map_comp,capHn_map_id] at hz
    exact hz
  refine ⟨fun a b => ?_⟩
  calc
    a = ((capHnFunctor n).map (TopCat.ofHom s)).hom
        (((capHnFunctor n).map (TopCat.ofHom p)).hom a) := (hleft a).symm
    _ = ((capHnFunctor n).map (TopCat.ofHom s)).hom
        (((capHnFunctor n).map (TopCat.ofHom p)).hom b) :=
      congrArg ((capHnFunctor n).map (TopCat.ofHom s)).hom (Subsingleton.elim _ _)
    _ = b := hleft b

private theorem capHn_subsingleton_of_contractible
    (n : ℕ) (hn : n ≠ 0) (X : Type u)
    [TopologicalSpace X] [ContractibleSpace X] :
    Subsingleton (capHnQ n X) := by
  let e : ContinuousMap.HomotopyEquiv X PUnit.{u+1} :=
    (ContractibleSpace.hequiv X PUnit.{u+1}).some
  letI : Subsingleton (capHnQ n PUnit.{u+1}) :=
    capHn_subsingleton_of_totallyDisconnected n hn PUnit.{u+1}
  exact capHn_subsingleton_of_retract n e.toFun e.invFun e.left_inv

private theorem h2_subsingleton_of_homotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y)
    (hY : Subsingleton (actualH2Functor.obj (TopCat.of Y))) :
    Subsingleton (actualH2Functor.obj (TopCat.of X)) := by
  change Subsingleton (capHnQ 2 X)
  letI : Subsingleton (capHnQ 2 Y) := hY
  exact capHn_subsingleton_of_retract 2 e.toFun e.invFun e.left_inv

private theorem h1_subsingleton_of_discrete_retract
    {X D : Type u} [TopologicalSpace X] [TopologicalSpace D]
    [TotallyDisconnectedSpace D]
    (p : C(X,D)) (s : C(D,X))
    (h : (s.comp p).Homotopic (ContinuousMap.id X)) :
    Subsingleton (H1Q X) := by
  change Subsingleton (capHnQ 1 X)
  letI : Subsingleton (capHnQ 1 D) :=
    capHn_subsingleton_of_totallyDisconnected 1 (by decide) D
  exact capHn_subsingleton_of_retract 1 p s h

private theorem h2_subsingleton_of_discrete_retract
    {X D : Type u} [TopologicalSpace X] [TopologicalSpace D]
    [TotallyDisconnectedSpace D]
    (p : C(X,D)) (s : C(D,X))
    (h : (s.comp p).Homotopic (ContinuousMap.id X)) :
    Subsingleton (actualH2Functor.obj (TopCat.of X)) := by
  change Subsingleton (capHnQ 2 X)
  letI : Subsingleton (capHnQ 2 D) :=
    capHn_subsingleton_of_totallyDisconnected 2 (by decide) D
  exact capHn_subsingleton_of_retract 2 p s h

private theorem h2_subsingleton_of_contractible
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X] :
    Subsingleton (actualH2Functor.obj (TopCat.of X)) := by
  change Subsingleton (capHnQ 2 X)
  exact capHn_subsingleton_of_contractible 2 (by decide) X


private def capH2LiftHomotopyEquiv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    ContinuousMap.HomotopyEquiv (ULift.{u} X) (ULift.{u} Y) :=
  (((Homeomorph.ulift : ULift.{u} X ≃ₜ X).toHomotopyEquiv).trans e).trans
    ((Homeomorph.ulift : ULift.{u} Y ≃ₜ Y).symm.toHomotopyEquiv)

private def capH2EquivOfRetraction
    {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    (inc : C(A,X)) (ret : C(X,A))
    (hleft : ret.comp inc = ContinuousMap.id A)
    (hright : (inc.comp ret).Homotopic (ContinuousMap.id X)) :
    ContinuousMap.HomotopyEquiv X A where
  toFun := ret
  invFun := inc
  left_inv := hright
  right_inv := by
    simpa only [hleft] using (ContinuousMap.Homotopic.refl (ContinuousMap.id A))

/-- Both cap HE outputs are supplied from the SAME original P.
The first target is the actual Type-u lift of the physical literal graph.
No singular-homology universe or coefficient comparison occurs here. -/
private theorem packet_cap_homotopy_equivalences
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    let U : Set P.Sigma := {x | P.iSigma x ∉ P.iS '' P.RS}
    let V : Set P.Sigma := {x | P.iSigma x ∉ P.iF '' P.RF}
    Nonempty (ContinuousMap.HomotopyEquiv ↥U
      (ULift.{u} KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.Graph)) ∧
    Nonempty (ContinuousMap.HomotopyEquiv ↥V ↥P.RS) := by
  classical
  intro U V
  obtain ⟨hU,hV,hcover,incF,retF,hincF,hleftF,hrightF,
    incS,retS,hincS,hleftS,hrightS,hPaths,jFcont,hjF,hjFsurj⟩ :=
    ball_safe_open_caps_retractions_and_h1_surjection m hm h2 w P
  let eU : ContinuousMap.HomotopyEquiv ↥U (ULift.{u} ↥P.RF) :=
    capH2EquivOfRetraction incF retF hleftF hrightF
  let eV : ContinuousMap.HomotopyEquiv ↥V ↥P.RS :=
    capH2EquivOfRetraction incS retS hleftS hrightS
  obtain ⟨haF,haFeps,haS,haSeps,jF0,hjF0,EF,hEF,hTF,hRSzero⟩ :=
    ball_safe_packet_actual_retained_h1 m hm h2 w P
  obtain ⟨rF,HF,hFixF,hLeftF,eF,heFr,heFi,LF,hLF,hDimF,hGenusF⟩ :=
    original_surface_retained_homotopy_equivalence P.SF P.aF haF haFeps
  let eSpine : ContinuousMap.HomotopyEquiv P.SF.core.carrier
      KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.Graph :=
    KnotHolonomy.Family.DoubleTwistSeifertPositiveSurfaceSpine.surfaceGraphEquiv m hm
  let eRFGraph : ContinuousMap.HomotopyEquiv ↥P.RF
      KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.Graph :=
    eF.symm.trans eSpine
  exact ⟨⟨eU.trans (capH2LiftHomotopyEquiv eRFGraph)⟩,⟨eV⟩⟩

namespace DiscreteCoverHelpers

open KnotHolonomy.Topology.FiniteMultigraphTreeCover

/-- The actual affine interval contraction, packaged as an HE with Unit. -/
private def intervalToUnitHE {a b : ℝ} (p : Set.Ioo a b) :
    ContinuousMap.HomotopyEquiv (Set.Ioo a b) Unit where
  toFun := ContinuousMap.const _ ()
  invFun := ContinuousMap.const _ p
  left_inv := by
    change (ContinuousMap.const (Set.Ioo a b) p).Homotopic
      (ContinuousMap.id (Set.Ioo a b))
    exact ⟨(intervalContraction p).symm⟩
  right_inv := by
    have he : (ContinuousMap.const (Set.Ioo a b) ()).comp
        (ContinuousMap.const Unit p) = ContinuousMap.id Unit :=
      ContinuousMap.ext (fun z => Subsingleton.elim _ _)
    simpa only [he] using (ContinuousMap.Homotopic.refl (ContinuousMap.id Unit))

private def leftAnchor : LeftArmParameter :=
  ⟨13 / 40, by norm_num, by norm_num⟩

private def rightAnchor : RightArmParameter :=
  ⟨27 / 40, by norm_num, by norm_num⟩

private def armAnchorSection : C(ArmSide, ArmParameter) :=
  ⟨fun side => match side with
      | .left => Sum.inl leftAnchor
      | .right => Sum.inr rightAnchor,
    continuous_of_discreteTopology⟩

/-- Both interval contractions are joined by the actual product/sum homeomorphism.
The homotopy preserves each side and is continuous on the whole arm space. -/
private def armContraction :
    (ContinuousMap.id ArmParameter).Homotopy
      (armAnchorSection.comp armSideMap) := by
  let CL := intervalContraction leftAnchor
  let CR := intervalContraction rightAnchor
  let split : (unitInterval × ArmParameter) ≃ₜ
      ((unitInterval × LeftArmParameter) ⊕
        (unitInterval × RightArmParameter)) := Homeomorph.prodSumDistrib
  refine
    { toFun := fun q => Sum.elim
        (fun z => Sum.inl (CL z))
        (fun z => Sum.inr (CR z)) (split q)
      continuous_toFun :=
        ((continuous_inl.comp CL.continuous).sumElim
          (continuous_inr.comp CR.continuous)).comp split.continuous
      map_zero_left := ?_
      map_one_left := ?_ }
  · intro x
    cases x with
    | inl l =>
        change Sum.inl (CL (0,l)) = Sum.inl l
        exact congrArg Sum.inl (CL.map_zero_left l)
    | inr r =>
        change Sum.inr (CR (0,r)) = Sum.inr r
        exact congrArg Sum.inr (CR.map_zero_left r)
  · intro x
    cases x with
    | inl l =>
        change Sum.inl (CL (1,l)) = Sum.inl leftAnchor
        exact congrArg Sum.inl (CL.map_one_left l)
    | inr r =>
        change Sum.inr (CR (1,r)) = Sum.inr rightAnchor
        exact congrArg Sum.inr (CR.map_one_left r)

private def armsDiscreteHE :
    ContinuousMap.HomotopyEquiv ArmParameter ArmSide where
  toFun := armSideMap
  invFun := armAnchorSection
  left_inv := ⟨armContraction.symm⟩
  right_inv := by
    have he : armSideMap.comp armAnchorSection = ContinuousMap.id ArmSide := by
      ext side
      cases side <;> rfl
    simpa only [he] using (ContinuousMap.Homotopic.refl (ContinuousMap.id ArmSide))

private abbrev LiteralNonTree := NonTreeEdge
  KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.source
  KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.target
  KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.bouquetTree

private abbrev LiteralMiddle := MiddleSet
  KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.source
  KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.target
  KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.bouquetTree

private abbrev LiteralIntersection :=
  ↥(CutTreeSet
      KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.source
      KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.target
      KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.bouquetTree ∩
    MiddleSet
      KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.source
      KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.target
      KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.bouquetTree)

/-- Actual middle-cover piece -> actual discrete non-tree-edge labels. -/
private def actualGraphMiddleDiscreteHE :
    ContinuousMap.HomotopyEquiv LiteralMiddle LiteralNonTree :=
  (middleHomeomorph
      KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.source
      KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.target
      KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.bouquetTree).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl LiteralNonTree).prodCongr
      (intervalToUnitHE (⟨1 / 2, by norm_num, by norm_num⟩ :
        Set.Ioo (1 / 4 : ℝ) (3 / 4)))).trans
      (Homeomorph.prodUnique LiteralNonTree Unit).toHomotopyEquiv)

/-- Actual overlap of the graph's two cover pieces -> actual discrete labels.
The inverse selects 13/40 on the left arm and 27/40 on the right arm. -/
private def actualGraphIntersectionDiscreteHE :
    ContinuousMap.HomotopyEquiv LiteralIntersection (LiteralNonTree × ArmSide) :=
  (intersectionHomeomorph
      KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.source
      KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.target
      KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.bouquetTree).toHomotopyEquiv.trans
    ((ContinuousMap.HomotopyEquiv.refl LiteralNonTree).prodCongr armsDiscreteHE)

end DiscreteCoverHelpers

/-- This is an actual space homeomorphism, not a homology-universe comparison. -/
private def liftedSubsetHomeomorph {X : Type} [TopologicalSpace X] (A : Set X) :
    ↥{x : ULift.{u} X | x.down ∈ A} ≃ₜ ↥A where
  toEquiv :=
    { toFun := fun x => ⟨x.val.down,x.property⟩
      invFun := fun x => ⟨ULift.up x.val,x.property⟩
      left_inv := by intro x; cases x; rfl
      right_inv := by intro x; cases x; rfl }
  continuous_toFun :=
    (continuous_uliftDown.comp continuous_subtype_val).subtype_mk (fun x => x.property)
  continuous_invFun :=
    (continuous_uliftUp.comp continuous_subtype_val).subtype_mk (fun x => x.property)

/-- Every H2 calculation here takes place on the Type-u lifted literal graph. -/
private theorem lifted_literal_graph_h2_zero :
    Subsingleton (actualH2Functor.obj
      (TopCat.of (ULift.{u} KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.Graph))) := by
  classical
  let G := KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.Graph
  let src := KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.source
  let dst := KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.target
  let T := KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine.bouquetTree
  let A : Set G := KnotHolonomy.Topology.FiniteMultigraphTreeCover.CutTreeSet src dst T
  let B : Set G := KnotHolonomy.Topology.FiniteMultigraphTreeCover.MiddleSet src dst T
  let GU : Set (ULift.{u} G) := {x | x.down ∈ A}
  let GV : Set (ULift.{u} G) := {x | x.down ∈ B}
  have hGU : IsOpen GU :=
    (KnotHolonomy.Topology.FiniteMultigraphTreeCover.isOpen_cutTree src dst T).preimage
      continuous_uliftDown
  have hGV : IsOpen GV :=
    (KnotHolonomy.Topology.FiniteMultigraphTreeCover.isOpen_middle src dst T).preimage
      continuous_uliftDown
  have hAB : A ∪ B = univ :=
    KnotHolonomy.Topology.FiniteMultigraphTreeCover.cut_middle_cover src dst T
  have hcover : GU ∪ GV = univ := by
    change (ULift.down ⁻¹' A) ∪ (ULift.down ⁻¹' B) = univ
    rw [← preimage_union,hAB]
    rfl
  letI : ContractibleSpace ↥A :=
    KnotHolonomy.Topology.FiniteMultigraphTreeCover.cutTree_contractible
      src dst T PUnit.unit
  letI : ContractibleSpace ↥GU := (liftedSubsetHomeomorph A).contractibleSpace
  letI : Subsingleton (actualH2Functor.obj (TopCat.of ↥GU)) :=
    h2_subsingleton_of_contractible ↥GU
  let D := KnotHolonomy.Topology.FiniteMultigraphTreeCover.NonTreeEdge src dst T
  let eMiddle : ContinuousMap.HomotopyEquiv ↥GV (ULift.{u} D) :=
    (((liftedSubsetHomeomorph B).toHomotopyEquiv).trans
      DiscreteCoverHelpers.actualGraphMiddleDiscreteHE).trans
      ((Homeomorph.ulift : ULift.{u} D ≃ₜ D).symm.toHomotopyEquiv)
  letI : Subsingleton (actualH2Functor.obj (TopCat.of ↥GV)) :=
    h2_subsingleton_of_discrete_retract eMiddle.toFun eMiddle.invFun eMiddle.left_inv
  let DI := D × KnotHolonomy.Topology.FiniteMultigraphTreeCover.ArmSide
  let eOverlap : ContinuousMap.HomotopyEquiv ↥(GU ∩ GV) (ULift.{u} DI) :=
    (((liftedSubsetHomeomorph (A ∩ B)).toHomotopyEquiv).trans
      DiscreteCoverHelpers.actualGraphIntersectionDiscreteHE).trans
      ((Homeomorph.ulift : ULift.{u} DI ≃ₜ DI).symm.toHomotopyEquiv)
  letI : Subsingleton (H1Q ↥(GU ∩ GV)) :=
    h1_subsingleton_of_discrete_retract eOverlap.toFun eOverlap.invFun eOverlap.left_inv
  have hdelta : Function.Injective
      (rationalAbsoluteMVBoundary (ULift.{u} G) GU GV hGU hGV hcover) :=
    rational_absolute_mayer_vietoris_h2_injective_of_caps_zero
      (ULift.{u} G) GU GV hGU hGV hcover
  exact ⟨fun x y => hdelta (Subsingleton.elim _ _)⟩

/-- Actual rational H2 vanishes on both literal caps of the original SAME packet. -/
theorem ball_safe_packet_caps_h2_zero :
  ∀ (e : (Plane × Plane) ≃L[ℝ] E4) (c : Plane ≃L[ℝ] ℂ)
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w)
    (gr0 : HasClassicalGenus w.surface.core 0),
    let U : Set P.Sigma := {x | P.iSigma x ∉ P.iS '' P.RS}
    let V : Set P.Sigma := {x | P.iSigma x ∉ P.iF '' P.RF}
    Subsingleton (actualH2Functor.obj (TopCat.of ↥U)) ∧
      Subsingleton (actualH2Functor.obj (TopCat.of ↥V)) := by
  classical
  intro e c m hm h2 w P gr0 U V
  obtain ⟨⟨eU⟩,⟨eV⟩⟩ := packet_cap_homotopy_equivalences m hm h2 w P
  letI : ContractibleSpace ↥P.RS :=
    (ball_safe_slice_cap_loops_nullhomotopic m hm h2 w P gr0).1
  exact ⟨h2_subsingleton_of_homotopyEquiv eU lifted_literal_graph_h2_zero,
    h2_subsingleton_of_homotopyEquiv eV (h2_subsingleton_of_contractible ↥P.RS)⟩

end KnotHolonomy.ProofExecution20261021.Task0304BallSafeCapH2Zero
