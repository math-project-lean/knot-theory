import KnotHolonomy.ProofExecution20261021.Task0304ActualChartCompactSupportTransport
import Batteries.Tactic.OpenPrivate

/-! M792 SOURCE ONLY: full-chart point-H3 transition coherence.
The actual singular relative pairs, quotient projections, overlap excision and
chart maps are retained. No native elaboration, kernel acceptance, independent
review credit, positive-C1 corollary, or canonical adoption is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

open private M669Internal.m669_open_cover_pair_h3
  from KnotHolonomy.ProofExecution20261021.Task0304ActualRelativeH3Excision

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualChartPointTransitionCoherence

abbrev CoordinateSpace : Type u := ULift.{u} (EuclideanSpace ℝ (Fin 3))
abbrev Coeff : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
abbrev Chains : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj Coeff.{u}
abbrev PointPair (Z : Type u) [TopologicalSpace Z] (z : Z) : SSetPair.{u} :=
  actualSingularPair Z (Set.ofPred (fun a : Z => a ≠ z))
abbrev LocalPair (Z : Type u) [TopologicalSpace Z] (A : Set Z) (z : Z) : SSetPair.{u} :=
  actualSingularPair ↥A (Set.ofPred (fun a : ↥A => a.val ≠ z))
abbrev Q (P : SSetPair.{u}) := P.chainComplex (C := ModuleCat.{u} ℚ) Coeff.{u}
abbrev Pi (P : SSetPair.{u}) := P.chainComplexπ (C := ModuleCat.{u} ℚ) Coeff.{u}
abbrev PointH3 (Z : Type u) [TopologicalSpace Z] (z : Z) : ModuleCat.{u} ℚ :=
  (Q (PointPair Z z)).homology 3

def Inclusion (Z : Type u) [TopologicalSpace Z] (A : Set Z) :
    TopCat.of ↥A ⟶ TopCat.of Z :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def ChartMap {X : Type u} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X CoordinateSpace.{u}) :
    TopCat.of ↥e.source ⟶ TopCat.of ↥e.target :=
  TopCat.ofHom ⟨e.toHomeomorphSourceTarget, e.toHomeomorphSourceTarget.continuous⟩

/-- The whole normalized packet uses the FULL chart source and target.
The parameter y permits dependent transport of ALL fields by e x = y.
There is no independently chosen identification of relative quotient objects. -/
structure PointChartPacket (X : Type u) [TopologicalSpace X]
    (e : OpenPartialHomeomorph X CoordinateSpace.{u}) (x : X) (y : CoordinateSpace.{u}) where
  FX : Q (LocalPair X e.source x) ⟶ Q (PointPair X x)
  FY : Q (LocalPair CoordinateSpace.{u} e.target y) ⟶ Q (PointPair CoordinateSpace.{u} y)
  Phi : Q (LocalPair X e.source x) ≅ Q (LocalPair CoordinateSpace.{u} e.target y)
  chi : PointH3 X x ≅ PointH3 CoordinateSpace.{u} y
  normalizeX : Pi (LocalPair X e.source x) ≫ FX =
    Chains.{u}.map (Inclusion X e.source) ≫ Pi (PointPair X x)
  normalizeY : Pi (LocalPair CoordinateSpace.{u} e.target y) ≫ FY =
    Chains.{u}.map (Inclusion CoordinateSpace.{u} e.target) ≫ Pi (PointPair CoordinateSpace.{u} y)
  normalizePhi : Pi (LocalPair X e.source x) ≫ Phi.hom =
    Chains.{u}.map (ChartMap e) ≫ Pi (LocalPair CoordinateSpace.{u} e.target y)
  isoX : IsIso (HomologicalComplex.homologyMap FX 3)
  isoY : IsIso (HomologicalComplex.homologyMap FY 3)
  triangle : HomologicalComplex.homologyMap FX 3 ≫ chi.hom =
    HomologicalComplex.homologyMap Phi.hom 3 ≫ HomologicalComplex.homologyMap FY 3

/-- This Prop keeps the original ambient target support as a dependent index.
Singleton equality therefore transports every relative object/map at once. -/
private abbrev m792RawPacket
    (X : Type u) [TopologicalSpace X]
    (e : OpenPartialHomeomorph X CoordinateSpace.{u}) (x : X)
    (J : Set CoordinateSpace.{u}) : Prop :=
  let PV := actualSingularPair ↥e.target
    (Set.ofPred (fun y : ↥e.target => y.val ∉ J))
  let PY := actualSingularPair CoordinateSpace.{u} Jᶜ
  ∃ (FX : Q (LocalPair X e.source x) ⟶ Q (PointPair X x))
    (FY : Q PV ⟶ Q PY)
    (Phi : Q (LocalPair X e.source x) ≅ Q PV),
    Pi (LocalPair X e.source x) ≫ FX =
      Chains.{u}.map (Inclusion X e.source) ≫ Pi (PointPair X x) ∧
    Pi PV ≫ FY = Chains.{u}.map (Inclusion CoordinateSpace.{u} e.target) ≫ Pi PY ∧
    Pi (LocalPair X e.source x) ≫ Phi.hom = Chains.{u}.map (ChartMap e) ≫ Pi PV ∧
    IsIso (HomologicalComplex.homologyMap FX 3) ∧
    IsIso (HomologicalComplex.homologyMap FY 3) ∧
    ∃ chi : PointH3 X x ≅ (Q PY).homology 3,
      HomologicalComplex.homologyMap FX 3 ≫ chi.hom =
        HomologicalComplex.homologyMap Phi.hom 3 ≫ HomologicalComplex.homologyMap FY 3

private theorem m792SingletonPacket
    (X : Type u) [TopologicalSpace X] [T2Space X]
    (e : OpenPartialHomeomorph X CoordinateSpace.{u}) (x : X) (hx : x ∈ e.source) :
    Nonempty (PointChartPacket X e x (e x)) := by
  have hK : IsCompact ({x} : Set X) := isCompact_singleton
  have hKU : ({x} : Set X) ⊆ e.source := by
    intro z hz
    have hzx : z = x := Set.mem_singleton_iff.mp hz
    subst z
    exact hx
  obtain ⟨hImage, _hCompact, _hSubset, FX, FY, Phi, hFX, hFY, hPhi,
      hIsoX, hIsoY, chi, hTriangle, _hH4⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualChartCompactSupportTransport.actual_chart_compact_support_transport.{u}
      X e ({x} : Set X) hK hKU
  let J : Set CoordinateSpace.{u} :=
    (fun a : ↥e.source => (e.toHomeomorphSourceTarget a).val) ''
      Set.ofPred (fun a : ↥e.source => a.val ∈ ({x} : Set X))
  have hJ : J = ({e x} : Set CoordinateSpace.{u}) := by
    calc
      J = e '' ({x} : Set X) := hImage
      _ = {e x} := Set.image_singleton
  have hRaw : m792RawPacket X e x J :=
    ⟨FX, FY, Phi, hFX, hFY, hPhi, hIsoX, hIsoY, chi, hTriangle⟩
  rw [hJ] at hRaw
  rcases hRaw with ⟨FX', FY', Phi', hFX', hFY', hPhi', hIsoX', hIsoY', chi', hTriangle'⟩
  exact ⟨{
    FX := FX'
    FY := FY'
    Phi := Phi'
    chi := chi'
    normalizeX := hFX'
    normalizeY := hFY'
    normalizePhi := hPhi'
    isoX := hIsoX'
    isoY := hIsoY'
    triangle := hTriangle' }⟩

private theorem m792TransitionSource
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e f : OpenPartialHomeomorph X Y) (x : X)
    (hxE : x ∈ e.source) (hxF : x ∈ f.source) :
    e x ∈ (e.symm.trans f).source := by
  change e x ∈ e.target ∧ e.symm (e x) ∈ f.source
  exact ⟨e.map_source hxE, by simpa only [e.left_inv hxE] using hxF⟩

private theorem m792TransitionApply
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e f : OpenPartialHomeomorph X Y) (x : X) (hxE : x ∈ e.source) :
    (e.symm.trans f) (e x) = f x := by
  change f (e.symm (e x)) = f x
  rw [e.left_inv hxE]

private theorem m792TransitionPacket
    (X : Type u) [TopologicalSpace X] [T2Space X]
    (e f : OpenPartialHomeomorph X CoordinateSpace.{u}) (x : X)
    (hxE : x ∈ e.source) (hxF : x ∈ f.source) :
    Nonempty (PointChartPacket CoordinateSpace.{u} (e.symm.trans f) (e x) (f x)) := by
  have hPacket := m792SingletonPacket CoordinateSpace.{u} (e.symm.trans f) (e x)
    (m792TransitionSource e f x hxE hxF)
  -- Dependent transport of the complete packet, including FY, Phi, chi and all squares.
  rw [m792TransitionApply e f x hxE] at hPacket
  exact hPacket

/-- An actual map of relative pairs, using its actual restriction to the subspace. -/
private def m792PairMap
    (L G : Type u) [TopologicalSpace L] [TopologicalSpace G]
    (A : Set L) (B : Set G) (f : ContinuousMap L G) (hf : Set.MapsTo f A B) :
    actualSingularPair L A ⟶ actualSingularPair G B := by
  let fA : ContinuousMap ↥A ↥B :=
    ⟨fun a => ⟨f a.val, hf a.property⟩,
      (f.continuous_toFun.comp continuous_subtype_val).subtype_mk
        (fun a : ↥A => hf a.property)⟩
  have hsq : TopCat.ofHom fA ≫ actualSubsetInclusion G B =
      actualSubsetInclusion L A ≫ TopCat.ofHom f := by
    ext a
    rfl
  refine SSetPair.homMk (TopCat.toSSet.map (TopCat.ofHom fA))
    (TopCat.toSSet.map (TopCat.ofHom f)) ?_
  change TopCat.toSSet.map (TopCat.ofHom fA) ≫
      TopCat.toSSet.map (actualSubsetInclusion G B) =
    TopCat.toSSet.map (actualSubsetInclusion L A) ≫ TopCat.toSSet.map (TopCat.ofHom f)
  simpa only [← Functor.map_comp] using congrArg (fun k => TopCat.toSSet.map k) hsq

private abbrev m792Induced
    (L G : Type u) [TopologicalSpace L] [TopologicalSpace G]
    (A : Set L) (B : Set G) (f : ContinuousMap L G) (hf : Set.MapsTo f A B) :
    Q (actualSingularPair L A) ⟶ Q (actualSingularPair G B) :=
  SSetPair.chainComplexMap (C := ModuleCat.{u} ℚ) (m792PairMap L G A B f hf) Coeff.{u}

private theorem m792Induced_pi
    (L G : Type u) [TopologicalSpace L] [TopologicalSpace G]
    (A : Set L) (B : Set G) (f : ContinuousMap L G) (hf : Set.MapsTo f A B) :
    Pi (actualSingularPair L A) ≫ m792Induced L G A B f hf =
      Chains.{u}.map (TopCat.ofHom f) ≫ Pi (actualSingularPair G B) := by
  have h := ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℚ)).app Coeff.{u}).naturality
    (m792PairMap L G A B f hf)
  change Chains.{u}.map (TopCat.ofHom f) ≫ Pi (actualSingularPair G B) =
    Pi (actualSingularPair L A) ≫ m792Induced L G A B f hf at h
  exact h.symm

private theorem m792PiExt
    (P : SSetPair.{u}) {D : ChainComplex (ModuleCat.{u} ℚ) ℕ}
    (f g : Q P ⟶ D) (h : Pi P ≫ f = Pi P ≫ g) : f = g := by
  exact (cancel_epi (Pi P)).mp h

private theorem m792Composite_pi
    (P0 P1 P2 : SSetPair.{u})
    (a : P0.right.chainComplex Coeff.{u} ⟶ P1.right.chainComplex Coeff.{u})
    (b : P1.right.chainComplex Coeff.{u} ⟶ P2.right.chainComplex Coeff.{u})
    (J : Q P0 ⟶ Q P1) (F : Q P1 ⟶ Q P2)
    (hJ : Pi P0 ≫ J = a ≫ Pi P1) (hF : Pi P1 ≫ F = b ≫ Pi P2) :
    Pi P0 ≫ (J ≫ F) = (a ≫ b) ≫ Pi P2 := by
  calc
    Pi P0 ≫ (J ≫ F) = (Pi P0 ≫ J) ≫ F := (Category.assoc _ _ _).symm
    _ = (a ≫ Pi P1) ≫ F := by rw [hJ]
    _ = a ≫ (Pi P1 ≫ F) := Category.assoc _ _ _
    _ = a ≫ (b ≫ Pi P2) := by rw [hF]
    _ = (a ≫ b) ≫ Pi P2 := (Category.assoc _ _ _).symm

private theorem m792Triple_pi
    (P0 P1 P2 P3 : SSetPair.{u})
    (a : P0.right.chainComplex Coeff.{u} ⟶ P1.right.chainComplex Coeff.{u})
    (b : P1.right.chainComplex Coeff.{u} ⟶ P2.right.chainComplex Coeff.{u})
    (c : P2.right.chainComplex Coeff.{u} ⟶ P3.right.chainComplex Coeff.{u})
    (J : Q P0 ⟶ Q P1) (Phi : Q P1 ⟶ Q P2) (FY : Q P2 ⟶ Q P3)
    (hJ : Pi P0 ≫ J = a ≫ Pi P1)
    (hPhi : Pi P1 ≫ Phi = b ≫ Pi P2) (hFY : Pi P2 ≫ FY = c ≫ Pi P3) :
    Pi P0 ≫ (J ≫ Phi ≫ FY) = (a ≫ b ≫ c) ≫ Pi P3 := by
  have hJPhi := m792Composite_pi P0 P1 P2 a b J Phi hJ hPhi
  have hAll := m792Composite_pi P0 P2 P3 (a ≫ b) c (J ≫ Phi) FY hJPhi hFY
  simpa only [Category.assoc] using hAll

private theorem m792OpenToPoint
    (X : Type u) [TopologicalSpace X] [T2Space X]
    (U : Set X) (hU : IsOpen U) (x : X) (hx : x ∈ U) :
    ∃ I : Q (LocalPair X U x) ⟶ Q (PointPair X x),
      Pi (LocalPair X U x) ≫ I =
        Chains.{u}.map (Inclusion X U) ≫ Pi (PointPair X x) ∧
      IsIso (HomologicalComplex.homologyMap I 3) := by
  have hPuncture : IsOpen (Set.ofPred (fun z : X => z ≠ x)) := by
    change IsOpen ({x} : Set X)ᶜ
    exact isClosed_singleton.isOpen_compl
  have hcover : U ∪ Set.ofPred (fun z : X => z ≠ x) = Set.univ := by
    classical
    ext z
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases hzx : z = x
    · exact Or.inl (by simpa only [hzx] using hx)
    · exact Or.inr hzx
  exact M669Internal.m669_open_cover_pair_h3 X U (Set.ofPred (fun z : X => z ≠ x))
    hU hPuncture hcover

private def m792OverlapE
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e f : OpenPartialHomeomorph X Y) :
    ContinuousMap ↥(e.source ∩ f.source) ↥e.source :=
  ⟨fun z => ⟨z.val, z.property.1⟩,
    continuous_subtype_val.subtype_mk
      (fun z : ↥(e.source ∩ f.source) => z.property.1)⟩

private def m792OverlapF
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e f : OpenPartialHomeomorph X Y) :
    ContinuousMap ↥(e.source ∩ f.source) ↥f.source :=
  ⟨fun z => ⟨z.val, z.property.2⟩,
    continuous_subtype_val.subtype_mk
      (fun z : ↥(e.source ∩ f.source) => z.property.2)⟩

private def m792OverlapG
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e f : OpenPartialHomeomorph X Y) :
    ContinuousMap ↥(e.source ∩ f.source) ↥(e.symm.trans f).source := by
  let k : ContinuousMap ↥(e.source ∩ f.source) Y :=
    ⟨fun z => (e.toHomeomorphSourceTarget (m792OverlapE e f z)).val,
      continuous_subtype_val.comp
        (e.toHomeomorphSourceTarget.continuous.comp (m792OverlapE e f).continuous_toFun)⟩
  have hk : ∀ z : ↥(e.source ∩ f.source), k z ∈ (e.symm.trans f).source := by
    intro z
    change e z.val ∈ e.target ∧ e.symm (e z.val) ∈ f.source
    exact ⟨e.map_source z.property.1,
      by simpa only [e.left_inv z.property.1] using z.property.2⟩
  exact ⟨fun z => ⟨k z, hk z⟩, k.continuous_toFun.subtype_mk hk⟩

private theorem m792OverlapImageNe
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e f : OpenPartialHomeomorph X Y) (x : X) (hxE : x ∈ e.source)
    (z : ↥(e.source ∩ f.source)) (hz : z.val ≠ x) : e z.val ≠ e x := by
  intro heq
  apply hz
  calc
    z.val = e.symm (e z.val) := (e.left_inv z.property.1).symm
    _ = e.symm (e x) := congrArg e.symm heq
    _ = x := e.left_inv hxE

/-- All packets here have the full e/f/g source; the overlap is only the test
pair used to compare them. No coherence or homology equality is a premise. -/
private theorem m792Coherence
    (X : Type u) [TopologicalSpace X] [T2Space X]
    (e f : OpenPartialHomeomorph X CoordinateSpace.{u}) (x : X)
    (hxE : x ∈ e.source) (hxF : x ∈ f.source)
    (de : PointChartPacket X e x (e x))
    (df : PointChartPacket X f x (f x))
    (dg : PointChartPacket CoordinateSpace.{u} (e.symm.trans f) (e x) (f x)) :
    de.chi.hom ≫ dg.chi.hom = df.chi.hom := by
  let U : Set X := e.source ∩ f.source
  let g := e.symm.trans f
  let PU := LocalPair X U x
  let PE := LocalPair X e.source x
  let PF := LocalPair X f.source x
  let PG := LocalPair CoordinateSpace.{u} g.source (e x)
  let VE := LocalPair CoordinateSpace.{u} e.target (e x)
  let VF := LocalPair CoordinateSpace.{u} f.target (f x)
  let VG := LocalPair CoordinateSpace.{u} g.target (f x)
  let PX := PointPair X x
  let PYe := PointPair CoordinateSpace.{u} (e x)
  let PYf := PointPair CoordinateSpace.{u} (f x)
  obtain ⟨I, hI, hI3⟩ := m792OpenToPoint X U (e.open_source.inter f.open_source) x ⟨hxE, hxF⟩
  have hMapsE : Set.MapsTo (m792OverlapE e f)
      (Set.ofPred (fun z : ↥U => z.val ≠ x))
      (Set.ofPred (fun z : ↥e.source => z.val ≠ x)) := by
    intro z hz
    exact hz
  have hMapsF : Set.MapsTo (m792OverlapF e f)
      (Set.ofPred (fun z : ↥U => z.val ≠ x))
      (Set.ofPred (fun z : ↥f.source => z.val ≠ x)) := by
    intro z hz
    exact hz
  have hMapsG : Set.MapsTo (m792OverlapG e f)
      (Set.ofPred (fun z : ↥U => z.val ≠ x))
      (Set.ofPred (fun z : ↥g.source => z.val ≠ e x)) := by
    intro z hz
    exact m792OverlapImageNe e f x hxE z hz
  let Je : Q PU ⟶ Q PE := m792Induced ↥U ↥e.source
    (Set.ofPred (fun z : ↥U => z.val ≠ x))
    (Set.ofPred (fun z : ↥e.source => z.val ≠ x)) (m792OverlapE e f) hMapsE
  let Jf : Q PU ⟶ Q PF := m792Induced ↥U ↥f.source
    (Set.ofPred (fun z : ↥U => z.val ≠ x))
    (Set.ofPred (fun z : ↥f.source => z.val ≠ x)) (m792OverlapF e f) hMapsF
  let Jg : Q PU ⟶ Q PG := m792Induced ↥U ↥g.source
    (Set.ofPred (fun z : ↥U => z.val ≠ x))
    (Set.ofPred (fun z : ↥g.source => z.val ≠ e x)) (m792OverlapG e f) hMapsG
  let a := Chains.{u}.map (TopCat.ofHom (m792OverlapE e f))
  let b := Chains.{u}.map (TopCat.ofHom (m792OverlapF e f))
  let c := Chains.{u}.map (TopCat.ofHom (m792OverlapG e f))
  let iU := Chains.{u}.map (Inclusion X U)
  let iE := Chains.{u}.map (Inclusion X e.source)
  let iF := Chains.{u}.map (Inclusion X f.source)
  let iG := Chains.{u}.map (Inclusion CoordinateSpace.{u} g.source)
  let tE := Chains.{u}.map (ChartMap e)
  let tF := Chains.{u}.map (ChartMap f)
  let tG := Chains.{u}.map (ChartMap g)
  let vE := Chains.{u}.map (Inclusion CoordinateSpace.{u} e.target)
  let vF := Chains.{u}.map (Inclusion CoordinateSpace.{u} f.target)
  let vG := Chains.{u}.map (Inclusion CoordinateSpace.{u} g.target)
  have hJe : Pi PU ≫ Je = a ≫ Pi PE := m792Induced_pi ↥U ↥e.source
    (Set.ofPred (fun z : ↥U => z.val ≠ x))
    (Set.ofPred (fun z : ↥e.source => z.val ≠ x)) (m792OverlapE e f) hMapsE
  have hJf : Pi PU ≫ Jf = b ≫ Pi PF := m792Induced_pi ↥U ↥f.source
    (Set.ofPred (fun z : ↥U => z.val ≠ x))
    (Set.ofPred (fun z : ↥f.source => z.val ≠ x)) (m792OverlapF e f) hMapsF
  have hJg : Pi PU ≫ Jg = c ≫ Pi PG := m792Induced_pi ↥U ↥g.source
    (Set.ofPred (fun z : ↥U => z.val ≠ x))
    (Set.ofPred (fun z : ↥g.source => z.val ≠ e x)) (m792OverlapG e f) hMapsG
  have haI : a ≫ iE = iU := by
    have hTop : TopCat.ofHom (m792OverlapE e f) ≫ Inclusion X e.source = Inclusion X U := by
      apply CategoryTheory.ConcreteCategory.ext_apply
      intro z
      rfl
    dsimp only [a, iE, iU]
    simpa only [← Functor.map_comp] using congrArg (fun k => Chains.{u}.map k) hTop
  have hbI : b ≫ iF = iU := by
    have hTop : TopCat.ofHom (m792OverlapF e f) ≫ Inclusion X f.source = Inclusion X U := by
      apply CategoryTheory.ConcreteCategory.ext_apply
      intro z
      rfl
    dsimp only [b, iF, iU]
    simpa only [← Functor.map_comp] using congrArg (fun k => Chains.{u}.map k) hTop
  have haEg : a ≫ tE ≫ vE = c ≫ iG := by
    have hTop : TopCat.ofHom (m792OverlapE e f) ≫ ChartMap e ≫
        Inclusion CoordinateSpace.{u} e.target =
        TopCat.ofHom (m792OverlapG e f) ≫ Inclusion CoordinateSpace.{u} g.source := by
      apply CategoryTheory.ConcreteCategory.ext_apply
      intro z
      rfl
    dsimp only [a, tE, vE, c, iG]
    simpa only [← Functor.map_comp] using congrArg (fun k => Chains.{u}.map k) hTop
  have hcGf : c ≫ tG ≫ vG = b ≫ tF ≫ vF := by
    have hTop : TopCat.ofHom (m792OverlapG e f) ≫ ChartMap g ≫
        Inclusion CoordinateSpace.{u} g.target =
        TopCat.ofHom (m792OverlapF e f) ≫ ChartMap f ≫ Inclusion CoordinateSpace.{u} f.target := by
      apply CategoryTheory.ConcreteCategory.ext_apply
      intro z
      change f (e.symm (e z.val)) = f z.val
      rw [e.left_inv z.property.1]
    dsimp only [c, tG, vG, b, tF, vF]
    simpa only [← Functor.map_comp] using congrArg (fun k => Chains.{u}.map k) hTop
  have hE : Je ≫ de.FX = I := by
    apply m792PiExt PU
    calc
      Pi PU ≫ (Je ≫ de.FX) = (a ≫ iE) ≫ Pi PX :=
        m792Composite_pi PU PE PX a iE Je de.FX hJe de.normalizeX
      _ = iU ≫ Pi PX := by rw [haI]
      _ = Pi PU ≫ I := hI.symm
  have hF : Jf ≫ df.FX = I := by
    apply m792PiExt PU
    calc
      Pi PU ≫ (Jf ≫ df.FX) = (b ≫ iF) ≫ Pi PX :=
        m792Composite_pi PU PF PX b iF Jf df.FX hJf df.normalizeX
      _ = iU ≫ Pi PX := by rw [hbI]
      _ = Pi PU ≫ I := hI.symm
  have hEg : Je ≫ de.Phi.hom ≫ de.FY = Jg ≫ dg.FX := by
    apply m792PiExt PU
    calc
      Pi PU ≫ (Je ≫ de.Phi.hom ≫ de.FY) = (a ≫ tE ≫ vE) ≫ Pi PYe :=
        m792Triple_pi PU PE VE PYe a tE vE Je de.Phi.hom de.FY
          hJe de.normalizePhi de.normalizeY
      _ = (c ≫ iG) ≫ Pi PYe := by rw [haEg]
      _ = Pi PU ≫ (Jg ≫ dg.FX) :=
        (m792Composite_pi PU PG PYe c iG Jg dg.FX hJg dg.normalizeX).symm
  have hGf : Jg ≫ dg.Phi.hom ≫ dg.FY = Jf ≫ df.Phi.hom ≫ df.FY := by
    apply m792PiExt PU
    calc
      Pi PU ≫ (Jg ≫ dg.Phi.hom ≫ dg.FY) = (c ≫ tG ≫ vG) ≫ Pi PYf :=
        m792Triple_pi PU PG VG PYf c tG vG Jg dg.Phi.hom dg.FY
          hJg dg.normalizePhi dg.normalizeY
      _ = (b ≫ tF ≫ vF) ≫ Pi PYf := by rw [hcGf]
      _ = Pi PU ≫ (Jf ≫ df.Phi.hom ≫ df.FY) :=
        (m792Triple_pi PU PF VF PYf b tF vF Jf df.Phi.hom df.FY
          hJf df.normalizePhi df.normalizeY).symm
  have hE3 : HomologicalComplex.homologyMap Je 3 ≫
      HomologicalComplex.homologyMap de.FX 3 = HomologicalComplex.homologyMap I 3 := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun k : Q PU ⟶ Q PX => HomologicalComplex.homologyMap k 3) hE
  have hF3 : HomologicalComplex.homologyMap Jf 3 ≫
      HomologicalComplex.homologyMap df.FX 3 = HomologicalComplex.homologyMap I 3 := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun k : Q PU ⟶ Q PX => HomologicalComplex.homologyMap k 3) hF
  have hEg3 : HomologicalComplex.homologyMap Je 3 ≫
      HomologicalComplex.homologyMap de.Phi.hom 3 ≫ HomologicalComplex.homologyMap de.FY 3 =
      HomologicalComplex.homologyMap Jg 3 ≫ HomologicalComplex.homologyMap dg.FX 3 := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun k : Q PU ⟶ Q PYe => HomologicalComplex.homologyMap k 3) hEg
  have hGf3 : HomologicalComplex.homologyMap Jg 3 ≫
      HomologicalComplex.homologyMap dg.Phi.hom 3 ≫ HomologicalComplex.homologyMap dg.FY 3 =
      HomologicalComplex.homologyMap Jf 3 ≫ HomologicalComplex.homologyMap df.Phi.hom 3 ≫
        HomologicalComplex.homologyMap df.FY 3 := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun k : Q PU ⟶ Q PYf => HomologicalComplex.homologyMap k 3) hGf
  haveI : IsIso (HomologicalComplex.homologyMap I 3) := hI3
  apply (cancel_epi (HomologicalComplex.homologyMap I 3)).1
  calc
    HomologicalComplex.homologyMap I 3 ≫ (de.chi.hom ≫ dg.chi.hom) =
        (HomologicalComplex.homologyMap Je 3 ≫
          (HomologicalComplex.homologyMap de.FX 3 ≫ de.chi.hom)) ≫ dg.chi.hom := by
      rw [← hE3]
      simp only [Category.assoc]
    _ = (HomologicalComplex.homologyMap Je 3 ≫
          (HomologicalComplex.homologyMap de.Phi.hom 3 ≫
            HomologicalComplex.homologyMap de.FY 3)) ≫ dg.chi.hom := by
      rw [de.triangle]
    _ = (HomologicalComplex.homologyMap Jg 3 ≫
          HomologicalComplex.homologyMap dg.FX 3) ≫ dg.chi.hom := by rw [hEg3]
    _ = HomologicalComplex.homologyMap Jg 3 ≫
          (HomologicalComplex.homologyMap dg.FX 3 ≫ dg.chi.hom) := Category.assoc _ _ _
    _ = HomologicalComplex.homologyMap Jg 3 ≫
          (HomologicalComplex.homologyMap dg.Phi.hom 3 ≫
            HomologicalComplex.homologyMap dg.FY 3) := by rw [dg.triangle]
    _ = HomologicalComplex.homologyMap Jf 3 ≫
          (HomologicalComplex.homologyMap df.Phi.hom 3 ≫
            HomologicalComplex.homologyMap df.FY 3) := hGf3
    _ = HomologicalComplex.homologyMap Jf 3 ≫
          (HomologicalComplex.homologyMap df.FX 3 ≫ df.chi.hom) := by rw [← df.triangle]
    _ = (HomologicalComplex.homologyMap Jf 3 ≫
          HomologicalComplex.homologyMap df.FX 3) ≫ df.chi.hom := (Category.assoc _ _ _).symm
    _ = HomologicalComplex.homologyMap I 3 ≫ df.chi.hom := by rw [hF3]

/-- Actual two-chart point-H3 coherence, with the actual coordinate transition.
The existence clause is supplied by M760 on each full chart. The universal clause
allows the SAME normalized transition packet from a later M781 positive-C1
family to be consumed, with no new origin generator or translation field choice. -/
theorem actual_chart_point_transition_coherence :
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X]
    (e f : OpenPartialHomeomorph X CoordinateSpace.{u}) (x : X),
    x ∈ e.source → x ∈ f.source →
    ∃ (de : PointChartPacket X e x (e x))
      (df : PointChartPacket X f x (f x))
      (dg : PointChartPacket CoordinateSpace.{u} (e.symm.trans f) (e x) (f x)),
      de.chi.hom ≫ dg.chi.hom = df.chi.hom ∧
      ∀ (de' : PointChartPacket X e x (e x))
        (df' : PointChartPacket X f x (f x))
        (dg' : PointChartPacket CoordinateSpace.{u} (e.symm.trans f) (e x) (f x)),
        de'.chi.hom ≫ dg'.chi.hom = df'.chi.hom := by
  classical
  intro X instTop instT2 e f x hxE hxF
  let de := Classical.choice (m792SingletonPacket X e x hxE)
  let df := Classical.choice (m792SingletonPacket X f x hxF)
  let dg := Classical.choice (m792TransitionPacket X e f x hxE hxF)
  refine ⟨de, df, dg, m792Coherence X e f x hxE hxF de df dg, ?_⟩
  intro de' df' dg'
  exact m792Coherence X e f x hxE hxF de' df' dg'

end KnotHolonomy.ProofExecution20261021.Task0304ActualChartPointTransitionCoherence
