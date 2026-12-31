import KnotHolonomy.ProofExecution20261021.Task0304ActualChartCompactSupportTransport

/-! M770 SOURCE ONLY. Uses only the M760R1 public normalized packet interface.
One canonical restriction family precedes charts/supports/classes. The actual
quotient projections force naturality of every selected normalized chi family.
No W0 eta/xi, orientation normalization, or kernel acceptance is claimed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair

namespace M770CanonicalRestrictionFragment

private def m770SubsetMap
    (X : Type u) [TopologicalSpace X] (A B : Set X) (hAB : A ⊆ B) :
    TopCat.of ↥A ⟶ TopCat.of ↥B :=
  TopCat.ofHom
    ⟨fun a : ↥A => (⟨a.1, hAB a.2⟩ : ↥B),
      continuous_subtype_val.subtype_mk (fun a : ↥A => hAB a.2)⟩

private theorem m770SubsetMap_comp_inclusion
    (X : Type u) [TopologicalSpace X] (A B : Set X) (hAB : A ⊆ B) :
    m770SubsetMap X A B hAB ≫ actualSubsetInclusion X B =
      actualSubsetInclusion X A := by
  ext a
  rfl

private def m770PairMap
    (X : Type u) [TopologicalSpace X] (A B : Set X) (hAB : A ⊆ B) :
    actualSingularPair X A ⟶ actualSingularPair X B :=
  SSetPair.homMk
    (TopCat.toSSet.map (m770SubsetMap X A B hAB))
    (𝟙 (TopCat.toSSet.obj (TopCat.of X))) (by
      change
        TopCat.toSSet.map (m770SubsetMap X A B hAB) ≫
            TopCat.toSSet.map (actualSubsetInclusion X B) =
          TopCat.toSSet.map (actualSubsetInclusion X A) ≫
            𝟙 (TopCat.toSSet.obj (TopCat.of X))
      simp only [← Functor.map_comp, m770SubsetMap_comp_inclusion,
        Category.comp_id])

private abbrev m770PairRestriction
    (X : Type u) [TopologicalSpace X] (A B : Set X) (hAB : A ⊆ B)
    (R : ModuleCat.{u} ℚ) :
    (actualSingularPair X A).chainComplex R ⟶
      (actualSingularPair X B).chainComplex R :=
  SSetPair.chainComplexMap (m770PairMap X A B hAB) R

private theorem m770PairRestriction_projection
    (X : Type u) [TopologicalSpace X] (A B : Set X) (hAB : A ⊆ B)
    (R : ModuleCat.{u} ℚ) :
    (actualSingularPair X A).chainComplexπ R ≫ m770PairRestriction X A B hAB R =
      (actualSingularPair X B).chainComplexπ R := by
  let f := m770PairMap X A B hAB
  have hn :=
    ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℚ)).app R).naturality f
  change SSet.chainComplexMap f.right R ≫
      (actualSingularPair X B).chainComplexπ R =
    (actualSingularPair X A).chainComplexπ R ≫
      SSetPair.chainComplexMap f R at hn
  have hr : SSet.chainComplexMap f.right R = 𝟙 _ := by
    change ((SSet.chainComplexFunctor (ModuleCat.{u} ℚ)).obj R).map (𝟙 _) = _
    exact CategoryTheory.Functor.map_id _ _
  rw [hr, Category.id_comp] at hn
  exact hn.symm

/-- For support sets A subset B, restriction goes from the quotient by B-complement
into the quotient by A-complement, using the literal inclusion B-complement ->
A-complement and the identity on the common ambient space. -/
private abbrev m770SupportRestriction
    (X : Type u) [TopologicalSpace X] (A B : Set X) (hAB : A ⊆ B)
    (R : ModuleCat.{u} ℚ) :
    (actualSingularPair X Bᶜ).chainComplex R ⟶
      (actualSingularPair X Aᶜ).chainComplex R :=
  m770PairRestriction X Bᶜ Aᶜ (Set.compl_subset_compl.mpr hAB) R

private theorem m770SupportRestriction_projection
    (X : Type u) [TopologicalSpace X] (A B : Set X) (hAB : A ⊆ B)
    (R : ModuleCat.{u} ℚ) :
    (actualSingularPair X Bᶜ).chainComplexπ R ≫
        m770SupportRestriction X A B hAB R =
      (actualSingularPair X Aᶜ).chainComplexπ R :=
  m770PairRestriction_projection X Bᶜ Aᶜ (Set.compl_subset_compl.mpr hAB) R

/-- The maps FXB and FXA are actual chain maps. Their two pi-normalizations use
one fixed ambient continuous map f. Epi uniqueness of the actual local quotient
projection then proves the canonical restriction square. -/
private theorem m770NormalizedRestrictionSquare
    (L G : Type u) [TopologicalSpace L] [TopologicalSpace G]
    (R : ModuleCat.{u} ℚ) (f : ContinuousMap L G)
    (LB LA : Set L) (GB GA : Set G) (hL : LB ⊆ LA) (hG : GB ⊆ GA)
    (FXB : (actualSingularPair L LB).chainComplex R ⟶
      (actualSingularPair G GB).chainComplex R)
    (FXA : (actualSingularPair L LA).chainComplex R ⟶
      (actualSingularPair G GA).chainComplex R)
    (hB : (actualSingularPair L LB).chainComplexπ R ≫ FXB =
      ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R).map (TopCat.ofHom f) ≫
        (actualSingularPair G GB).chainComplexπ R)
    (hA : (actualSingularPair L LA).chainComplexπ R ≫ FXA =
      ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R).map (TopCat.ofHom f) ≫
        (actualSingularPair G GA).chainComplexπ R) :
    FXB ≫ m770PairRestriction G GB GA hG R =
      m770PairRestriction L LB LA hL R ≫ FXA := by
  let cMap :=
    ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R).map (TopCat.ofHom f)
  apply (cancel_epi ((actualSingularPair L LB).chainComplexπ R)).1
  calc
    (actualSingularPair L LB).chainComplexπ R ≫
        (FXB ≫ m770PairRestriction G GB GA hG R) =
      ((actualSingularPair L LB).chainComplexπ R ≫ FXB) ≫
        m770PairRestriction G GB GA hG R := (Category.assoc _ _ _).symm
    _ = (cMap ≫ (actualSingularPair G GB).chainComplexπ R) ≫
        m770PairRestriction G GB GA hG R := by rw [hB]
    _ = cMap ≫ (actualSingularPair G GA).chainComplexπ R := by
      rw [Category.assoc, m770PairRestriction_projection]
    _ = (actualSingularPair L LA).chainComplexπ R ≫ FXA := hA.symm
    _ = ((actualSingularPair L LB).chainComplexπ R ≫
        m770PairRestriction L LB LA hL R) ≫ FXA := by
      rw [m770PairRestriction_projection]
    _ = (actualSingularPair L LB).chainComplexπ R ≫
        (m770PairRestriction L LB LA hL R ≫ FXA) := Category.assoc _ _ _

end M770CanonicalRestrictionFragment

namespace M770NaturalityAlgebraFragment

universe v

private theorem m770_naturality_of_local_triangles
    {C : Type u} [Category.{v} C]
    (LXB LXA LYB LYA XB XA YB YA : C)
    (FXB : LXB ⟶ XB) (FXA : LXA ⟶ XA)
    (FYB : LYB ⟶ YB) (FYA : LYA ⟶ YA)
    (PhiB : LXB ⟶ LYB) (PhiA : LXA ⟶ LYA)
    (localresX : LXB ⟶ LXA) (localresY : LYB ⟶ LYA)
    (resX : XB ⟶ XA) (resY : YB ⟶ YA)
    (chiB : XB ⟶ YB) (chiA : XA ⟶ YA)
    (hFX : FXB ≫ resX = localresX ≫ FXA)
    (hFY : FYB ≫ resY = localresY ≫ FYA)
    (hPhi : PhiB ≫ localresY = localresX ≫ PhiA)
    (hTriangleB : FXB ≫ chiB = PhiB ≫ FYB)
    (hTriangleA : FXA ≫ chiA = PhiA ≫ FYA)
    [Epi FXB] :
    chiB ≫ resY = resX ≫ chiA := by
  apply (cancel_epi FXB).1
  calc
    FXB ≫ (chiB ≫ resY) = (FXB ≫ chiB) ≫ resY :=
      (Category.assoc FXB chiB resY).symm
    _ = (PhiB ≫ FYB) ≫ resY :=
      congrArg (fun f => f ≫ resY) hTriangleB
    _ = PhiB ≫ (FYB ≫ resY) :=
      Category.assoc PhiB FYB resY
    _ = PhiB ≫ (localresY ≫ FYA) :=
      congrArg (fun f => PhiB ≫ f) hFY
    _ = (PhiB ≫ localresY) ≫ FYA :=
      (Category.assoc PhiB localresY FYA).symm
    _ = (localresX ≫ PhiA) ≫ FYA :=
      congrArg (fun f => f ≫ FYA) hPhi
    _ = localresX ≫ (PhiA ≫ FYA) :=
      Category.assoc localresX PhiA FYA
    _ = localresX ≫ (FXA ≫ chiA) :=
      congrArg (fun f => localresX ≫ f) hTriangleA.symm
    _ = (localresX ≫ FXA) ≫ chiA :=
      (Category.assoc localresX FXA chiA).symm
    _ = (FXB ≫ resX) ≫ chiA :=
      congrArg (fun f => f ≫ chiA) hFX.symm
    _ = FXB ≫ (resX ≫ chiA) :=
      Category.assoc FXB resX chiA

end M770NaturalityAlgebraFragment


namespace M770ActualChartNaturality

open M770CanonicalRestrictionFragment M770NaturalityAlgebraFragment

private abbrev LiftedSpace : Type u := ULift.{u} (EuclideanSpace ℝ (Fin 3))
private abbrev Coeff : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev Chains : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj Coeff.{u}
private abbrev SupportPair (X : Type u) [TopologicalSpace X] (S : Set X) : SSetPair.{u} :=
  actualSingularPair X Sᶜ

private def ChartImage {X : Type u} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X LiftedSpace.{u}) (S : Set X) : Set LiftedSpace.{u} :=
  (fun x : ↥e.source => (e.toHomeomorphSourceTarget x).val) ''
    Set.ofPred (fun x : ↥e.source => x.val ∈ S)

private abbrev SourceComplement {X : Type u} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X LiftedSpace.{u}) (S : Set X) : Set ↥e.source :=
  Set.ofPred (fun x : ↥e.source => x.val ∉ S)
private abbrev TargetComplement {X : Type u} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X LiftedSpace.{u}) (S : Set X) : Set ↥e.target :=
  Set.ofPred (fun y : ↥e.target => y.val ∉ ChartImage e S)
private abbrev SourcePair {X : Type u} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X LiftedSpace.{u}) (S : Set X) : SSetPair.{u} :=
  actualSingularPair ↥e.source (SourceComplement e S)
private abbrev TargetPair {X : Type u} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X LiftedSpace.{u}) (S : Set X) : SSetPair.{u} :=
  actualSingularPair ↥e.target (TargetComplement e S)

private def SourceInclusion {X : Type u} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X LiftedSpace.{u}) : TopCat.of ↥e.source ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
private def TargetInclusion {X : Type u} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X LiftedSpace.{u}) :
    TopCat.of ↥e.target ⟶ TopCat.of LiftedSpace.{u} :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
private def ActualChartMap {X : Type u} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X LiftedSpace.{u}) :
    TopCat.of ↥e.source ⟶ TopCat.of ↥e.target :=
  TopCat.ofHom ⟨e.toHomeomorphSourceTarget,e.toHomeomorphSourceTarget.continuous⟩

/-- All DATA are the actual maps and normalized chi selected from M760R1.
The complete record type is internal; none of its fields is a public input. -/
private structure ChartPacket (X : Type u) [TopologicalSpace X]
    (e : OpenPartialHomeomorph X LiftedSpace.{u}) (S : Set X) where
  FX : (SourcePair e S).chainComplex Coeff.{u} ⟶ (SupportPair X S).chainComplex Coeff.{u}
  FY : (TargetPair e S).chainComplex Coeff.{u} ⟶
    (SupportPair LiftedSpace.{u} (ChartImage e S)).chainComplex Coeff.{u}
  Phi : (SourcePair e S).chainComplex Coeff.{u} ≅ (TargetPair e S).chainComplex Coeff.{u}
  chi : ((SupportPair X S).chainComplex Coeff.{u}).homology 3 ≅
    ((SupportPair LiftedSpace.{u} (ChartImage e S)).chainComplex Coeff.{u}).homology 3
  image_eq : ChartImage e S = e '' S
  image_compact : IsCompact (ChartImage e S)
  image_subset : ChartImage e S ⊆ e.target
  normalizeX : (SourcePair e S).chainComplexπ Coeff.{u} ≫ FX =
    Chains.{u}.map (SourceInclusion e) ≫ (SupportPair X S).chainComplexπ Coeff.{u}
  normalizeY : (TargetPair e S).chainComplexπ Coeff.{u} ≫ FY =
    Chains.{u}.map (TargetInclusion e) ≫
      (SupportPair LiftedSpace.{u} (ChartImage e S)).chainComplexπ Coeff.{u}
  normalizePhi : (SourcePair e S).chainComplexπ Coeff.{u} ≫ Phi.hom =
    Chains.{u}.map (ActualChartMap e) ≫ (TargetPair e S).chainComplexπ Coeff.{u}
  isoX : IsIso (HomologicalComplex.homologyMap FX 3)
  isoY : IsIso (HomologicalComplex.homologyMap FY 3)
  triangle : HomologicalComplex.homologyMap FX 3 ≫ chi.hom =
    HomologicalComplex.homologyMap Phi.hom 3 ≫ HomologicalComplex.homologyMap FY 3

private noncomputable def actualChartPacket
    (X : Type u) [TopologicalSpace X] [T2Space X]
    (e : OpenPartialHomeomorph X LiftedSpace.{u}) (S : Set X)
    (hS : IsCompact S) (hSU : S ⊆ e.source) : ChartPacket X e S :=
  Classical.choice (by
    obtain ⟨hImage,hCompact,hSubset,FX,FY,Phi,hFX,hFY,hPhi,hIsoX,hIsoY,
      chi,hTriangle,_hLocalH4⟩ :=
      KnotHolonomy.ProofExecution20261021.Task0304ActualChartCompactSupportTransport.actual_chart_compact_support_transport
        X e S hS hSU
    exact ⟨{
      FX := FX
      FY := FY
      Phi := Phi
      chi := chi
      image_eq := hImage
      image_compact := hCompact
      image_subset := hSubset
      normalizeX := hFX
      normalizeY := hFY
      normalizePhi := hPhi
      isoX := hIsoX
      isoY := hIsoY
      triangle := hTriangle }⟩)

private theorem chartImage_mono
    {X : Type u} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X LiftedSpace.{u}) (A B : Set X) (hAB : A ⊆ B) :
    ChartImage e A ⊆ ChartImage e B := by
  rintro y ⟨x,hx,rfl⟩
  exact ⟨x,hAB hx,rfl⟩

/-- The quotient-normalized DATA, not an arbitrary chosen homology iso, determine
all restriction squares. Compactness is used by actualChartPacket, not here. -/
private theorem actual_chart_packet_naturality
    (X : Type u) [TopologicalSpace X]
    (e : OpenPartialHomeomorph X LiftedSpace.{u}) (A B : Set X) (hAB : A ⊆ B)
    (dA : ChartPacket X e A) (dB : ChartPacket X e B) :
    dB.chi.hom ≫ HomologicalComplex.homologyMap
        (m770SupportRestriction LiftedSpace.{u} (ChartImage e A) (ChartImage e B)
          (chartImage_mono e A B hAB) Coeff.{u}) 3 =
      HomologicalComplex.homologyMap (m770SupportRestriction X A B hAB Coeff.{u}) 3 ≫
        dA.chi.hom := by
  have hL : SourceComplement e B ⊆ SourceComplement e A := by
    intro x hx hxa
    exact hx (hAB hxa)
  have hJ : ChartImage e A ⊆ ChartImage e B := chartImage_mono e A B hAB
  have hV : TargetComplement e B ⊆ TargetComplement e A := by
    intro y hy hya
    exact hy (hJ hya)
  let rU := m770PairRestriction ↥e.source
    (SourceComplement e B) (SourceComplement e A) hL Coeff.{u}
  let rV := m770PairRestriction ↥e.target
    (TargetComplement e B) (TargetComplement e A) hV Coeff.{u}
  let rX := m770SupportRestriction X A B hAB Coeff.{u}
  let rY := m770SupportRestriction LiftedSpace.{u}
    (ChartImage e A) (ChartImage e B) hJ Coeff.{u}
  have hFX : dB.FX ≫ rX = rU ≫ dA.FX :=
    m770NormalizedRestrictionSquare ↥e.source X Coeff.{u}
      ⟨Subtype.val,continuous_subtype_val⟩
      (SourceComplement e B) (SourceComplement e A) Bᶜ Aᶜ hL
      (Set.compl_subset_compl.mpr hAB) dB.FX dA.FX dB.normalizeX dA.normalizeX
  have hFY : dB.FY ≫ rY = rV ≫ dA.FY :=
    m770NormalizedRestrictionSquare ↥e.target LiftedSpace.{u} Coeff.{u}
      ⟨Subtype.val,continuous_subtype_val⟩
      (TargetComplement e B) (TargetComplement e A)
      (ChartImage e B)ᶜ (ChartImage e A)ᶜ hV
      (Set.compl_subset_compl.mpr hJ) dB.FY dA.FY dB.normalizeY dA.normalizeY
  have hPhi : dB.Phi.hom ≫ rV = rU ≫ dA.Phi.hom :=
    m770NormalizedRestrictionSquare ↥e.source ↥e.target Coeff.{u}
      ⟨e.toHomeomorphSourceTarget,e.toHomeomorphSourceTarget.continuous⟩
      (SourceComplement e B) (SourceComplement e A)
      (TargetComplement e B) (TargetComplement e A) hL hV
      dB.Phi.hom dA.Phi.hom dB.normalizePhi dA.normalizePhi
  have hFX3 : HomologicalComplex.homologyMap dB.FX 3 ≫
        HomologicalComplex.homologyMap rX 3 =
      HomologicalComplex.homologyMap rU 3 ≫ HomologicalComplex.homologyMap dA.FX 3 := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun f : (SourcePair e B).chainComplex Coeff.{u} ⟶
        (SupportPair X A).chainComplex Coeff.{u} => HomologicalComplex.homologyMap f 3) hFX
  have hFY3 : HomologicalComplex.homologyMap dB.FY 3 ≫
        HomologicalComplex.homologyMap rY 3 =
      HomologicalComplex.homologyMap rV 3 ≫ HomologicalComplex.homologyMap dA.FY 3 := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun f : (TargetPair e B).chainComplex Coeff.{u} ⟶
        (SupportPair LiftedSpace.{u} (ChartImage e A)).chainComplex Coeff.{u} =>
          HomologicalComplex.homologyMap f 3) hFY
  have hPhi3 : HomologicalComplex.homologyMap dB.Phi.hom 3 ≫
        HomologicalComplex.homologyMap rV 3 =
      HomologicalComplex.homologyMap rU 3 ≫ HomologicalComplex.homologyMap dA.Phi.hom 3 := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun f : (SourcePair e B).chainComplex Coeff.{u} ⟶
        (TargetPair e A).chainComplex Coeff.{u} => HomologicalComplex.homologyMap f 3) hPhi
  letI : IsIso (HomologicalComplex.homologyMap dB.FX 3) := dB.isoX
  exact m770_naturality_of_local_triangles
    _ _ _ _ _ _ _ _
    (HomologicalComplex.homologyMap dB.FX 3) (HomologicalComplex.homologyMap dA.FX 3)
    (HomologicalComplex.homologyMap dB.FY 3) (HomologicalComplex.homologyMap dA.FY 3)
    (HomologicalComplex.homologyMap dB.Phi.hom 3) (HomologicalComplex.homologyMap dA.Phi.hom 3)
    (HomologicalComplex.homologyMap rU 3) (HomologicalComplex.homologyMap rV 3)
    (HomologicalComplex.homologyMap rX 3) (HomologicalComplex.homologyMap rY 3)
    dB.chi.hom dA.chi.hom hFX3 hFY3 hPhi3 dB.triangle dA.triangle

end M770ActualChartNaturality


namespace KnotHolonomy.ProofExecution20261021.Task0304ActualChartSupportH3Naturality

open M770CanonicalRestrictionFragment M770ActualChartNaturality

theorem actual_chart_support_h3_naturality :
let E := EuclideanSpace ℝ (Fin 3)
let Y : Type u := ULift.{u} E
let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
∀ (X : Type u) [TopologicalSpace X] [T2Space X],
let PX : Set X → SSetPair.{u} := fun S =>
  KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair X (Sᶜ)
let PY : Set Y → SSetPair.{u} := fun S =>
  KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair Y (Sᶜ)
∃ (rX : ∀ (A B : Set X), A ⊆ B →
      ((PX B).chainComplex (C := ModuleCat.{u} ℚ) R ⟶
        (PX A).chainComplex (C := ModuleCat.{u} ℚ) R))
  (rY : ∀ (A B : Set Y), A ⊆ B →
      ((PY B).chainComplex (C := ModuleCat.{u} ℚ) R ⟶
        (PY A).chainComplex (C := ModuleCat.{u} ℚ) R)),
  (∀ (A B : Set X) (hAB : A ⊆ B),
    (PX B).chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ rX A B hAB =
      (PX A).chainComplexπ (C := ModuleCat.{u} ℚ) R) ∧
  (∀ (A B : Set Y) (hAB : A ⊆ B),
    (PY B).chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ rY A B hAB =
      (PY A).chainComplexπ (C := ModuleCat.{u} ℚ) R) ∧
  ∀ e : OpenPartialHomeomorph X Y,
    let U : Set X := e.source
    let V : Set Y := e.target
    let h : ↥U ≃ₜ ↥V := e.toHomeomorphSourceTarget
    let KS : Set X → Set ↥U := fun S => Set.ofPred (fun x : ↥U => x.val ∈ S)
    let J : Set X → Set Y := fun S => (fun x : ↥U => (h x).val) '' KS S
    let AU : Set X → Set ↥U := fun S => Set.ofPred (fun x : ↥U => x.val ∉ S)
    let AV : Set X → Set ↥V := fun S => Set.ofPred (fun y : ↥V => y.val ∉ J S)
    let PU : Set X → SSetPair.{u} := fun S =>
      KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair ↥U (AU S)
    let PV : Set X → SSetPair.{u} := fun S =>
      KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair ↥V (AV S)
    let iU : TopCat.of ↥U ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
    let iV : TopCat.of ↥V ⟶ TopCat.of Y := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
    let chart : TopCat.of ↥U ⟶ TopCat.of ↥V := TopCat.ofHom ⟨h,h.continuous⟩
    ∃ chi3 : ∀ (S : Set X), IsCompact S → S ⊆ U →
        (((PX S).chainComplex (C := ModuleCat.{u} ℚ) R).homology 3 ≅
          ((PY (J S)).chainComplex (C := ModuleCat.{u} ℚ) R).homology 3),
      (∀ (S : Set X) (hS : IsCompact S) (hSU : S ⊆ U),
        J S = e '' S ∧ IsCompact (J S) ∧ J S ⊆ V ∧
        ∃ (FX : (PU S).chainComplex (C := ModuleCat.{u} ℚ) R ⟶
              (PX S).chainComplex (C := ModuleCat.{u} ℚ) R)
          (FY : (PV S).chainComplex (C := ModuleCat.{u} ℚ) R ⟶
              (PY (J S)).chainComplex (C := ModuleCat.{u} ℚ) R)
          (Phi : (PU S).chainComplex (C := ModuleCat.{u} ℚ) R ≅
              (PV S).chainComplex (C := ModuleCat.{u} ℚ) R),
          (PU S).chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ FX =
            C.map iU ≫ (PX S).chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
          (PV S).chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ FY =
            C.map iV ≫ (PY (J S)).chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
          (PU S).chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ Phi.hom =
            C.map chart ≫ (PV S).chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
          IsIso (HomologicalComplex.homologyMap FX 3) ∧
          IsIso (HomologicalComplex.homologyMap FY 3) ∧
          HomologicalComplex.homologyMap FX 3 ≫ (chi3 S hS hSU).hom =
            HomologicalComplex.homologyMap Phi.hom 3 ≫ HomologicalComplex.homologyMap FY 3) ∧
      ∀ (A B : Set X) (hA : IsCompact A) (hB : IsCompact B)
        (hAU : A ⊆ U) (hBU : B ⊆ U) (hAB : A ⊆ B),
        (chi3 B hB hBU).hom ≫ HomologicalComplex.homologyMap
            (rY (J A) (J B) (by
              rintro y ⟨x,hx,rfl⟩
              exact ⟨x,hAB hx,rfl⟩)) 3 =
          HomologicalComplex.homologyMap (rX A B hAB) 3 ≫ (chi3 A hA hAU).hom
 := by
  classical
  dsimp only
  intro X instTop instT2
  let rX := fun (A B : Set X) (hAB : A ⊆ B) =>
    m770SupportRestriction X A B hAB Coeff.{u}
  let rY := fun (A B : Set LiftedSpace.{u}) (hAB : A ⊆ B) =>
    m770SupportRestriction LiftedSpace.{u} A B hAB Coeff.{u}
  refine ⟨rX,rY,?_,?_,?_⟩
  · intro A B hAB
    exact m770SupportRestriction_projection X A B hAB Coeff.{u}
  · intro A B hAB
    exact m770SupportRestriction_projection LiftedSpace.{u} A B hAB Coeff.{u}
  · intro e
    let packet := fun (S : Set X) (hS : IsCompact S) (hSU : S ⊆ e.source) =>
      actualChartPacket X e S hS hSU
    refine ⟨(fun S hS hSU => (packet S hS hSU).chi),?_,?_⟩
    · intro S hS hSU
      let d := packet S hS hSU
      exact ⟨d.image_eq,d.image_compact,d.image_subset,d.FX,d.FY,d.Phi,
        d.normalizeX,d.normalizeY,d.normalizePhi,d.isoX,d.isoY,d.triangle⟩
    · intro A B hA hB hAU hBU hAB
      exact actual_chart_packet_naturality X e A B hAB
        (packet A hA hAU) (packet B hB hBU)

end KnotHolonomy.ProofExecution20261021.Task0304ActualChartSupportH3Naturality
