import KnotHolonomy.Geometry.SurfaceGenus
import KnotHolonomy.Geometry.SurfaceMorseHandleAssembly
import Mathlib.Logic.Small.Basic
import Mathlib.Topology.Homeomorph.TransferInstance
import Mathlib.Topology.Separation.Basic
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

noncomputable section
open Set Function CategoryTheory AlgebraicTopology Convexity
open scoped Manifold ContDiff Topology ENat Simplicial
set_option autoImplicit false
set_option pp.universes true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u v
namespace KnotHolonomy.Geometry.SurfaceGenusUniverse
open SurfaceLocalGeometry SurfaceGenus SurfaceHomology SurfaceMorseHandleAssembly

-- Actual first prototype: T0+second-countable is enough for carrier smallness.
theorem carrierSmall (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] [T0Space X] : Small.{0} X := by
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis X
  let code : X → Set ℕ := fun x => {n | x ∈ b n}
  apply small_of_injective (f := code)
  intro x y h
  apply hb.eq_iff.mpr
  intro s hs
  obtain ⟨n, rfl⟩ := hs
  change n ∈ code x ↔ n ∈ code y
  rw [h]

-- The code above is only an injection; its Bool/Set-sequence topology is unused.
-- Shrink receives the topology induced by the actual equivalence back to X.
def smallHomeomorph (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] [T0Space X] :
    letI : Small.{0} X := carrierSmall X
    letI : TopologicalSpace (Shrink.{0} X) := (equivShrink X).symm.topologicalSpace
    X ≃ₜ Shrink.{0} X := by
  letI : Small.{0} X := carrierSmall X
  letI : TopologicalSpace (Shrink.{0} X) := (equivShrink X).symm.topologicalSpace
  exact (equivShrink X).symm.homeomorph.symm

-- Reuse the accepted whole native chart transport; no old proof body is copied.
def smallNativeDiffeomorph (S : CompactSurfaceCore.{u}) :
    letI : Small.{0} S.carrier := carrierSmall S.carrier
    letI : TopologicalSpace (Shrink.{0} S.carrier) :=
      (equivShrink S.carrier).symm.topologicalSpace
    let e := smallHomeomorph S.carrier
    letI : ChartedSpace HalfPlane (Shrink.{0} S.carrier) := e.chartedSpace
    S.carrier ≃ₘ⟮boundaryModel, boundaryModel⟯ Shrink.{0} S.carrier := by
  letI : Small.{0} S.carrier := carrierSmall S.carrier
  letI : TopologicalSpace (Shrink.{0} S.carrier) :=
    (equivShrink S.carrier).symm.topologicalSpace
  exact homeomorphNativeDiffeomorph (smallHomeomorph S.carrier)

-- An actual cross-universe linear equivalence transfers the existing genus predicate.
-- The unconditional actual H1 supplier below discharges this receiver.
theorem hasGenus_iff_crossUniverse {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : H1Q X ≃ₗ[ℚ] H1Q Y) (g : ℕ) :
    HasHomologicalGenus X g ↔ HasHomologicalGenus Y g := by
  constructor
  · rintro ⟨a⟩
    exact ⟨e.symm.trans a⟩
  · rintro ⟨a⟩
    exact ⟨e.trans a⟩

-- Equality of the full extended infima, including empty candidate families.
theorem candidateInf_eq (P Q : ℕ → Prop) (h : ∀ g, P g ↔ Q g) :
    (⨅ (g : ℕ) (_ : P g), (g : ℕ∞)) =
      (⨅ (g : ℕ) (_ : Q g), (g : ℕ∞)) := by
  apply le_antisymm
  · exact le_iInf fun g => le_iInf fun hq =>
      iInf_le_of_le g (iInf_le_of_le ((h g).mpr hq) le_rfl)
  · exact le_iInf fun g => le_iInf fun hp =>
      iInf_le_of_le g (iInf_le_of_le ((h g).mp hp) le_rfl)

-- Exact actual chain objects used by the constructed comparison below.
abbrev actualSingularComplex (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).obj
    (TopCat.of X)

abbrev liftedSmallComplex (X : Type) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ((ModuleCat.uliftFunctor.{u, 0} ℚ).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (actualSingularComplex X)

-- Output type for the genuine degreewise and differential comparison below.
abbrev smallChainComparisonType (X : Type) [TopologicalSpace X] :=
  actualSingularComplex (ULift.{u} X) ≅ liftedSmallComplex.{u} X


-- All topology/native/orientation output is computed from an arbitrary relabeling.
def relabelCore (S : CompactSurfaceCore.{u}) (Y : Type v)
    (e : S.carrier ≃ Y) : CompactSurfaceCore.{v} := by
  letI : TopologicalSpace Y := e.symm.topologicalSpace
  let h : S.carrier ≃ₜ Y := e.symm.homeomorph.symm
  letI : ChartedSpace HalfPlane Y := h.chartedSpace
  letI : IsManifold boundaryModel ∞ Y := homeomorphNative_isManifold h
  let d := homeomorphNativeDiffeomorph h
  exact { carrier := Y
          topology := inferInstance
          hausdorff := h.t2Space
          secondCountable := h.symm.secondCountableTopology
          compact := h.compactSpace
          connected := h.connectedSpace_iff.mp inferInstance
          chartedSpace := inferInstance
          manifold := inferInstance
          orientation := pushNativeOrientedAtlas d S.orientation }

def smallCore (S : CompactSurfaceCore.{u}) : CompactSurfaceCore.{0} := by
  letI : Small.{0} S.carrier := carrierSmall S.carrier
  exact relabelCore S (Shrink.{0} S.carrier) (equivShrink S.carrier)

-- Actual simplex index comparison across source universes; coefficient change is separate.
def singularSimplexEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (n : SimplexCategoryᵒᵖ) :
    (TopCat.toSSet.obj (TopCat.of X)).obj n ≃
      (TopCat.toSSet.obj (TopCat.of Y)).obj n :=
  (TopCat.toSSetObjEquiv (TopCat.of X) n).trans
    (((Homeomorph.refl (StdSimplex ℝ (Fin (n.unop.len + 1)))).continuousMapCongr e).trans
      (TopCat.toSSetObjEquiv (TopCat.of Y) n).symm)

example : (ModuleCat.uliftFunctor.{u, 0} ℚ).PreservesHomology := inferInstance

-- A genuine chain-level iso suffices for H1. This receiver is discharged
-- by the unconditional smallChainComparison construction below.
def h1ULiftOfActualChainComparison (X : Type) [TopologicalSpace X]
    (c : smallChainComparisonType.{u} X) : H1Q (ULift.{u} X) ≃ₗ[ℚ] H1Q X := by
  let F := ModuleCat.uliftFunctor.{u, 0} ℚ
  let h1 : H1Object (ULift.{u} X) ≅ (liftedSmallComplex.{u} X).homology 1 :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) 1).mapIso c
  let h2 : (liftedSmallComplex.{u} X).homology 1 ≅ F.obj (H1Object X) :=
    (actualSingularComplex X).sc 1 |>.mapHomologyIso F
  exact h1.toLinearEquiv.trans (h2.toLinearEquiv.trans ULift.moduleEquiv)


-- Actual coefficient isomorphism; the scalar ring stays Q throughout.
def rationalCoefficientLiftIso :
    rationalCoefficient.{u} ≅
      (ModuleCat.uliftFunctor.{u, 0} ℚ).obj rationalCoefficient.{0} :=
  (rationalCoefficientLinearEquiv.{u}.trans
    (rationalCoefficientLinearEquiv.{0}.symm.trans ULift.moduleEquiv.symm)).toModuleIso

-- Actual degreewise lift of a concrete coproduct, without assuming that
-- uliftFunctor preserves all large coproducts.
def finsuppUniverseLift (ι M : Type) [AddCommGroup M] [Module ℚ M] :
    ULift.{u} (ι →₀ M) ≃ₗ[ℚ] (ULift.{u} ι →₀ ULift.{u} M) :=
  ULift.moduleEquiv.trans
    ((Finsupp.domLCongr (Equiv.ulift.{u}.symm)).trans
      (Finsupp.mapRange.linearEquiv ULift.moduleEquiv.symm))


-- Same actual singular H1 of a large space and a genuinely homeomorphic small space.
-- The later unconditional factory supplies its computed chain comparison.
def h1SmallHomeomorphOfActualChainComparison {X : Type u} {Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (c : smallChainComparisonType.{u} Y) : H1Q X ≃ₗ[ℚ] H1Q Y := by
  let e' : X ≃ₜ ULift.{u} Y := e.trans Homeomorph.ulift.symm
  let h : H1Object X ≅ H1Object (ULift.{u} Y) :=
    H1Functor.mapIso (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of (ULift.{u} Y)) e')
  exact h.toLinearEquiv.trans (h1ULiftOfActualChainComparison Y c)


-- These identities keep every later witness on the same computed dictionaries.
def relabelDiffeomorph (S : CompactSurfaceCore.{u}) (Y : Type v)
    (e : S.carrier ≃ Y) :
    S.carrier ≃ₘ⟮boundaryModel, boundaryModel⟯ (relabelCore S Y e).carrier := by
  letI : TopologicalSpace Y := e.symm.topologicalSpace
  let h : S.carrier ≃ₜ Y := e.symm.homeomorph.symm
  letI : ChartedSpace HalfPlane Y := h.chartedSpace
  exact homeomorphNativeDiffeomorph h

@[simp] theorem relabelDiffeomorph_apply (S : CompactSurfaceCore.{u})
    (Y : Type v) (e : S.carrier ≃ Y) (x : S.carrier) :
    relabelDiffeomorph S Y e x = e x := rfl

@[simp] theorem relabelDiffeomorph_symm_apply (S : CompactSurfaceCore.{u})
    (Y : Type v) (e : S.carrier ≃ Y) (y : (relabelCore S Y e).carrier) :
    (relabelDiffeomorph S Y e).symm y = e.symm y := rfl

theorem relabelCore_orientation (S : CompactSurfaceCore.{u}) (Y : Type v)
    (e : S.carrier ≃ Y) :
    (relabelCore S Y e).orientation =
      pushNativeOrientedAtlas (relabelDiffeomorph S Y e) S.orientation := rfl

section NativeBoundaryTransport
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace HalfPlane X] [ChartedSpace HalfPlane Y]
    [IsManifold boundaryModel ∞ X] [IsManifold boundaryModel ∞ Y]

omit [IsManifold boundaryModel ∞ X] [IsManifold boundaryModel ∞ Y] in
theorem nativeBoundary_iff (d : X ≃ₘ⟮boundaryModel, boundaryModel⟯ Y) (x : X) :
    x ∈ boundaryModel.boundary X ↔ d x ∈ boundaryModel.boundary Y :=
  (d.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)

omit [IsManifold boundaryModel ∞ X] [IsManifold boundaryModel ∞ Y] in
theorem nativeInterior_iff (d : X ≃ₘ⟮boundaryModel, boundaryModel⟯ Y) (x : X) :
    x ∈ boundaryModel.interior X ↔ d x ∈ boundaryModel.interior Y :=
  (d.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)

omit [IsManifold boundaryModel ∞ X] [IsManifold boundaryModel ∞ Y] in
theorem nativeBoundary_image (d : X ≃ₘ⟮boundaryModel, boundaryModel⟯ Y) :
    d '' boundaryModel.boundary X = boundaryModel.boundary Y := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (nativeBoundary_iff d x).mp hx
  · intro hy
    exact ⟨d.symm y, (by simpa using (nativeBoundary_iff d.symm y).mp hy), by simp⟩

omit [IsManifold boundaryModel ∞ X] [IsManifold boundaryModel ∞ Y] in
theorem pushedBoundaryWrittenTangent
    (d : X ≃ₘ⟮boundaryModel, boundaryModel⟯ Y)
    (c : OpenPartialHomeomorph X HalfPlane) (b : Circle → X) (z : Circle) :
    boundaryWrittenTangent (diffeomorphPushChart d c) (d ∘ b) z =
      boundaryWrittenTangent c b z := by
  have hf : (fun t : ℝ => (diffeomorphPushChart d c).extend boundaryModel
      ((d ∘ b) (z * Circle.exp t))) =
      (fun t : ℝ => c.extend boundaryModel (b (z * Circle.exp t))) := by
    funext t
    simp [diffeomorphPushChart, Function.comp_apply]
  unfold boundaryWrittenTangent
  rw [hf]

theorem pushedOutwardFirst
    (d : X ≃ₘ⟮boundaryModel, boundaryModel⟯ Y) (o : OrientedAtlas X)
    (b : Circle → X) (h : OutwardFirstBoundaryOrientation o b) :
    OutwardFirstBoundaryOrientation (pushNativeOrientedAtlas d o) (d ∘ b) := by
  rintro z _ ⟨c,hc,rfl⟩ hz
  have hx : b z ∈ c.source := by simpa only [diffeomorphPushChart_source,
    Set.mem_preimage, Function.comp_apply, Diffeomorph.symm_apply_apply] using hz
  simpa only [outwardFirstFrame, pushedBoundaryWrittenTangent] using h z c hc hx
-- Nonzero native scalar derivative transports even at intrinsic boundary points.
omit [IsManifold boundaryModel ∞ X] [IsManifold boundaryModel ∞ Y] in
theorem nativeScalarNonzero_comp
    (d : X ≃ₘ⟮boundaryModel, boundaryModel⟯ Y) (F : X → ℝ) (y : Y)
    (hF : mfderiv boundaryModel 𝓘(ℝ, ℝ) F (d.symm y) ≠ 0) :
    mfderiv boundaryModel 𝓘(ℝ, ℝ) (F ∘ d.symm) y ≠ 0 := by
  classical
  have hd : MDifferentiableAt boundaryModel 𝓘(ℝ, ℝ) F (d.symm y) := by
    by_contra hn
    exact hF (mfderiv_zero_of_not_mdifferentiableAt hn)
  rw [mfderiv_comp y hd (d.symm.contMDiff.mdifferentiable (by simp) y)]
  intro hz
  apply hF
  ext w
  obtain ⟨v,hv⟩ := (d.symm.mfderivToContinuousLinearEquiv (by simp) y).surjective w
  change (mfderiv boundaryModel boundaryModel d.symm y) v = w at hv
  have h := congrArg (fun (L : TangentSpace boundaryModel y →L[ℝ] ℝ) => L v) hz
  change (mfderiv boundaryModel 𝓘(ℝ, ℝ) F (d.symm y))
    ((mfderiv boundaryModel boundaryModel d.symm y) v) = 0 at h
  change (mfderiv boundaryModel 𝓘(ℝ, ℝ) F (d.symm y)) w = 0
  rw [hv] at h
  exact h
end NativeBoundaryTransport

def relabelSurface (S : CompactOrientedSurface.{u}) (Y : Type v)
    (e : S.core.carrier ≃ Y) : CompactOrientedSurface.{v} := by
  let C := relabelCore S.core Y e
  let d := relabelDiffeomorph S.core Y e
  let b := S.boundary.map.transDiffeomorph d
  refine { core := C, boundary := { map := b, wholeBoundary := ?_, outwardFirst := ?_ } }
  · change Set.range (d ∘ S.boundary.map) = boundaryModel.boundary C.carrier
    rw [Set.range_comp, S.boundary.wholeBoundary]
    exact nativeBoundary_image d
  · change OutwardFirstBoundaryOrientation C.orientation (d ∘ S.boundary.map)
    rw [relabelCore_orientation]
    exact pushedOutwardFirst d S.core.orientation S.boundary.map S.boundary.outwardFirst


@[simp] theorem relabelSurface_core (S : CompactOrientedSurface.{u}) (Y : Type v)
    (e : S.core.carrier ≃ Y) : (relabelSurface S Y e).core = relabelCore S.core Y e := rfl

@[simp] theorem relabelSurface_boundary_apply (S : CompactOrientedSurface.{u}) (Y : Type v)
    (e : S.core.carrier ≃ Y) (z : Circle) :
    (relabelSurface S Y e).boundary.map z = e (S.boundary.map z) := rfl

def relabelSeifert (S : CompactOrientedSurface.{u}) (K : KnotHolonomy.Unknotting.KnotType.Representative)
    (s : SeifertSurface S K) (Y : Type v) (e : S.core.carrier ≃ Y) :
    SeifertSurface (relabelSurface S Y e) K := by
  let d := relabelDiffeomorph S.core Y e
  refine { embedding := s.embedding.compDiffeomorph d.symm, boundary_eq := ?_ }
  intro z
  change s.embedding (d.symm (d (S.boundary.map z))) = K z
  simpa using s.boundary_eq z

def relabelProperSlice (S : CompactOrientedSurface.{u})
    (K : KnotHolonomy.Unknotting.KnotType.Representative)
    (s : ProperSliceSurface S K) (Y : Type v) (e : S.core.carrier ≃ Y) :
    ProperSliceSurface (relabelSurface S Y e) K := by
  let d := relabelDiffeomorph S.core Y e
  refine { embedding := s.embedding.compDiffeomorph d.symm, boundary_eq := ?_, interior_mem := ?_, boundary_mem := ?_, neat := ?_ }
  · intro z
    change s.embedding (d.symm (d (S.boundary.map z))) = _
    simpa using s.boundary_eq z
  · intro p hp
    exact s.interior_mem (d.symm p) ((nativeInterior_iff d.symm p).mp hp)
  · intro p hp
    exact s.boundary_mem (d.symm p) ((nativeBoundary_iff d.symm p).mp hp)
  · intro p hp
    exact nativeScalarNonzero_comp d (fun q => ‖s.embedding q‖ ^ 2) p
      (s.neat (d.symm p) ((nativeBoundary_iff d.symm p).mp hp))

def relabelSeifertWitness {k : KnotHolonomy.Unknotting.KnotType.Knot}
    (w : SeifertSurfaceWitness.{u} k) (Y : Type v) (e : w.surface.core.carrier ≃ Y) :
    SeifertSurfaceWitness.{v} k :=
  { representative := w.representative, knot_eq := w.knot_eq,
    surface := relabelSurface w.surface Y e,
    seifert := relabelSeifert w.surface w.representative w.seifert Y e }

def relabelSliceWitness {k : KnotHolonomy.Unknotting.KnotType.Knot}
    (w : SliceSurfaceWitness.{u} k) (Y : Type v) (e : w.surface.core.carrier ≃ Y) :
    SliceSurfaceWitness.{v} k :=
  { representative := w.representative, knot_eq := w.knot_eq,
    surface := relabelSurface w.surface Y e,
    proper := relabelProperSlice w.surface w.representative w.proper Y e }


@[simp] theorem singularSimplexEquiv_apply {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (n : SimplexCategoryᵒᵖ)
    (x : (TopCat.toSSet.obj (TopCat.of X)).obj n)
    (z : StdSimplex ℝ (Fin (n.unop.len + 1))) :
    TopCat.toSSetObjEquiv (TopCat.of Y) n (singularSimplexEquiv e n x) z =
      e (TopCat.toSSetObjEquiv (TopCat.of X) n x z) := rfl

theorem singularSimplexEquiv_naturality {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {n m : SimplexCategory} (f : n ⟶ m)
    (x : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op m)) :
    singularSimplexEquiv e (Opposite.op n) ((TopCat.toSSet.obj (TopCat.of X)).map f.op x) =
      (TopCat.toSSet.obj (TopCat.of Y)).map f.op (singularSimplexEquiv e (Opposite.op m) x) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op n)).injective
  ext z
  rfl


open CategoryTheory.Limits

abbrev singularIndex (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌

def chainFinsuppIso (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (actualSingularComplex X).X n ≅
      ModuleCat.of ℚ (singularIndex X n →₀ rationalCoefficient.{u}) :=
  ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan
    rationalCoefficient.{u} n).coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit ℚ rationalCoefficient.{u} (singularIndex X n))

abbrev singularι (X : Type u) [TopologicalSpace X] {n : ℕ} (x : singularIndex X n) :
    rationalCoefficient.{u} ⟶ (actualSingularComplex X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := rationalCoefficient.{u}) x

@[reassoc (attr := simp)] theorem singularι_chainFinsuppIso
    (X : Type u) [TopologicalSpace X] {n : ℕ} (x : singularIndex X n) :
    singularι X x ≫ (chainFinsuppIso X n).hom =
      ModuleCat.ofHom (Finsupp.lsingle x (R := ℚ) (M := rationalCoefficient.{u})) :=
  ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan
    rationalCoefficient.{u} n).comp_coconePointUniqueUpToIso_hom
      (ModuleCat.finsuppCoconeIsColimit ℚ rationalCoefficient.{u} (singularIndex X n)) ⟨x⟩

def singularIndexLiftEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    singularIndex (ULift.{u} X) n ≃ ULift.{u} (singularIndex X n) :=
  (singularSimplexEquiv Homeomorph.ulift _).trans Equiv.ulift.symm

def degreeConcreteLift (X : Type) [TopologicalSpace X] (n : ℕ) :
    (singularIndex (ULift.{u} X) n →₀ rationalCoefficient.{u}) ≃ₗ[ℚ]
      ULift.{u} (singularIndex X n →₀ rationalCoefficient.{0}) :=
  (Finsupp.domLCongr (singularIndexLiftEquiv X n)).trans
    ((Finsupp.mapRange.linearEquiv rationalCoefficientLiftIso.toLinearEquiv).trans
      (finsuppUniverseLift (singularIndex X n) rationalCoefficient.{0}).symm)

-- The middle iso names the actual functor object, including its module dictionary.
def degreeConcreteIso (X : Type) [TopologicalSpace X] (n : ℕ) :
    ModuleCat.of ℚ (singularIndex (ULift.{u} X) n →₀ rationalCoefficient.{u}) ≅
      (ModuleCat.uliftFunctor.{u,0} ℚ).obj
        (ModuleCat.of ℚ (singularIndex X n →₀ rationalCoefficient.{0})) :=
  (degreeConcreteLift X n).toModuleIso

def smallChainDegreeIso (X : Type) [TopologicalSpace X] (n : ℕ) :
    (actualSingularComplex (ULift.{u} X)).X n ≅ (liftedSmallComplex.{u} X).X n :=
  chainFinsuppIso (ULift.{u} X) n ≪≫ degreeConcreteIso X n ≪≫
    ((ModuleCat.uliftFunctor.{u,0} ℚ).mapIso (chainFinsuppIso X n)).symm


@[reassoc] theorem degreeConcreteLift_generator (X : Type) [TopologicalSpace X]
    {n : ℕ} (x : singularIndex (ULift.{u} X) n) :
    ModuleCat.ofHom (Finsupp.lsingle x (R := ℚ) (M := rationalCoefficient.{u})) ≫
        (degreeConcreteIso X n).hom =
      rationalCoefficientLiftIso.hom ≫ (ModuleCat.uliftFunctor.{u,0} ℚ).map
        (ModuleCat.ofHom (Finsupp.lsingle (singularIndexLiftEquiv X n x).down
          (R := ℚ) (M := rationalCoefficient.{0}))) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply (finsuppUniverseLift (singularIndex X n) rationalCoefficient.{0}).injective
  simp [degreeConcreteIso, degreeConcreteLift, finsuppUniverseLift, ModuleCat.uliftFunctor,
    Finsupp.mapRange.linearEquiv_apply]
  rfl

@[reassoc] theorem smallChainDegreeIso_generator (X : Type) [TopologicalSpace X]
    {n : ℕ} (x : singularIndex (ULift.{u} X) n) :
    singularι (ULift.{u} X) x ≫ (smallChainDegreeIso X n).hom =
      rationalCoefficientLiftIso.hom ≫ (ModuleCat.uliftFunctor.{u,0} ℚ).map
        (singularι X (singularIndexLiftEquiv X n x).down) := by
  apply (cancel_mono ((ModuleCat.uliftFunctor.{u,0} ℚ).mapIso (chainFinsuppIso X n)).hom).1
  change (singularι (ULift.{u} X) x ≫ (chainFinsuppIso (ULift.{u} X) n).hom) ≫
      ((degreeConcreteIso X n).hom ≫
        ((ModuleCat.uliftFunctor.{u,0} ℚ).mapIso (chainFinsuppIso X n)).inv) ≫
        ((ModuleCat.uliftFunctor.{u,0} ℚ).mapIso (chainFinsuppIso X n)).hom =
    (rationalCoefficientLiftIso.hom ≫ (ModuleCat.uliftFunctor.{u,0} ℚ).map
      (singularι X (singularIndexLiftEquiv X n x).down)) ≫
        (ModuleCat.uliftFunctor.{u,0} ℚ).map (chainFinsuppIso X n).hom
  rw [singularι_chainFinsuppIso]
  simp only [Category.assoc]
  rw [((ModuleCat.uliftFunctor.{u,0} ℚ).mapIso (chainFinsuppIso X n)).inv_hom_id,
    Category.comp_id]
  rw [← Functor.map_comp, singularι_chainFinsuppIso]
  exact degreeConcreteLift_generator X x


@[simp] theorem singularIndexLiftEquiv_δ (X : Type) [TopologicalSpace X] {n : ℕ}
    (i : Fin (n + 2)) (x : singularIndex (ULift.{u} X) (n + 1)) :
    (singularIndexLiftEquiv X n ((TopCat.toSSet.obj (TopCat.of (ULift.{u} X))).δ i x)).down =
      (TopCat.toSSet.obj (TopCat.of X)).δ i (singularIndexLiftEquiv X (n + 1) x).down := rfl

@[simp] theorem singularIndexLiftEquiv_σ (X : Type) [TopologicalSpace X] {n : ℕ}
    (i : Fin (n + 1)) (x : singularIndex (ULift.{u} X) n) :
    (singularIndexLiftEquiv X (n + 1) ((TopCat.toSSet.obj (TopCat.of (ULift.{u} X))).σ i x)).down =
      (TopCat.toSSet.obj (TopCat.of X)).σ i (singularIndexLiftEquiv X n x).down := rfl

theorem smallChainDegreeIso_d (X : Type) [TopologicalSpace X] (n : ℕ) :
    (smallChainDegreeIso.{u} X (n + 1)).hom ≫ (liftedSmallComplex.{u} X).d (n + 1) n =
      (actualSingularComplex (ULift.{u} X)).d (n + 1) n ≫ (smallChainDegreeIso X n).hom := by
  let F := ModuleCat.uliftFunctor.{u,0} ℚ
  let H := TopCat.toSSet.obj (TopCat.of (ULift.{u} X))
  let L := TopCat.toSSet.obj (TopCat.of X)
  apply SSet.chainComplex_hom_ext (X := H) (R := rationalCoefficient.{u})
  intro x
  change singularι (ULift.{u} X) x ≫ ((smallChainDegreeIso X (n + 1)).hom ≫
    F.map ((actualSingularComplex X).d (n + 1) n)) =
    singularι (ULift.{u} X) x ≫ ((actualSingularComplex (ULift.{u} X)).d (n + 1) n ≫
      (smallChainDegreeIso X n).hom)
  rw [smallChainDegreeIso_generator_assoc, ← F.map_comp]
  change rationalCoefficientLiftIso.hom ≫ F.map (L.ιChainComplex _ ≫
    (L.chainComplex rationalCoefficient.{0}).d (n + 1) n) =
    (H.ιChainComplex x ≫ (H.chainComplex rationalCoefficient.{u}).d (n + 1) n) ≫
      (smallChainDegreeIso X n).hom
  rw [SSet.ιChainComplex_d, SSet.ιChainComplex_d]
  simp only [Functor.map_sum, Functor.map_zsmul, Preadditive.comp_sum,
    Preadditive.comp_zsmul, Preadditive.sum_comp, Preadditive.zsmul_comp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smallChainDegreeIso_generator]
  dsimp only [H, L, F]
  rw [singularIndexLiftEquiv_δ]

def smallChainComparison (X : Type) [TopologicalSpace X] : smallChainComparisonType.{u} X :=
  HomologicalComplex.Hom.isoOfComponents (smallChainDegreeIso X) (by
    intro i j hij
    change j + 1 = i at hij
    subst i
    exact smallChainDegreeIso_d X j)

def h1ULiftLinearEquiv (X : Type) [TopologicalSpace X] : H1Q (ULift.{u} X) ≃ₗ[ℚ] H1Q X :=
  h1ULiftOfActualChainComparison X (smallChainComparison X)

def h1SmallHomeomorphLinearEquiv {X : Type u} {Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) : H1Q X ≃ₗ[ℚ] H1Q Y :=
  h1SmallHomeomorphOfActualChainComparison e (smallChainComparison Y)


open KnotHolonomy.Unknotting.KnotType

-- Unconditional actual H1 across both source and coefficient universes.
def h1HomeomorphLinearEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology X] [T0Space X]
    (e : X ≃ₜ Y) : H1Q X ≃ₗ[ℚ] H1Q Y := by
  letI : Small.{0} X := carrierSmall X
  letI : TopologicalSpace (Shrink.{0} X) := (equivShrink X).symm.topologicalSpace
  let h := smallHomeomorph X
  exact (h1SmallHomeomorphLinearEquiv h).trans
    (h1SmallHomeomorphLinearEquiv (e.symm.trans h)).symm

def smallSurface (S : CompactOrientedSurface.{u}) : CompactOrientedSurface.{0} := by
  letI : Small.{0} S.core.carrier := carrierSmall S.core.carrier
  exact relabelSurface S (Shrink.{0} S.core.carrier) (equivShrink S.core.carrier)

def smallSurfaceDiffeomorph (S : CompactOrientedSurface.{u}) :
    S.core.carrier ≃ₘ⟮boundaryModel, boundaryModel⟯ (smallSurface S).core.carrier := by
  letI : Small.{0} S.core.carrier := carrierSmall S.core.carrier
  exact relabelDiffeomorph S.core (Shrink.{0} S.core.carrier) (equivShrink S.core.carrier)

def smallSurfaceH1LinearEquiv (S : CompactOrientedSurface.{u}) :
    H1Q S.core.carrier ≃ₗ[ℚ] H1Q (smallSurface S).core.carrier :=
  h1HomeomorphLinearEquiv (smallSurfaceDiffeomorph S).toHomeomorph

def smallSliceWitness {k : Knot} (w : SliceSurfaceWitness.{u} k) :
    SliceSurfaceWitness.{0} k := by
  letI : Small.{0} w.surface.core.carrier := carrierSmall w.surface.core.carrier
  exact relabelSliceWitness w (Shrink.{0} w.surface.core.carrier) (equivShrink w.surface.core.carrier)

def smallSeifertWitness {k : Knot} (w : SeifertSurfaceWitness.{u} k) :
    SeifertSurfaceWitness.{0} k := by
  letI : Small.{0} w.surface.core.carrier := carrierSmall w.surface.core.carrier
  exact relabelSeifertWitness w (Shrink.{0} w.surface.core.carrier) (equivShrink w.surface.core.carrier)

@[simp] theorem smallSliceWitness_surface {k : Knot} (w : SliceSurfaceWitness.{u} k) :
    (smallSliceWitness w).surface = smallSurface w.surface := rfl

@[simp] theorem smallSeifertWitness_surface {k : Knot} (w : SeifertSurfaceWitness.{u} k) :
    (smallSeifertWitness w).surface = smallSurface w.surface := rfl

def liftSurface (S : CompactOrientedSurface.{0}) : CompactOrientedSurface.{v} :=
  relabelSurface S (ULift.{v} S.core.carrier) Equiv.ulift.symm

@[simp] theorem liftSurface_topology (S : CompactOrientedSurface.{0}) :
    (liftSurface.{v} S).core.topology =
      (inferInstance : TopologicalSpace (ULift.{v} S.core.carrier)) := rfl

def liftSurfaceDiffeomorph (S : CompactOrientedSurface.{0}) :
    S.core.carrier ≃ₘ⟮boundaryModel, boundaryModel⟯ (liftSurface.{v} S).core.carrier :=
  relabelDiffeomorph S.core (ULift.{v} S.core.carrier) Equiv.ulift.symm

def liftSliceWitness {k : Knot} (w : SliceSurfaceWitness.{0} k) :
    SliceSurfaceWitness.{v} k :=
  relabelSliceWitness w (ULift.{v} w.surface.core.carrier) Equiv.ulift.symm

def liftSeifertWitness {k : Knot} (w : SeifertSurfaceWitness.{0} k) :
    SeifertSurfaceWitness.{v} k :=
  relabelSeifertWitness w (ULift.{v} w.surface.core.carrier) Equiv.ulift.symm

@[simp] theorem liftSliceWitness_surface {k : Knot} (w : SliceSurfaceWitness.{0} k) :
    (liftSliceWitness.{v} w).surface = liftSurface.{v} w.surface := rfl

@[simp] theorem liftSeifertWitness_surface {k : Knot} (w : SeifertSurfaceWitness.{0} k) :
    (liftSeifertWitness.{v} w).surface = liftSurface.{v} w.surface := rfl

def resizeSliceWitness {k : Knot} (w : SliceSurfaceWitness.{u} k) :
    SliceSurfaceWitness.{v} k := liftSliceWitness (smallSliceWitness w)

def resizeSeifertWitness {k : Knot} (w : SeifertSurfaceWitness.{u} k) :
    SeifertSurfaceWitness.{v} k := liftSeifertWitness (smallSeifertWitness w)

def resizeSliceDiffeomorph {k : Knot} (w : SliceSurfaceWitness.{u} k) :
    w.surface.core.carrier ≃ₘ⟮boundaryModel, boundaryModel⟯
      (resizeSliceWitness.{u,v} w).surface.core.carrier :=
  (smallSurfaceDiffeomorph w.surface).trans (liftSurfaceDiffeomorph (smallSurface w.surface))

def resizeSeifertDiffeomorph {k : Knot} (w : SeifertSurfaceWitness.{u} k) :
    w.surface.core.carrier ≃ₘ⟮boundaryModel, boundaryModel⟯
      (resizeSeifertWitness.{u,v} w).surface.core.carrier :=
  (smallSurfaceDiffeomorph w.surface).trans (liftSurfaceDiffeomorph (smallSurface w.surface))

def resizeSliceH1LinearEquiv {k : Knot} (w : SliceSurfaceWitness.{u} k) :
    H1Q w.surface.core.carrier ≃ₗ[ℚ]
      H1Q (resizeSliceWitness.{u,v} w).surface.core.carrier :=
  h1HomeomorphLinearEquiv (resizeSliceDiffeomorph w).toHomeomorph

def resizeSeifertH1LinearEquiv {k : Knot} (w : SeifertSurfaceWitness.{u} k) :
    H1Q w.surface.core.carrier ≃ₗ[ℚ]
      H1Q (resizeSeifertWitness.{u,v} w).surface.core.carrier :=
  h1HomeomorphLinearEquiv (resizeSeifertDiffeomorph w).toHomeomorph

theorem sliceSmallRepresentative : SliceSmallRepresentativeStatement.{u} := by
  intro k w
  exact ⟨smallSliceWitness w, ⟨smallSurfaceDiffeomorph w.surface⟩,
    hasGenus_iff_crossUniverse (smallSurfaceH1LinearEquiv w.surface)⟩

theorem seifertSmallRepresentative : SeifertSmallRepresentativeStatement.{u} := by
  intro k w
  exact ⟨smallSeifertWitness w, ⟨smallSurfaceDiffeomorph w.surface⟩,
    hasGenus_iff_crossUniverse (smallSurfaceH1LinearEquiv w.surface)⟩

theorem sliceCandidates_universe (k : Knot) (g : ℕ) :
    SliceGenusCandidate.{u} k g ↔ SliceGenusCandidate.{v} k g := by
  constructor
  · rintro ⟨w,hg⟩
    exact ⟨resizeSliceWitness.{u,v} w,
      (hasGenus_iff_crossUniverse (resizeSliceH1LinearEquiv.{u,v} w) g).mp hg⟩
  · rintro ⟨w,hg⟩
    exact ⟨resizeSliceWitness.{v,u} w,
      (hasGenus_iff_crossUniverse (resizeSliceH1LinearEquiv.{v,u} w) g).mp hg⟩

theorem seifertCandidates_universe (k : Knot) (g : ℕ) :
    SeifertGenusCandidate.{u} k g ↔ SeifertGenusCandidate.{v} k g := by
  constructor
  · rintro ⟨w,hg⟩
    exact ⟨resizeSeifertWitness.{u,v} w,
      (hasGenus_iff_crossUniverse (resizeSeifertH1LinearEquiv.{u,v} w) g).mp hg⟩
  · rintro ⟨w,hg⟩
    exact ⟨resizeSeifertWitness.{v,u} w,
      (hasGenus_iff_crossUniverse (resizeSeifertH1LinearEquiv.{v,u} w) g).mp hg⟩

theorem sliceUniverseIndependence : SliceUniverseIndependenceStatement.{u,v} := by
  intro k
  exact candidateInf_eq (SliceGenusCandidate.{u} k) (SliceGenusCandidate.{v} k)
    (sliceCandidates_universe k)

theorem seifertUniverseIndependence : SeifertUniverseIndependenceStatement.{u,v} := by
  intro k
  exact candidateInf_eq (SeifertGenusCandidate.{u} k) (SeifertGenusCandidate.{v} k)
    (seifertCandidates_universe k)

-- Actual raw witnesses and original H1 data are consumed at any target universe.
theorem resizeSlice_actual_candidate {k : Knot} (w : SliceSurfaceWitness.{u} k)
    {g : ℕ} (hg : HasHomologicalGenus w.surface.core.carrier g) :
    SliceGenusCandidate.{v} k g :=
  ⟨resizeSliceWitness.{u,v} w,
    (hasGenus_iff_crossUniverse (resizeSliceH1LinearEquiv.{u,v} w) g).mp hg⟩

theorem resizeSeifert_actual_candidate {k : Knot} (w : SeifertSurfaceWitness.{u} k)
    {g : ℕ} (hg : HasHomologicalGenus w.surface.core.carrier g) :
    SeifertGenusCandidate.{v} k g :=
  ⟨resizeSeifertWitness.{u,v} w,
    (hasGenus_iff_crossUniverse (resizeSeifertH1LinearEquiv.{u,v} w) g).mp hg⟩


-- Public identities pin the exact transported topology and native charts.
@[simp] theorem relabelCore_carrier (S : CompactSurfaceCore.{u}) (Y : Type v)
    (e : S.carrier ≃ Y) : (relabelCore S Y e).carrier = Y := rfl

@[simp] theorem relabelCore_topology (S : CompactSurfaceCore.{u}) (Y : Type v)
    (e : S.carrier ≃ Y) : (relabelCore S Y e).topology = e.symm.topologicalSpace := rfl

theorem relabelCore_chartedSpace (S : CompactSurfaceCore.{u}) (Y : Type v)
    (e : S.carrier ≃ Y) :
    letI : TopologicalSpace Y := e.symm.topologicalSpace
    (relabelCore S Y e).chartedSpace =
      (e.symm.homeomorph.symm : S.carrier ≃ₜ Y).chartedSpace := rfl

@[simp] theorem relabelSeifert_embedding_apply (S : CompactOrientedSurface.{u})
    (K : Representative) (s : SeifertSurface S K) (Y : Type v) (e : S.core.carrier ≃ Y)
    (p : (relabelSurface S Y e).core.carrier) :
    (relabelSeifert S K s Y e).embedding p = s.embedding (e.symm p) := rfl

@[simp] theorem relabelProperSlice_embedding_apply (S : CompactOrientedSurface.{u})
    (K : Representative) (s : ProperSliceSurface S K) (Y : Type v) (e : S.core.carrier ≃ Y)
    (p : (relabelSurface S Y e).core.carrier) :
    (relabelProperSlice S K s Y e).embedding p = s.embedding (e.symm p) := rfl

@[simp] theorem resizeSlice_representative {k : Knot} (w : SliceSurfaceWitness.{u} k) :
    (resizeSliceWitness.{u,v} w).representative = w.representative := rfl

@[simp] theorem resizeSeifert_representative {k : Knot} (w : SeifertSurfaceWitness.{u} k) :
    (resizeSeifertWitness.{u,v} w).representative = w.representative := rfl

-- Both signs are computed from the original atlas and the same native relabeling.
theorem relabelDiffeomorph_positive (S : CompactSurfaceCore.{u}) (Y : Type v)
    (e : S.carrier ≃ Y) :
    PositiveNativeMap S.orientation (relabelCore S Y e).orientation
      (relabelDiffeomorph S Y e) := by
  rw [relabelCore_orientation]
  exact pushNativeOrientedAtlas_forward_positive (relabelDiffeomorph S Y e) S.orientation

theorem relabelDiffeomorph_symm_positive (S : CompactSurfaceCore.{u}) (Y : Type v)
    (e : S.carrier ≃ Y) :
    PositiveNativeMap (relabelCore S Y e).orientation S.orientation
      (relabelDiffeomorph S Y e).symm := by
  rw [relabelCore_orientation]
  exact pushNativeOrientedAtlas_inverse_positive (relabelDiffeomorph S Y e) S.orientation

-- Direct constructors consume an actual original witness and its original H1 data.
-- They require no selected genus, comparison certificate, or actual-family existence.
def resizeSlice_actual_H1_constructor {k : Knot} (w : SliceSurfaceWitness.{u} k)
    {g : ℕ} (a : H1Q w.surface.core.carrier ≃ₗ[ℚ] (Fin (2 * g) → ℚ)) :
    H1Q (resizeSliceWitness.{u,v} w).surface.core.carrier ≃ₗ[ℚ] (Fin (2 * g) → ℚ) :=
  (resizeSliceH1LinearEquiv.{u,v} w).symm.trans a

def resizeSeifert_actual_H1_constructor {k : Knot} (w : SeifertSurfaceWitness.{u} k)
    {g : ℕ} (a : H1Q w.surface.core.carrier ≃ₗ[ℚ] (Fin (2 * g) → ℚ)) :
    H1Q (resizeSeifertWitness.{u,v} w).surface.core.carrier ≃ₗ[ℚ] (Fin (2 * g) → ℚ) :=
  (resizeSeifertH1LinearEquiv.{u,v} w).symm.trans a

theorem resizeSlice_constructor_candidate {k : Knot} (w : SliceSurfaceWitness.{u} k)
    {g : ℕ} (a : H1Q w.surface.core.carrier ≃ₗ[ℚ] (Fin (2 * g) → ℚ)) :
    SliceGenusCandidate.{v} k g :=
  ⟨resizeSliceWitness.{u,v} w, ⟨resizeSlice_actual_H1_constructor.{u,v} w a⟩⟩

theorem resizeSeifert_constructor_candidate {k : Knot} (w : SeifertSurfaceWitness.{u} k)
    {g : ℕ} (a : H1Q w.surface.core.carrier ≃ₗ[ℚ] (Fin (2 * g) → ℚ)) :
    SeifertGenusCandidate.{v} k g :=
  ⟨resizeSeifertWitness.{u,v} w, ⟨resizeSeifert_actual_H1_constructor.{u,v} w a⟩⟩

end KnotHolonomy.Geometry.SurfaceGenusUniverse
