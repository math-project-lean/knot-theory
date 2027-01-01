import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC22
import AD04ActualSelectedRelativePositivePrism

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Function Filter Manifold Topology Bundle CategoryTheory Convexity
open scoped Topology ContDiff Manifold Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR03
open GC01 GC02 GC03 GC04 GC05 GC06 GC07 GC12
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration
open DifferentialGeometry.Topology
open SC20Actual SC22 SC22R1

/-- Literal constant simplex in the actual singular simplicial set of X. -/
def point0 (X : TopCat.{0}) (p : X) :
    (TopCat.toSSet.obj X) _⦋0⦌ :=
  (TopCat.toSSetObjEquiv X (Opposite.op ⦋0⦌)).symm (ContinuousMap.const _ p)

theorem point0_value (X : TopCat.{0}) (p : X) (w : StdSimplex ℝ (Fin 1)) :
    TopCat.toSSetObjEquiv X (Opposite.op ⦋0⦌) (point0 X p) w = p := by
  simp only [point0, Equiv.apply_symm_apply, ContinuousMap.const_apply]

theorem point0_push {X Y : TopCat.{0}} (f : X ⟶ Y) (p : X) :
    (TopCat.toSSet.map f).app (Opposite.op ⦋0⦌) (point0 X p) = point0 Y (f p) := by
  rfl

/-- Unit is the original unnormalized rational coefficient, not a
complex-normalized or alternate chain representative. -/
def unit0 (K : SSet.{0}) (s : K _⦋0⦌) : (K.chainComplex rationalCoeff).X 0 :=
  (K.ιChainComplex (R := rationalCoeff) s).hom (ULift.up (1 : ℚ))

theorem unit0_push {K L : SSet.{0}} (f : K ⟶ L) (s : K _⦋0⦌) :
    ((SSet.chainComplexMap f rationalCoeff).f 0).hom (unit0 K s) =
      unit0 L (f.app (Opposite.op ⦋0⦌) s) :=
  congrArg (fun k : rationalCoeff ⟶ (L.chainComplex rationalCoeff).X 0 =>
    k.hom (ULift.up (1 : ℚ)))
    (SSet.ι_chainComplexMap_f K L f rationalCoeff s)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

local notation "βcap" => actualBoundary x d n hn
local notation "Mcap" => ActualAuxiliaryDouble x d n hn
local notation "DF" => range (inclusion βcap true)
local notation "FC" => SC01.Filled x d n
local notation "XF" => TopCat.of (SC01.Filled x d n)

/-- The same selected-index intersection as the original AD04 physical
prism; subtypes change presentation, never the underlying cap point. -/
abbrev selectedLocal (S : DF → Set Mcap) (a : Finset DF) (J : Set DF) :=
  let Ja : Set (↥a) := {i | i.val ∈ J}
  let Q : ↥a → Set DF := fun i => Subtype.val ⁻¹' S i.val
  ↥(⋂ i ∈ Ja, Q i)

def localIntoCap (S : DF → Set Mcap) (a : Finset DF) (J : Set DF) :
    TopCat.of (selectedLocal x d n hn S a J) ⟶ XF :=
  TopCat.ofHom ⟨fun y => projection βcap y.val.val,
    ((projection_continuous βcap).comp continuous_subtype_val).comp continuous_subtype_val⟩

def localRestriction (S : DF → Set Mcap) (a : Finset DF) {J K : Set DF} (hJK : J ⊆ K) :
    TopCat.of (selectedLocal x d n hn S a K) ⟶
      TopCat.of (selectedLocal x d n hn S a J) := by
  let f : selectedLocal x d n hn S a K → selectedLocal x d n hn S a J :=
    fun y => ⟨y.val, by
      refine mem_iInter.mpr (fun i => mem_iInter.mpr (fun hi => ?_))
      exact mem_iInter.mp (mem_iInter.mp y.property i) (hJK hi)⟩
  exact TopCat.ofHom ⟨f, continuous_subtype_val.subtype_mk _⟩

/-- The actual global admissibility of a locally supported constant simplex.
For each weight use the chart centered at the original point and the constant
extension on the whole weight space. This also handles boundary points. -/
theorem capPoint0_smooth (p : FC) :
    letI := capFilledChartedSpace x d n hn
    hasSmoothNeighborhood (𝓡∂ 4) (Opposite.op ⦋0⦌) (point0 XF p) := by
  letI := capFilledChartedSpace x d n hn
  intro z
  refine ⟨p,univ,isOpen_univ,mem_univ _,?_,fun _ => extChartAt (𝓡∂ 4) p p,?_,?_⟩
  · intro w _
    rw [point0_value, extChartAt_source]
    exact mem_chart_source (EuclideanHalfSpace 4) p
  · intro a _
    exact contMDiffAt_const
  · intro w _
    rw [point0_value]

/-- The actual smooth lift of an original constant degree-zero generator,
which is subsequently fed to the original SC22 cochain. -/
def smoothPoint0 (p : FC) : (actualSmoothSingular x d n hn) _⦋0⦌ :=
  ⟨point0 XF p, capPoint0_smooth x d n hn p⟩

/-- Retype the original SC20 restriction inclusion at its definitionally
identical filled ordinary target, so chain naturality uses one syntactic X. -/
def smoothIntoOrdinary : (actualSmoothSingular x d n hn) ⟶ (TopCat.toSSet.obj XF) :=
  (filledSmoothBoundaryInclusion x d n hn).right

/-- Selected local ordinary unit compared to the literal image of the
smooth unit. The lifted simplex stays at the same point for each weight,
so its entire support is carried by that selected local intersection. -/
def LocalPointComparison (S : DF → Set Mcap) (a : Finset DF) (J : Set DF) : Prop :=
  ∀ (y : selectedLocal x d n hn S a J) (c : ℂ),
    let ι := localIntoCap x d n hn S a J
    let p := ι y
    let T := TopCat.of (selectedLocal x d n hn S a J)
    let t := smoothPoint0 x d n hn p
    ((SSet.chainComplexMap (TopCat.toSSet.map ι) rationalCoeff).f 0).hom
        (unit0 (TopCat.toSSet.obj T) (point0 T y)) =
      ((SSet.chainComplexMap (smoothIntoOrdinary x d n hn) rationalCoeff).f 0).hom
        (absoluteSimplexChain x d n hn 0 t) ∧
    (∀ w : StdSimplex ℝ (Fin 1),
      TopCat.toSSetObjEquiv XF (Opposite.op ⦋0⦌) t.val w = ι y) ∧
    ((actualSC22Data x d n hn).absolute 0 (constantZeroForm x d n hn c)).hom
      (absoluteSimplexChain x d n hn 0 t) = c

theorem localPointComparison (S : DF → Set Mcap) (a : Finset DF) (J : Set DF) :
    LocalPointComparison x d n hn S a J := by
  intro y c
  dsimp only
  refine ⟨?_,?_,?_⟩
  · change _ = ((SSet.chainComplexMap (smoothIntoOrdinary x d n hn)
        rationalCoeff).f 0).hom
      (unit0 (actualSmoothSingular x d n hn)
        (smoothPoint0 x d n hn (localIntoCap x d n hn S a J y)))
    rw [unit0_push, unit0_push, point0_push]
    rfl
  · intro w
    exact point0_value _ _ _
  · exact (actualSC22Data x d n hn).dr03.constantReadback _ c

/-- The actual selected-index restriction is identity on the underlying
filled point; its ordinary chain map preserves the rational unit, and the
same smooth simplex is used on both sides. -/
def LocalPointRestriction (S : DF → Set Mcap) (a : Finset DF) (J K : Set DF)
    (hJK : J ⊆ K) : Prop :=
  ∀ y : selectedLocal x d n hn S a K,
    let ρ := localRestriction x d n hn S a hJK
    let X := TopCat.of (selectedLocal x d n hn S a K)
    let Y := TopCat.of (selectedLocal x d n hn S a J)
    ((SSet.chainComplexMap (TopCat.toSSet.map ρ) rationalCoeff).f 0).hom
        (unit0 (TopCat.toSSet.obj X) (point0 X y)) =
      unit0 (TopCat.toSSet.obj Y) (point0 Y (ρ y)) ∧
    smoothPoint0 x d n hn (localIntoCap x d n hn S a J (ρ y)) =
      smoothPoint0 x d n hn (localIntoCap x d n hn S a K y)

theorem localPointRestriction (S : DF → Set Mcap) (a : Finset DF) (J K : Set DF)
    (hJK : J ⊆ K) : LocalPointRestriction x d n hn S a J K hJK := by
  intro y
  dsimp only
  constructor
  · rw [unit0_push, point0_push]
  · rfl

private theorem originalAtlasClasses {x : TargetSpectralPoint}
    {d : SourceWorkingDisk x} {n : ℕ} {hn : 0<n}
    (W : GC01Data x d n hn) :
    (letI := W.atlas; IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn)) ∧
    CompactSpace (ActualAuxiliaryDouble x d n hn) ∧ T2Space (ActualAuxiliaryDouble x d n hn) := by
  have H := W.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_,_,_,_,_,_,_,_,_,hA,_,hK,hT,_⟩ := H
  exact ⟨hA,hK,hT⟩


/-- Narrow original DR03 consumer edge, not full DR03: on the very same
selected-index local cover and positive relative prism supplied by
the actual AD04 constructor, identify the ordinary and smooth original
constant degree-zero generators, retain actual SC22 evaluation, and
make the literal restriction maps commute. No new geometric input. -/
theorem actualLocalConstantGeneratorComparison
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) :
    let W := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := (originalAtlasClasses W).1
    letI := (originalAtlasClasses W).2.1
    letI := (originalAtlasClasses W).2.2
    letI := actualBoundaryChartedSpace x d n hn
    letI := actualBoundary_smoothAtlas x d n hn
    letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
    letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
    letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
    let F := range (inclusion B true)
    let U := range (actualInteriorInclusion x d n hn)
    ∃ (S : F → Set M) (a : Finset F),
      let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
      ((∀ i, IsOpen (Q i)) ∧ (univ : Set F) ⊆ ⋃ i : ↥a, Q i) ∧
      (∀ J : Set F, J ⊆ (↑a : Set F) → LocalPointComparison x d n hn S a J) ∧
      (∀ J K : Set F, K ⊆ (↑a : Set F) → ∀ hJK : J ⊆ K,
        LocalPointRestriction x d n hn S a J K hJK) ∧
      ∀ (J : Set F), J.Nonempty → ∀ (_hJa : J ⊆ (↑a : Set F)),
        (∀ p ∈ J, p.val ∉ U) →
        let W := (⋂ p ∈ J, S p) ∩ F
        W.Nonempty →
        ∃ (b : ↥W) (H : (ContinuousMap.id ↥W).Homotopy (ContinuousMap.const ↥W b)),
          ∃ (_hb : b.val ∈ F \ U)
              (hH : ∀ q : unitInterval × ↥W, q.2.val ∈ F \ U → (H q).val ∈ F \ U),
            let Ja : Set (↥a) := {i | i.val ∈ J}
            let Y : TopCat.{0} := TopCat.of ↥(⋂ i ∈ Ja, Q i)
            let E' : Set Y := {y | y.val.val ∈ F \ U}
            let A := TopPair.ofSubset (X := Y) E'
            let K := actualSelectedIntersectionTransportedPairH x d n hn S a J _hJa b H _hb hH
            let L := K.singularChainComplexMap DG01.coeff
            let Cq := A.singularChainComplex DG01.coeff
            ∀ k : ℕ,
              (Cq.d (k+1) k ≫ L.hom k (k+1)) +
                (L.hom (k+1) (k+2) ≫ Cq.d (k+2) (k+1)) =
                  𝟙 (Cq.X (k+1)) := by

  have h := actualAD04_selectedRelativePositivePrism x d n hn gphysical
  dsimp only at h ⊢
  obtain ⟨S, a, hCover, hActualRelativePrism⟩ := h
  exact ⟨S, a, hCover, (fun J _ => localPointComparison x d n hn S a J),
    (fun J K _ hJK => localPointRestriction x d n hn S a J K hJK), hActualRelativePrism⟩

#print axioms actualLocalConstantGeneratorComparison

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR03
