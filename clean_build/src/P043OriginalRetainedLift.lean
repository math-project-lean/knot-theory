import P043OriginalEndReferenceTransport
import P043RotationRetained
import P037SourceLiftRetargetWitness

/-! Turn the preserved literal retained SOURCE arrow into a genuine
partial diffeomorphism to the unchanged original normal chart. The native
950 gauge is removed in both the point and differential. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalRetainedLift
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG02.Reentry996 Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open P026FullBundle P037OriginalSourceSections
open KnotHolonomy.P002I02 KnotHolonomy.P043OriginalEndReferenceTransport

universe u v w w'
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {beta : ℝ}
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable {i : Normalized809Index x d n S}
  {p : Completion.Surface d.disk} {a : retained949Domain x d n S p}
  (A : Arrow x d n S hn beta i (.inr (.inr (.inl (Sigma.mk p a)))))
local notation "G" => retained950NativeGauge (retained984Weight x d n S p a.val)

def arrowDiffeomorph : PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) E4 E4 ∞ where
  toPartialEquiv := A.base.toPartialEquiv
  open_source := A.base.open_source
  open_target := A.base.open_target
  contMDiffOn_toFun := A.smooth.contMDiffOn
  contMDiffOn_invFun := A.smooth_inverse.contMDiffOn

def originalDiffeomorph : PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) E4 E4 ∞ :=
  (arrowDiffeomorph A).trans (G).symm.toDiffeomorph.toPartialDiffeomorph

theorem originalDiffeomorph_value (z : E4) :
    originalDiffeomorph A z = (G).symm (A.base z) := rfl

theorem originalDiffeomorph_source : (originalDiffeomorph A).source = A.base.source := by
  ext z
  change (z ∈ A.base.source ∧ A.base z ∈ univ) ↔ z ∈ A.base.source
  simp only [mem_univ, and_true]

theorem originalDiffeomorph_maps :
    MapsTo (originalDiffeomorph A) (originalDiffeomorph A).source
      ((originalNativeAtlas S).domain (.inl p)) := by
  intro z hz
  exact P043RotationRetained.gauge_mapsTo x d n S hn beta p a
    (A.target (A.base.map_source hz.1))

theorem originalDiffeomorph_physical (z : E4) (hz : z ∈ (originalDiffeomorph A).source) :
    ∃ q : capAttachmentOriginalPiece x d S.completion,
      q.val = uniformizingMap S.completion n (S.atlas.charts p).chart (originalDiffeomorph A z) ∧
      (normalized809Family x d n S hn beta i).projection z =
        rightInclusion (actualTwoCapOverlap x d S.completion) q := by
  obtain ⟨hs, hproj, _, _⟩ := retained996_readback x d n S hn beta p a
    (A.base z) (A.target (A.base.map_source hz.1))
  refine ⟨⟨uniformizingMap S.completion n (S.atlas.charts p).chart
    ((G).symm (A.base z)), hs.2⟩, rfl, ?_⟩
  exact (A.projection z hz.1).symm.trans hproj

/-- The actual retained SOURCE arrow has a normal target at a divisor
point. This geometric selection uses no coefficient-family premise. -/
theorem normal_arrow_at (i : Normalized809Index x d n S) (y : E4)
    (L : SourceLiftAt (hn:=hn) (β:=beta) (index:=allRetainedIndex x d n S) i y)
    (axis : (normalized809Family x d n S hn beta i).projection y ∈
      KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001.actualTwoCapDivisor
        x d S.completion) :
    ∃ (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
      (A : Arrow x d n S hn beta i (.inr (.inr (.inl (Sigma.mk p a))))),
      y ∈ A.base.source := by
  have targetAxis :
      (normalized809Family x d n S hn beta (allRetainedIndex x d n S L.sourceIndex)).projection
        (L.arrow.base y) ∈
      KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001.actualTwoCapDivisor
        x d S.completion := by
    rw [L.arrow.projection y L.mem]
    exact axis
  obtain ⟨p,a,h⟩ := P037ClosedSourceArrowRetarget.allRetained_axis_normal x d n S hn beta
    L.sourceIndex (L.arrow.base y) (L.arrow.target (L.arrow.base.map_source L.mem)) targetAxis
  refine ⟨p,a,P037ClosedSourceArrowRetarget.retarget L.arrow h,?_⟩
  rw [P037ClosedSourceArrowRetarget.retarget_base]
  exact L.mem

section Reference
variable {Y : Type v} [TopologicalSpace Y]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w'} [TopologicalSpace H] [ChartedSpace H Y]
  (I : ModelWithCorners ℝ E H) (pi : Y → UnitS3) (side : Bool)
local notation "J" => I.prod 𝓘(ℝ,ℝ)

/-- The literal band-to-cap coordinate supplied by the P037 cap posting.
This interface records only geometric point incidence and raw time. -/
structure BandParameterData (projection : E4→ActualTwoCapAttachment x d S.completion) where
  chart : PartialDiffeomorph J 𝓘(ℝ,E4) (Y × ℝ) E4 ∞
  positive : ∀ q ∈ chart.source, 0 < q.2
  physical : ∀ q (hq : q ∈ chart.source),
    ∃ r : capAttachmentOriginalPiece x d S.completion,
      r.val = openEndMap (d := d.disk) side (pi q.1, ⟨q.2,positive q hq⟩) ∧
      projection (chart q) =
        rightInclusion (actualTwoCapOverlap x d S.completion) r

abbrev BandParameter := BandParameterData (S:=S) I pi side
  (normalized809Family x d n S hn beta i).projection

variable {I pi side} (P : BandParameter (S:=S) (hn:=hn) (beta:=beta) (i:=i) I pi side)

def referenceChart : PartialDiffeomorph J 𝓘(ℝ,E4) (Y × ℝ) E4 ∞ :=
  P.chart.trans (originalDiffeomorph A)

def referenceLift : ReferenceLift S I pi side p where
  chart := referenceChart A P
  maps := fun _ hq => originalDiffeomorph_maps A hq.2
  positive := fun q hq => P.positive q hq.1
  physical := by
    intro q hq
    obtain ⟨r, hr, hπ⟩ := P.physical q hq.1
    obtain ⟨r', hr', hπ'⟩ := originalDiffeomorph_physical A (P.chart q) hq.2
    have he : r'=r := rightInclusion_injective (actualTwoCapOverlap x d S.completion)
      (hπ'.symm.trans hπ)
    exact hr'.symm.trans ((congrArg Subtype.val he).trans hr)
end Reference

#print axioms originalDiffeomorph_maps
#print axioms originalDiffeomorph_physical
#print axioms referenceLift
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalRetainedLift
