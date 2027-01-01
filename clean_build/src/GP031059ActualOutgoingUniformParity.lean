import GP031059ActualOuterChartDensity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceUnknotNormalCoordinates
open Geometry.GG01.IncomingSign
open KnotHolonomy.Dots.Development.FlatCorrespondence
local notation "J" => SurfaceAngleTimeModel
local notation "RP" => 𝓘(ℝ,ℝ×ℝ)


local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2


open KnotHolonomy.Geometry.SurfaceLocalGeometry

open Filter Topology
open scoped Topology
set_option quotPrecheck false
local notation "S" => (sourceCapSurface x).core.carrier
local notation "SC" => OpenPartialHomeomorph S HalfPlane


theorem angleChartDensity_nonzero (P : GP01Data x d G) (e : SC)
    (he : e ∈ (sourceCapSurface x).core.orientation.charts) (p : ℝ × capAttachmentTimeOpen x d)
    (hp : capAngleRaw x d G p ∈ e.source) : angleChartDensity x d G e p ≠ 0 := by
  let a := (Subtype.val : outgoingParameterOpen x d → S)
  let c := literalOuterAngleCap x d G
  have inj1 := (Manifold.IsSmoothEmbedding.of_opens (I:=boundaryModel) (n:=∞) (outgoingParameterOpen x d)).isImmersion.mfderiv_injective (by simp) (c p)
  have inj2 := (literalOuterAngleCap_bijective x d G P p).1
  have hr : Injective (mfderiv J boundaryModel (capAngleRaw x d G) p) := by
    change Injective (mfderiv J boundaryModel (a ∘ c) p)
    rw [mfderiv_comp p ((contMDiff_subtype_val (n:=∞) (c p)).mdifferentiableAt (by simp)) ((literalOuterAngleCap_smooth x d G p).mdifferentiableAt (by simp))]
    exact inj1.comp inj2
  have es : e ∈ IsManifold.maximalAtlas boundaryModel 1 S := by
    apply IsManifold.maximalAtlas_subset_of_le (n:=∞) (by simp)
    exact (sourceCapSurface x).core.orientation.smooth he
  have ec : Injective (seifertChartCol x e (capAngleRaw x d G p)) := (isInvertible_mfderiv_extend es hp).injective
  have sw : Injective swapAxes := by
    intro a b h
    change ((a 1,a 0):ℝ×ℝ) = (b 1,b 0) at h
    ext i; fin_cases i
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  have hi : Injective (angleChartMatrix x d G e p) := by
    rw [angleChartMatrix_at x d G e he p hp]
    exact ec.comp (hr.comp sw)
  exact fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hi)
def anglePositiveLocus : Set (ℝ × capAttachmentTimeOpen x d) :=
  {p | ∃ e ∈ (sourceCapSurface x).core.orientation.charts,
    capAngleRaw x d G p ∈ e.source ∧ 0 < angleChartDensity x d G e p}
theorem anglePositive_iff (e : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (p : ℝ × capAttachmentTimeOpen x d) (hp : capAngleRaw x d G p ∈ e.source) :
    p ∈ anglePositiveLocus x d G ↔ 0 < angleChartDensity x d G e p := by
  refine ⟨?_,fun h => ⟨e,he,hp,h⟩⟩
  rintro ⟨f,hf,hs,hpos⟩
  obtain ⟨r,hr,eq⟩ := angleChartDensity_change x d G f e hf he p ⟨hs,hp⟩
  rw [eq]; exact mul_pos hr hpos
theorem outgoingAngleUniformSign (P : GP01Data x d G) :
    ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ ∀ (p : ℝ × capAttachmentTimeOpen x d) (e : SC),
      e ∈ (sourceCapSurface x).core.orientation.charts → capAngleRaw x d G p ∈ e.source →
      0 < r * angleChartDensity x d G e p := by
  let T := anglePositiveLocus x d G
  let := realAngleCylinder_preconnected x d
  have hcl : IsClopen T := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro p hp
      obtain ⟨e,he,hs⟩ := (sourceCapSurface x).core.orientation.covers (capAngleRaw x d G p)
      have ht : angleChartDensity x d G e p < 0 := lt_of_le_of_ne (le_of_not_gt (fun h => hp ((anglePositive_iff x d G e he p hs).mpr h))) (angleChartDensity_nonzero x d G P e he p hs)
      have h₁ := (angleChartDensity_cont x d G e he p hs).eventually (eventually_lt_nhds ht)
      have h₂ := (capAngleRaw_smooth x d G).continuous.continuousAt.eventually (e.open_source.mem_nhds hs)
      filter_upwards [h₁,h₂] with q hq hmem
      exact fun ht => (not_lt_of_ge hq.le) ((anglePositive_iff x d G e he q hmem).mp ht)
    · apply isOpen_iff_mem_nhds.mpr
      intro p hp
      obtain ⟨e,he,hs,hpos⟩ := hp
      have h₁ := (angleChartDensity_cont x d G e he p hs).eventually (eventually_gt_nhds hpos)
      have h₂ := (capAngleRaw_smooth x d G).continuous.continuousAt.eventually (e.open_source.mem_nhds hs)
      filter_upwards [h₁,h₂] with q hq hmem
      exact (anglePositive_iff x d G e he q hmem).mpr hq
  by_cases h : T.Nonempty
  · refine ⟨1,Or.inl rfl,?_⟩
    intro p e he hs; rw [one_mul]
    apply (anglePositive_iff x d G e he p hs).mp
    change p ∈ T; rw [hcl.eq_univ h]; trivial
  · refine ⟨-1,Or.inr rfl,?_⟩
    intro p e he hs
    have hn : ¬ 0 < angleChartDensity x d G e p := fun hp => h ⟨p,(anglePositive_iff x d G e he p hs).mpr hp⟩
    have ht := lt_of_le_of_ne (le_of_not_gt hn) (angleChartDensity_nonzero x d G P e he p hs)
    simp [ht]
#print axioms outgoingAngleUniformSign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
