import KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
import KnotHolonomy.ContractRevision20261021.CovariantSobolev
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
The actual original physical tail and the actual original product tail
carry inverse L2 coefficient pullbacks.  Both measure-preserving maps
are supplied from the original metric/volume conditions and the literal
end inverse.  The same maps act on every component of the original
finite whole-jet coefficient array.

These are coefficient-array isometries.  Equality with differentiated
transported tensors, full orbifold core transport, and closed graph
transport are separate obligations; none is assumed or claimed here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
open Set Function Bundle Manifold Filter MeasureTheory Topology
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261109.SourceActualEndL2Transport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry NativeProductEndSmoothOneForm NativeProductEndInverse
open PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- Totalization outside the end is only a measurable anchor; it does not
change either original end map. -/
theorem physicalEndRetraction_measurable (side : Bool)
    (anchor : physicalEndOpen G side) :
    Measurable (physicalEndRetraction G side anchor) := by
  classical
  have hm : Measurable (fun q : ASDGeometry.Complement G =>
      if q ∈ physicalEndOpen G side then q else anchor.val) :=
    Measurable.ite (physicalEndOpen G side).isOpen.measurableSet
      measurable_id measurable_const
  have hh (q : ASDGeometry.Complement G) :
      (if q ∈ physicalEndOpen G side then q else anchor.val) ∈ physicalEndOpen G side := by
    split_ifs with hq
    · exact hq
    · exact anchor.property
  convert hm.subtype_mk (h := hh) using 1
  funext q
  apply Subtype.ext
  by_cases hq : q ∈ physicalEndOpen G side <;>
    simp [physicalEndRetraction,hq]

/-- The literal original inverse is globally measurable, including its
unchanged measurable totalization outside the chosen physical end. -/
theorem nativeProductEndParameter_measurable (side : Bool)
    (anchor : physicalEndOpen G side) :
    Measurable (nativeProductEndParameter G side anchor) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hr := physicalEndRetraction_measurable G side anchor
  exact ((physicalEndBoundary_contMDiff G side).continuous.measurable.comp hr).prodMk
    (measurable_snd.comp ((physicalEndParameter_contMDiff G side).continuous.measurable.comp hr))

def actualPhysicalTail (side : Bool) : Set (ASDGeometry.Complement G) :=
  nativeProductEndPoint G side '' nativeProductEndTail K side

theorem actualPhysicalTail_measurable (side : Bool) :
    MeasurableSet (actualPhysicalTail G side) :=
  (nativeProductEndPoint_isOpenEmbedding G side).measurableEmbedding.measurableSet_image.mpr
    (nativeProductEndTail_measurable K side)

variable (nu : ℕ) (D : ASDGeometry.MetricData G)
  (hD : ASDGeometry.MetricConditions G nu D)
  (mu : ASDGeometry.VolumeMeasure G)
  (hmu : ASDGeometry.MetricVolumeCondition G D.metric mu) (z0 : Circle)

include hD hmu z0 in
/-- Inverse measure preservation is a consequence of the original forward
measure formula and the actual global left inverse, not a new hypothesis. -/
theorem nativeProductEndParameter_tail_measurePreserving (side : Bool)
    (anchor : physicalEndOpen G side) :
    MeasurePreserving (nativeProductEndParameter G side anchor)
      (mu.restrict (actualPhysicalTail G side))
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have hP := nativeProductEndPoint_tail_measurePreserving G nu D hD mu hmu z0 side
  have hr := nativeProductEndParameter_measurable G side anchor
  refine ⟨hr,?_⟩
  change Measure.map (nativeProductEndParameter G side anchor)
    (mu.restrict (nativeProductEndPoint G side '' nativeProductEndTail K side)) = _
  rw [←hP.map_eq,Measure.map_map hr hP.measurable]
  have hi : nativeProductEndParameter G side anchor ∘ nativeProductEndPoint G side = id :=
    funext (nativeProductEndParameter_point G side anchor)
  rw [hi,Measure.map_id]

/-- The other inverse identity holds on the literal measured physical
end, hence almost everywhere for the actual restricted volume. -/
theorem nativeProductEndPoint_parameter_tail_ae (side : Bool)
    (anchor : physicalEndOpen G side) :
    ∀ᵐ q ∂mu.restrict (actualPhysicalTail G side),
      nativeProductEndPoint G side (nativeProductEndParameter G side anchor q) = q := by
  filter_upwards [ae_restrict_mem (actualPhysicalTail_measurable G side)] with q hq
  obtain ⟨p,hpt,rfl⟩ := hq
  rw [nativeProductEndParameter_point]

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualEndL2Pullback (side : Bool) :
    Lp E 2 (mu.restrict (actualPhysicalTail G side)) →ₗᵢ[ℝ]
      Lp E 2 (nativeProductEndTailMeasure K (nu : ℝ) side) :=
  Lp.compMeasurePreservingₗᵢ ℝ (nativeProductEndPoint G side)
    (nativeProductEndPoint_tail_measurePreserving G nu D hD mu hmu z0 side)

def actualEndL2Pushforward (side : Bool) (anchor : physicalEndOpen G side) :
    Lp E 2 (nativeProductEndTailMeasure K (nu : ℝ) side) →ₗᵢ[ℝ]
      Lp E 2 (mu.restrict (actualPhysicalTail G side)) :=
  Lp.compMeasurePreservingₗᵢ ℝ (nativeProductEndParameter G side anchor)
    (nativeProductEndParameter_tail_measurePreserving G nu D hD mu hmu z0 side anchor)

theorem actualEndL2Pullback_coe_ae (side : Bool)
    (f : Lp E 2 (mu.restrict (actualPhysicalTail G side))) :
    actualEndL2Pullback G nu D hD mu hmu z0 E side f =ᵐ[
      nativeProductEndTailMeasure K (nu : ℝ) side] f ∘ nativeProductEndPoint G side :=
  Lp.coeFn_compMeasurePreserving f
    (nativeProductEndPoint_tail_measurePreserving G nu D hD mu hmu z0 side)

theorem actualEndL2Pushforward_coe_ae (side : Bool) (anchor : physicalEndOpen G side)
    (f : Lp E 2 (nativeProductEndTailMeasure K (nu : ℝ) side)) :
    actualEndL2Pushforward G nu D hD mu hmu z0 E side anchor f =ᵐ[
      mu.restrict (actualPhysicalTail G side)] f ∘ nativeProductEndParameter G side anchor :=
  Lp.coeFn_compMeasurePreserving f
    (nativeProductEndParameter_tail_measurePreserving G nu D hD mu hmu z0 side anchor)

theorem actualEndL2Pushforward_pullback (side : Bool) (anchor : physicalEndOpen G side)
    (f : Lp E 2 (mu.restrict (actualPhysicalTail G side))) :
    actualEndL2Pushforward G nu D hD mu hmu z0 E side anchor
      (actualEndL2Pullback G nu D hD mu hmu z0 E side f) = f := by
  apply Lp.ext
  have hr := nativeProductEndParameter_tail_measurePreserving G nu D hD mu hmu z0 side anchor
  have hp := actualEndL2Pullback_coe_ae G nu D hD mu hmu z0 E side f
  filter_upwards [actualEndL2Pushforward_coe_ae G nu D hD mu hmu z0 E side anchor
    (actualEndL2Pullback G nu D hD mu hmu z0 E side f),
    hr.quasiMeasurePreserving.ae hp,
    nativeProductEndPoint_parameter_tail_ae G mu side anchor] with q hq hpq hiq
  exact hq.trans (hpq.trans (congrArg f hiq))

theorem actualEndL2Pullback_pushforward (side : Bool) (anchor : physicalEndOpen G side)
    (f : Lp E 2 (nativeProductEndTailMeasure K (nu : ℝ) side)) :
    actualEndL2Pullback G nu D hD mu hmu z0 E side
      (actualEndL2Pushforward G nu D hD mu hmu z0 E side anchor f) = f := by
  apply Lp.ext
  have hP := nativeProductEndPoint_tail_measurePreserving G nu D hD mu hmu z0 side
  have hr := actualEndL2Pushforward_coe_ae G nu D hD mu hmu z0 E side anchor f
  filter_upwards [actualEndL2Pullback_coe_ae G nu D hD mu hmu z0 E side
    (actualEndL2Pushforward G nu D hD mu hmu z0 E side anchor f),
    hP.quasiMeasurePreserving.ae hr] with p hp hrp
  exact hp.trans (hrp.trans (congrArg f (nativeProductEndParameter_point G side anchor p)))

/-- Actual two-sided coefficient isometry, retaining the original metric
and volume on both sides. -/
def actualEndL2Equiv (side : Bool) (anchor : physicalEndOpen G side) :
    Lp E 2 (mu.restrict (actualPhysicalTail G side)) ≃ₗᵢ[ℝ]
      Lp E 2 (nativeProductEndTailMeasure K (nu : ℝ) side) where
  toLinearEquiv :=
    { toLinearMap := (actualEndL2Pullback G nu D hD mu hmu z0 E side).toLinearMap
      invFun := actualEndL2Pushforward G nu D hD mu hmu z0 E side anchor
      left_inv := actualEndL2Pushforward_pullback G nu D hD mu hmu z0 E side anchor
      right_inv := actualEndL2Pullback_pushforward G nu D hD mu hmu z0 E side anchor }
  norm_map' := (actualEndL2Pullback G nu D hD mu hmu z0 E side).norm_map

/-- The original finite whole-jet array carrier is transported component
by component.  This theorem does not identify these arrays with the jets
of a transported tensor. -/
def actualEndJetL2Equiv (side : Bool) (anchor : physicalEndOpen G side) (n r p k : ℕ) :
    CovariantSobolev.JetL2 (n := n) (r := r)
      (mu.restrict (actualPhysicalTail G side)) p k ≃ₗᵢ[ℝ]
    CovariantSobolev.JetL2 (n := n) (r := r)
      (nativeProductEndTailMeasure K (nu : ℝ) side) p k :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j : Fin (k+1) =>
    actualEndL2Equiv G nu D hD mu hmu z0
      (CovariantSobolev.JetValue (n := n) (r := r) p j.val) side anchor)

section TwoOriginalEnds
variable {d₁ d₂ : ImmersedDisk K}
  (G₁ : Completion.Geometry d₁) (G₂ : Completion.Geometry d₂)
  (D₁ : ASDGeometry.MetricData G₁) (D₂ : ASDGeometry.MetricData G₂)
  (hD₁ : ASDGeometry.MetricConditions G₁ nu D₁)
  (hD₂ : ASDGeometry.MetricConditions G₂ nu D₂)
  (mu₁ : ASDGeometry.VolumeMeasure G₁) (mu₂ : ASDGeometry.VolumeMeasure G₂)
  (hmu₁ : ASDGeometry.MetricVolumeCondition G₁ D₁.metric mu₁)
  (hmu₂ : ASDGeometry.MetricVolumeCondition G₂ D₂.metric mu₂)

/-- Two actual original physical ends are identified through their SAME
literal boundary and product-tail measure. Neither volume is replaced. -/
def actualTwoEndL2Equiv (side : Bool)
    (anchor₁ : physicalEndOpen G₁ side) (anchor₂ : physicalEndOpen G₂ side) :
    Lp E 2 (mu₁.restrict (actualPhysicalTail G₁ side)) ≃ₗᵢ[ℝ]
      Lp E 2 (mu₂.restrict (actualPhysicalTail G₂ side)) :=
  (actualEndL2Equiv G₁ nu D₁ hD₁ mu₁ hmu₁ z0 E side anchor₁).trans
    (actualEndL2Equiv G₂ nu D₂ hD₂ mu₂ hmu₂ z0 E side anchor₂).symm

/-- Physical readback of the constructed two-space L2 map. This is the
actual inverse collar map on coefficients, with no assumed intertwiner. -/
theorem actualTwoEndL2Equiv_coe_ae (side : Bool)
    (anchor₁ : physicalEndOpen G₁ side) (anchor₂ : physicalEndOpen G₂ side)
    (f : Lp E 2 (mu₁.restrict (actualPhysicalTail G₁ side))) :
    actualTwoEndL2Equiv nu z0 E G₁ G₂ D₁ D₂ hD₁ hD₂ mu₁ mu₂ hmu₁ hmu₂
      side anchor₁ anchor₂ f =ᵐ[mu₂.restrict (actualPhysicalTail G₂ side)]
      fun q => f (nativeProductEndPoint G₁ side (nativeProductEndParameter G₂ side anchor₂ q)) := by
  change actualEndL2Pushforward G₂ nu D₂ hD₂ mu₂ hmu₂ z0 E side anchor₂
    (actualEndL2Pullback G₁ nu D₁ hD₁ mu₁ hmu₁ z0 E side f) =ᵐ[_] _
  have hr := nativeProductEndParameter_tail_measurePreserving G₂ nu D₂ hD₂ mu₂ hmu₂ z0 side anchor₂
  filter_upwards [actualEndL2Pushforward_coe_ae G₂ nu D₂ hD₂ mu₂ hmu₂ z0 E side anchor₂
      (actualEndL2Pullback G₁ nu D₁ hD₁ mu₁ hmu₁ z0 E side f),
    hr.quasiMeasurePreserving.ae
      (actualEndL2Pullback_coe_ae G₁ nu D₁ hD₁ mu₁ hmu₁ z0 E side f)] with q hq hread
  exact hq.trans hread

/-- The same actual two-space transport on the original finite
coefficient-array carrier; no derivative or core identification is hidden. -/
def actualTwoEndJetL2Equiv (side : Bool)
    (anchor₁ : physicalEndOpen G₁ side) (anchor₂ : physicalEndOpen G₂ side) (n r p k : ℕ) :
    CovariantSobolev.JetL2 (n := n) (r := r)
      (mu₁.restrict (actualPhysicalTail G₁ side)) p k ≃ₗᵢ[ℝ]
    CovariantSobolev.JetL2 (n := n) (r := r)
      (mu₂.restrict (actualPhysicalTail G₂ side)) p k :=
  (actualEndJetL2Equiv G₁ nu D₁ hD₁ mu₁ hmu₁ z0 side anchor₁ n r p k).trans
    (actualEndJetL2Equiv G₂ nu D₂ hD₂ mu₂ hmu₂ z0 side anchor₂ n r p k).symm

end TwoOriginalEnds

#print axioms nativeProductEndParameter_tail_measurePreserving
#print axioms actualEndL2Equiv
#print axioms actualEndJetL2Equiv
#print axioms actualTwoEndL2Equiv_coe_ae
#print axioms actualTwoEndJetL2Equiv

end KnotHolonomy.ContractRevision20261109.SourceActualEndL2Transport
