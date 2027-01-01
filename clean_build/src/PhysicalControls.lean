import K036CapSquareReads
import NeckPieces
import PhysicalGradient
import PhysicalSlots
import PointSymbol
import CapVanishing
/-! Actual six pieces in the low graph presentation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 12288
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
namespace Knot036.Cutoff
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.P043OriginalWeight
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure
open ActualReferencePairClosure ActualReferencePairFredholm
open P036OriginalTargetDensity P043OriginalProductCores
attribute [local instance] originalA07Add originalA07Module

open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P043NativeChannelCores P053N12OriginalCoreDefect
open Excision Excision.Piece
attribute [local instance] originalSourceAdd originalSourceModule originalTargetAdd originalTargetModule
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
  (hD : actualGraphRealizes S 0 D0)

local notation "rate" => effectiveRate (reducible:=fun _ => True) (delta:=S.delta)
local notation "μ₀" => (fun side : Bool => -rate side)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=fun _ => True) (mu:=μ₀)
local notation "C" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=μ₀) (pos:=pos) (hReduction:=hR)
local notation "D" => P043N01ActualChannels.cylinders (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (hphi:=hphi) (mu:=μ₀)


open P036OriginalTargetDensity P043ChannelMeasureTransport
open P043RotationPhysicalCutoff
open KnotHolonomy.Dots.Development.ImmersedCobordism

def PointBound (Y : OriginalNativeAnalyticChannel) (f k : Y.Base → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ t p m, SymbolAt Y t f p m → targetEnergy Y 0 t p ≤ c * (k p * m)

private theorem grant (Y : OriginalNativeAnalyticChannel) (f g : Y.Base → ℝ)
    (hlaw : PositiveStar Y)
    (hfg : ∀ p, f p ∈ Set.Icc (0:ℝ) 1 ∧ g p ∈ Set.Icc (0:ℝ) 1)
    (hb : ∃ c : ℝ, 0 ≤ c ∧ ∀ i z, z ∈ Y.atlas.domain i →
      (∑ j : Fin Y.atlas.dimension,
        (((slope Y f i z) (Geometry.GG37.nativeMetricFrame Y.atlas Y.metric i z j)) ^ 2 +
         ((slope Y g i z) (Geometry.GG37.nativeMetricFrame Y.atlas Y.metric i z j)) ^ 2)) ≤
        c * f (Y.atlas.projection i z) * g (Y.atlas.projection i z)) :
    (PointBound Y f f ∧ PointBound Y g g) ∧ (PointBound Y f g ∧ PointBound Y g f) := by
  obtain ⟨a,b,c,e⟩ := slope_pair Y f g hfg hb
  exact ⟨⟨bound_symbol Y hlaw f f a,bound_symbol Y hlaw g g e⟩,
     ⟨bound_symbol Y hlaw f g b,bound_symbol Y hlaw g f c⟩⟩

local notation "fc" => fC x d n S hn anchor w.B
local notation "gc" => gC x d n S hn anchor w.B
local notation "fz" i:arg => fCylinder x d n S hn anchor w.B i
local notation "gz" i:arg => gCylinder x d n S hn anchor w.B i

theorem closed_controls :
    PointBound (C) (fc) (fc) ∧ PointBound (C) (gc) (gc) := by
  have hl := closed_energy_law x d n S hS hAb pos anchor hn w hR hphi
  have hf := Quadrant.closed x d n S hn anchor w.B
  have hg := closed_gradient x d n S hn anchor w
  exact (grant (C) (fc) (gc) hl hf hg).1

include hn in
theorem cylinder_quadrant (i : Bool) (p : UnitS3 × ℝ) :
    (fz i) p ∈ Set.Icc (0:ℝ) 1 ∧ (gz i) p ∈ Set.Icc (0:ℝ) 1 := by
  cases i
  · let h := P043PhysicalCylinderProjection.Incoming.projection_surjective n p
    let q := h.choose
    have hf := (incoming_f_physical x d n S hn anchor w.B q).trans
      (congrArg (fz false) h.choose_spec)
    have hg := (incoming_g_physical x d n S hn anchor w.B q).trans
      (congrArg (gz false) h.choose_spec)
    have hq := Quadrant.incoming x d n S hn anchor w.B q
    exact ⟨Eq.mp (congrArg (fun a : ℝ => a ∈ Set.Icc (0:ℝ) 1) hf) hq.1,
      Eq.mp (congrArg (fun a : ℝ => a ∈ Set.Icc (0:ℝ) 1) hg) hq.2⟩
  · let h := P043PhysicalCylinderProjection.Outgoing.projection_surjective x d n p
    let q := h.choose
    have hf := (outgoing_f_physical x d n S hn anchor w.B q).trans
      (congrArg (fz true) h.choose_spec)
    have hg := (outgoing_g_physical x d n S hn anchor w.B q).trans
      (congrArg (gz true) h.choose_spec)
    have hq := Quadrant.outgoing x d n S hn anchor w.B q
    exact ⟨Eq.mp (congrArg (fun a : ℝ => a ∈ Set.Icc (0:ℝ) 1) hf) hq.1,
      Eq.mp (congrArg (fun a : ℝ => a ∈ Set.Icc (0:ℝ) 1) hg) hq.2⟩

theorem incoming_controls :
    PointBound (D false) (fz false) (gz false) ∧ PointBound (D false) (gz false) (fz false) := by
  have hl := incoming_energy_law x d n S hS hAb anchor hn w D26 hphi
  have hf := cylinder_quadrant x d n S anchor hn w false
  have hg := incoming_gradient x d n hn S hS hAb anchor w D26 (rate false) (-rate false)
  exact (grant (D false) (fz false) (gz false) hl hf hg).2

theorem outgoing_controls :
    PointBound (D true) (fz true) (gz true) ∧ PointBound (D true) (gz true) (fz true) := by
  have hl := outgoing_energy_law x d n S hS hAb anchor hn w D26 hphi
  have hf := cylinder_quadrant x d n S anchor hn w true
  have hg := outgoing_gradient x d n hn S hS hAb anchor w D26 (rate true) (-rate true)
  exact (grant (D true) (fz true) (gz true) hl hf hg).2

#print axioms PointBound
#print axioms closed_controls
#print axioms cylinder_quadrant
#print axioms incoming_controls
#print axioms outgoing_controls
end Knot036.Cutoff
end
