import NativeGradient
import PhysicalQuadrant

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9600
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Set Filter Function Manifold
open scoped Topology ContDiff BigOperators Manifold
namespace Knot036.Cutoff

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open P037SameWitness P037ActualNative P037OriginalFlat P043RotationPhysicalCutoff

universe u

section Compact

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)
  (w : Paired x d n S hn anchor)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "aClosed" => w.Q.D7.native
local notation "mClosed" => w.Q.D8.metric
local notation "fClosed" => fC x d n S hn anchor w.B
local notation "gClosed" => gC x d n S hn anchor w.B


theorem closed_gradient :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : (aClosed).Chart) (z : (aClosed).Model), z ∈ (aClosed).domain i →
      (∑ j : Fin ((aClosed).dimension),
        ((fderiv ℝ (fun q => (fClosed) ((aClosed).projection i q)) z
          (Geometry.GG37.nativeMetricFrame (aClosed) (mClosed) i z j)) ^ 2 +
        (fderiv ℝ (fun q => (gClosed) ((aClosed).projection i q)) z
          (Geometry.GG37.nativeMetricFrame (aClosed) (mClosed) i z j)) ^ 2)) ≤
        C * (fClosed) ((aClosed).projection i z) * (gClosed) ((aClosed).projection i z) := by
  letI : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
    actualTwoCapAttachment_compactSpace x d S.completion
  have hf := P043CompactCutoffCovariantBounds.paired_f_smooth x d n S hn anchor w
  have hg := P043CompactCutoffCovariantBounds.paired_g_smooth x d n S hn anchor w
  exact native_gradient_bound_global (aClosed) w.Q.D7.laws (mClosed) (fClosed) (gClosed) hf hg
    (fun p => (Knot036.Quadrant.closed x d n S hn anchor w.B p).1.1)
    (fun p => (Knot036.Quadrant.closed x d n S hn anchor w.B p).2.1)
    (compact_circle x d n S hn anchor w.B) univ isCompact_univ
    (fun p hp => (hp (mem_univ p)).elim)

end Compact

section Cylinders

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [nonzeroN : NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (δ μ : ℝ)

local notation "fCyl" s => fCylinder x d n S hn anchor w.B s
local notation "gCyl" s => gCylinder x d n S hn anchor w.B s
local notation "transition" =>
  (univ : Set UnitS3) ×ˢ Icc (2+w.B.gamma/3) (2+2*w.B.gamma/3)

private theorem cutoff_read_pair {f g a b : ℝ} (hf : f = a) (hg : g = b) :
    a ^ 2 + b ^ 2 = f ^ 2 + g ^ 2 :=
  (congrArg₂ (fun u v : ℝ => u ^ 2 + v ^ 2) hf hg).symm

include nonzeroN in
private theorem cylinder_values (side : Bool) (p : UnitS3 × ℝ) :
    ((fCyl side) p ^ 2 + (gCyl side) p ^ 2 = 1) ∧
      (p.2 ≤ 2+w.B.gamma/3 → (fCyl side) p = 1 ∧ (gCyl side) p = 0) ∧
      (2+2*w.B.gamma/3 ≤ p.2 → (fCyl side) p = 0 ∧ (gCyl side) p = 1) := by
  cases side
  · have hex : ∃ q, P043PhysicalCylinderProjection.Incoming.projection n q = p :=
      P043PhysicalCylinderProjection.Incoming.projection_surjective n p
    let q := hex.choose
    have hq : P043PhysicalCylinderProjection.Incoming.projection n q = p := hex.choose_spec
    have hf := (incoming_f_physical x d n S hn anchor w.B q).trans
      (congrArg (fCyl false) hq)
    have hg := (incoming_g_physical x d n S hn anchor w.B q).trans
      (congrArg (gCyl false) hq)
    have htime : (P043PhysicalCylinderProjection.Incoming.projection n q).2 = p.2 :=
      congrArg (fun z : UnitS3 × ℝ => z.2) hq
    have ht : q.2 = p.2 := htime
    refine ⟨(cutoff_read_pair hf hg).trans (incoming_circle x d n S hn anchor w.B q), ?_, ?_⟩
    · intro hp
      have h := incoming_lower x d n S hn anchor w.B q (ht.le.trans hp)
      exact ⟨hf.symm.trans h.1,hg.symm.trans h.2⟩
    · intro hp
      have h := incoming_upper x d n S hn anchor w.B q (hp.trans ht.ge)
      exact ⟨hf.symm.trans h.1,hg.symm.trans h.2⟩
  · have hex : ∃ q, P043PhysicalCylinderProjection.Outgoing.projection x d n q = p :=
      P043PhysicalCylinderProjection.Outgoing.projection_surjective x d n p
    let q := hex.choose
    have hq : P043PhysicalCylinderProjection.Outgoing.projection x d n q = p := hex.choose_spec
    have hf := (outgoing_f_physical x d n S hn anchor w.B q).trans
      (congrArg (fCyl true) hq)
    have hg := (outgoing_g_physical x d n S hn anchor w.B q).trans
      (congrArg (gCyl true) hq)
    have htime : (P043PhysicalCylinderProjection.Outgoing.projection x d n q).2 = p.2 :=
      congrArg (fun z : UnitS3 × ℝ => z.2) hq
    have ht : q.2 = p.2 := htime
    refine ⟨(cutoff_read_pair hf hg).trans (outgoing_circle x d n S hn anchor w.B q), ?_, ?_⟩
    · intro hp
      have h := outgoing_lower x d n S hn anchor w.B q (ht.le.trans hp)
      exact ⟨hf.symm.trans h.1,hg.symm.trans h.2⟩
    · intro hp
      have h := outgoing_upper x d n S hn anchor w.B q (hp.trans ht.ge)
      exact ⟨hf.symm.trans h.1,hg.symm.trans h.2⟩

include nonzeroN in
private theorem cylinder_const (side : Bool) (p : UnitS3 × ℝ) (hp : p ∉ (transition)) :
    ∃ a b : ℝ, (fCyl side) =ᶠ[𝓝 p] (fun _ => a) ∧ (gCyl side) =ᶠ[𝓝 p] (fun _ => b) := by
  by_cases hlo : p.2 < 2+w.B.gamma/3
  · have h : ∀ᶠ q in 𝓝 p, (fCyl side) q = 1 ∧ (gCyl side) q = 0 := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hlo] with q hq
      exact (cylinder_values x d n hn S anchor w side q).2.1 hq.le
    exact ⟨1,0,h.mono (fun _ hq => hq.1),h.mono (fun _ hq => hq.2)⟩
  · have hhi : 2+2*w.B.gamma/3 < p.2 :=
      lt_of_not_ge (fun hh => hp ⟨mem_univ _,le_of_not_gt hlo,hh⟩)
    have h : ∀ᶠ q in 𝓝 p, (fCyl side) q = 0 ∧ (gCyl side) q = 1 := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hhi] with q hq
      exact (cylinder_values x d n hn S anchor w side q).2.2 hq.le
    exact ⟨0,1,h.mono (fun _ hq => hq.1),h.mono (fun _ hq => hq.2)⟩

include nonzeroN in
private theorem incoming_nonneg (p : UnitS3 × ℝ) :
    0 ≤ (fCyl false) p ∧ 0 ≤ (gCyl false) p := by
  have hex : ∃ q, P043PhysicalCylinderProjection.Incoming.projection n q = p :=
    P043PhysicalCylinderProjection.Incoming.projection_surjective n p
  let q := hex.choose
  have hq : P043PhysicalCylinderProjection.Incoming.projection n q = p := hex.choose_spec
  have hf := (incoming_f_physical x d n S hn anchor w.B q).trans
    (congrArg (fCyl false) hq)
  have hg := (incoming_g_physical x d n S hn anchor w.B q).trans
    (congrArg (gCyl false) hq)
  have h := Knot036.Quadrant.incoming x d n S hn anchor w.B q
  exact ⟨h.1.1.trans_eq hf,
    h.2.1.trans_eq hg⟩

include nonzeroN in
private theorem outgoing_nonneg (p : UnitS3 × ℝ) :
    0 ≤ (fCyl true) p ∧ 0 ≤ (gCyl true) p := by
  have hex : ∃ q, P043PhysicalCylinderProjection.Outgoing.projection x d n q = p :=
    P043PhysicalCylinderProjection.Outgoing.projection_surjective x d n p
  let q := hex.choose
  have hq : P043PhysicalCylinderProjection.Outgoing.projection x d n q = p := hex.choose_spec
  have hf := (outgoing_f_physical x d n S hn anchor w.B q).trans
    (congrArg (fCyl true) hq)
  have hg := (outgoing_g_physical x d n S hn anchor w.B q).trans
    (congrArg (gCyl true) hq)
  have h := Knot036.Quadrant.outgoing x d n S hn anchor w.B q
  exact ⟨h.1.1.trans_eq hf,
    h.2.1.trans_eq hg⟩

local notation "incomingChannel" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ μ
local notation "outgoingChannel" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 δ μ
local notation "aIn" => (incomingChannel).atlas
local notation "aOut" => (outgoingChannel).atlas
local notation "mIn" => (incomingChannel).metric
local notation "mOut" => (outgoingChannel).metric

private theorem incoming_chart_smooth (i : P043IncomingCylinderAtlas.ChartIndex) :
    ContDiffOn ℝ ∞ (fun z => (fCyl false)
      (P043PhysicalCylinderProjection.Incoming.projection n ((P043IncomingCylinderAtlas.charts n i).symm z)))
      (P043IncomingCylinderAtlas.charts n i).target ∧
    ContDiffOn ℝ ∞ (fun z => (gCyl false)
      (P043PhysicalCylinderProjection.Incoming.projection n ((P043IncomingCylinderAtlas.charts n i).symm z)))
      (P043IncomingCylinderAtlas.charts n i).target := by
  let E := (P043IncomingCylinderAtlas.charts n i).symm
  have hf := ((incoming_f_smooth x d n S hn anchor w.B).comp_contMDiffOn E.contMDiffOn_toFun).contDiffOn
  have hg := ((incoming_g_smooth x d n S hn anchor w.B).comp_contMDiffOn E.contMDiffOn_toFun).contDiffOn
  exact ⟨hf.congr (fun z _ => (incoming_f_physical x d n S hn anchor w.B (E z)).symm),
    hg.congr (fun z _ => (incoming_g_physical x d n S hn anchor w.B (E z)).symm)⟩

local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

include hS in
private theorem outgoing_chart_smooth (i : P043OutgoingCylinderAtlas.ChartIndex x d n hn) :
    ContDiffOn ℝ ∞ (fun z => (fCyl true)
      (P043PhysicalCylinderProjection.Outgoing.projection x d n ((P043OutgoingCylinderAtlas.charts x d n hn i).symm z)))
      (P043OutgoingCylinderAtlas.charts x d n hn i).target ∧
    ContDiffOn ℝ ∞ (fun z => (gCyl true)
      (P043PhysicalCylinderProjection.Outgoing.projection x d n ((P043OutgoingCylinderAtlas.charts x d n hn i).symm z)))
      (P043OutgoingCylinderAtlas.charts x d n hn i).target := by
  letI := outgoingBoundaryChartedSpace x d n hn
  let E := (P043OutgoingCylinderAtlas.charts x d n hn i).symm
  have hf := ((outgoing_f_smooth x d n S hn anchor w.B hS).comp_contMDiffOn E.contMDiffOn_toFun).contDiffOn
  have hg := ((outgoing_g_smooth x d n S hn anchor w.B hS).comp_contMDiffOn E.contMDiffOn_toFun).contDiffOn
  exact ⟨hf.congr (fun z _ => (outgoing_f_physical x d n S hn anchor w.B (E z)).symm),
    hg.congr (fun z _ => (outgoing_g_physical x d n S hn anchor w.B (E z)).symm)⟩


theorem incoming_gradient :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : (aIn).Chart) (z : (aIn).Model), z ∈ (aIn).domain i →
      (∑ j : Fin ((aIn).dimension),
        ((fderiv ℝ (fun q => (fCyl false) ((aIn).projection i q)) z
          (Geometry.GG37.nativeMetricFrame (aIn) (mIn) i z j)) ^ 2 +
        (fderiv ℝ (fun q => (gCyl false) ((aIn).projection i q)) z
          (Geometry.GG37.nativeMetricFrame (aIn) (mIn) i z j)) ^ 2)) ≤
        C * (fCyl false) ((aIn).projection i z) * (gCyl false) ((aIn).projection i z) := by
  have hSmooth := incoming_chart_smooth x d n hn S anchor w
  have hNonneg := incoming_nonneg x d n hn S anchor w
  exact native_gradient_bound_global (M := UnitS3 × ℝ) (aIn) (incomingChannel).atlasLaws (mIn)
    (fCyl false) (gCyl false) (fun i => (hSmooth i).1) (fun i => (hSmooth i).2)
    (fun p => (hNonneg p).1) (fun p => (hNonneg p).2)
    (fun p => (cylinder_values x d n hn S anchor w false p).1)
    (transition) (isCompact_univ.prod isCompact_Icc)
    (cylinder_const x d n hn S anchor w false)


theorem outgoing_gradient :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : (aOut).Chart) (z : (aOut).Model), z ∈ (aOut).domain i →
      (∑ j : Fin ((aOut).dimension),
        ((fderiv ℝ (fun q => (fCyl true) ((aOut).projection i q)) z
          (Geometry.GG37.nativeMetricFrame (aOut) (mOut) i z j)) ^ 2 +
        (fderiv ℝ (fun q => (gCyl true) ((aOut).projection i q)) z
          (Geometry.GG37.nativeMetricFrame (aOut) (mOut) i z j)) ^ 2)) ≤
        C * (fCyl true) ((aOut).projection i z) * (gCyl true) ((aOut).projection i z) := by
  have hSmooth := outgoing_chart_smooth x d n hn S hS anchor w
  have hNonneg := outgoing_nonneg x d n hn S anchor w
  exact native_gradient_bound_global (M := UnitS3 × ℝ) (aOut) (outgoingChannel).atlasLaws (mOut)
    (fCyl true) (gCyl true) (fun i => (hSmooth i).1) (fun i => (hSmooth i).2)
    (fun p => (hNonneg p).1) (fun p => (hNonneg p).2)
    (fun p => (cylinder_values x d n hn S anchor w true p).1)
    (transition) (isCompact_univ.prod isCompact_Icc)
    (cylinder_const x d n hn S anchor w true)

end Cylinders

#print axioms closed_gradient
#print axioms incoming_gradient
#print axioms outgoing_gradient


end Knot036.Cutoff
end
