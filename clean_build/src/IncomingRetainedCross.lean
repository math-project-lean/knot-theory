import K036ExplicitApplication
import K036IncomingRetainedTensor
import K036IncomingRetainedCap
import K036IncomingRetainedRegular

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9800
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace Knot036.SelectedOutput

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809 (incoming949Chart)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalFrame809
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product P026OriginalContext
open P037SameWitness P037PairedNative P037OriginalSourceSections P037OriginalFlat P037ActualNative
open P037IncomingGeometry P037IncomingAuxiliary P037MetricGluing
open P043RotationPhysicalCutoff P043OriginalIncomingCylinderTensor P043RotationNativeCoordinates
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hn : 0 < n) (w : Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (D26 : GG26Data x d S hS hAb anchor)
  {r : ℕ} (v : P043RotationFullOrderedSection.Data
    (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) r)
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) r)

local notation "ICS" => P037IncomingShort.chartedSpace x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "radial" => radialDiffeomorph x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "posting" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor w.B
local notation "bandCoord" => P043OriginalIncomingBandParameter.coordinate x d n S hn anchor w.B
local notation "oldCharts" => P043IncomingCylinderAtlas.oldCharts
local notation "oldCover" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "fZ" => fIncoming x d n S hn anchor w.B
local notation "gZ" => gIncoming x d n S hn anchor w.B
local notation "fN" => P043RotationIncomingCapCutoff.f x d n S hn anchor w.B
local notation "gN" => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B
local notation "phiC" => fC x d n S hn anchor w.B
local notation "psiC" => gC x d n S hn anchor w.B
local notation "known" => P043OriginalIncomingCylinderLocal.known x d n
local notation "V0" => InitialFibre x d S hS hAb anchor
local notation "leftChart" => incoming949Chart x d n S hn leftCenter
local notation "capCore" => capLeft x d n S hS hAb anchor hn w pos hR v D26 leftCenter
local notation "oldReturn" => Knot036.Atlas.runLinear
  (P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor w.B r) (k036_call (P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor w.B D26 (q := r)) [(capCore)])
local notation "retained" => k036_call (retain x d n S hS hAb anchor hn w pos hR (r := r)) [v, R]
local notation "readTensor" => k036_call (tensor x d n S hS hAb anchor hR tau (r := r)) [R, (retained), hn, w.B]

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

private theorem crossed_band_join {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (f g F G : ℝ) (t l r : V) (hf : f = F) (hg : g = G)
    (hl : l = g • (F • t)) (hr : r = f • (G • t)) : l = r := by
  subst F
  subst G
  exact hl.trans ((smul_comm g f t).trans hr.symm)

private theorem crossed_band (p : IncomingCylinder) (hp : p ∈ (known))
    (hf : (fZ) p ≠ 0) (hg : (gZ) p ≠ 0) (a : Fin r → Model 3 × ℝ) :
    (readTensor) p a =
      tangent x d S hS hAb anchor SphereTimeModel (oldCharts) (oldCover) (oldReturn) p a := by
  letI := ICS
  let L := (bandCoord)
  have hb := P043RotationCylinderTransitionBand.incoming x d n S hn anchor w.B p hf hg
  have hSource := P043OriginalIncomingBandParameter.coordinate_source x d n S hn anchor w.B
  have hs : p ∈ L.source :=
    Eq.mp (congrArg (fun A : Set IncomingCylinder => p ∈ A) hSource.symm) hb
  have ht := (incoming_lower_clock w.B.gamma w.B.gamma_pos).trans hb.1
  have hTime := hb.2.trans (incoming_upper_clock w.B.gamma w.B.gamma_pos)
  have hpA := incoming_high_active x d n p hp ht
  let z := L p
  have hzL : z ∈ L.target := L.map_source hs
  let slots : Fin r → E4 := fun j => mfderiv SphereTimeModel (𝓡 4) L p (a j)
  let β := (leftChart).projection z
  let value := initialFrame S hS hAb anchor (v.value (.inr (.inl leftCenter)) z slots)
  have hZ : (radial) ((posting) p) = z :=
    P043CoreIncomingBandCoordinates.coordinate_forward x d n S hn anchor w.B p hs
  have hzD := P043OriginalIncomingCanonicalRead.native_domain x d n S hn anchor w leftCenter z hzL
  have hPost := (congrArg (radial).symm hZ).symm.trans ((radial).symm_apply_apply ((posting) p))
  have hfN := P043CoreCapCylinderIncoming.match_source x d n S hn anchor w.B p
    (P043CoreIncomingBandCoordinates.coordinate_toCap_mem x d n S hn anchor w.B p hs)
  have hgN := P043CoreCapCylinderTransitionBand.Incoming.g_match x d n S hn anchor w.B p hTime
  have hfC := P043RotationIncomingMixed.cap_f_read x d n S anchor hn w leftCenter z hzD
  have hgC := P043RotationIncomingMixed.cap_g_read x d n S anchor hn w leftCenter z hzD
  have hF : (fZ) p = (phiC) β := hfN.trans ((congrArg (fN) hPost).symm.trans hfC)
  have hG : (gZ) p = (psiC) β := hgN.trans ((congrArg (gN) hPost).symm.trans hgC)
  have hLeft := k036_call (incoming_crossed_band_regular x d n S hS hAb anchor hn w pos hR tau (r := r)) [v, R, p, hpA, hs, a]
  have hRight := k036_call (incoming_crossed_band_cap x d n S hS hAb anchor hn w pos hR D26 (r := r)) [v, p, hs, a]
  p053_kernel_application (crossed_band_join ((fZ) p) ((gZ) p) ((phiC) β) ((psiC) β) value)
    [(readTensor) p a,
     tangent x d S hS hAb anchor SphereTimeModel (oldCharts) (oldCover) (oldReturn) p a,
     hF, hG, hLeft, hRight]

private theorem crossed_values {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (f g : ℝ) (l u t : W) (hu : u = f • t)
    (lf : f = 0 → l = 0) (lg : g = 0 → l = 0)
    (ug : f ≠ 0 → g = 0 → u = 0) (band : f ≠ 0 → g ≠ 0 → l = u) :
    l = u := by
  by_cases hf : f = 0
  · have h := hu.trans ((congrArg (fun k : ℝ => k • t) hf).trans (zero_smul ℝ t))
    exact (lf hf).trans h.symm
  by_cases hg : g = 0
  · exact (lg hg).trans (ug hf hg).symm
  exact band hf hg

private theorem crossed_pointwise (p : IncomingCylinder) (hp : p ∈ (known))
    (a : Fin r → Model 3 × ℝ) :
    (readTensor) p a =
      tangent x d S hS hAb anchor SphereTimeModel (oldCharts) (oldCover) (oldReturn) p a := by
  letI := ICS
  let value := (capCore).val () ((radial) ((posting) p))
    (fun j => mfderiv (𝓡 4) (𝓡 4) (radial) ((posting) p)
      (mfderiv SphereTimeModel (𝓡 4) (posting) p (a j)))
  have hRead := k036_call (incoming_crossed_cap_read x d n S hS hAb anchor hn w pos hR D26 (r := r))
    [v, p, a]
  let lf := fun hf : (fZ) p = 0 =>
    k036_call (incoming_crossed_tensor_zero_f x d n S hS hAb anchor hn w pos hR tau (r := r))
      [v, R, p, hp, hf, a]
  let lg := fun hg : (gZ) p = 0 =>
    k036_call (incoming_crossed_tensor_zero_g x d n S hS hAb anchor hn w pos hR tau (r := r))
      [v, R, p, hg, a]
  let ug := fun (hf : (fZ) p ≠ 0) (hg : (gZ) p = 0) =>
    k036_call (incoming_crossed_cap_zero_g x d n S hS hAb anchor hn w pos hR D26 (r := r))
      [v, p, hf, hg, a]
  let band := fun (hf : (fZ) p ≠ 0) (hg : (gZ) p ≠ 0) =>
    k036_call (crossed_band x d n S hS hAb anchor hn w pos hR tau D26 (r := r))
      [v, R, p, hp, hf, hg, a]
  p053_kernel_application (crossed_values (W := V0))
    [(fZ) p, (gZ) p, (readTensor) p a,
     tangent x d S hS hAb anchor SphereTimeModel (oldCharts) (oldCover) (oldReturn) p a,
     value, hRead, lf, lg, ug, band]

private theorem crossed_ext
    (s : OriginalCore S r R)
    (t : P043CoreCapCylinderIncoming.CylinderCore x d n S hS hAb anchor r)
    (h : ∀ p ∈ (known), ∀ a : Fin r → Model 3 × ℝ,
      tensor x d n S hS hAb anchor hR tau R s hn w.B p a =
        tangent x d S hS hAb anchor SphereTimeModel (oldCharts) (oldCover) t p a) :
    P043OriginalIncomingCylinderCore.core x d n S hS hAb anchor hR tau hn w R s = t := by
  let l := P043OriginalIncomingCylinderCore.core x d n S hS hAb anchor hR tau hn w R s
  have he (p : IncomingCylinder) (hp : p ∈ (known)) :
      tangent x d S hS hAb anchor SphereTimeModel (oldCharts) (oldCover) l p =
      tangent x d S hS hAb anchor SphereTimeModel (oldCharts) (oldCover) t p := by
    apply ContinuousMultilinearMap.ext
    intro a
    have hs := k036_call (P043OriginalIncomingCylinderCore.core_tangent_read
      x d n S hS hAb anchor hR tau hn w (r := r)) [R, s, p, hp, a]
    p053_kernel_application (@Eq.trans V0)
      [tangent x d S hS hAb anchor SphereTimeModel (oldCharts) (oldCover) l p a,
       tensor x d n S hS hAb anchor hR tau R s hn w.B p a,
       tangent x d S hS hAb anchor SphereTimeModel (oldCharts) (oldCover) t p a,
       hs, h p hp a]
  p053_kernel_application (P043NativeLocalTensorCore.core_ext_on_tangent x d S hS hAb anchor
    SphereTimeModel (q := r) (oldCharts) (oldCover) (known))
    [P043OriginalIncomingCylinderCore.chart_dense x d n S hS anchor hn w, l, t, he]

theorem incoming_retained_cross :
    P043OriginalIncomingCylinderCore.core x d n S hS hAb anchor hR tau hn w R
      (retain x d n S hS hAb anchor hn w pos hR v R) =
    Knot036.Atlas.runLinear (P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor w.B r)
      (P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor w.B D26
        (capLeft x d n S hS hAb anchor hn w pos hR v D26 leftCenter)) := by
  p053_kernel_application (crossed_ext x d n S hS hAb anchor hn w hR tau (r := r))
    [R, (retained), (oldReturn),
     k036_call (crossed_pointwise x d n S hS hAb anchor hn w pos hR tau D26 (r := r)) [v, R]]

#print axioms incoming_retained_cross

end Knot036.SelectedOutput
