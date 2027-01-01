import K036ExplicitApplication
import K036TargetAllOrders
import AtlasSquare
import CylinderToNativeCap
import LeftCapTarget
import RetainedLift
import CylinderReturnSD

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
local notation "gN" => P043RotationIncomingCapCutoff.g x d n S hn anchor w.B
local notation "psiC" => gC x d n S hn anchor w.B
local notation "V0" => InitialFibre x d S hS hAb anchor
local notation "leftChart" => incoming949Chart x d n S hn leftCenter
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

theorem incoming_upper_clock (g : ℝ) (hg : 0 < g) : 2 + 2*g/3 < 2 + g := by
  linarith only [hg]

section ReturnRead

variable (B : GG41OriginalSelection x d n S hn anchor)

local notation "shortCS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "rhoB" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "postB" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "weightB" => fIncoming x d n S hn anchor B

local notation "capAtlasB" => P037OrientedGeometry.charts (𝓡 4)
  (P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le)
  (P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le)
local notation "capCoverB" => P037OrientedGeometry.charts_cover (𝓡 4)
  (P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le)
  (P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le)
  (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
local notation "shortCoreB" => P043CoreCapCylinderIncoming.CapCore x d n S hn hS hAb anchor B r
local notation "quotCore" => P043RotationIncomingEnergy.QuotientCore x d n S hS hAb anchor D26 r

-- The cylinder comparison needs no quotient, left centre, or coefficient section.
private def cylinderValue (s : shortCoreB) (p : IncomingCylinder) :
    ContinuousMultilinearMap ℝ (fun _ : Fin r => Model 3 × ℝ) V0 := by
  p053_kernel_application (tangent x d S hS hAb anchor SphereTimeModel (oldCharts) (oldCover) (q := r))
    [Knot036.Atlas.runLinear (P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor B r) s, p]

private theorem paired_read_only (s : shortCoreB)
    (p : IncomingCylinder) (a : Fin r → Model 3 × ℝ) :
    letI := shortCS
    cylinderValue x d n S hS hAb anchor hn (r := r) B s p a =
      (weightB) p • tangent x d S hS hAb anchor (𝓡 4) (capAtlasB) (capCoverB) s ((postB) p)
        (fun j => mfderiv SphereTimeModel (𝓡 4) (postB) p (a j)) := by
  letI := shortCS
  p053_kernel_application (P043PartialCopyReadbacks.pairedCore_tangent x d S hS hAb anchor
    (𝓡 4) SphereTimeModel (capAtlasB) (capCoverB) (oldCharts) (oldCover) (postB) (q := r))
    [s, (weightB), P043RotationIncomingCapCutoff.f x d n S hn anchor B,
     incoming_f_smooth x d n S hn anchor B,
     P043CoreCapCylinderSupport.Incoming.cylinder_f_support x d n S hn anchor B,
     P043CoreCapCylinderSupport.Incoming.cap_f_support x d n S hn anchor B,
     P043CoreCapCylinderIncoming.match_source x d n S hn anchor B, p, a]

private def oldIncoming (c : quotCore) : shortCoreB := by
  p053_kernel_application (P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor B D26 (q := r))
    [c]

private theorem old_incoming_read (c : quotCore) (p : IncomingCylinder) (aN : Fin r → E4) :
    letI := shortCS
    tangent x d S hS hAb anchor (𝓡 4) (capAtlasB) (capCoverB)
      (oldIncoming x d n S hS hAb anchor hn D26 (r := r) B c) ((postB) p) aN =
      c.val () ((rhoB) ((postB) p))
        (fun j => mfderiv (𝓡 4) (𝓡 4) (rhoB) ((postB) p) (aN j)) := by
  letI := shortCS
  let aE : Fin r → E4 := fun j => mfderiv (𝓡 4) (𝓡 4) (rhoB) ((postB) p) (aN j)
  let oldIn := oldIncoming x d n S hS hAb anchor hn D26 (r := r) B c
  have hFrame := k036_call (tangent_of_globalField x d S hS hAb anchor
    (𝓡 4) (capAtlasB) (capCoverB) (q := r)) [oldIn, (rhoB), (postB) p, aN]
  have hField := DFunLike.congr_fun
    (k036_call (P043RotationIncomingEnergy.oldCore_global x d n hn S hS hAb anchor
      B D26 (q := r)) [c, (rhoB) ((postB) p)]) aE
  p053_kernel_application (hFrame.trans hField) []

private theorem cap_weighted_eq {W : Type*} [SMul ℝ W] (k : ℝ) (l m u : W)
    (hl : l = k • m) (hm : m = u) : l = k • u :=
  hl.trans (congrArg (fun b : W => k • b) hm)

private theorem combined_return_read (c : quotCore) (p : IncomingCylinder)
    (a : Fin r → Model 3 × ℝ) :
    letI := shortCS
    cylinderValue x d n S hS hAb anchor hn (r := r) B
      (oldIncoming x d n S hS hAb anchor hn D26 (r := r) B c) p a =
      (weightB) p • c.val () ((rhoB) ((postB) p))
        (fun j => mfderiv (𝓡 4) (𝓡 4) (rhoB) ((postB) p)
          (mfderiv SphereTimeModel (𝓡 4) (postB) p (a j))) := by
  letI := shortCS
  let s := oldIncoming x d n S hS hAb anchor hn D26 (r := r) B c
  let aN : Fin r → E4 := fun j => mfderiv SphereTimeModel (𝓡 4) (postB) p (a j)
  let aE : Fin r → E4 := fun j => mfderiv (𝓡 4) (𝓡 4) (rhoB) ((postB) p) (aN j)
  have hL := k036_call (paired_read_only x d n S hS hAb anchor hn (r := r)) [B, s, p, a]
  have hRho := k036_call (old_incoming_read x d n S hS hAb anchor hn D26 (r := r)) [B, c, p, aN]
  p053_kernel_application (cap_weighted_eq (W := V0))
    [(weightB) p, cylinderValue x d n S hS hAb anchor hn (r := r) B s p a,
     tangent x d S hS hAb anchor (𝓡 4) (capAtlasB) (capCoverB) s ((postB) p) aN,
     c.val () ((rhoB) ((postB) p)) aE, hL, hRho]

end ReturnRead

private def retainedLeftCore
    (v0 : P043RotationFullOrderedSection.Data
      (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR) r) :
    P043RotationIncomingEnergy.QuotientCore x d n S hS hAb anchor D26 r := by
  p053_kernel_application (capLeft x d n S hS hAb anchor hn w pos hR (r := r))
    [v0, (inferInstance : NeZero n), D26, leftCenter]

local notation "capCore" => retainedLeftCore x d n S hS hAb anchor hn w pos hR D26 (r := r) v
local notation "readReturn" c "atPoint" y =>
  cylinderValue x d n S hS hAb anchor hn (r := r) w.B
    (oldIncoming x d n S hS hAb anchor hn D26 (r := r) w.B c) y

theorem incoming_crossed_cap_read (p : IncomingCylinder) (a : Fin r → Model 3 × ℝ) :
    letI := ICS
    (readReturn (capCore) atPoint p) a =
      (fZ) p • (capCore).val () ((radial) ((posting) p))
        (fun j => mfderiv (𝓡 4) (𝓡 4) (radial) ((posting) p)
          (mfderiv SphereTimeModel (𝓡 4) (posting) p (a j))) := by
  p053_kernel_application (combined_return_read x d n S hS hAb anchor hn D26 (r := r))
    [w.B, (capCore), p, a]

private theorem cap_weight_zero {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (k : ℝ) (l m : W) (hl : l = k • m) (hk : k = 0) : l = 0 :=
  hl.trans ((congrArg (fun b : ℝ => b • m) hk).trans (zero_smul ℝ m))

private theorem cap_value_zero {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (k : ℝ) (l m : W) (hl : l = k • m) (hm : m = 0) : l = 0 :=
  (cap_weighted_eq k l m 0 hl hm).trans (smul_zero k)

private theorem cap_weighted_move {W : Type*} {Y : Type*} {A : Type*} [SMul ℝ W] (k : ℝ)
    (l : W) (F : Y → A → W) (y₀ y : Y) (a₀ a : A) (t : W)
    (h : l = k • F y₀ a₀) (hy : y₀ = y) (ha : a₀ = a) (ht : F y a = t) :
    l = k • t :=
  cap_weighted_eq k l (F y₀ a₀) t h ((congrArg₂ F hy ha).trans ht)

private theorem cap_cases_zero {W : Type*} [Zero W] (b : W)
    (P : Prop) (yes : P → b = 0) (no : ¬ P → b = 0) : b = 0 :=
  Classical.byCases yes no

private theorem cap_zero_at
    (z : E4) (aE : Fin r → E4)
    (hvanish : z ∈ (leftChart).domain → (psiC) ((leftChart).projection z) = 0) :
    (capCore).val () z aE = 0 := by
  have yes (hz : z ∈ (leftChart).domain) : (capCore).val () z aE = 0 := by
    have hZero := hvanish hz
    have hRead := k036_call (left_read x d n S hS hAb anchor hn w pos hR D26 (r := r)) [v, leftCenter, leftCenter, z, hz, aE]
    p053_kernel_application (cap_weight_zero (W := V0))
      [(psiC) ((leftChart).projection z), (capCore).val () z aE,
       initialFrame S hS hAb anchor (v.value (.inr (.inl leftCenter)) z aE), hRead, hZero]
  have no (hz : z ∉ (leftChart).domain) : (capCore).val () z aE = 0 := by
    have hZero := k036_call (left_zero x d n S hS hAb anchor hn w pos hR D26 (r := r)) [v, leftCenter, z, hz]
    exact (DFunLike.congr_fun hZero aE).trans (ContinuousMultilinearMap.zero_apply _)
  p053_kernel_application (cap_cases_zero (W := V0)) [(capCore).val () z aE, z ∈ (leftChart).domain, yes, no]

theorem incoming_crossed_cap_zero_g (p : IncomingCylinder) (hf : (fZ) p ≠ 0) (hg : (gZ) p = 0)
    (a : Fin r → Model 3 × ℝ) :
    (readReturn (capCore) atPoint p) a = 0 := by
  letI := ICS
  let z := (radial) ((posting) p)
  let aE : Fin r → E4 := fun j => mfderiv (𝓡 4) (𝓡 4) (radial) ((posting) p)
    (mfderiv SphereTimeModel (𝓡 4) (posting) p (a j))
  have ht : p.2 < 2 + 2*w.B.gamma/3 :=
    lt_of_not_ge (fun h => hf (incoming_upper x d n S hn anchor w.B p h).1)
  have hTime := ht.trans (incoming_upper_clock w.B.gamma w.B.gamma_pos)
  have hVanish : z ∈ (leftChart).domain → (psiC) ((leftChart).projection z) = 0 := by
    intro hz
    have hgN := P043CoreCapCylinderTransitionBand.Incoming.g_match x d n S hn anchor w.B p hTime
    have hgC := P043RotationIncomingMixed.cap_g_read x d n S anchor hn w leftCenter z hz
    have hInv : (radial).symm z = (posting) p := (radial).symm_apply_apply ((posting) p)
    p053_kernel_application (hgC.symm.trans ((congrArg (gN) hInv).trans (hgN.symm.trans hg))) []
  have hCap := k036_call (cap_zero_at x d n S hS hAb anchor hn w pos hR D26 (r := r))
    [v, z, aE, hVanish]
  have hRead := k036_call (incoming_crossed_cap_read x d n S hS hAb anchor hn w pos hR D26 (r := r)) [v, p, a]
  p053_kernel_application (cap_value_zero (W := V0))
    [(fZ) p, (readReturn (capCore) atPoint p) a, (capCore).val () z aE, hRead, hCap]

private theorem cap_slots_eq {α : Type*} {β : Type*} (f g : α → β)
    (h : ∀ i, f i = g i) : f = g :=
  funext h

theorem incoming_crossed_band_cap (p : IncomingCylinder)
    (hs : p ∈ (bandCoord).source) (a : Fin r → Model 3 × ℝ) :
    let L := (bandCoord)
    let z := L p
    let slots : Fin r → E4 := fun j => mfderiv SphereTimeModel (𝓡 4) L p (a j)
    let value := initialFrame S hS hAb anchor (v.value (.inr (.inl leftCenter)) z slots)
    (readReturn (capCore) atPoint p) a =
      (fZ) p • ((psiC) ((leftChart).projection z) • value) := by
  letI := ICS
  let L := (bandCoord)
  let z := L p
  have hzL : z ∈ L.target := L.map_source hs
  let slots : Fin r → E4 := fun j => mfderiv SphereTimeModel (𝓡 4) L p (a j)
  have hZ : (radial) ((posting) p) = z :=
    P043CoreIncomingBandCoordinates.coordinate_forward x d n S hn anchor w.B p hs
  let aE : Fin r → E4 := fun j => mfderiv (𝓡 4) (𝓡 4) (radial) ((posting) p)
    (mfderiv SphereTimeModel (𝓡 4) (posting) p (a j))
  have hd := k036_call (P043CoreIncomingBandCoordinates.forward_derivative x d n S hn anchor w.B)
    [p, hs]
  have hA := k036_call (cap_slots_eq (α := Fin r) (β := E4))
    [aE, slots, (fun j : Fin r => hd (a j))]
  have hCapRead := k036_call (incoming_crossed_cap_read x d n S hS hAb anchor hn w pos hR D26 (r := r)) [v, p, a]
  let field := (capCore).val ()
  have hzD := P043OriginalIncomingCanonicalRead.native_domain x d n S hn anchor w leftCenter z hzL
  have hCap := k036_call (left_read x d n S hS hAb anchor hn w pos hR D26 (r := r)) [v, leftCenter, leftCenter, z, hzD, slots]
  let value := initialFrame S hS hAb anchor (v.value (.inr (.inl leftCenter)) z slots)
  p053_kernel_application (cap_weighted_move (W := V0) (Y := E4) (A := Fin r → E4))
    [(fZ) p, (readReturn (capCore) atPoint p) a,
     (fun (y : E4) (b : Fin r → E4) => field y b), (radial) ((posting) p), z,
     aE, slots, (psiC) ((leftChart).projection z) • value, hCapRead, hZ, hA, hCap]

end Knot036.SelectedOutput
