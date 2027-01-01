import ReferenceIntegrals
import IndexAccounting

/-! Substitution of the actual P044 integrals in the signed index arithmetic.
The neck identity and the cap and cylinder remainder stay explicit hypotheses. -/

noncomputable section

namespace Knot036.PhysicalIndexBalance

open MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open EndpointIndexContracts ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261117.SourceForward0306

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : MeasurableSpace (Complement S.completion) := borel _
local instance : BorelSpace (Complement S.completion) := ⟨rfl⟩

variable (paired : P037SameWitness.Paired x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (T : TopologyData d.disk)

local notation "ActualA" => KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S
local notation "weight" => (x.omega : ℝ)
local notation "pairing" => (T.pairing T.surface T.surface : ℝ)
local notation "ambientEuler" => (ExceptionalPairing.eulerCharacteristic d.disk : ℝ)
local notation "signature" => (ExceptionalPairing.signature d.disk T.pairing : ℝ)
local notation "surfaceEuler" => (TopologyData.surfaceEuler (d := d.disk) : ℝ)
local notation "referenceIntegral" =>
  fullSurfaceMonopoleIntegral S.completion (P044Compensated.referenceAxisCurvature S hS)
local notation "ReferenceKappa[" a "]" =>
  (∫ q : Complement S.completion,
    ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric
      (KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature.referenceCurvature S a) q
      ∂S.measure)
local notation "kadIntegral" =>
  (∫ y, P044NativeKad.k_ad x d n S hS hAb pos anchor hn paired.Q hReduction y ∂paired.Q.mu)
local notation "compactC" => P044CompactIntegral.C x d n S hS hAb

/-- The original bulk term evaluated at the actual solution's reference curvature. -/
def referenceBulk (a : ActualA) : ℝ :=
  T.bulk S (ReferenceKappa[a]) (-referenceIntegral + 2 * weight * pairing)

local notation "ClosedFormula[" b "]" =>
  (IndexAccounting.closed weight kadIntegral compactC pairing
    (ambientEuler + 2) signature (surfaceEuler + 1 + b))

private theorem reference_integrals (a : ActualA) :
    kadIntegral = ReferenceKappa[a] ∧ compactC = referenceIntegral / 2 := by
  have hAmbient := ReferenceIntegrals.ambient x d n hn S hS hAb pos anchor paired hReduction a
  have hSurface := ReferenceIntegrals.surface x d n hn S hS hAb pos anchor paired hReduction a
  exact ⟨hAmbient.2.2, hSurface.2.2.1.trans hSurface.2.2.2.1⟩

/-- The measured closed formula differs from the original reference bulk by b − 2. -/
theorem closed_eq_referenceBulk_add (a : ActualA) (b : ℝ) :
    ClosedFormula[b] = referenceBulk x d n S hS T a + b - 2 := by
  have hIntegrals := reference_integrals x d n hn S hS hAb pos anchor paired hReduction a
  exact show ClosedFormula[b] =
    IndexAccounting.physical weight (ReferenceKappa[a]) referenceIntegral pairing
      ambientEuler signature surfaceEuler + b - 2 from
    IndexAccounting.closed_eq_physical_add
      (w := weight) (k := ReferenceKappa[a]) (j := referenceIntegral) (q := pairing)
      (e := ambientEuler) (s := signature) (t := surfaceEuler) (b := b)
      (K := kadIntegral) (C := compactC) (Q := pairing)
      (E := ambientEuler + 2) (S := signature) (T := surfaceEuler + 1 + b)
      hIntegrals.1 hIntegrals.2 rfl rfl rfl rfl

/-- Given the signed neck and end equations, the retained defect is one
exactly when the compact index equals the measured closed formula. -/
theorem defect_one_iff (a : ActualA) (b : ℝ) (retained caps compact cylinder : ℤ)
    (hneck : compact + cylinder = retained + caps)
    (hends : (cylinder : ℝ) - (caps : ℝ) = 3 - b) :
    (retained : ℝ) - referenceBulk x d n S hS T a = 1 ↔
      (compact : ℝ) = ClosedFormula[b] := by
  have hIntegrals := reference_integrals x d n hn S hS hAb pos anchor paired hReduction a
  exact show (retained : ℝ) -
    IndexAccounting.physical weight (ReferenceKappa[a]) referenceIntegral pairing
      ambientEuler signature surfaceEuler = 1 ↔ (compact : ℝ) = ClosedFormula[b] from
    IndexAccounting.defect_one_iff
      (retained := retained) (caps := caps) (compact := compact) (cylinder := cylinder)
      (w := weight) (k := ReferenceKappa[a]) (j := referenceIntegral) (q := pairing)
      (e := ambientEuler) (s := signature) (t := surfaceEuler) (b := b)
      (K := kadIntegral) (C := compactC) (Q := pairing)
      (E := ambientEuler + 2) (S := signature) (T := surfaceEuler + 1 + b)
      hneck hends hIntegrals.1 hIntegrals.2 rfl rfl rfl rfl

end Knot036.PhysicalIndexBalance
