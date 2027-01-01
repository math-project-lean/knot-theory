import VerticalPart036
import TrivialKernel036
import FlatSourceRealize036
import IncomingPoint
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactAtlasAdmitsSmoothScalarSplitting
import AddedFlat
import TestDensity036
import WeakClosure036
import FlatTwoForm036
import SignAt036
import PhysicalSeven
import FullGreen036
import ScalarCohomology036
import OutgoingCapGap
import RelativePoint
import OppositeExact036
import WeightedReading036
import ClosedIntersection036

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
open Knot036.Chart Knot036.Trivial Knot036.Clear Knot036.Coh
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness P043NativeChannelCores
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace GG29Construction
open P039OriginalChannelDensity P043ChannelMeasureTransport

open scoped InnerProductSpace
open P053N12OriginalChannelDifferential

open OX07 SC24 SC22R1 SC25 Knot036.Forms Knot036.Pairing

open Knot036.Box

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeExteriorIntegralFollowsFromLocalReadings

private theorem read_add {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}
    (a : InvariantForm N 3) (i : N.Chart) (z : N.Model) (hz : z ∈ N.domain i)
    (e : Fin 4 → N.Model) (f g : M → ℝ) (hf : SmoothScalar N f) (hg : SmoothScalar N g) :
    (extDeriv (fun y => (f (N.projection i y) + g (N.projection i y)) •
      a.coefficient i y) z e).re =
      (extDeriv (fun y => f (N.projection i y) • a.coefficient i y) z e).re +
      (extDeriv (fun y => g (N.projection i y) • a.coefficient i y) z e).re := by
  have diff (v : M → ℝ) (hv : SmoothScalar N v) :
      DifferentiableAt ℝ (fun y => v (N.projection i y) • a.coefficient i y) z :=
    (((hv i).smul (a.smooth i)).contDiffAt ((N.domain_open i).mem_nhds hz)).differentiableAt
      (by simp)
  have eq : (fun y => (f (N.projection i y) + g (N.projection i y)) • a.coefficient i y) =
      (fun y => f (N.projection i y) • a.coefficient i y) +
      (fun y => g (N.projection i y) • a.coefficient i y) :=
    funext fun y => add_smul (f (N.projection i y)) (g (N.projection i y)) (a.coefficient i y)
  have d := (congrArg (fun w => extDeriv w z) eq).trans
    (extDeriv_add (diff f hf) (diff g hg))
  rw [d]
  rfl

theorem native_exterior_integral_follows_from_local_readings :
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
    (N : NativeAtlasData M) (_B : NativeAtlasLaws N) (U : N.Chart → Set M),
    (∀ i, IsOpen (U i)) → (∀ p, ∃ i, p ∈ U i) →
    ∀ (μ : Measure M) (χ : M → N.Chart) (z : M → N.Model),
    (∀ p, z p ∈ N.domain (χ p)) →
    ∀ (e : M → Fin 4 → N.Model) (a : InvariantForm N 3),
    let read := fun (f : M → ℝ) (p : M) =>
      (extDeriv (fun y => f (N.projection (χ p) y) • a.coefficient (χ p) y) (z p) (e p)).re
    (∀ i f, SmoothScalar N f → tsupport f ⊆ U i →
      Integrable (read f) μ ∧ (∫ p, read f p ∂μ) = 0) →
    let h := fun p => ((derivForm a).coefficient (χ p) (z p) (e p)).re
    Integrable h μ ∧ (∫ p, h p ∂μ) = 0 := by
  intro M _ _ _ _ N B U ho hc μ χ z hz e a read hlocal h
  have ha (f g : M → ℝ) (hf : SmoothScalar N f) (hg : SmoothScalar N g) :
      read (fun x => f x + g x) = read f + read g :=
    funext fun p => read_add a (χ p) (z p) (hz p) (e p) f g hf hg
  have h1 : read (fun _ => 1) = h := by
    funext p
    dsimp only [read, h]
    simp only [one_smul]
    rfl
  rw [← h1]
  refine OriginalNativeCompactAtlasAdmitsSmoothScalarSplitting.native_compact_atlas_admits_smooth_scalar_splitting
    M N B U ho hc (fun f => Integrable (read f) μ ∧ (∫ p, read f p ∂μ) = 0) ?_ ?_ hlocal
  · have h0 : SmoothScalar N (fun _ => 0) := fun _ => contDiffOn_const
    have eq := ha _ _ h0 h0
    simp only [zero_add] at eq
    have ez : read (fun _ => 0) = 0 := by
      exact (add_left_cancel (show read (fun _ => 0) + read (fun _ => 0) =
        read (fun _ => 0) + 0 by rw [add_zero]; exact eq.symm))
    rw [ez]
    simp
  · rintro f g hf hg ⟨fi, fz⟩ ⟨gi, gz⟩
    rw [ha f g hf hg]
    exact ⟨fi.add gi, by simp only [Pi.add_apply]; rw [integral_add fi gi, fz, gz, add_zero]⟩

private theorem checkedExpected :
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
    (N : NativeAtlasData M) (_B : NativeAtlasLaws N) (U : N.Chart → Set M),
    (∀ i, IsOpen (U i)) → (∀ p, ∃ i, p ∈ U i) →
    ∀ (μ : Measure M) (χ : M → N.Chart) (z : M → N.Model),
    (∀ p, z p ∈ N.domain (χ p)) →
    ∀ (e : M → Fin 4 → N.Model) (a : InvariantForm N 3),
    let read := fun (f : M → ℝ) (p : M) =>
      (extDeriv (fun y => f (N.projection (χ p) y) • a.coefficient (χ p) y) (z p) (e p)).re
    (∀ i f, SmoothScalar N f → tsupport f ⊆ U i →
      Integrable (read f) μ ∧ (∫ p, read f p ∂μ) = 0) →
    let h := fun p => ((derivForm a).coefficient (χ p) (z p) (e p)).re
    Integrable h μ ∧ (∫ p, h p ∂μ) = 0 := native_exterior_integral_follows_from_local_readings

end KnotHolonomy.ProofExecution20261113.OriginalNativeExteriorIntegralFollowsFromLocalReadings
