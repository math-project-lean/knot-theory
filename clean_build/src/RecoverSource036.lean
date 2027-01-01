import K036ExplicitApplication
import RestoreCore036
import SmoothHarmonic036
import FlatSourceRealize036
import NeckBinding
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10000

open Set MeasureTheory
open scoped ContDiff

namespace Knot036.Clear
open Knot036.Chart Knot036.Trivial

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre
open P036OriginalTargetDensity P037SameWitness

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "CC" => clearChannel x d n S hS hAb pos anchor hn w hR hphi mu

open P043NativeChannelCores P043ChannelMeasureTransport P039OriginalChannelDensity
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "A" => w.Q.D7.native
local notation "ρ" => Analytic.W04.originalDensity x d n S anchor hn w.Q

local notation "D" => sourceEnergy (CC) 0
local notation "v" => flat_srcRows x d n S hS hAb pos anchor hn w hR hphi mu
local notation "u₀" => sourceInsertionLinear (CC) 0
local notation "Core" => (CC).SourceCore
local notation "H" => (CC).SourceSpace 0

open Knot036.Harmonic
local notation "read" => flat_srcRead x d n S hS hAb pos anchor hn w hR hphi mu
local notation "put" => flat_srcPut x d n S hS hAb pos anchor hn w hR hphi mu


private theorem keepSourceInsertion {σ : Type*} {P Q : σ → Prop}
    (post : ∃ s, P s ∧ Q s) : ∃ s, P s :=
  post.elim fun s hs => ⟨s, hs.1⟩

private theorem recoverSourceTest (l : Label (A)) (q : Plane → Fibre) (hq : TestIn ((A).domain (patch (A) l)) q) :
      ∃ e : Core, (u₀) e = (put) (patch (A) l) (bin q) := by
  let i := patch (A) l
  have enlarged := k036_call (saturated_enlarge (A) w.Q.D7.laws)
    [i, tsupport q, hq.2.1, hq.2.2]
  let M := Classical.choose enlarged
  have hM := Classical.choose_spec enlarged
  have hq₀ (z : Plane) (hz : z ∉ M) : q z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun he => hz (hM.1 he))
  have post := k036_call (flat_src_realize x d n S hS hAb pos anchor hn w hR hphi mu)
    [i, M, hM.2.1, hM.2.2.1, hM.2.2.2.1, q, hq.1, hq₀, bin q, hq.read]
  k036_done keepSourceInsertion post

theorem recover_source (z₀ : H)
    (hr : ∀ l : Label (A), ∃ f : Plane → Fibre, representedHere ((A).domain (patch (A) l))
      (((put) (patch (A) l)).adjoint z₀) f) : ∃ e : Core, (u₀) e = z₀ := by
  let g := fun (i : (A).Chart) (s : Core) (z : E4) =>
    ρ i z * D s ((A).projection i z)
  have h₀ (s : Core) (p : (CC).Base) : 0 ≤ D s p := by
    obtain ⟨i,z,hz,rfl⟩ := (CC).atlas.covers p
    rw [Knot036.Cutoff.source_zero_energy (CC) s i z hz]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

  have hi (s : Core) :
      (∑ a : Label (A), ∫ z in (A).domain (patch (A) a),
        factor (A) a z ^ 2 * g (patch (A) a) s z) = ‖u₀ s‖ ^ 2 := by
    have hm := chart_balance x d n S anchor hn w.Q (D s)
      (sourceEnergy_continuous (CC) 0 s) (h₀ s) (sourceEnergy_integrable (CC) 0 s)
    have hn' := source_norm_sq_integral (CC) 0 s
    k036_done hm.trans hn'.symm
  have hd := sourceInsertion_denseRange (CC) 0
  have hp := recoverSourceTest x d n S hS hAb pos anchor hn w hR hphi mu
  have ha := flat_src_read x d n S hS hAb pos anchor hn w hR hphi mu
  have hn' := flat_src_norm x d n S hS hAb pos anchor hn w hR hphi mu
  k036_bind (recover_core (ι := Label (A)) (E := Core) («H» := H) (u₀)) from_slots
    [hd, (fun l : Label (A) => (A).domain (patch (A) l)),
     (fun l : Label (A) => (A).domain_open (patch (A) l)),
     (fun l : Label (A) => (read) (patch (A) l)), factor (A),
     factor_smooth (A) w.Q.D7.laws, factor_compact (A), factor_support (A),
     (fun l : Label (A) => (v) (patch (A) l)), (fun l : Label (A) => g (patch (A) l)),
     (fun l : Label (A) => ha (patch (A) l)), (fun l : Label (A) => hn' (patch (A) l)),
     hi,hp,z₀,hr]

#print axioms recover_source
end Knot036.Clear
end
