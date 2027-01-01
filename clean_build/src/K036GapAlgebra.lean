import K036ExplicitApplication
import P043WeightedCapCylinderMatching
import P043WeightedCompactCapGeometry
import PointGap
import K036PhysicalReturn
import AtlasRead

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 11000
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Atlas

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers ASDNormalConventions
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037OriginalFlat P037ActualNative P037SameWitness P036OriginalTargetDensity
open P043NativeChannelCores P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore

private theorem zero_comp_slots {X Y V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ}
    (F : Fin r → X →L[ℝ] Y) (s : ContinuousMultilinearMap ℝ (fun _ : Fin r => Y) V)
    (hs : s = 0) : s.compContinuousLinearMap F = 0 := by
  subst s
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

private theorem eventually_below {Y V : Type*} [TopologicalSpace Y] [Zero V]
    (A : NativeAtlasData (Y × ℝ)) (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (ht : (A.projection i z).2 < 2) (s : A.Model → V)
    (hs : ∀ y ∈ A.domain i, (A.projection i y).2 < 2 → s y = 0) :
    s =ᶠ[𝓝 z] (fun _ => 0) := by
  have hd := (A.domain_open i).mem_nhds hz
  have hProj := (A.projection_continuous i).continuousAt hd
  have hClock : ContinuousAt (fun y => (A.projection i y).2) z :=
    continuous_snd.continuousAt.comp hProj
  have hLow : ∀ᶠ y in 𝓝 z, (A.projection i y).2 < 2 :=
    hClock.tendsto.eventually (Iio_mem_nhds ht)
  filter_upwards [hd,hLow] with y hy hyLow
  exact hs y hy hyLow

private theorem below_cutoff (t γ : ℝ) (ht : t < 2) (hγ : 0 < γ) :
    t ≤ 2+γ/3 := by linarith only [ht,hγ]

end Knot036.Atlas
end
