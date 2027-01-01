import MatchedCapCharts
import RadialMetric
import RadialPositive
import PhysicalGradient
import IncomingScatter
import CapsFromCylinder
import FlatSymbol
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 9600
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace Knot036.Back.Incoming

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P037IncomingShort
open P043RotationPartialCopy P043RotationNativeCoordinates NativeFiniteJets
open Knot036.Atlas

private theorem incoming_comp_det_pos (A Q : E4 →L[ℝ] E4) (U : E4 ≃L[ℝ] E4)
    (h : Q = A.comp U.toContinuousLinearMap)
    (hA : 0 < A.toLinearMap.det) (hU : 0 < U.toLinearMap.det) :
    0 < Q.toLinearMap.det := by
  subst Q
  change 0 < LinearMap.det (A.toLinearMap.comp U.toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos hA hU

open P043RotationRestrictedCore

section ZoneAssembly

universe v w r w' r'

private theorem incoming_zone_aux
    {M N : Type v} [TopologicalSpace M] [T2Space M] [TopologicalSpace N]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
    {E' : Type w'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type r'} [TopologicalSpace H'] [ChartedSpace H' N]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    {ι κ : Type v}
    (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
    (D : κ → PartialDiffeomorph J 𝓘(ℝ,NativeE 4) N (NativeE 4) ∞)
    (F : PartialDiffeomorph J I N M ∞)
    (g : ι → E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (h : κ → E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (L : Diffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
    (q : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (target : P043QuotientAtlasAllRefinement.Index J D → Set E4)
    (hpoint : ∀ b z, ∀ hz : z ∈ (D b).target, z ∈ target (pointIndex J D b z hz))
    (hposL : ∀ i z, z ∈ (C i).target →
      0 < (fderiv ℝ (localToGlobal I C L i) z).toLinearMap.det)
    (hmetric : ∀ i z, z ∈ (C i).target → ∀ v w : E4,
      let φ := localToGlobal I C L i
      q (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w) = g i z v w)
    (hCharts : ∀ p ∈ F.source,
    ∃ i j, ∃ (T : E4 ≃L[ℝ] E4),
    p ∈ (D j).source ∧ (F) p ∈ (C i).source ∧ 0 < T.toLinearMap.det ∧
    (∀ z ∈ (chartMap J I D C F.symm j i).source, fderiv ℝ (chartMap J I D C F.symm j i) z = T.toContinuousLinearMap) ∧
    (∀ z ∈ (chartMap J I D C F.symm j i).source, ∀ v w : E4,
      h j ((chartMap J I D C F.symm j i) z) (T v) (T w) = g i z v w) ∧
    0 < T.symm.toLinearMap.det ∧
    (∀ y ∈ (chartMap I J C D F i j).source, fderiv ℝ (chartMap I J C D F i j) y = T.symm.toContinuousLinearMap) ∧
    (∀ y ∈ (chartMap I J C D F i j).source, ∀ v w : E4,
      g i ((chartMap I J C D F i j) y) (T.symm v) (T.symm w) = h j y v w)) :
    ∀ p ∈ F.source,
    ∃ (i : ι) (j : P043QuotientAtlasAllRefinement.Index J D) (z : E4) (T : E4 ≃L[ℝ] E4),
      (D j.1).symm z = p ∧ z ∈ target j ∧ z ∈ (chartMap I J C D F i j.1).source ∧
      0 < T.toLinearMap.det ∧
      fderiv ℝ (fun y : E4 => localToGlobal I C L i (chartMap I J C D F i j.1 y)) z =
        T.toContinuousLinearMap ∧
      ∀ᶠ y in 𝓝 z, ∀ v w,
        let φ := fun a : E4 => localToGlobal I C L i (chartMap I J C D F i j.1 a)
        q (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w) = h j.1 y v w := by
  intro p hp
  obtain ⟨i,b,T,hb,ha,_,_,_,ht,hd,hm⟩ := hCharts p hp
  let z := D b p
  let Ψ := chartMap I J C D F i b
  let Λ := localToGlobal I C L i
  let ψ : E4 → E4 := fun y => Λ (Ψ y)
  have hz : z ∈ (D b).target := (D b).map_source hb
  have he : (D b).symm z = p := (D b).left_inv hb
  have hφ : z ∈ Ψ.source := by
    refine ⟨hz,?_⟩
    change (D b).symm z ∈ (F).source ∧ (F) ((D b).symm z) ∈ (C i).source
    exact (congrArg (fun q => q ∈ (F).source ∧ (F) q ∈ (C i).source) he).mpr ⟨hp,ha⟩
  have hq (y : E4) (hy : y ∈ Ψ.source) : Ψ y ∈ (C i).target := (C i).map_source hy.2.2
  let j := pointIndex J D b z hz
  have hj : z ∈ target j := hpoint b z hz
  have hc (y : E4) (hy : y ∈ Ψ.source) :
      fderiv ℝ ψ y = (fderiv ℝ Λ (Ψ y)).comp (fderiv ℝ Ψ y) := by
    have hL : Ψ y ∈ Λ.source :=
      (congrArg (fun U : Set E4 => Ψ y ∈ U) (localToGlobal_source I C L i)).mpr (hq y hy)
    exact fderiv_comp y
      ((Λ.contMDiffOn_toFun.contDiffOn.contDiffAt (Λ.open_source.mem_nhds hL)).differentiableAt (by simp))
      ((Ψ.contMDiffOn_toFun.contDiffOn.contDiffAt (Ψ.open_source.mem_nhds hy)).differentiableAt (by simp))
  have hcomp (y : E4) (hy : y ∈ Ψ.source) :
      fderiv ℝ ψ y = (fderiv ℝ Λ (Ψ y)).comp T.symm.toContinuousLinearMap :=
    (hc y hy).trans (congrArg (fun A : E4 →L[ℝ] E4 => (fderiv ℝ Λ (Ψ y)).comp A)
      (show fderiv ℝ Ψ y = T.symm.toContinuousLinearMap from hd y hy))
  have hpos : 0 < (fderiv ℝ ψ z).toLinearMap.det :=
    incoming_comp_det_pos (fderiv ℝ Λ (Ψ z)) (fderiv ℝ ψ z) T.symm (hcomp z hφ)
      (hposL i (Ψ z) (hq z hφ)) ht
  let R : E4 ≃L[ℝ] E4 := (fderiv ℝ ψ z).toContinuousLinearEquivOfDetNeZero hpos.ne'
  refine ⟨i,j,z,R,he,hj,hφ,hpos,rfl,?_⟩
  filter_upwards [Ψ.open_source.mem_nhds hφ] with y hy
  intro v u
  have H : q (ψ y) (fderiv ℝ ψ y v) (fderiv ℝ ψ y u) = h j.1 y v u := by
    have hstep := congrArg (fun A : E4 →L[ℝ] E4 => q (ψ y) (A v) (A u))
      (hcomp y hy)
    have hr := hmetric i (Ψ y) (hq y hy) (T.symm v) (T.symm u)
    exact hstep.trans (hr.trans (hm y hy v u))
  exact H

end ZoneAssembly

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))

open P043RotationPhysicalCutoff P053N12OriginalChannelDifferential P036OriginalTargetDensity
open P043ChannelMeasureTransport Knot036.Cutoff KnotHolonomy.P043OriginalWeight
local notation "B" => w.B
local notation "Col"  => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup Col := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ Col := P043InitialFibreInstances.inner x d S hS hAb anchor

local notation "CS" => P037IncomingShort.chartedSpace x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le
local notation "C₀" => P037IncomingCalibration.charts x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C₀ cal
local notation "D" => P043IncomingCylinderAtlas.oldCharts
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "L" => P037IncomingGeometry.radialDiffeomorph x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Incoming.oldCore
  x d n hn S hS hAb anchor B D26
local notation "cylinderToCap[" i "," j "]" => chartMap (𝓡 4) SphereTimeModel C D F i j


local notation "Ix" => (P037IncomingOriented.nativeAtlas x d (B).gamma (B).gamma_pos (B).gamma_lt_width.le).Chart
local notation "Jx" => P043IncomingCylinderAtlas.ChartIndex
local notation "ZChart" => P043IncomingCylinderAtlas.charts n
local notation "ng" => P043IncomingPhysicalMetric.metric x d n hn S anchor B hS
local notation "zg" => P043PhysicalCylinderMetric.Incoming.metric x d n hn S hS anchor B
local notation "τ[" i "," j "]" => cylinderToCap[i,j.1]
local notation "φ[" i "," j "]" => (fun z : E4 => localToGlobal (𝓡 4) C L i (cylinderToCap[i,j.1] z))


open P043RotationRestrictedCore

theorem incoming_zone : letI := CS; ∀ p ∈ (F).source,
    ∃ (i : Ix) (j : Jx) (z : E4) (T : E4 ≃L[ℝ] E4),
      (D j.1).symm z = p ∧ z ∈ (ZChart j).target ∧ z ∈ (τ[i,j]).source ∧
      0 < T.toLinearMap.det ∧ fderiv ℝ (φ[i,j]) z = T.toContinuousLinearMap ∧
      ∀ᶠ y in 𝓝 z, ∀ v w, (ng).tensor () (φ[i,j] y)
        (fderiv ℝ (φ[i,j]) y v) (fderiv ℝ (φ[i,j]) y w) = (zg).tensor j y v w := by
  letI := CS
  p053_kernel_application (incoming_zone_aux (𝓡 4) SphereTimeModel C D F)
    [(P037IncomingOriented.nativeMetric x d n hn S anchor B hS).tensor,
     (P037ProductOriented.incomingCylinderMetric x d n hn S hS).tensor,
     L, (ng).tensor (), (fun j : Jx => (ZChart j).target),
     pointIndex_target SphereTimeModel D (incomingCylinderFiniteDiffeomorph n)
       (P043PhysicalCylinderProjection.Incoming.action_zero n)
       (P043PhysicalCylinderProjection.Incoming.action_add n)
       (P043PhysicalCylinderProjection.Incoming.orbit_type n),
     radial_positive x d n hn S anchor B,
     radial_metric x d n hn S hS anchor B,
     matched_charts_inverse x d n hn S hS anchor B]

#print axioms incoming_zone
end Knot036.Back.Incoming
end
