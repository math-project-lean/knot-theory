import P037GlobalMetricTransport
import P037AuxiliaryTensorReadout

/-! Coordinate-independent ordered tensors read from the unchanged
full-native auxiliary compact cores. These formulas use the actual chart
derivatives; their selected chart disappears by native covariance. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeCoordinates
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037MetricGluing

universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M, ∃ i, p ∈ (C i).source)

local notation "A" => ofDiffeomorphicCover I C covers
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "R" q => nativeOrdered x d S hS hAb anchor A q

abbrev OrderedCore (q : ℕ) := NativeCompactCore.Core A
  (fun _=>NativeOrdered m q V) (R q).toNativeLinearTransport

variable {q : ℕ} (s : OrderedCore x d S hS hAb anchor I C covers q)

theorem covariance (i j : ι) (z : NativeE m)
    (hz : z ∈ (overlap I C i j).source) (v : Fin q → NativeE m) :
    s.val j (overlap I C i j z)
        (fun k=>fderiv ℝ (overlap I C i j) z (v k)) = s.val i z v := by
  have h := congrArg (fun T=>T (fun k=>(overlapDerivative I C i j z) (v k)))
    ((NativeCompactCore.core_compatible s).2 (i,j) z hz)
  change s.val j (overlap I C i j z)
      (fun k=>(overlapDerivative I C i j z) (v k)) =
    ((R q).overlap (i,j) z (s.val i z))
      (fun k=>(overlapDerivative I C i j z) (v k)) at h
  rw [nativeOrdered_arrow_all_slots x d S hS hAb anchor A q (i,j) z hz] at h
  change s.val j (overlap I C i j z)
      (fun k=>(overlapDerivative I C i j z) (v k)) =
    s.val i z (fun k=>(overlapDerivative I C i j z).symm
      ((overlapDerivative I C i j z) (v k))) at h
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  have hd := overlapDerivative_eq I C i j z hz
  rw [fderivWithin_of_isOpen (overlap I C i j).open_source hz] at hd
  change s.val j (overlap I C i j z)
      (fun k=>(overlapDerivative I C i j z).toContinuousLinearMap (v k)) = s.val i z v at h
  rw [hd] at h
  exact h

def tangent (p : M) : ContinuousMultilinearMap ℝ (fun _ : Fin q=>E) V :=
  let i := Classical.choose (covers p)
  (s.val i (C i p)).compContinuousLinearMap
    (fun _=>mfderiv I 𝓘(ℝ,NativeE m) (C i) p)

theorem tangent_chart (i : ι) (z : NativeE m) (hz : z ∈ (C i).target)
    (v : Fin q → NativeE m) :
    tangent x d S hS hAb anchor I C covers s ((C i).symm z)
        (fun k=>mfderiv 𝓘(ℝ,NativeE m) I (C i).symm z (v k)) = s.val i z v := by
  let p := (C i).symm z
  let j := Classical.choose (covers p)
  have hj : p ∈ (C j).source := Classical.choose_spec (covers p)
  have hsource : z ∈ (overlap I C i j).source := ⟨hz,hj⟩
  have hd : fderiv ℝ (overlap I C i j) z =
      (mfderiv I 𝓘(ℝ,NativeE m) (C j) p).comp
        (mfderiv 𝓘(ℝ,NativeE m) I (C i).symm z) := by
    have hc := mfderiv_comp z ((C j).mdifferentiableAt (by simp) hj)
      ((C i).symm.mdifferentiableAt (by simp) hz)
    change (mfderiv 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) (overlap I C i j) z :
      NativeE m →L[ℝ] NativeE m)=_ at hc
    rw [mfderiv_eq_fderiv] at hc
    exact hc
  have hc := covariance x d S hS hAb anchor I C covers s i j z hsource v
  rw [hd] at hc
  exact hc

theorem tangent_at_chart (i : ι) (p : M) (hp : p ∈ (C i).source) (v : Fin q → E) :
    tangent x d S hS hAb anchor I C covers s p v =
      s.val i (C i p) (fun k=>mfderiv I 𝓘(ℝ,NativeE m) (C i) p (v k)) := by
  have h := tangent_chart x d S hS hAb anchor I C covers s i (C i p)
    ((C i).map_source hp) (fun k=>mfderiv I 𝓘(ℝ,NativeE m) (C i) p (v k))
  have hv : (fun k=>mfderiv 𝓘(ℝ,NativeE m) I (C i).symm (C i p)
      (mfderiv I 𝓘(ℝ,NativeE m) (C i) p (v k))) = v := by
    funext k
    exact partial_right_tangent 𝓘(ℝ,NativeE m) I (C i).symm p hp (v k)
  erw [(C i).left_inv hp,hv] at h
  exact h

variable (L : Diffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)

def globalField (z : NativeE m) : NativeOrdered m q V :=
  (tangent x d S hS hAb anchor I C covers s (L.symm z)).compContinuousLinearMap
    (fun _=>mfderiv 𝓘(ℝ,NativeE m) I L.symm z)

def globalChart (i : ι) : PartialDiffeomorph 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m)
    (NativeE m) (NativeE m) ∞ := L.symm.toPartialDiffeomorph.trans (C i)

theorem globalField_chart (i : ι) (z : NativeE m)
    (hz : z ∈ (globalChart I C L i).source) (v : Fin q → NativeE m) :
    globalField x d S hS hAb anchor I C covers s L z v =
      s.val i (globalChart I C L i z)
        (fun k=>fderiv ℝ (globalChart I C L i) z (v k)) := by
  have ht := tangent_at_chart x d S hS hAb anchor I C covers s i (L.symm z) hz.2
    (fun k=>mfderiv 𝓘(ℝ,NativeE m) I L.symm z (v k))
  have hd := mfderiv_comp z ((C i).mdifferentiableAt (by simp) hz.2)
    (L.symm.contMDiff.mdifferentiable (by simp) z)
  change (mfderiv 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) (globalChart I C L i) z :
      NativeE m →L[ℝ] NativeE m)=_ at hd
  rw [mfderiv_eq_fderiv] at hd
  change fderiv ℝ (globalChart I C L i) z =
    (mfderiv I 𝓘(ℝ,NativeE m) (C i) (L.symm z)).comp
      (mfderiv 𝓘(ℝ,NativeE m) I L.symm z) at hd
  rw [hd]
  exact ht

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeCoordinates
