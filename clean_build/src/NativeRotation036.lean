import ActualFrames036
import BlockFrames036
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10600

open Set Filter Topology MeasureTheory
open scoped Topology ContDiff

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P037SameWitness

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

local notation "A" => w.Q.D7.native
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

open Gaussian
local notation "RR" => P038Geometry.actualTangentFrameCLE w.Q.D8.metric
local notation "GG" => P026LC.nativeLC (A) w.Q.D8.metric
local notation "g" => w.Q.D8.metric
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix

local notation "channel" => fun i => frameConn ((GG) i) ((RR) i)
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 SourceActualTwoCapDivisor001



def native_rotation (i j : (A).Chart) (a : (A).Arrow) : Plane → TangentMat :=
  frameTransition ((RR) i) ((RR) j) ((A).arrow a)

def motion_first (i j : (A).Chart) (a : (A).Arrow) (x₀ : Axis2) :=
  firstBlock (native_rotation x d n S anchor hn w i j a (axisBase x₀))

def motion_last (i j : (A).Chart) (a : (A).Arrow) (x₀ : Axis2) :=
  lastBlock (native_rotation x d n S anchor hn w i j a (axisBase x₀))

local notation "Bψ" => native_rotation x d n S anchor hn w

private theorem rotation_pair_inverse (R : Frame4) (v u : Plane) (a : ℝ)
    (h : inner ℝ (R.symm (R v)) (R.symm (R u)) = a) : a = inner ℝ v u := by
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply] at h
  exact h.symm

private theorem rotation_chart_indices {I : Type*} {i j p q : I}
    (hi : p = i) (hj : q = j) (P : I → I → Prop) (h : P p q) : P i j := by
  subst i j
  exact h

private theorem rotation_by_derivative (R S : Frame4) (D E M : TangentMat)
    (G H : Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (he : ∀ v, S (M v) = D (R v))
    (hR : ∀ v w, G (R v) (R w) = inner ℝ v w)
    (hS : ∀ v w, H (S v) (S w) = inner ℝ v w)
    (hDE : D = E) (hE : ∀ v w, H (E v) (E w) = G v w)
    (r : 0 < R.toLinearMap.det) (s : 0 < S.toLinearMap.det) (d : 0 < E.det) :
    (∀ v w, inner ℝ (M v) (M w) = inner ℝ v w) ∧ 0 < M.det := by
  subst E
  exact frame_ortho R S D M G H he hR hS hE r s d

def native_rotation_smooth (i j : (A).Chart) (a : (A).Arrow)
    (hi : (A).sourceChart a = i) (hj : (A).targetChart a = j) :=
  rotation_chart_indices hi hj (fun i j =>
      ContDiffOn ℝ ∞ ((Bψ) i j a) ((A).arrowDomain a)) (
    frame_transition_smooth ((A).arrowDomain_open a) ((A).arrow_smooth a)
      (fun v h => (A).arrow_mem a v h) ((actual_frames x d n S anchor hn w _).fr.mono
        ((A).arrowDomain_subset a)) (actual_frames x d n S anchor hn w _).frInv)


def metric_actual (i : (A).Chart) (z : Plane) (hz : z ∈ (A).domain i) (v t : Plane) :=
  let h : inner ℝ (((RR) i z).symm ((RR) i z v)) (((RR) i z).symm ((RR) i z t)) =
      (g).tensor i z ((RR) i z v) ((RR) i z t) := by
    k036_done P038Geometry.coframeField_pairing ((A).domain i) ((g).tensor i)
      ((g).symmetric i) ((g).positive i) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis z hz
      ((RR) i z v) ((RR) i z t)
  rotation_pair_inverse ((RR) i z) v t _ h

def rotation_value (i j : (A).Chart) (a : (A).Arrow) (z v : Plane) :=
  ((RR) j ((A).arrow a z)).apply_symm_apply (fderiv ℝ ((A).arrow a) z ((RR) i z v))

def rotation_ortho (i j : (A).Chart) (a : (A).Arrow)
    (hi : (A).sourceChart a = i) (hj : (A).targetChart a = j)
    (z : Plane) (hz : z ∈ (A).arrowDomain a) :=
  rotation_chart_indices hi hj (fun i j =>
      let M := (Bψ) i j a z
      (∀ v t, inner ℝ (M v) (M t) = inner ℝ v t) ∧ 0 < M.det) (
    let hu := (A).arrowDomain_subset a hz
    let hv := (A).arrow_mem a z hz
    let hD := P026LC.native_arrow_fderiv (A) a z hz
    rotation_by_derivative ((RR) ((A).sourceChart a) z)
      ((RR) ((A).targetChart a) ((A).arrow a z)) (fderiv ℝ ((A).arrow a) z) _
      ((Bψ) ((A).sourceChart a) ((A).targetChart a) a z)
      ((g).tensor ((A).sourceChart a) z) ((g).tensor ((A).targetChart a) ((A).arrow a z))
      (rotation_value x d n S anchor hn w _ _ a z)
      (metric_actual x d n S anchor hn w _ _ hu) (metric_actual x d n S anchor hn w _ _ hv)
      hD ((g).arrow_covariant a z hz) (actual_jacobian x d n S anchor hn w.Q _ _ hu).1
      (actual_jacobian x d n S anchor hn w.Q _ _ hv).1 (w.Q.D7.laws.arrow_orientation a z hz))


def rotation_law (i j : (A).Chart) (a : (A).Arrow)
    (hi : (A).sourceChart a = i) (hj : (A).targetChart a = j)
    (z : Plane) (hz : z ∈ (A).arrowDomain a) (v : Plane) :=
  rotation_chart_indices hi hj (fun i j =>
      fderiv ℝ ((Bψ) i j a) z v +
        (channel) j ((A).arrow a z) (fderiv ℝ ((A).arrow a) z v) * (Bψ) i j a z =
        (Bψ) i j a z * (channel) i z v) (
    let hu := (A).arrowDomain_subset a hz
    let hv := (A).arrow_mem a z hz
    let h₁ := actual_frames x d n S anchor hn w ((A).sourceChart a)
    let h₂ := actual_frames x d n S anchor hn w ((A).targetChart a)
    frame_transition_law ((GG) ((A).sourceChart a)) ((GG) ((A).targetChart a)) z
      (((A).arrow_smooth a).contDiffAt (((A).arrowDomain_open a).mem_nhds hz))
      ((h₁.fr.contDiffAt (h₁.domain.mem_nhds hu)).differentiableAt (by simp))
      ((h₂.fr.contDiffAt (h₂.domain.mem_nhds hv)).differentiableAt (by simp))
      ((h₂.frInv.contDiffAt (h₂.domain.mem_nhds hv)).differentiableAt (by simp))
      (P026LC.nativeLC_change (A) (g) a z hz) v)
#print axioms native_rotation
#print axioms motion_first
#print axioms motion_last
#print axioms native_rotation_smooth
#print axioms metric_actual
#print axioms rotation_value
#print axioms rotation_ortho
#print axioms rotation_law
end Knot036.Chart
end
