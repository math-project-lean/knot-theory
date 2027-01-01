import CylinderMetric
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9800
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Atlas
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037OriginalFlat P037ActualNative P037NativeAtlas P037ProductCalibration
open Geometry.GG41Original Geometry.GG41Product NativeCompactCore
open KnotHolonomy.ContractRevision20261109 SourceActualCapSphereRegularity
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry

open Geometry.GG41ProductMeasure
open KnotHolonomy.Dots.Development.ImmersedCobordism
universe u

open P053E29Cap
open SourceEndpointContracts
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open scoped P053E29Cap
set_option synthInstance.maxHeartbeats 300000
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n] (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "Col" => InitialFibre x d S hS hAb anchor


open scoped RealInnerProductSpace
open NativeFiniteJets
variable {m r : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def valuePair (e : Fin m → NativeE m) (a b : NativeAlternating m r V) : ℝ :=
  (r.factorial:ℝ)⁻¹ * ∑ l : Fin r → Fin m,
    ⟪a (fun j => e (l j)),b (fun j => e (l j))⟫

theorem valuePair_diag (e : Fin m → NativeE m) (a : NativeAlternating m r V) :
    0 ≤ valuePair e a a := by
  apply mul_nonneg (by positivity : 0 ≤ (r.factorial:ℝ)⁻¹)
  apply Finset.sum_nonneg
  exact fun i _ => real_inner_self_nonneg

theorem valuePair_zero_left (e : Fin m → NativeE m) (b : NativeAlternating m r V) :
    valuePair e 0 b = 0 := by simp [valuePair]

theorem valuePair_zero_right (e : Fin m → NativeE m) (b : NativeAlternating m r V) :
    valuePair e b 0 = 0 := by simp [valuePair]

theorem valuePair_scale (e : Fin m → NativeE m) (a b : NativeAlternating m r V) (c : ℝ) :
    valuePair e (c • a) (c • b) = c^2 * valuePair e a b := by
  simp only [valuePair,ContinuousAlternatingMap.smul_apply,real_inner_smul_left,real_inner_smul_right,
    ← Finset.mul_sum]
  ring

theorem frame_eq {M : Type*} [TopologicalSpace M] (A : NativeAtlasData M)
    (g : NativeMetricData A) (i j : A.Chart) (z : A.Model)
    (h : g.tensor i z = g.tensor j z) :
    Geometry.GG37.nativeMetricFrame A g i z = Geometry.GG37.nativeMetricFrame A g j z := by
  unfold Geometry.GG37.nativeMetricFrame
  rw [h]

variable (part : AuxiliaryComponent)
local notation "A" => P053E29Cap.atlas x d S hS anchor hn G part
local notation "g" => P053E29Cap.metric x d S hS anchor hn G part
local notation "F" => nativePairingField x d S hS hAb anchor D26 hn G part
local notation "E" => fun q => P053E29Cap.Core x d S hS hAb anchor D26 hn G part q

theorem field_zero_read (q : ℕ) (a b : (E) q)
    (i : (A).Chart) (z : (A).Model) (hz : z ∈ (A).domain i) :
    (F) q 0 a b ((A).projection i z) =
      valuePair (Geometry.GG37.nativeMetricFrame A g i z) (a.val.val i z) (b.val.val i z) := by
  rw [nativePairingField_read x d S hS hAb anchor D26 hn G part q 0 a b i z hz]
  unfold nativePhysicalPairing
  simp only [nativeJetPairing,Nat.zero_add,Finset.sum_range_one,orderedCovariantTensorJet_zero]
  rw [← nativeOrderedPairing_eq_frame (V := P053E29Cap.fibres x d S hS hAb anchor hn G part)
    (q := q) g i z hz]
  rfl

theorem field_nonneg (q : ℕ) (a : (E) q) (p : Carrier x d hn part) :
    0 ≤ (F) q 0 a a p := by
  obtain ⟨i,z,hz,h⟩ := (A).covers p
  rw [←h,field_zero_read x d n hn S hS hAb anchor G D26 part q a a i z hz]
  exact valuePair_diag _ _

#print axioms valuePair_diag
#print axioms valuePair_scale
#print axioms frame_eq
#print axioms field_zero_read
#print axioms field_nonneg
end Knot036.Atlas
end
