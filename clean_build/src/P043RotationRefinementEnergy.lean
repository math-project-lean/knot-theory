import P043NativeMultiplierEnergy
import P043RotationRestrictedSigned
import P053E29OriginalLocalCore
import P053E29OriginalLocalQuotientMetric

/-! Literal old-chart restrictions preserve every true covariant jet and
its intrinsic same-metric energy. The actual callers discharge the metric
readback by their unchanged original tensor constructors. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationRefinementEnergy
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates
open P043QuotientAtlasAllRefinement NativeFiniteJets P039FlatSignedSource
universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι→ PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (base : ZMod n→ Diffeomorph I I M M ∞)
  (base_zero : ∀p,base 0 p=p)
  (base_add : ∀k l p,base (k+l) p=base k (base l p))
  (dichotomy : ∀p : M,(∀k,base k p=p) ∨ Injective (fun k=>base k p))
local notation "Cs" => charts I C base base_zero base_add dichotomy
variable {X : Type v} [TopologicalSpace X] [T2Space X]
  (D : P043LocalQuotientAtlas.CoverData I (charts I C base base_zero base_add dichotomy) base X)
local notation "A0" => ofDiffeomorphicCover I C covers
local notation "A1" => P043LocalQuotientAtlas.atlas I Cs base D
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "QC" q => P043RotationLocalCore.QuotientCore x d S hS hAb anchor D26 I Cs base D q
variable (g0 : NativeMetricData (ofDiffeomorphicCover I C covers))
  (g1 : NativeMetricData (P043LocalQuotientAtlas.atlas I
    (charts I C base base_zero base_add dichotomy) base D))
  (hmetric : ∀ (p : Index I C) (z : NativeE m),g1.tensor p z=g0.tensor p.1 z)
local notation "R0" => coefficients x d S hS hAb anchor A0 g0
local notation "R1" => coefficients x d S hS hAb anchor A1 g1

def oldCore {q : ℕ} (s : QC q) : OrderedCore x d S hS hAb anchor I C covers q :=
  P043RotationRestrictedCore.lift x d S hS hAb anchor I C covers base base_zero base_add dichotomy
    (P043RotationLocalCore.fromQuotient x d S hS hAb anchor D26 I Cs base D s).val

theorem oldCore_read {q : ℕ} (s : QC q) (p : Index I C) (z : NativeE m)
    (hz : z∈(Cs p).target) :
    (oldCore x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s).val p.1 z =
      s.val p z := by
  exact P043RotationRestrictedCore.lift_read x d S hS hAb anchor I C covers base
    base_zero base_add dichotomy
    (P043RotationLocalCore.fromQuotient x d S hS hAb anchor D26 I Cs base D s).val p z hz

include hmetric in
theorem lc_read (p : Index I C) (z : NativeE m) :
    P026LC.nativeLC A1 g1 p z=P026LC.nativeLC A0 g0 p.1 z := by
  have hg : P026LC.coordinateMetric A1 g1 p = P026LC.coordinateMetric A0 g0 p.1 := by
    funext a
    unfold P026LC.coordinateMetric P026LC.coordinateTensor
    rw [hmetric]
    rfl
  simp only [P026LC.nativeLC,hg]
  rfl

include hmetric in
theorem step_read {q : ℕ} (p : Index I C)
    (f : NativeE m→NativeOrdered m q V) (z : NativeE m) :
    orderedCovariantTensor R1 p f z=orderedCovariantTensor R0 p.1 f z := by
  rw [P043NativeMultiplierEnergy.orderedCovariantTensor_eq_derivative,
    P043NativeMultiplierEnergy.orderedCovariantTensor_eq_derivative]
  change P026TensorAllSlots.derivative (P026LC.nativeLC A1 g1 p)
      (0 : NativeE m→NativeE m→L[ℝ]V→L[ℝ]V) f z =
    P026TensorAllSlots.derivative (P026LC.nativeLC A0 g0 p.1)
      (0 : NativeE m→NativeE m→L[ℝ]V→L[ℝ]V) f z
  have he := funext (fun y=>lc_read I C covers base base_zero base_add dichotomy D g0 g1 hmetric p y)
  rw [he]

include hmetric in
theorem jet_read {q : ℕ} (s : QC q) (a : ℕ) (p : Index I C) (z : NativeE m)
    (hz : z∈(Cs p).target) :
    orderedCovariantTensorJet R1 s a p z =
      orderedCovariantTensorJet R0
        (oldCore x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s)
        a p.1 z := by
  induction a generalizing z with
  | zero=> exact (oldCore_read x d S hS hAb anchor D26 I C covers base
      base_zero base_add dichotomy D s p z hz).symm
  | succ a ih=>
    rw [orderedCovariantTensorJet_succ,orderedCovariantTensorJet_succ]
    have he : (fun y=>orderedCovariantTensorJet R1 s a p y)=ᶠ[𝓝 z]
        (fun y=>orderedCovariantTensorJet R0
          (oldCore x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s)
          a p.1 y) := by
      filter_upwards [(Cs p).open_target.mem_nhds hz] with y hy
      exact ih y hy
    exact (orderedCovariantTensor_congr_germ R1 p _ _ z (ih z hz) he).trans
      (step_read x d S hS hAb anchor I C covers base base_zero base_add dichotomy D
        g0 g1 hmetric p _ z)

include hmetric in
theorem pairing_read {q : ℕ} (s t : QC q) (a : ℕ) (p : Index I C) (z : NativeE m)
    (hz : z∈(Cs p).target) :
    nativeJetPairing R1 g1 s t a p z =
      nativeJetPairing R0 g0
        (oldCore x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s)
        (oldCore x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D t)
        a p.1 z := by
  unfold nativeJetPairing
  apply Finset.sum_congr rfl
  intro k hk
  rw [jet_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
      g0 g1 hmetric s k p z hz,
    jet_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
      g0 g1 hmetric t k p z hz]
  unfold nativeOrderedPairing
  rw [hmetric p z]
  rfl

include hmetric in
theorem energy_read {q : ℕ} (s : QC q) (a : ℕ) (p : Index I C) (z : NativeE m)
    (hz : z∈(Cs p).target) :
    nativeJetEnergy R1 g1 s a p z =
      nativeJetEnergy R0 g0
        (oldCore x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s)
        a p.1 z := by
  have hzo : z∈(C p.1).target := charts_target_subset I C base base_zero base_add dichotomy p hz
  rw [←nativeJetPairing_self_eq_energy R1 g1 s a p z hz,
    ←nativeJetPairing_self_eq_energy R0 g0
      (oldCore x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D s)
      a p.1 z hzo]
  exact pairing_read x d S hS hAb anchor D26 I C covers base base_zero base_add dichotomy D
    g0 g1 hmetric s s a p z hz

#print axioms jet_read
#print axioms energy_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationRefinementEnergy
end
