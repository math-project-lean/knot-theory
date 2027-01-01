import P043GlobalFlatMetricPullback
import P043CovariantLocalNaturality
import P043NativeMultiplierEnergy
import P053E29OriginalFlatSignedFoundation
import P043InitialFibreInstances
import P053E29OriginalNativeCoordinates

/-! All finite covariant energies under an actual local isometry between
the original flat-coefficient manifold atlases.  Only the actual metric
and zeroth tensor pullbacks are inputs; all higher jets are derived. -/
open Lean Elab Command

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalFlatLocalEnergy
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P037OriginalFlat P037NativeAtlas P039FlatSignedSource P043RotationNativeCoordinates
open P043NativeTensorAlgebra P043NativeMultiplierEnergy NativeFiniteJets
universe u v w w' a b
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M N : Type v} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type a} [TopologicalSpace H] [ChartedSpace H M]
  {E' : Type w'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type b} [TopologicalSpace H'] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') {m : ℕ} {ι κ : Type v}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (D : κ→PartialDiffeomorph J 𝓘(ℝ,NativeE m) N (NativeE m) ∞)
  (newcovers : ∀p : N,∃j,p∈(D j).source)
variable (metricOld : NativeMetricData (M:=M) (P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers)) (metricNew : NativeMetricData (M:=N) (P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers)) (i : ι) (j : κ)
local instance : NormedAddCommGroup (InitialFibre x d S hS hAb anchor) := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ (InitialFibre x d S hS hAb anchor) := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (f : NativeE m→NativeE m) (U : Set (NativeE m)) (hU : IsOpen U)
  (hUi : U⊆((P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers)).domain i) (hmap : MapsTo f U (((P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers)).domain j))
  (hf : ContDiffOn ℝ ∞ f U)
  (hmetric : ∀(z : NativeE m),z∈U→∀(v w : NativeE m),
    NativeMetricData.tensor (M:=N) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers)) metricNew j (f z) (fderiv ℝ f z v) (fderiv ℝ f z w)=
      NativeMetricData.tensor (M:=M) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers)) metricOld i z v w)


variable {r : ℕ} (s : NativeE m→NativeOrdered m r (InitialFibre x d S hS hAb anchor))
  (t : OrderedCore x d S hS hAb anchor J D newcovers r)
  (hs : ContDiffOn ℝ ∞ s U)
  (hread : ∀z∈U,∀v : Fin r→NativeE m,
    t.val j (f z) (fun a=>fderiv ℝ f z (v a))=s z v)

include metricOld metricNew hU hUi hmap hf hmetric hs hread in
theorem all_jets (k : ℕ) (z : NativeE m) (hz : z∈U) (v : Fin (r+k)→NativeE m) :
    orderedCovariantTensorJet (coefficients x d S hS hAb anchor (P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers) metricNew) t k j (f z) (fun a=>fderiv ℝ f z (v a))=
      jet (P043EuclideanMetricPullback.coefficient (m:=m) (NativeMetricData.tensor (M:=M) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers)) metricOld i)) (0 : NativeE m→NativeE m→L[ℝ](InitialFibre x d S hS hAb anchor)→L[ℝ](InitialFibre x d S hS hAb anchor)) s k z v := by
  rw [orderedCovariantTensorJet_eq_jet]
  have H := P043CovariantLocalNaturality.flat_all_jets (E:=NativeE m) (V:=(InitialFibre x d S hS hAb anchor)) (W:=(InitialFibre x d S hS hAb anchor)) (P043EuclideanMetricPullback.coefficient (m:=m) (NativeMetricData.tensor (M:=M) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers)) metricOld i)) (P043EuclideanMetricPullback.coefficient (m:=m) (NativeMetricData.tensor (M:=N) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers)) metricNew j)) f (ContinuousLinearMap.id ℝ (InitialFibre x d S hS hAb anchor))
    s (t.val j) U (((P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers)).domain j) hU (((P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers)).domain_open j) hmap
    ((P026LC.nativeLC_smooth (P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers) metricOld i).mono hUi) (P026LC.nativeLC_smooth (P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers) metricNew j)
    hf hs (NativeCompactCore.core_smooth t j) hread
    (fun y hy a b=>lc_pullback I J C covers D newcovers metricOld metricNew i j f U hU hUi hmap hf hmetric y hy a b)
    k z hz v
  exact H

include metricOld metricNew hU hUi hmap hf hmetric hs hread in
theorem energy (k : ℕ) (z : NativeE m) (hz : z∈U) :
    jetEnergy (P043EuclideanMetricPullback.coefficient (m:=m) (NativeMetricData.tensor (M:=M) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers)) metricOld i)) (0 : NativeE m→NativeE m→L[ℝ](InitialFibre x d S hS hAb anchor)→L[ℝ](InitialFibre x d S hS hAb anchor)) s k
      (Geometry.GG37.nativeMetricFrame (P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers) metricOld i z) z=nativeJetEnergy (coefficients x d S hS hAb anchor (P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers) metricNew) metricNew t k j (f z) := by
  let e : Fin m→NativeE m := Geometry.GG37.nativeMetricFrame (P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers) metricOld i z
  let e' : Fin m→NativeE m := fun a=>fderiv ℝ f z (e a)
  have he := Geometry.GG37.nativeMetricFrame_orthonormal (P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers) metricOld i z (hUi hz)
  have he' (a b : Fin m) : NativeMetricData.tensor (M:=N) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers)) metricNew j (f z) (e' a) (e' b)=if a=b then 1 else 0 :=
    (hmetric z hz (e a) (e b)).trans (he a b)
  rw [←nativeJetPairing_self_eq_energy (coefficients x d S hS hAb anchor (P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers) metricNew) metricNew t k j (f z) (hmap hz)]
  unfold jetEnergy nativeJetPairing
  apply Finset.sum_congr rfl
  intro a ha
  rw [←pairing_in_any_actual_orthonormalFrame metricNew j (f z) e' he']
  unfold coefficientEnergy
  apply Finset.sum_congr rfl
  intro b hb
  have H := all_jets x d S hS hAb anchor I J C covers D newcovers metricOld metricNew i j f U hU hUi hmap hf hmetric
    s t hs hread a z hz (fun c=>e (b c))
  change ‖jet (P043EuclideanMetricPullback.coefficient (m:=m) (NativeMetricData.tensor (M:=M) (A:=(P037NativeAtlas.ofDiffeomorphicCover (M:=M) (m:=m) (ι:=ι) I C covers)) metricOld i)) (0 : NativeE m→NativeE m→L[ℝ](InitialFibre x d S hS hAb anchor)→L[ℝ](InitialFibre x d S hS hAb anchor)) s a z (fun c=>e (b c))‖^2=
    inner ℝ (orderedCovariantTensorJet (coefficients x d S hS hAb anchor (P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers) metricNew) t a j (f z) (fun c=>e' (b c)))
      (orderedCovariantTensorJet (coefficients x d S hS hAb anchor (P037NativeAtlas.ofDiffeomorphicCover (M:=N) (m:=m) (ι:=κ) J D newcovers) metricNew) t a j (f z) (fun c=>e' (b c)))
  rw [H,real_inner_self_eq_norm_sq]

#print all_jets
#print axioms all_jets
#print energy
#print axioms energy
run_cmd do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in #[``all_jets, ``energy] do
    let axs ← Lean.collectAxioms n
    let bad := axs.filter (fun a => !allowed.contains a)
    unless bad.isEmpty do
      throwError "Forbidden recursive axioms for {n}: {bad}"
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalFlatLocalEnergy
