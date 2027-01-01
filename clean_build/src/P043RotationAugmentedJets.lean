import P043RotationAugmentedCore
import P053E29OriginalFlatSignedFoundation

/-! Every actual I02 covariant jet and finite energy pairing is read through
the common native refinement. This invokes the existing proved first
covariant arrow law with the unchanged flat coefficient connection and
actual Levi-Civita terms; ordinary derivative jets are not substituted. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationAugmentedJets
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P043RotationNativeCoordinates
open P043RotationAugmentedMetric P043RotationAugmentedCore NativeFiniteJets P039FlatSignedSource

universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι→ PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M,∃ i,p∈(C i).source)
  (g : NativeMetricData (ofDiffeomorphicCover I C covers))
  (L : Diffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  {q : ℕ} (s t : OrderedCore x d S hS hAb anchor I C covers q)

local notation "A0" => ofDiffeomorphicCover I C covers
local notation "A1" => atlas I C L
local notation "g1" => metric I C covers g L
local notation "RC0" => coefficients x d S hS hAb anchor A0 g
local notation "RC1" => coefficients x d S hS hAb anchor A1 g1
local notation "B1" => nativeCoefficients x d S hS hAb anchor A1
local notation "s1" => core x d S hS hAb anchor I C covers L s
local notation "t1" => core x d S hS hAb anchor I C covers L t

theorem old_coefficient (i : ι) : (RC1).coefficient (.inl i)=(RC0).coefficient i := rfl

theorem old_christoffel (i : ι) : (RC1).christoffel (.inl i)=(RC0).christoffel i := rfl

theorem old_step {a : ℕ} (i : ι)
    (f : NativeE m→ NativeOrdered m a (InitialFibre x d S hS hAb anchor)) (z : NativeE m) :
    orderedCovariantTensor RC1 (.inl i) f z=orderedCovariantTensor RC0 i f z := rfl

theorem old_jet (a : ℕ) (i : ι) (z : NativeE m) :
    orderedCovariantTensorJet RC1 s1 a (.inl i) z=
      orderedCovariantTensorJet RC0 s a i z := by
  induction a generalizing z with
  | zero=>exact core_old x d S hS hAb anchor I C covers L s i z
  | succ a ih=>
    rw [orderedCovariantTensorJet_succ,orderedCovariantTensorJet_succ]
    have hf := funext ih
    rw [hf]
    rfl

theorem old_pairing (a : ℕ) (i : ι) (z : NativeE m) :
    nativeJetPairing RC1 g1 s1 t1 a (.inl i) z=nativeJetPairing RC0 g s t a i z := by
  unfold nativeJetPairing
  apply Finset.sum_congr rfl
  intro k _
  rw [old_jet x d S hS hAb anchor I C covers g L s k i z,
    old_jet x d S hS hAb anchor I C covers g L t k i z]
  rfl

theorem actual_jet_cross (a : ℕ) (i : ι) (z : NativeE m)
    (hz : z∈(globalChart I C L i).source)
    (v : Fin (q+a)→ NativeE m) :
    orderedCovariantTensorJet RC0 s a i (globalChart I C L i z)
        (fun b=>fderiv ℝ (globalChart I C L i) z (v b)) =
      orderedCovariantTensorJet RC1 s1 a (.inr ()) z v := by
  have h := orderedJets_follow_actual_first_arrow B1 RC1
    (coefficients_smooth x d S hS hAb anchor A1 g1)
    (christoffel_smooth x d S hS hAb anchor A1 g1)
    (first_arrow x d S hS hAb anchor A1 g1) s1 a
    (.inr (),.inl i) z hz v
  change orderedCovariantTensorJet RC1 s1 a (.inl i) (globalChart I C L i z)
      (fun b=>(overlapDerivative I (charts I C L) (.inr ()) (.inl i) z).toContinuousLinearMap (v b)) =
    orderedCovariantTensorJet RC1 s1 a (.inr ()) z v at h
  rw [old_jet x d S hS hAb anchor I C covers g L s a i _] at h
  have hd := overlapDerivative_eq I (charts I C L) (.inr ()) (.inl i) z hz
  change (overlapDerivative I (charts I C L) (.inr ()) (.inl i) z).toContinuousLinearMap=
    fderivWithin ℝ (globalChart I C L i) (globalChart I C L i).source z at hd
  rw [fderivWithin_of_isOpen (globalChart I C L i).open_source hz] at hd
  rw [hd] at h
  exact h

theorem actual_pairing_cross (a : ℕ) (i : ι) (z : NativeE m)
    (hz : z∈(globalChart I C L i).source) :
    nativeJetPairing RC1 g1 s1 t1 a (.inr ()) z=
      nativeJetPairing RC0 g s t a i (globalChart I C L i z) := by
  have h := nativeJetPairing_all_orders_arrow B1 RC1
    (coefficients_smooth x d S hS hAb anchor A1 g1)
    (christoffel_smooth x d S hS hAb anchor A1 g1)
    (first_arrow x d S hS hAb anchor A1 g1) g1 s1 t1 a
    (.inr (),.inl i) z hz
  change nativeJetPairing RC1 g1 s1 t1 a (.inl i) (globalChart I C L i z)=
    nativeJetPairing RC1 g1 s1 t1 a (.inr ()) z at h
  rw [old_pairing x d S hS hAb anchor I C covers g L s t a i _] at h
  exact h.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationAugmentedJets
