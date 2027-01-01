import P043NativeLocalTensorDescent
import P053N12NativeCoverCore
import P043InitialFibreInstances

/-! The local tensor descent constructs the literal old OrderedCore,
on the supplied actual manifold and old charts, in the original fibre. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeLocalTensorCore
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037MetricGluing
open P043RotationNativeCoordinates P043NativeLocalTensorDescent
universe u v w a
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type a} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m q : ℕ} {ι : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M,∃ i,p∈(C i).source)
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
variable
  (T : M → ContinuousMultilinearMap ℝ (fun _ : Fin q => E)
    (InitialFibre x d S hS hAb anchor)) (O : Set M)
  (L : LocalData I C T O)
  (dense : ∀ (i : ι) (U : Set (NativeE m)), IsOpen U → U⊆(C i).target →
    U⊆closure (U∩regularSet I C O i))
  (K : Set M) (hK : IsCompact K) (hzero : ∀ p∈O,p∉K → T p=0)

def core :=
  ofCovariant x d S hS hAb anchor I C covers
    (family I C T O L)
    (family_smooth I C T O L dense)
    (family_covariant I C T O L dense)
    K hK (family_support I C T O L dense K hK hzero)
    (family_off I C T O L)

theorem core_family (i : ι) (z : NativeE m) :
    (core x d S hS hAb anchor I C covers T O L dense K hK hzero).val i z=
      family I C T O L i z := rfl

theorem core_read (i : ι) (z : NativeE m) (hz : z∈regularSet I C O i) :
    (core x d S hS hAb anchor I C covers T O L dense K hK hzero).val i z=
      raw I C T i z := family_read I C T O L dense i z hz

theorem core_local (i : ι) (z : NativeE m) (hz : z∈(C i).target)
    (l : KnotHolonomy.P036LocalSmoothDescent.LocalSmoothData
      (C i).target (regularSet I C O i) (raw I C T i) z) :
    EqOn (fun y => (core x d S hS hAb anchor I C covers T O L dense K hK hzero).val i y)
      l.value l.carrier := family_local I C T O L dense i z hz l

theorem core_tangent_read (p : M) (hp : p∈O) (v : Fin q → E) :
    tangent x d S hS hAb anchor I C covers
      (core x d S hS hAb anchor I C covers T O L dense K hK hzero) p v=T p v := by
  obtain ⟨i,hi⟩ := covers p
  have hc := tangent_at_chart x d S hS hAb anchor I C covers
    (core x d S hS hAb anchor I C covers T O L dense K hK hzero) i p hi v
  have hr : C i p∈regularSet I C O i := by
    refine ⟨(C i).map_source hi,?_⟩
    exact (congrArg (fun y : M=>y∈O) ((C i).left_inv hi)).mpr hp
  rw [core_read x d S hS hAb anchor I C covers T O L dense K hK hzero i (C i p) hr] at hc
  change tangent x d S hS hAb anchor I C covers
      (core x d S hS hAb anchor I C covers T O L dense K hK hzero) p v=
    T ((C i).symm (C i p)) (fun k => mfderiv 𝓘(ℝ,NativeE m) I (C i).symm (C i p)
      (mfderiv I 𝓘(ℝ,NativeE m) (C i) p (v k))) at hc
  have hv : (fun k => mfderiv 𝓘(ℝ,NativeE m) I (C i).symm (C i p)
      (mfderiv I 𝓘(ℝ,NativeE m) (C i) p (v k)))=v := by
    funext k
    exact partial_right_tangent 𝓘(ℝ,NativeE m) I (C i).symm p hi (v k)
  exact hc.trans ((congrArg (fun y : M=>T y
    (fun k=>(mfderiv 𝓘(ℝ,NativeE m) I (C i).symm (C i p) : NativeE m→L[ℝ]E)
      ((mfderiv I 𝓘(ℝ,NativeE m) (C i) p : E→L[ℝ]NativeE m) (v k))))
    ((C i).left_inv hi)).trans (congrArg (T p) hv))

#print axioms core
#print axioms core_tangent_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeLocalTensorCore
