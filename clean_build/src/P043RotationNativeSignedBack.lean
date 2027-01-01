import P043RotationNativePullback
import P043RotationNativeSigned

/-! Reverse signed readback. The actual finite base action and its actual
coordinate conjugacy supply the entire old global signed condition. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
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
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type v}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (covers : ∀ p : M, ∃ i, p ∈ (C i).source)
  (base : ZMod n → Diffeomorph I I M M ∞)
  (L : Diffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (G : ZMod n → NativeE m ≃L[ℝ] NativeE m)
  (hconj : ∀ k z,L.symm (G k z)=base k (L.symm z))

local notation "V" => InitialFibre x d S hS hAb anchor

include hconj in
theorem coordinate_conjugacy (k : ZMod n) (p : M) : L (base k p)=G k (L p) := by
  have h := congrArg L (hconj k (L p))
  simpa only [L.symm_apply_apply,L.apply_symm_apply] using h.symm

include hconj in
theorem localToGlobal_deck (k : ZMod n) (i j : ι) (z : NativeE m)
    (hz : z∈(globalDeckChange I C base k i j).source) :
    localToGlobal I C L j (globalDeckChange I C base k i j z)=G k (localToGlobal I C L i z) := by
  change L ((C j).symm (C j (base k ((C i).symm z))))=G k (L ((C i).symm z))
  erw [(C j).left_inv hz.2]
  exact coordinate_conjugacy I base L G hconj k ((C i).symm z)

include hconj in
theorem localToGlobal_deck_derivative (k : ZMod n) (i j : ι) (z : NativeE m)
    (hz : z∈(globalDeckChange I C base k i j).source) :
    (fderiv ℝ (localToGlobal I C L j) (globalDeckChange I C base k i j z)).comp
        (fderiv ℝ (globalDeckChange I C base k i j) z) =
      (G k).toContinuousLinearMap.comp (fderiv ℝ (localToGlobal I C L i) z) := by
  let T := globalDeckChange I C base k i j
  let e := localToGlobal I C L j
  have ht : T z∈e.source := by
    rw [localToGlobal_source]
    exact (C j).map_source hz.2
  have hi : z∈(localToGlobal I C L i).source := by
    rw [localToGlobal_source]
    exact hz.1.1
  have heq : (e ∘ T) =ᶠ[𝓝 z] (G k ∘ localToGlobal I C L i) := by
    filter_upwards [T.open_source.mem_nhds hz] with y hy
    exact localToGlobal_deck I C base L G hconj k i j y hy
  have hd := heq.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp z
      ((e.contMDiffOn_toFun.contDiffOn.contDiffAt (e.open_source.mem_nhds ht)).differentiableAt (by simp))
      ((T.contMDiffOn_toFun.contDiffOn.contDiffAt (T.open_source.mem_nhds hz)).differentiableAt (by simp)),
    fderiv_comp z (G k).differentiableAt
      (((localToGlobal I C L i).contMDiffOn_toFun.contDiffOn.contDiffAt
        ((localToGlobal I C L i).open_source.mem_nhds hi)).differentiableAt (by simp)),
    (G k).fderiv] at hd
  exact hd

include hconj in
theorem pullCore_signed {q : ℕ} (f : NativeE m→NativeOrdered m q V)
    (hf : ContDiff ℝ ∞ f) (K : Set (NativeE m)) (hK : IsCompact K)
    (hzero : ∀ z,z∉K→f z=0)
    (hsigned : ∀ k z (v : Fin q→NativeE m),
      f (G k z) (fun a=>G k (v a))=signedTransport x d S hS hAb anchor D26 k (f z v)) :
    OrderedSigned x d S hS hAb anchor D26 I C covers base
      (pullCore x d S hS hAb anchor I C covers L f hf K hK hzero) := by
  intro k i j z hz v
  change pullFamily x d S hS hAb anchor I C L f j (globalDeckChange I C base k i j z)
      (fun a=>fderiv ℝ (globalDeckChange I C base k i j) z (v a)) =
    signedTransport x d S hS hAb anchor D26 k
      (pullFamily x d S hS hAb anchor I C L f i z v)
  erw [pullFamily_read x d S hS hAb anchor I C L f j _ ((C j).map_source hz.2),
    pullFamily_read x d S hS hAb anchor I C L f i z hz.1.1,
    localToGlobal_deck I C base L G hconj k i j z hz]
  have hv : (fun a=>fderiv ℝ (localToGlobal I C L j) (globalDeckChange I C base k i j z)
        (fderiv ℝ (globalDeckChange I C base k i j) z (v a))) =
      (fun a=>G k (fderiv ℝ (localToGlobal I C L i) z (v a))) := by
    funext a
    exact congrArg (fun D=>D (v a))
      (localToGlobal_deck_derivative I C base L G hconj k i j z hz)
  erw [hv]
  exact hsigned k (localToGlobal I C L i z)
    (fun a=>fderiv ℝ (localToGlobal I C L i) z (v a))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeCoordinates
