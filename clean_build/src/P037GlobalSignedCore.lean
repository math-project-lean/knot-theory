import P037DiffeomorphicNativeAtlas
import P037NativeFlatExterior
import P037SignedNativeBundle

/-! Physical equivariant compact cores for the original global finite
representation. The local order-one native atlas retains its actual full
overlap laws, and the original global action imposes an additional, genuine
all-tangent-slot condition. Flat d preserves that condition by exterior
naturality, proved here rather than assumed by the provider. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open P037NativeAtlas I17FlatCapCoreInternal
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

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

def globalDeckChange (k : ZMod n) (i j : ι) :
    PartialDiffeomorph 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) (NativeE m) (NativeE m) ∞ :=
  ((C i).symm.trans (base k).toPartialDiffeomorph).trans (C j)

theorem globalDeckChange_source (k : ZMod n) (i j : ι) (z : NativeE m)
    (hz : z ∈ (globalDeckChange I C base k i j).source) : z ∈ (C i).target := hz.1.1

theorem globalDeckChange_target (k : ZMod n) (i j : ι) (z : NativeE m)
    (hz : z ∈ (globalDeckChange I C base k i j).source) :
    globalDeckChange I C base k i j z ∈ (C j).target :=
  (C j).map_source hz.2

abbrev AtlasCore (q : ℕ) :=
  EntireDegreeCore (ofDiffeomorphicCover I C covers)
    (nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers))
    (nativeAlternating x d S hS hAb anchor (ofDiffeomorphicCover I C covers)) q

def GlobalSignedCompatible (q : ℕ) (s : AtlasCore x d S hS hAb anchor I C covers q) : Prop :=
  ∀ (k : ZMod n) (i j : ι) (z : NativeE m),
    z ∈ (globalDeckChange I C base k i j).source →
      (s.val j (globalDeckChange I C base k i j z)).compContinuousLinearMap
        (fderiv ℝ (globalDeckChange I C base k i j) z) =
      signedFormMap x d S hS hAb anchor D26 m q k (s.val i z)

theorem globalSigned_all_slots (q : ℕ)
    (s : AtlasCore x d S hS hAb anchor I C covers q)
    (hs : GlobalSignedCompatible x d S hS hAb anchor D26 I C covers base q s)
    (k : ZMod n) (i j : ι) (z : NativeE m)
    (hz : z ∈ (globalDeckChange I C base k i j).source) (w : Fin q → NativeE m) :
    s.val j (globalDeckChange I C base k i j z)
        (fun a => fderiv ℝ (globalDeckChange I C base k i j) z (w a)) =
      signedTransport x d S hS hAb anchor D26 k (s.val i z w) :=
  congrArg (fun T => T w) (hs k i j z hz)

def physicalCore (q : ℕ) : Submodule ℝ (AtlasCore x d S hS hAb anchor I C covers q) where
  carrier := {s | GlobalSignedCompatible x d S hS hAb anchor D26 I C covers base q s}
  zero_mem' := by
    intro k i j z hz
    apply ContinuousAlternatingMap.ext
    intro w
    change (0 : InitialFibre x d S hS hAb anchor) = signedTransport x d S hS hAb anchor D26 k 0
    exact (map_zero _).symm
  add_mem' := by
    intro s t hs ht k i j z hz
    apply ContinuousAlternatingMap.ext
    intro w
    change s.val j (globalDeckChange I C base k i j z)
        (fun a => fderiv ℝ (globalDeckChange I C base k i j) z (w a)) +
      t.val j (globalDeckChange I C base k i j z)
        (fun a => fderiv ℝ (globalDeckChange I C base k i j) z (w a)) =
      signedTransport x d S hS hAb anchor D26 k (s.val i z w + t.val i z w)
    rw [map_add]
    exact congrArg₂ (fun a b => a+b)
      (globalSigned_all_slots x d S hS hAb anchor D26 I C covers base q s hs k i j z hz w)
      (globalSigned_all_slots x d S hS hAb anchor D26 I C covers base q t ht k i j z hz w)
  smul_mem' := by
    intro c s hs k i j z hz
    apply ContinuousAlternatingMap.ext
    intro w
    change c • s.val j (globalDeckChange I C base k i j z)
        (fun a => fderiv ℝ (globalDeckChange I C base k i j) z (w a)) =
      signedTransport x d S hS hAb anchor D26 k (c • s.val i z w)
    rw [map_smul]
    exact congrArg (fun a => c • a)
      (globalSigned_all_slots x d S hS hAb anchor D26 I C covers base q s hs k i j z hz w)

theorem nativeFlatD_preserves_globalSigned (q : ℕ)
    (s : AtlasCore x d S hS hAb anchor I C covers q)
    (hs : GlobalSignedCompatible x d S hS hAb anchor D26 I C covers base q s) :
    GlobalSignedCompatible x d S hS hAb anchor D26 I C covers base (q+1)
      (nativeFlatD x d S hS hAb anchor (ofDiffeomorphicCover I C covers) q s) := by
  intro k i j z hz
  let G := globalDeckChange I C base k i j
  have hz' : z ∈ G.source := hz
  have hi : z ∈ (ofDiffeomorphicCover I C covers).domain i :=
    globalDeckChange_source I C base k i j z hz
  have hj : G z ∈ (ofDiffeomorphicCover I C covers).domain j :=
    globalDeckChange_target I C base k i j z hz
  have hsi : ContDiffAt ℝ ∞ (s.val i) z :=
    (s.property.1 i).contDiffAt ((C i).open_target.mem_nhds hi)
  have hsj : ContDiffAt ℝ ∞ (s.val j) (G z) :=
    (s.property.1 j).contDiffAt ((C j).open_target.mem_nhds hj)
  have hG : ContDiffAt ℝ ∞ G z :=
    G.contMDiffOn_toFun.contDiffOn.contDiffAt (G.open_source.mem_nhds hz')
  have he : (fun y => (s.val j (G y)).compContinuousLinearMap (fderiv ℝ G y)) =ᶠ[𝓝 z]
      (fun y => signedFormMap x d S hS hAb anchor D26 m q k (s.val i y)) := by
    filter_upwards [G.open_source.mem_nhds hz'] with y hy
    exact hs k i j y hy
  have hd := he.extDeriv_eq
  rw [extDeriv_pullback (hsj.differentiableAt (by simp)) hG (by simp)] at hd
  change _ = extDeriv (fun y => (signedTransport x d S hS hAb anchor D26 k).toContinuousLinearMap.compContinuousAlternatingMap (s.val i y)) z at hd
  rw [extDeriv_coefficient _ _ _ (hsi.differentiableAt (by simp))] at hd
  change ((nativeFlatD x d S hS hAb anchor (ofDiffeomorphicCover I C covers) q s).val j (G z)).compContinuousLinearMap (fderiv ℝ G z) = _
  rw [nativeFlatD_literal x d S hS hAb anchor _ q s j (G z) hj,
    nativeFlatD_literal x d S hS hAb anchor _ q s i z hi]
  exact hd

def physicalD (q : ℕ) :
    physicalCore x d S hS hAb anchor D26 I C covers base q →ₗ[ℝ]
      physicalCore x d S hS hAb anchor D26 I C covers base (q+1) where
  toFun s := ⟨nativeFlatD x d S hS hAb anchor (ofDiffeomorphicCover I C covers) q s.val,
    nativeFlatD_preserves_globalSigned x d S hS hAb anchor D26 I C covers base q s.val s.property⟩
  map_add' s t := Subtype.ext
    (map_add (nativeFlatD x d S hS hAb anchor (ofDiffeomorphicCover I C covers) q) s.val t.val)
  map_smul' c s := Subtype.ext
    (map_smul (nativeFlatD x d S hS hAb anchor (ofDiffeomorphicCover I C covers) q) c s.val)

theorem physicalD_square (q : ℕ) :
    (physicalD x d S hS hAb anchor D26 I C covers base (q+1)).comp
      (physicalD x d S hS hAb anchor D26 I C covers base q) = 0 := by
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  exact LinearMap.congr_fun
    (nativeFlatD_square x d S hS hAb anchor (ofDiffeomorphicCover I C covers) q) s.val

#print axioms nativeFlatD_preserves_globalSigned
#print axioms physicalD
#print axioms physicalD_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
