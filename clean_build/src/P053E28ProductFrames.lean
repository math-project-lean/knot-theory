import P053E28NativeReconstruction
import P053E28Translated
import GG39bGuardEstimates
import P026NativeLCModelRead
import P037CylinderInverseDerivative
import P037OriginalProductTangent
import P053E28OriginalProfiles
import P037ProductOriented
import P037RefinedHodgeReadout
import P037AuxiliaryTensorReadout
import P046SymbolFourier

set_option quotPrecheck false
attribute [local instance] Classical.propDecidable


/- Exact original GG39bWholeCylinders source, SHA256 136d86aea8e304c293be776217a63c918a16961782f21b4fa1495f7e4479e85f. -/

/-! Both same-original full native cylinders, with the fixed finite native
boundary charts, the original positive finite actions and the shared integer
cutoff grid. Scalar and larger-guard derivatives are bounded at every finite order. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1000000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bCylinders
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original Geometry.GG41Product
open GG39bInvariantBoundary

private theorem product_compact {E H Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y] [CompactSpace Y] [Fintype ι]
    {I : ModelWithCorners ℝ E H} {U : ι→Set Y} (p : GG39bSquareCover.Data I Y ι univ U)
    (g : Bool) (i : ι) (k : ℤ) :
    HasCompactSupport (if g then GG39bProductTail.guard p i k else GG39bProductTail.scalar p i k) := by
  cases g
  · have hc : HasCompactSupport (p.scalar i) :=
      isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)
    exact (hc.prod (GG39bFixedGrid.translated_compact (k:ℝ))).of_isClosed_subset
      isClosed_closure (GG39bProductTail.scalar_tsupport p i k)
  · have hc : HasCompactSupport (GG39bFixedGrid.translatedGuard (k:ℝ)) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure (GG39bFixedGrid.translatedGuard_tsupport (k:ℝ))
    have hb : HasCompactSupport (p.guard i) :=
      isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)
    exact (hb.prod hc).of_isClosed_subset
      isClosed_closure (GG39bProductTail.guard_tsupport p i k)

variable (n : ℕ) (hn : 0<n)
def incomingField (g : Bool) (ik : IncomingChartIndex×ℤ) : IncomingCylinder→ℝ :=
  if g then incomingGuard n hn ik.1 ik.2 else incomingScalar n hn ik.1 ik.2

def incomingBound (g : Bool) (m : ℕ) : ℝ := if g then
  GG39bGuardEstimates.derivativeBound (GG39bFiniteChartFamily.coordinate incomingFixedBoundaryChart
    GG39bActualBoundary.incomingCover (incomingCover n hn).guard) m
  else incomingDerivativeBound n hn m

theorem incoming_smooth (g : Bool) (ik : IncomingChartIndex×ℤ) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (incomingField n hn g ik) := by
  cases g
  · exact GG39bProductTail.scalar_smooth (incomingCover n hn) ik.1 ik.2
  · exact GG39bProductTail.guard_smooth (incomingCover n hn) ik.1 ik.2

theorem incoming_compact (g : Bool) (ik : IncomingChartIndex×ℤ) : HasCompactSupport (incomingField n hn g ik) :=
  product_compact (incomingCover n hn) g ik.1 ik.2

theorem incoming_locallyFinite (g : Bool) : LocallyFinite (fun ik=>tsupport (incomingField n hn g ik)) := by
  cases g
  · exact GG39bProductTail.locallyFinite_supports (incomingCover n hn)
  · exact GG39bGuardEstimates.product_guard_locallyFinite (incomingCover n hn)

theorem incoming_deck (g : Bool) (ik : IncomingChartIndex×ℤ) (q : IncomingCylinder) :
    incomingField n hn g ik (GG39bActualDeck.incomingPositive n q.1,q.2)=incomingField n hn g ik q := by
  cases g
  · exact incoming_scalar_invariant n hn ik.1 ik.2 q
  · exact incoming_guard_invariant n hn ik.1 ik.2 q

theorem incoming_bound (g : Bool) (m k : ℕ) (hk : k≤m) (i : IncomingChartIndex)
    (v : IncomingChartIndex×ℤ) (q : Model) (hq : q.1∈(incomingFixedBoundaryChart i).target)
    (hy : (incomingFixedBoundaryChart i).symm q.1∈tsupport (GG39bActualBoundary.incomingCover.scalar i)) :
    ‖iteratedFDeriv ℝ k (fun z=>incomingField n hn g v ((incomingFixedBoundaryChart i).symm z.1,z.2)) q‖≤ incomingBound n hn g m := by
  cases g
  · exact incoming_finite_order_bound n hn m k hk i v.1 v.2 q hq hy
  · exact GG39bGuardEstimates.native_finite_order_bound incomingFixedBoundaryChart
      GG39bActualBoundary.incomingCover (incomingCover n hn).guard (incomingCover n hn).guard_smooth
      (fun i=>(incomingFixedBoundaryChart_native_smooth i).2) m k hk i v.1 v.2 q hq hy

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : CompactSpace (OutgoingBoundary x d n) := GG39bActualBoundary.outgoingCompact x d n (NeZero.pos n)

def outgoingField (g : Bool) (ik : OutgoingChartIndex x d n hn×ℤ) : OutgoingCylinder x d n→ℝ :=
  if g then outgoingGuard x d n hn ik.1 ik.2 else outgoingScalar x d n hn ik.1 ik.2

def outgoingBound (g : Bool) (m : ℕ) : ℝ := if g then
  GG39bGuardEstimates.derivativeBound (GG39bFiniteChartFamily.coordinate (outgoingFixedBoundaryChart x d n hn)
    (GG39bActualBoundary.outgoingCover x d n hn) (outgoingCover x d n hn).guard) m
  else outgoingDerivativeBound x d n hn m

theorem outgoing_smooth (g : Bool) (ik : OutgoingChartIndex x d n hn×ℤ) :
    ContMDiff OutgoingNativeProductModel 𝓘(ℝ) ∞ (outgoingField n hn x d g ik) := by
  cases g
  · exact GG39bProductTail.scalar_smooth (outgoingCover x d n hn) ik.1 ik.2
  · exact GG39bProductTail.guard_smooth (outgoingCover x d n hn) ik.1 ik.2

theorem outgoing_compact (g : Bool) (ik : OutgoingChartIndex x d n hn×ℤ) : HasCompactSupport (outgoingField n hn x d g ik) :=
  product_compact (outgoingCover x d n hn) g ik.1 ik.2

theorem outgoing_locallyFinite (g : Bool) : LocallyFinite (fun ik=>tsupport (outgoingField n hn x d g ik)) := by
  cases g
  · exact GG39bProductTail.locallyFinite_supports (outgoingCover x d n hn)
  · exact GG39bGuardEstimates.product_guard_locallyFinite (outgoingCover x d n hn)

theorem outgoing_deck (g : Bool) (ik : OutgoingChartIndex x d n hn×ℤ) (q : OutgoingCylinder x d n) :
    outgoingField n hn x d g ik (GG39bActualDeck.outgoingPositive x d n hn q.1,q.2)=outgoingField n hn x d g ik q := by
  cases g
  · exact outgoing_scalar_invariant x d n hn ik.1 ik.2 q
  · exact outgoing_guard_invariant x d n hn ik.1 ik.2 q

theorem outgoing_bound (g : Bool) (m k : ℕ) (hk : k≤m) (i : OutgoingChartIndex x d n hn)
    (v : OutgoingChartIndex x d n hn×ℤ) (q : Model) (hq : q.1∈(outgoingFixedBoundaryChart x d n hn i).target)
    (hy : (outgoingFixedBoundaryChart x d n hn i).symm q.1∈tsupport ((GG39bActualBoundary.outgoingCover x d n hn).scalar i)) :
    ‖iteratedFDeriv ℝ k (fun z=>outgoingField n hn x d g v ((outgoingFixedBoundaryChart x d n hn i).symm z.1,z.2)) q‖≤outgoingBound n hn x d g m := by
  cases g
  · exact outgoing_finite_order_bound x d n hn m k hk i v.1 v.2 q hq hy
  · exact GG39bGuardEstimates.native_finite_order_bound (outgoingFixedBoundaryChart x d n hn)
      (GG39bActualBoundary.outgoingCover x d n hn) (outgoingCover x d n hn).guard (outgoingCover x d n hn).guard_smooth
      (fun i=>(outgoingFixedBoundaryChart_native_smooth x d n hn i).2) m k hk i v.1 v.2 q hq hy

#print axioms incoming_bound
#print axioms outgoing_bound
#print axioms outgoing_compact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bCylinders

end

/-! The fixed translated product grid acts on I01's original full-native
test carrier through the original product coordinate. Compact tests see a
finite number of translates, and the actual enlarged guard absorbs each. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
open Set Function
open scoped Topology BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
open GG39bFixedGrid
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (F : (A).Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport A F)
  (height : M → ℝ)
  (hHeight : ∀ i, ContDiffOn ℝ ∞ (fun z => height ((A).projection i z)) ((A).domain i))

def nativeGridScalar (k : ℤ) :
    NativeCompactCore.Core A F R →ₗ[ℝ] NativeCompactCore.Core A F R :=
  nativeScalar A F R (fun x => translated (k : ℝ) (height x))
    (fun i => (translated_smooth (k : ℝ)).comp_contDiffOn (hHeight i))

@[simp] theorem nativeGridScalar_apply (k : ℤ)
    (s : NativeCompactCore.Core A F R) (i : (A).Chart) (z : (A).Model) :
    (nativeGridScalar A F R height hHeight k s).val i z =
      translated (k : ℝ) (height ((A).projection i z)) • s.val i z :=
  nativeScalar_apply A F R _ _ s i z

def nativeGridGuard (k : ℤ) :
    NativeCompactCore.Core A F R →ₗ[ℝ] NativeCompactCore.Core A F R :=
  nativeScalar A F R (fun x => translatedGuard (k : ℝ) (height x))
    (fun i => (guard_smooth.comp (contDiff_id.sub contDiff_const)).comp_contDiffOn (hHeight i))

@[simp] theorem nativeGridGuard_apply (k : ℤ)
    (s : NativeCompactCore.Core A F R) (i : (A).Chart) (z : (A).Model) :
    (nativeGridGuard A F R height hHeight k s).val i z =
      translatedGuard (k : ℝ) (height ((A).projection i z)) • s.val i z :=
  nativeScalar_apply A F R _ _ s i z

/-- The original enlarged guard is exactly one on the original grid
profile's support, as an equality in the original test carrier. -/
theorem native_grid_guard_absorbs (k : ℤ) (s : NativeCompactCore.Core A F R) :
    nativeGridGuard A F R height hHeight k (nativeGridScalar A F R height hHeight k s) =
      nativeGridScalar A F R height hHeight k s := by
  apply NativeCompactCore.ext
  intro i z
  simp only [nativeGridGuard_apply, nativeGridScalar_apply]
  by_cases hz : translated (k : ℝ) (height ((A).projection i z)) = 0
  · simp [hz]
  · rw [translatedGuard_one_on_support (k : ℝ) _ (subset_tsupport _ hz), one_smul]

theorem native_grid_reconstruction (s : NativeCompactCore.Core A F R)
    (K : Set ℝ) (hK : IsCompact K)
    (hsK : ∀ i z, z ∈ (A).domain i → height ((A).projection i z) ∉ K → s.val i z = 0) :
    ∑ k ∈ compactGridIndices K hK,
      nativeGridScalar A F R height hHeight k (nativeGridScalar A F R height hHeight k s) = s := by
  apply NativeCompactCore.ext_on
  intro i z hz
  simp only [Submodule.coe_sum, Finset.sum_apply, nativeGridScalar_apply, smul_smul, ← pow_two]
  by_cases hp : height ((A).projection i z) ∈ K
  · rw [← Finset.sum_smul, compact_grid_square_sum K hK _ hp, one_smul]
  · simp only [hsK i z hz hp, smul_zero, Finset.sum_const_zero]

/-- A true compact core test supplies its own finite set of actual grid
translates. Compactness is only used on that test's original support. -/
theorem native_grid_finite_reconstruction (hHeightC : Continuous height)
    (s : NativeCompactCore.Core A F R) :
    ∃ I : Finset ℤ, ∑ k ∈ I,
      nativeGridScalar A F R height hHeight k (nativeGridScalar A F R height hHeight k s) = s := by
  obtain ⟨C,hC,hsC⟩ := NativeCompactCore.core_compactlySupported s
  let K := height '' C
  have hK : IsCompact K := hC.image hHeightC
  refine ⟨compactGridIndices K hK, native_grid_reconstruction A F R height hHeight s K hK ?_⟩
  intro i z hz hKz
  exact hsC i z hz (fun hCz => hKz ⟨(A).projection i z,hCz,rfl⟩)

theorem native_grid_distribution_reconstruction {G : Type*}
    [AddCommMonoid G] [Module ℝ G]
    (T : NativeCompactCore.Core A F R →ₗ[ℝ] G)
    (hHeightC : Continuous height) (s : NativeCompactCore.Core A F R) :
    ∃ I : Finset ℤ, ∑ k ∈ I,
      T (nativeGridScalar A F R height hHeight k
        (nativeGridScalar A F R height hHeight k s)) = T s := by
  obtain ⟨I,hI⟩ := native_grid_finite_reconstruction A F R height hHeight hHeightC s
  refine ⟨I,?_⟩
  rw [← map_sum, hI]

/-- A locally finite actual native square partition reconstructs every
compact native test by a genuinely finite sum. -/
theorem native_locallyFinite_partition {ι : Type*}
    (chi : ι → M → ℝ)
    (hchi : ∀ a i, ContDiffOn ℝ ∞ (fun z => chi a ((A).projection i z)) ((A).domain i))
    (hloc : LocallyFinite (fun a => tsupport (chi a)))
    (hsquare : ∀ q, ∑ᶠ a, chi a q ^ 2 = 1)
    (s : NativeCompactCore.Core A F R) :
    ∃ I : Finset ι, ∑ a ∈ I, nativeScalar A F R (chi a) (hchi a)
      (nativeScalar A F R (chi a) (hchi a) s) = s := by
  classical
  obtain ⟨K,hK,hsK⟩ := NativeCompactCore.core_compactlySupported s
  let hfin := hloc.finite_nonempty_inter_compact hK
  let I := hfin.toFinset
  refine ⟨I,?_⟩
  apply NativeCompactCore.ext_on
  intro i z hz
  simp only [Submodule.coe_sum, Finset.sum_apply, nativeScalar_apply, smul_smul, ← pow_two]
  by_cases hq : (A).projection i z ∈ K
  · have hsum : ∑ a ∈ I, chi a ((A).projection i z)^2 = 1 := by
      rw [← hsquare ((A).projection i z)]
      symm
      apply finsum_eq_finsetSum_of_support_subset
      intro a ha
      apply hfin.mem_toFinset.mpr
      refine ⟨(A).projection i z,?_,hq⟩
      apply subset_tsupport
      intro hzero
      exact ha (by simp [hzero])
    rw [← Finset.sum_smul, hsum, one_smul]
  · simp only [hsK i z hz hq, smul_zero, Finset.sum_const_zero]

theorem native_locallyFinite_distribution {ι G : Type*}
    [AddCommMonoid G] [Module ℝ G]
    (chi : ι → M → ℝ)
    (hchi : ∀ a i, ContDiffOn ℝ ∞ (fun z => chi a ((A).projection i z)) ((A).domain i))
    (hloc : LocallyFinite (fun a => tsupport (chi a)))
    (hsquare : ∀ q, ∑ᶠ a, chi a q ^ 2 = 1)
    (T : NativeCompactCore.Core A F R →ₗ[ℝ] G)
    (s : NativeCompactCore.Core A F R) :
    ∃ I : Finset ι, ∑ a ∈ I, T (nativeScalar A F R (chi a) (hchi a)
      (nativeScalar A F R (chi a) (hchi a) s)) = T s := by
  obtain ⟨I,hI⟩ := native_locallyFinite_partition A F R chi hchi hloc hsquare s
  exact ⟨I, by rw [← map_sum,hI]⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
end

/-! The translated partition uses the literal original real time on the
accepted incoming and outgoing cylinders. The metric readback below
retains both tangent slots and the original physical metric. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 1
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Set Function Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ActualCylinder
open P053E28 P037ActualNative P037OriginalProduct
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
universe u v

theorem incoming_height_readback (ia : incomingCylinderNativeAtlas.Chart)
    (z : incomingCylinderNativeAtlas.Model) :
    (incomingCylinderNativeAtlas.projection ia z).2 =
      (originalProductCoordinates z).2-ia.2 := rfl

theorem incoming_height_smooth (ia : incomingCylinderNativeAtlas.Chart) :
    ContDiffOn ℝ ∞ (fun z => (incomingCylinderNativeAtlas.projection ia z).2)
      (incomingCylinderNativeAtlas.domain ia) := by
  change ContDiffOn ℝ ∞ (fun z : E4 => (originalProductCoordinates z).2-ia.2) _
  exact (originalProductCoordinates.contDiff.snd.sub contDiff_const).contDiffOn

/-- The chart labelled by minus the grid centre gives exactly the one
original bump profile. No new time coordinate or width is introduced. -/
theorem incoming_grid_actual_fixed_profile (i : IncomingChartIndex) (k : ℤ) :
    (fun z : E4 => GG39bFixedGrid.translated (k : ℝ)
      (incomingCylinderNativeAtlas.projection (i,-(k : ℝ)) z).2) =
      (fun z => GG39bFixedGrid.bump (originalProductCoordinates z).2) := by
  funext z
  rw [incoming_height_readback]
  unfold GG39bFixedGrid.translated
  congr 1
  ring

theorem incoming_guard_actual_fixed_profile (i : IncomingChartIndex) (k : ℤ) :
    (fun z : E4 => GG39bFixedGrid.translatedGuard (k : ℝ)
      (incomingCylinderNativeAtlas.projection (i,-(k : ℝ)) z).2) =
      (fun z => GG39bFixedGrid.guard (originalProductCoordinates z).2) := by
  funext z
  rw [incoming_height_readback]
  unfold GG39bFixedGrid.translatedGuard
  congr 1
  ring

section IncomingTests
variable (F : incomingCylinderNativeAtlas.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport incomingCylinderNativeAtlas F)

def incomingGridCut (k : ℤ) :=
  nativeGridScalar incomingCylinderNativeAtlas F R Prod.snd incoming_height_smooth k

theorem incoming_test_reconstruction
    (s : NativeCompactCore.Core incomingCylinderNativeAtlas F R) :
    ∃ I : Finset ℤ, ∑ k ∈ I, incomingGridCut F R k (incomingGridCut F R k s) = s :=
  native_grid_finite_reconstruction incomingCylinderNativeAtlas F R Prod.snd
    incoming_height_smooth continuous_snd s

theorem incoming_distribution_reconstruction {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (T : NativeCompactCore.Core incomingCylinderNativeAtlas F R →ₗ[ℝ] G)
    (s : NativeCompactCore.Core incomingCylinderNativeAtlas F R) :
    ∃ I : Finset ℤ, ∑ k ∈ I, T (incomingGridCut F R k (incomingGridCut F R k s)) = T s :=
  native_grid_distribution_reconstruction incomingCylinderNativeAtlas F R Prod.snd
    incoming_height_smooth T continuous_snd s

theorem incoming_same_original_guard (k : ℤ)
    (s : NativeCompactCore.Core incomingCylinderNativeAtlas F R) :
    nativeGridGuard incomingCylinderNativeAtlas F R Prod.snd incoming_height_smooth k
      (incomingGridCut F R k s) = incomingGridCut F R k s :=
  native_grid_guard_absorbs incomingCylinderNativeAtlas F R Prod.snd incoming_height_smooth k s
end IncomingTests

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem outgoing_height_readback (ia : (outgoingCylinderNativeAtlas x d n hn).Chart)
    (z : (outgoingCylinderNativeAtlas x d n hn).Model) :
    ((outgoingCylinderNativeAtlas x d n hn).projection ia z).2 =
      (originalProductCoordinates z).2-ia.2 := rfl

theorem outgoing_height_smooth (ia : (outgoingCylinderNativeAtlas x d n hn).Chart) :
    ContDiffOn ℝ ∞ (fun z => ((outgoingCylinderNativeAtlas x d n hn).projection ia z).2)
      ((outgoingCylinderNativeAtlas x d n hn).domain ia) := by
  change ContDiffOn ℝ ∞ (fun z : E4 => (originalProductCoordinates z).2-ia.2) _
  exact (originalProductCoordinates.contDiff.snd.sub contDiff_const).contDiffOn

theorem outgoing_grid_actual_fixed_profile (i : OutgoingChartIndex x d n hn) (k : ℤ) :
    (fun z : E4 => GG39bFixedGrid.translated (k : ℝ)
      ((outgoingCylinderNativeAtlas x d n hn).projection (i,-(k : ℝ)) z).2) =
      (fun z => GG39bFixedGrid.bump (originalProductCoordinates z).2) := by
  funext z
  rw [outgoing_height_readback]
  unfold GG39bFixedGrid.translated
  congr 1
  ring

theorem outgoing_guard_actual_fixed_profile (i : OutgoingChartIndex x d n hn) (k : ℤ) :
    (fun z : E4 => GG39bFixedGrid.translatedGuard (k : ℝ)
      ((outgoingCylinderNativeAtlas x d n hn).projection (i,-(k : ℝ)) z).2) =
      (fun z => GG39bFixedGrid.guard (originalProductCoordinates z).2) := by
  funext z
  rw [outgoing_height_readback]
  unfold GG39bFixedGrid.translatedGuard
  congr 1
  ring

section OutgoingTests
variable (F : (outgoingCylinderNativeAtlas x d n hn).Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport (outgoingCylinderNativeAtlas x d n hn) F)

def outgoingGridCut (k : ℤ) :=
  nativeGridScalar (outgoingCylinderNativeAtlas x d n hn) F R Prod.snd
    (outgoing_height_smooth x d n hn) k

theorem outgoing_test_reconstruction
    (s : NativeCompactCore.Core (outgoingCylinderNativeAtlas x d n hn) F R) :
    ∃ I : Finset ℤ, ∑ k ∈ I,
      outgoingGridCut x d n hn F R k (outgoingGridCut x d n hn F R k s) = s :=
  native_grid_finite_reconstruction (outgoingCylinderNativeAtlas x d n hn) F R Prod.snd
    (outgoing_height_smooth x d n hn) continuous_snd s

theorem outgoing_distribution_reconstruction {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (T : NativeCompactCore.Core (outgoingCylinderNativeAtlas x d n hn) F R →ₗ[ℝ] G)
    (s : NativeCompactCore.Core (outgoingCylinderNativeAtlas x d n hn) F R) :
    ∃ I : Finset ℤ, ∑ k ∈ I,
      T (outgoingGridCut x d n hn F R k (outgoingGridCut x d n hn F R k s)) = T s :=
  native_grid_distribution_reconstruction (outgoingCylinderNativeAtlas x d n hn) F R Prod.snd
    (outgoing_height_smooth x d n hn) T continuous_snd s

theorem outgoing_same_original_guard (k : ℤ)
    (s : NativeCompactCore.Core (outgoingCylinderNativeAtlas x d n hn) F R) :
    nativeGridGuard (outgoingCylinderNativeAtlas x d n hn) F R Prod.snd
      (outgoing_height_smooth x d n hn) k (outgoingGridCut x d n hn F R k s) =
      outgoingGridCut x d n hn F R k s :=
  native_grid_guard_absorbs (outgoingCylinderNativeAtlas x d n hn) F R Prod.snd
    (outgoing_height_smooth x d n hn) k s
end OutgoingTests

/-- The actual GG39b finite-deck invariant spatial partition and fixed
integer grid are pulled back through the original native cylinder charts. -/
theorem incoming_partition_native_smooth (g : Bool) (ik : IncomingChartIndex × ℤ)
    (ia : incomingCylinderNativeAtlas.Chart) :
    ContDiffOn ℝ ∞ (fun z => GG39bCylinders.incomingField n hn g ik
      (incomingCylinderNativeAtlas.projection ia z)) (incomingCylinderNativeAtlas.domain ia) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (GG39bCylinders.incoming_smooth n hn g ik).comp_contMDiffOn
    (incomingCylinderChartE4 ia).contMDiffOn_invFun

theorem incoming_partition_square (q : IncomingCylinder) :
    ∑ᶠ ik : IncomingChartIndex × ℤ, GG39bCylinders.incomingField n hn false ik q ^ 2 = 1 := by
  classical
  let I := (Finset.univ : Finset IncomingChartIndex) ×ˢ GG39bFixedGrid.activeGrid q.2
  rw [finsum_eq_finsetSum_of_support_subset _ (s := I)]
  · simp only [I, Finset.sum_product]
    exact GG39bInvariantBoundary.incoming_square_sum n hn q
  · intro ik hik
    by_contra hnI
    have hk : ik.2 ∉ GG39bFixedGrid.activeGrid q.2 := by
      intro hk
      exact hnI (by simp [I,hk])
    exact hik (by simp [GG39bCylinders.incomingField, GG39bInvariantBoundary.incomingScalar,
      GG39bFixedGrid.grid_vanishes_off_active _ _ hk])

def incomingPartitionCut
    (F : incomingCylinderNativeAtlas.Chart → Type v)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (R : NativeLinearTransport incomingCylinderNativeAtlas F) (ik : IncomingChartIndex × ℤ) :=
  nativeScalar incomingCylinderNativeAtlas F R (GG39bCylinders.incomingField n hn false ik)
    (incoming_partition_native_smooth n hn false ik)

theorem incoming_partition_test_reconstruction
    (F : incomingCylinderNativeAtlas.Chart → Type v)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (R : NativeLinearTransport incomingCylinderNativeAtlas F)
    (s : NativeCompactCore.Core incomingCylinderNativeAtlas F R) :
    ∃ I : Finset (IncomingChartIndex × ℤ), ∑ ik ∈ I,
      incomingPartitionCut n hn F R ik (incomingPartitionCut n hn F R ik s) = s :=
  native_locallyFinite_partition incomingCylinderNativeAtlas F R
    (GG39bCylinders.incomingField n hn false) (incoming_partition_native_smooth n hn false)
    (GG39bCylinders.incoming_locallyFinite n hn false) (incoming_partition_square n hn) s

theorem incoming_partition_distribution
    (F : incomingCylinderNativeAtlas.Chart → Type v)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (R : NativeLinearTransport incomingCylinderNativeAtlas F)
    {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (T : NativeCompactCore.Core incomingCylinderNativeAtlas F R →ₗ[ℝ] G)
    (s : NativeCompactCore.Core incomingCylinderNativeAtlas F R) :
    ∃ I : Finset (IncomingChartIndex × ℤ), ∑ ik ∈ I,
      T (incomingPartitionCut n hn F R ik (incomingPartitionCut n hn F R ik s)) = T s :=
  native_locallyFinite_distribution incomingCylinderNativeAtlas F R
    (GG39bCylinders.incomingField n hn false) (incoming_partition_native_smooth n hn false)
    (GG39bCylinders.incoming_locallyFinite n hn false) (incoming_partition_square n hn) T s

theorem incoming_partition_guard_absorbs
    (F : incomingCylinderNativeAtlas.Chart → Type v)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (R : NativeLinearTransport incomingCylinderNativeAtlas F) (ik : IncomingChartIndex × ℤ)
    (s : NativeCompactCore.Core incomingCylinderNativeAtlas F R) :
    nativeScalar incomingCylinderNativeAtlas F R (GG39bCylinders.incomingField n hn true ik)
      (incoming_partition_native_smooth n hn true ik) (incomingPartitionCut n hn F R ik s) =
      incomingPartitionCut n hn F R ik s := by
  apply native_guard_absorbs
  intro q hq
  exact (GG39bProductTail.guard_one_nhdsSupport (GG39bInvariantBoundary.incomingCover n hn)
    ik.1 ik.2).self_of_nhdsSet q hq

section ActualOutgoingPartition
variable [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

theorem outgoing_partition_native_smooth (g : Bool)
    (ik : OutgoingChartIndex x d n hn × ℤ)
    (ia : (outgoingCylinderNativeAtlas x d n hn).Chart) :
    ContDiffOn ℝ ∞ (fun z => GG39bCylinders.outgoingField n hn x d g ik
      ((outgoingCylinderNativeAtlas x d n hn).projection ia z))
      ((outgoingCylinderNativeAtlas x d n hn).domain ia) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (GG39bCylinders.outgoing_smooth n hn x d g ik).comp_contMDiffOn
    (outgoingCylinderChartE4 x d n hn ia).contMDiffOn_invFun

theorem outgoing_partition_square (q : OutgoingCylinder x d n) :
    ∑ᶠ ik : OutgoingChartIndex x d n hn × ℤ,
      GG39bCylinders.outgoingField n hn x d false ik q ^ 2 = 1 := by
  classical
  let I := (Finset.univ : Finset (OutgoingChartIndex x d n hn)) ×ˢ GG39bFixedGrid.activeGrid q.2
  rw [finsum_eq_finsetSum_of_support_subset _ (s := I)]
  · simp only [I, Finset.sum_product]
    exact GG39bInvariantBoundary.outgoing_square_sum x d n hn q
  · intro ik hik
    by_contra hnI
    have hk : ik.2 ∉ GG39bFixedGrid.activeGrid q.2 := by
      intro hk
      exact hnI (by simp [I,hk])
    exact hik (by simp [GG39bCylinders.outgoingField, GG39bInvariantBoundary.outgoingScalar,
      GG39bFixedGrid.grid_vanishes_off_active _ _ hk])

def outgoingPartitionCut
    (F : (outgoingCylinderNativeAtlas x d n hn).Chart → Type v)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (R : NativeLinearTransport (outgoingCylinderNativeAtlas x d n hn) F)
    (ik : OutgoingChartIndex x d n hn × ℤ) :=
  nativeScalar (outgoingCylinderNativeAtlas x d n hn) F R
    (GG39bCylinders.outgoingField n hn x d false ik)
    (outgoing_partition_native_smooth x d n hn false ik)

theorem outgoing_partition_test_reconstruction
    (F : (outgoingCylinderNativeAtlas x d n hn).Chart → Type v)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (R : NativeLinearTransport (outgoingCylinderNativeAtlas x d n hn) F)
    (s : NativeCompactCore.Core (outgoingCylinderNativeAtlas x d n hn) F R) :
    ∃ I : Finset (OutgoingChartIndex x d n hn × ℤ), ∑ ik ∈ I,
      outgoingPartitionCut x d n hn F R ik (outgoingPartitionCut x d n hn F R ik s) = s :=
  native_locallyFinite_partition (outgoingCylinderNativeAtlas x d n hn) F R
    (GG39bCylinders.outgoingField n hn x d false) (outgoing_partition_native_smooth x d n hn false)
    (GG39bCylinders.outgoing_locallyFinite n hn x d false) (outgoing_partition_square x d n hn) s

theorem outgoing_partition_distribution
    (F : (outgoingCylinderNativeAtlas x d n hn).Chart → Type v)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (R : NativeLinearTransport (outgoingCylinderNativeAtlas x d n hn) F)
    {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (T : NativeCompactCore.Core (outgoingCylinderNativeAtlas x d n hn) F R →ₗ[ℝ] G)
    (s : NativeCompactCore.Core (outgoingCylinderNativeAtlas x d n hn) F R) :
    ∃ I : Finset (OutgoingChartIndex x d n hn × ℤ), ∑ ik ∈ I,
      T (outgoingPartitionCut x d n hn F R ik (outgoingPartitionCut x d n hn F R ik s)) = T s :=
  native_locallyFinite_distribution (outgoingCylinderNativeAtlas x d n hn) F R
    (GG39bCylinders.outgoingField n hn x d false) (outgoing_partition_native_smooth x d n hn false)
    (GG39bCylinders.outgoing_locallyFinite n hn x d false) (outgoing_partition_square x d n hn) T s

theorem outgoing_partition_guard_absorbs
    (F : (outgoingCylinderNativeAtlas x d n hn).Chart → Type v)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (R : NativeLinearTransport (outgoingCylinderNativeAtlas x d n hn) F)
    (ik : OutgoingChartIndex x d n hn × ℤ)
    (s : NativeCompactCore.Core (outgoingCylinderNativeAtlas x d n hn) F R) :
    nativeScalar (outgoingCylinderNativeAtlas x d n hn) F R
      (GG39bCylinders.outgoingField n hn x d true ik)
      (outgoing_partition_native_smooth x d n hn true ik)
      (outgoingPartitionCut x d n hn F R ik s) = outgoingPartitionCut x d n hn F R ik s := by
  apply native_guard_absorbs
  intro q hq
  exact (GG39bProductTail.guard_one_nhdsSupport (GG39bInvariantBoundary.outgoingCover x d n hn)
    ik.1 ik.2).self_of_nhdsSet q hq
end ActualOutgoingPartition

variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor) [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

theorem outgoing_domain_translate (i : OutgoingChartIndex x d n hn) (a b : ℝ) :
    (outgoingCylinderNativeAtlas x d n hn).domain (i,a) =
      (outgoingCylinderNativeAtlas x d n hn).domain (i,b) := rfl

theorem incoming_domain_translate (i : IncomingChartIndex) (a b : ℝ) :
    incomingCylinderNativeAtlas.domain (i,a) = incomingCylinderNativeAtlas.domain (i,b) := rfl

/-- Both actual derivative slots are unchanged by the raw chart shift. -/
theorem outgoing_metric_translate (i : OutgoingChartIndex x d n hn) (a b : ℝ)
    (z : E4) (hz : z ∈ (outgoingCylinderNativeAtlas x d n hn).domain (i,a))
    (v w : E4) :
    (P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor (i,a) z v w =
      (P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor (i,b) z v w := by
  have hza : z ∈ (outgoingCylinderChartE4 x d n hn (i,a)).target := hz
  have hzb : z ∈ (outgoingCylinderChartE4 x d n hn (i,b)).target := hz
  change P037MetricGluing.realProductForm
    (outgoingBoundaryMetric x d n hn B.g ((outgoingCylinderChartE4 x d n hn (i,a)).symm z).1)
    (mfderiv (𝓡 4) OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn (i,a)).symm z v)
    (mfderiv (𝓡 4) OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn (i,a)).symm z w) =
    P037MetricGluing.realProductForm
    (outgoingBoundaryMetric x d n hn B.g ((outgoingCylinderChartE4 x d n hn (i,b)).symm z).1)
    (mfderiv (𝓡 4) OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn (i,b)).symm z v)
    (mfderiv (𝓡 4) OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn (i,b)).symm z w)
  rw [outgoingCylinder_inverse_derivative x d n hn (i,a) z v hza,
    outgoingCylinder_inverse_derivative x d n hn (i,a) z w hza,
    outgoingCylinder_inverse_derivative x d n hn (i,b) z v hzb,
    outgoingCylinder_inverse_derivative x d n hn (i,b) z w hzb]
  rfl

theorem incoming_metric_translate (i : IncomingChartIndex) (a b : ℝ)
    (z : E4) (hz : z ∈ incomingCylinderNativeAtlas.domain (i,a)) (v w : E4) :
    (P037CylinderMetric.incomingCylinder x d n hn S hS).tensor (i,a) z v w =
      (P037CylinderMetric.incomingCylinder x d n hn S hS).tensor (i,b) z v w := by
  have hza : z ∈ (incomingCylinderChartE4 (i,a)).target := hz
  have hzb : z ∈ (incomingCylinderChartE4 (i,b)).target := hz
  change P037MetricGluing.realProductForm
    (incomingNativeBoundaryTensor x d S hn ((incomingCylinderChartE4 (i,a)).symm z).1)
    (mfderiv (𝓡 4) SphereTimeModel (incomingCylinderChartE4 (i,a)).symm z v)
    (mfderiv (𝓡 4) SphereTimeModel (incomingCylinderChartE4 (i,a)).symm z w) =
    P037MetricGluing.realProductForm
    (incomingNativeBoundaryTensor x d S hn ((incomingCylinderChartE4 (i,b)).symm z).1)
    (mfderiv (𝓡 4) SphereTimeModel (incomingCylinderChartE4 (i,b)).symm z v)
    (mfderiv (𝓡 4) SphereTimeModel (incomingCylinderChartE4 (i,b)).symm z w)
  rw [incomingCylinder_inverse_derivative (i,a) z v hza,
    incomingCylinder_inverse_derivative (i,a) z w hza,
    incomingCylinder_inverse_derivative (i,b) z v hzb,
    incomingCylinder_inverse_derivative (i,b) z w hzb]
  rfl

/-- This readback is to the original S metric at the unchanged regular
source point, retaining the actual two tangent maps. -/
def outgoing_original_metric := outgoingChartTangent_metric x d n hn S hS anchor B
def incoming_original_metric := incomingChartTangent_metric x d n hn S hS

/-- A fixed linear presentation of a compact product profile preserves
its finite derivative bounds uniformly over every actual real translate. -/
theorem finite_pulled_product_jets {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} [Fintype ι] (L : X ≃L[ℝ] E × ℝ) (f : ι → E → ℝ)
    (hc : ∀ i, HasCompactSupport (f i)) (hs : ∀ i, ContDiff ℝ ∞ (f i))
    (g : Bool) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i a, ∀ j ≤ m, ∀ z : X,
      ‖iteratedFDeriv ℝ j (fun q => if g then
          GG39bGuardEstimates.translated (f i) a (L q)
        else GG39bFixedGrid.chartTranslated (f i) a (L q)) z‖ ≤ C := by
  classical
  let profile : ι → X → ℝ := fun i q => if g then
    GG39bGuardEstimates.generator (f i) (L q) else GG39bFixedGrid.chartGenerator (f i) (L q)
  have hpc : ∀ i, HasCompactSupport (profile i) := by
    intro i
    cases g
    · exact (GG39bFixedGrid.chartGenerator_compact (hc i)).comp_homeomorph L.toHomeomorph
    · exact (GG39bGuardEstimates.generator_compact (hc i)).comp_homeomorph L.toHomeomorph
  have hps : ∀ i, ContDiff ℝ ∞ (profile i) := by
    intro i
    cases g
    · exact (GG39bFixedGrid.chartGenerator_smooth (hs i)).comp L.contDiff
    · exact (GG39bGuardEstimates.generator_smooth (hs i)).comp L.contDiff
  choose B hB hbound using fun i => (hpc i).exists_bound_iteratedFDeriv (hps i) m
  refine ⟨∑ i, B i, Finset.sum_nonneg (fun i _ => hB i), ?_⟩
  intro i a j hj z
  have he : (fun q => if g then GG39bGuardEstimates.translated (f i) a (L q)
      else GG39bFixedGrid.chartTranslated (f i) a (L q)) =
      fun q => profile i (q-L.symm (0,a)) := by
    funext q
    cases g <;> simp [profile,GG39bGuardEstimates.translated,GG39bGuardEstimates.generator,
      GG39bFixedGrid.chartTranslated,GG39bFixedGrid.chartGenerator,
      GG39bFixedGrid.translated,GG39bFixedGrid.translatedGuard,map_sub]
  rw [he, iteratedFDeriv_comp_sub]
  exact (hbound i j hj _).trans (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i))

/-- These are the literal invariant GG39b source profiles in the original
E4 presentation, including the original enlarged guard profile. -/
def incomingProfile (g : Bool) (ij : IncomingChartIndex × IncomingChartIndex) :
    BoundaryCoord → ℝ :=
  GG39bFiniteChartFamily.coordinate incomingFixedBoundaryChart GG39bActualBoundary.incomingCover
    (if g then (GG39bInvariantBoundary.incomingCover n hn).guard
      else (GG39bInvariantBoundary.incomingCover n hn).scalar) ij

theorem incomingProfile_compact (g : Bool) (ij : IncomingChartIndex × IncomingChartIndex) :
    HasCompactSupport (incomingProfile n hn g ij) :=
  GG39bFiniteChartFamily.coordinate_compact _ _ _ ij

theorem incomingProfile_smooth (g : Bool) (ij : IncomingChartIndex × IncomingChartIndex) :
    ContDiff ℝ ∞ (incomingProfile n hn g ij) := by
  apply GG39bFiniteChartFamily.coordinate_smooth
    incomingFixedBoundaryChart GG39bActualBoundary.incomingCover
    (if g then (GG39bInvariantBoundary.incomingCover n hn).guard
      else (GG39bInvariantBoundary.incomingCover n hn).scalar)
  · intro j
    cases g
    · exact (GG39bInvariantBoundary.incomingCover n hn).smooth j
    · exact (GG39bInvariantBoundary.incomingCover n hn).guard_smooth j
  · intro i
    exact (incomingFixedBoundaryChart_native_smooth i).2

theorem incoming_profile_finite_jets (g : Bool) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ij a, ∀ j ≤ m, ∀ z : E4,
      ‖iteratedFDeriv ℝ j (fun q => if g then
          GG39bGuardEstimates.translated (incomingProfile n hn g ij) a (originalProductCoordinates q)
        else GG39bFixedGrid.chartTranslated (incomingProfile n hn g ij) a (originalProductCoordinates q)) z‖ ≤ C :=
  finite_pulled_product_jets originalProductCoordinates (incomingProfile n hn g)
    (incomingProfile_compact n hn g) (incomingProfile_smooth n hn g) g m

/-- The comparison is a germ on the retained original chart support;
therefore every full E4 Fréchet derivative is read back. -/
theorem incoming_partition_profile_germ (g : Bool) (i j : IncomingChartIndex)
    (a : ℝ) (k : ℤ) (z : E4)
    (hz : (originalProductCoordinates z).1 ∈ (incomingFixedBoundaryChart i).target)
    (hy : (incomingFixedBoundaryChart i).symm (originalProductCoordinates z).1 ∈
      tsupport (GG39bActualBoundary.incomingCover.scalar i)) :
    (fun q => if g then
        GG39bGuardEstimates.translated (incomingProfile n hn g (i,j)) (a+(k:ℝ)) (originalProductCoordinates q)
      else GG39bFixedGrid.chartTranslated (incomingProfile n hn g (i,j)) (a+(k:ℝ)) (originalProductCoordinates q))
      =ᶠ[𝓝 z]
    (fun q => GG39bCylinders.incomingField n hn g (j,k)
      (incomingCylinderNativeAtlas.projection (i,a) q)) := by
  have h := (GG39bFiniteChartFamily.coordinate_eventuallyEq incomingFixedBoundaryChart
    GG39bActualBoundary.incomingCover
    (if g then (GG39bInvariantBoundary.incomingCover n hn).guard
      else (GG39bInvariantBoundary.incomingCover n hn).scalar)
    i j (originalProductCoordinates z).1 hz hy).comp_tendsto
      originalProductCoordinates.continuous.fst.continuousAt.tendsto
  filter_upwards [h] with q hq
  cases g
  · change incomingProfile n hn false (i,j) (originalProductCoordinates q).1 *
        GG39bFixedGrid.translated (a+(k:ℝ)) (originalProductCoordinates q).2 = _
    rw [show incomingProfile n hn false (i,j) (originalProductCoordinates q).1 =
      (GG39bInvariantBoundary.incomingCover n hn).scalar j
        ((incomingFixedBoundaryChart i).symm (originalProductCoordinates q).1) from hq]
    change _ * GG39bFixedGrid.bump ((originalProductCoordinates q).2-(a+(k:ℝ))) =
      _ * GG39bFixedGrid.bump (((originalProductCoordinates q).2-a)-(k:ℝ))
    congr 2
    ring
  · change incomingProfile n hn true (i,j) (originalProductCoordinates q).1 *
        GG39bFixedGrid.translatedGuard (a+(k:ℝ)) (originalProductCoordinates q).2 = _
    rw [show incomingProfile n hn true (i,j) (originalProductCoordinates q).1 =
      (GG39bInvariantBoundary.incomingCover n hn).guard j
        ((incomingFixedBoundaryChart i).symm (originalProductCoordinates q).1) from hq]
    change _ * GG39bFixedGrid.guard ((originalProductCoordinates q).2-(a+(k:ℝ))) =
      _ * GG39bFixedGrid.guard (((originalProductCoordinates q).2-a)-(k:ℝ))
    congr 2
    ring

theorem incoming_partition_native_finite_jets (g : Bool) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j a k, ∀ l ≤ m, ∀ z : E4,
      (originalProductCoordinates z).1 ∈ (incomingFixedBoundaryChart i).target →
      (incomingFixedBoundaryChart i).symm (originalProductCoordinates z).1 ∈
        tsupport (GG39bActualBoundary.incomingCover.scalar i) →
      ‖iteratedFDeriv ℝ l (fun q => GG39bCylinders.incomingField n hn g (j,k)
        (incomingCylinderNativeAtlas.projection (i,a) q)) z‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := incoming_profile_finite_jets n hn g m
  refine ⟨C,hC,?_⟩
  intro i j a k l hl z hz hy
  have he := ((incoming_partition_profile_germ n hn g i j a k z hz hy).iteratedFDeriv ℝ l).eq_of_nhds
  exact (congrArg norm he.symm).trans_le (hbound (i,j) (a+(k:ℝ)) l hl z)

local instance : CompactSpace (OutgoingBoundary x d n) :=
  GG39bActualBoundary.outgoingCompact x d n (NeZero.pos n)

def outgoingProfile (g : Bool) (ij : (OutgoingChartIndex x d n hn) × (OutgoingChartIndex x d n hn)) :
    BoundaryCoord → ℝ :=
  GG39bFiniteChartFamily.coordinate (outgoingFixedBoundaryChart x d n hn) (GG39bActualBoundary.outgoingCover x d n hn)
    (if g then (GG39bInvariantBoundary.outgoingCover x d n hn).guard
      else (GG39bInvariantBoundary.outgoingCover x d n hn).scalar) ij

theorem outgoingProfile_compact (g : Bool) (ij : (OutgoingChartIndex x d n hn) × (OutgoingChartIndex x d n hn)) :
    HasCompactSupport (outgoingProfile x d n hn g ij) :=
  GG39bFiniteChartFamily.coordinate_compact _ _ _ ij

theorem outgoingProfile_smooth (g : Bool) (ij : (OutgoingChartIndex x d n hn) × (OutgoingChartIndex x d n hn)) :
    ContDiff ℝ ∞ (outgoingProfile x d n hn g ij) := by
  apply GG39bFiniteChartFamily.coordinate_smooth
    (outgoingFixedBoundaryChart x d n hn) (GG39bActualBoundary.outgoingCover x d n hn)
    (if g then (GG39bInvariantBoundary.outgoingCover x d n hn).guard
      else (GG39bInvariantBoundary.outgoingCover x d n hn).scalar)
  · intro j
    cases g
    · exact (GG39bInvariantBoundary.outgoingCover x d n hn).smooth j
    · exact (GG39bInvariantBoundary.outgoingCover x d n hn).guard_smooth j
  · intro i
    exact (outgoingFixedBoundaryChart_native_smooth x d n hn i).2

theorem outgoing_profile_finite_jets (g : Bool) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ij a, ∀ j ≤ m, ∀ z : E4,
      ‖iteratedFDeriv ℝ j (fun q => if g then
          GG39bGuardEstimates.translated (outgoingProfile x d n hn g ij) a (originalProductCoordinates q)
        else GG39bFixedGrid.chartTranslated (outgoingProfile x d n hn g ij) a (originalProductCoordinates q)) z‖ ≤ C :=
  finite_pulled_product_jets originalProductCoordinates (outgoingProfile x d n hn g)
    (outgoingProfile_compact x d n hn g) (outgoingProfile_smooth x d n hn g) g m

/-- The comparison is a germ on the retained original chart support;
therefore every full E4 Fréchet derivative is read back. -/
theorem outgoing_partition_profile_germ (g : Bool) (i j : (OutgoingChartIndex x d n hn))
    (a : ℝ) (k : ℤ) (z : E4)
    (hz : (originalProductCoordinates z).1 ∈ ((outgoingFixedBoundaryChart x d n hn) i).target)
    (hy : ((outgoingFixedBoundaryChart x d n hn) i).symm (originalProductCoordinates z).1 ∈
      tsupport ((GG39bActualBoundary.outgoingCover x d n hn).scalar i)) :
    (fun q => if g then
        GG39bGuardEstimates.translated (outgoingProfile x d n hn g (i,j)) (a+(k:ℝ)) (originalProductCoordinates q)
      else GG39bFixedGrid.chartTranslated (outgoingProfile x d n hn g (i,j)) (a+(k:ℝ)) (originalProductCoordinates q))
      =ᶠ[𝓝 z]
    (fun q => GG39bCylinders.outgoingField n hn x d g (j,k)
      ((outgoingCylinderNativeAtlas x d n hn).projection (i,a) q)) := by
  have h := (GG39bFiniteChartFamily.coordinate_eventuallyEq (outgoingFixedBoundaryChart x d n hn)
    (GG39bActualBoundary.outgoingCover x d n hn)
    (if g then (GG39bInvariantBoundary.outgoingCover x d n hn).guard
      else (GG39bInvariantBoundary.outgoingCover x d n hn).scalar)
    i j (originalProductCoordinates z).1 hz hy).comp_tendsto
      originalProductCoordinates.continuous.fst.continuousAt.tendsto
  filter_upwards [h] with q hq
  cases g
  · change outgoingProfile x d n hn false (i,j) (originalProductCoordinates q).1 *
        GG39bFixedGrid.translated (a+(k:ℝ)) (originalProductCoordinates q).2 = _
    rw [show outgoingProfile x d n hn false (i,j) (originalProductCoordinates q).1 =
      (GG39bInvariantBoundary.outgoingCover x d n hn).scalar j
        (((outgoingFixedBoundaryChart x d n hn) i).symm (originalProductCoordinates q).1) from hq]
    change _ * GG39bFixedGrid.bump ((originalProductCoordinates q).2-(a+(k:ℝ))) =
      _ * GG39bFixedGrid.bump (((originalProductCoordinates q).2-a)-(k:ℝ))
    congr 2
    ring
  · change outgoingProfile x d n hn true (i,j) (originalProductCoordinates q).1 *
        GG39bFixedGrid.translatedGuard (a+(k:ℝ)) (originalProductCoordinates q).2 = _
    rw [show outgoingProfile x d n hn true (i,j) (originalProductCoordinates q).1 =
      (GG39bInvariantBoundary.outgoingCover x d n hn).guard j
        (((outgoingFixedBoundaryChart x d n hn) i).symm (originalProductCoordinates q).1) from hq]
    change _ * GG39bFixedGrid.guard ((originalProductCoordinates q).2-(a+(k:ℝ))) =
      _ * GG39bFixedGrid.guard (((originalProductCoordinates q).2-a)-(k:ℝ))
    congr 2
    ring

theorem outgoing_partition_native_finite_jets (g : Bool) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j a k, ∀ l ≤ m, ∀ z : E4,
      (originalProductCoordinates z).1 ∈ ((outgoingFixedBoundaryChart x d n hn) i).target →
      ((outgoingFixedBoundaryChart x d n hn) i).symm (originalProductCoordinates z).1 ∈
        tsupport ((GG39bActualBoundary.outgoingCover x d n hn).scalar i) →
      ‖iteratedFDeriv ℝ l (fun q => GG39bCylinders.outgoingField n hn x d g (j,k)
        ((outgoingCylinderNativeAtlas x d n hn).projection (i,a) q)) z‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := outgoing_profile_finite_jets x d n hn g m
  refine ⟨C,hC,?_⟩
  intro i j a k l hl z hz hy
  have he := ((outgoing_partition_profile_germ x d n hn g i j a k z hz hy).iteratedFDeriv ℝ l).eq_of_nhds
  exact (congrArg norm he.symm).trans_le (hbound (i,j) (a+(k:ℝ)) l hl z)

/-- Equal metric germs give the same actual Levi-Civita bilinear operator.
This retains the original inverse-metric and derivative formula. -/
theorem nativeLC_eq_of_metric_germ {M : Type*} [TopologicalSpace M]
    (A : NativeAtlasData M) (g : NativeMetricData A) (i j : (A).Chart) (z : (A).Model)
    (h : g.tensor i =ᶠ[𝓝 z] g.tensor j) :
    P026LC.nativeLC A g i z = P026LC.nativeLC A g j z := by
  have he : Filter.Tendsto (P026LC.coordinates A).symm (𝓝 (P026LC.coordinates A z)) (𝓝 z) := by
    simpa only [ContinuousAt,ContinuousLinearEquiv.symm_apply_apply] using
      ((P026LC.coordinates A).symm.continuous.continuousAt :
        ContinuousAt (P026LC.coordinates A).symm (P026LC.coordinates A z))
  have hnear := h.comp_tendsto he
  have hc : P026LC.coordinateMetric A g i =ᶠ[𝓝 (P026LC.coordinates A z)]
      P026LC.coordinateMetric A g j := by
    filter_upwards [hnear] with q hq
    dsimp only [Function.comp_def] at hq
    unfold P026LC.coordinateMetric P026LC.coordinateTensor
    rw [hq]
  ext v w
  rw [P026LC.nativeLC_apply, P026LC.nativeLC_apply,
    P026LC.coordinateLC_congr_of_eventuallyEq _ hc]

theorem outgoing_metric_germ (i : OutgoingChartIndex x d n hn) (a b : ℝ)
    (z : E4) (hz : z ∈ (outgoingCylinderNativeAtlas x d n hn).domain (i,a)) :
    (P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor (i,a) =ᶠ[𝓝 z]
      (P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor (i,b) := by
  filter_upwards [((outgoingCylinderNativeAtlas x d n hn).domain_open (i,a)).mem_nhds hz] with q hq
  ext v w
  exact outgoing_metric_translate x d n hn S anchor B i a b q hq v w

theorem incoming_metric_germ (i : IncomingChartIndex) (a b : ℝ)
    (z : E4) (hz : z ∈ incomingCylinderNativeAtlas.domain (i,a)) :
    (P037CylinderMetric.incomingCylinder x d n hn S hS).tensor (i,a) =ᶠ[𝓝 z]
      (P037CylinderMetric.incomingCylinder x d n hn S hS).tensor (i,b) := by
  filter_upwards [(incomingCylinderNativeAtlas.domain_open (i,a)).mem_nhds hz] with q hq
  ext v w
  exact incoming_metric_translate x d n hn S hS i a b q hq v w

theorem outgoing_LC_translate (i : OutgoingChartIndex x d n hn) (a b : ℝ)
    (z : E4) (hz : z ∈ (outgoingCylinderNativeAtlas x d n hn).domain (i,a)) :
    P026LC.nativeLC (outgoingCylinderNativeAtlas x d n hn)
      (P037CylinderMetric.outgoingCylinder x d n hn S anchor B) (i,a) z =
    P026LC.nativeLC (outgoingCylinderNativeAtlas x d n hn)
      (P037CylinderMetric.outgoingCylinder x d n hn S anchor B) (i,b) z :=
  nativeLC_eq_of_metric_germ _ _ _ _ _ (outgoing_metric_germ x d n hn S anchor B i a b z hz)

theorem incoming_LC_translate (i : IncomingChartIndex) (a b : ℝ)
    (z : E4) (hz : z ∈ incomingCylinderNativeAtlas.domain (i,a)) :
    P026LC.nativeLC incomingCylinderNativeAtlas
      (P037CylinderMetric.incomingCylinder x d n hn S hS) (i,a) z =
    P026LC.nativeLC incomingCylinderNativeAtlas
      (P037CylinderMetric.incomingCylinder x d n hn S hS) (i,b) z :=
  nativeLC_eq_of_metric_germ _ _ _ _ _ (incoming_metric_germ x d n hn S hS i a b z hz)

/-- A finite set of stationary coefficient profiles gives one finite jet
budget for every choice of actual real chart shifts. No constant is required
uniformly in the derivative order. -/
theorem finite_stationary_coefficient_jets
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type*} [Fintype ι] (U K : ι → Set E) (f : ι → ℝ → E → H)
    (hU : ∀ i, IsOpen (U i)) (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ U i)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i 0) (U i))
    (hfix : ∀ i a, EqOn (f i a) (f i 0) (U i)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ shift : ι → ℝ, ∀ j ≤ m, ∀ z : E,
      (∑ i, if z ∈ K i then ‖iteratedFDeriv ℝ j (f i (shift i)) z‖ else 0) ≤ C := by
  classical
  obtain ⟨C,hC,hbound⟩ := finite_coefficient_jet_sum U K (fun i => f i 0) hU hK hKU hf m
  refine ⟨C,hC,?_⟩
  intro shift j hj z
  convert hbound j hj z using 1
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hz
  · have he : f i (shift i) =ᶠ[𝓝 z] f i 0 := by
      filter_upwards [(hU i).mem_nhds (hKU i hz)] with q hq
      exact hfix i (shift i) hq
    rw [(he.iteratedFDeriv ℝ j).self_of_nhds]
  · rfl

section OutgoingFiniteJets
variable {ι : Type*} [Fintype ι] (chart : ι → OutgoingChartIndex x d n hn)
  (K : ι → Set E4) (hK : ∀ i, IsCompact (K i))
  (hKU : ∀ i, K i ⊆ (outgoingCylinderNativeAtlas x d n hn).domain (chart i,0))
include hK hKU


theorem outgoing_metric_finite_jets (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ shift : ι → ℝ, ∀ j ≤ m, ∀ z : E4,
      (∑ i, if z ∈ K i then ‖iteratedFDeriv ℝ j
        ((P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor (chart i,shift i)) z‖
      else 0) ≤ C := by
  apply finite_stationary_coefficient_jets (E := E4)
    (fun i => (outgoingCylinderNativeAtlas x d n hn).domain (chart i,0)) K
    (fun i a => (P037CylinderMetric.outgoingCylinder x d n hn S anchor B).tensor (chart i,a))
    (fun i => (outgoingCylinderNativeAtlas x d n hn).domain_open (chart i,0)) hK hKU
    (fun i => (P037CylinderMetric.outgoingCylinder x d n hn S anchor B).smooth (chart i,0))
    (fun i a z hz => ?_) m
  ext v w
  exact outgoing_metric_translate x d n hn S anchor B (chart i) a 0 z
    ((outgoing_domain_translate x d n hn (chart i) 0 a) ▸ hz) v w

theorem outgoing_LC_finite_jets (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ shift : ι → ℝ, ∀ j ≤ m, ∀ z : E4,
      (∑ i, if z ∈ K i then ‖iteratedFDeriv ℝ j
        (P026LC.nativeLC (outgoingCylinderNativeAtlas x d n hn)
          (P037CylinderMetric.outgoingCylinder x d n hn S anchor B) (chart i,shift i)) z‖
      else 0) ≤ C := by
  exact finite_stationary_coefficient_jets (E := E4)
    (fun i => (outgoingCylinderNativeAtlas x d n hn).domain (chart i,0)) K
    (fun i a => P026LC.nativeLC (outgoingCylinderNativeAtlas x d n hn)
      (P037CylinderMetric.outgoingCylinder x d n hn S anchor B) (chart i,a))
    (fun i => (outgoingCylinderNativeAtlas x d n hn).domain_open (chart i,0)) hK hKU
    (fun i => P026LC.nativeLC_smooth (outgoingCylinderNativeAtlas x d n hn)
      (P037CylinderMetric.outgoingCylinder x d n hn S anchor B) (chart i,0))
    (fun i a z hz => outgoing_LC_translate x d n hn S anchor B (chart i) a 0 z
      ((outgoing_domain_translate x d n hn (chart i) 0 a) ▸ hz)) m
end OutgoingFiniteJets

section IncomingFiniteJets
variable {ι : Type*} [Fintype ι] (chart : ι → IncomingChartIndex)
  (K : ι → Set E4) (hK : ∀ i, IsCompact (K i))
  (hKU : ∀ i, K i ⊆ incomingCylinderNativeAtlas.domain (chart i,0))
include hK hKU


theorem incoming_metric_finite_jets (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ shift : ι → ℝ, ∀ j ≤ m, ∀ z : E4,
      (∑ i, if z ∈ K i then ‖iteratedFDeriv ℝ j
        ((P037CylinderMetric.incomingCylinder x d n hn S hS).tensor (chart i,shift i)) z‖
      else 0) ≤ C := by
  apply finite_stationary_coefficient_jets (E := E4)
    (fun i => incomingCylinderNativeAtlas.domain (chart i,0)) K
    (fun i a => (P037CylinderMetric.incomingCylinder x d n hn S hS).tensor (chart i,a))
    (fun i => incomingCylinderNativeAtlas.domain_open (chart i,0)) hK hKU
    (fun i => (P037CylinderMetric.incomingCylinder x d n hn S hS).smooth (chart i,0))
    (fun i a z hz => ?_) m
  ext v w
  exact incoming_metric_translate x d n hn S hS (chart i) a 0 z
    ((incoming_domain_translate (chart i) 0 a) ▸ hz) v w

theorem incoming_LC_finite_jets (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ shift : ι → ℝ, ∀ j ≤ m, ∀ z : E4,
      (∑ i, if z ∈ K i then ‖iteratedFDeriv ℝ j
        (P026LC.nativeLC incomingCylinderNativeAtlas
          (P037CylinderMetric.incomingCylinder x d n hn S hS) (chart i,shift i)) z‖
      else 0) ≤ C := by
  exact finite_stationary_coefficient_jets (E := E4)
    (fun i => incomingCylinderNativeAtlas.domain (chart i,0)) K
    (fun i a => P026LC.nativeLC incomingCylinderNativeAtlas
      (P037CylinderMetric.incomingCylinder x d n hn S hS) (chart i,a))
    (fun i => incomingCylinderNativeAtlas.domain_open (chart i,0)) hK hKU
    (fun i => P026LC.nativeLC_smooth incomingCylinderNativeAtlas
      (P037CylinderMetric.incomingCylinder x d n hn S hS) (chart i,0))
    (fun i a z hz => incoming_LC_translate x d n hn S hS (chart i) a 0 z
      ((incoming_domain_translate (chart i) 0 a) ▸ hz)) m
end IncomingFiniteJets

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ActualCylinder
end



/-! Literal original positive product atlases, their unchanged original
metric and flat initial-fibre coefficients. The metric and LC readbacks
supply common finite profiles for the actual physical frame and matrices. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 1
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductFrames
open P037NativeAtlas P037OrientedCharts P037OrientedGeometry
open P038Geometry NativeFiniteJets

section RefinedDomain
universe u
variable {m : ℕ} [NeZero m] {M ι : Type u} {EM HM : Type*} [TopologicalSpace M]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [ChartedSpace HM M] (I : ModelWithCorners ℝ EM HM)
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (D : CalibrationData I C) (ε : ι → NativeE m → ℝ)

theorem refined_target_coordinate_sign
    (hread : ∀ i (p : (C i).source), D.sign i p = ε i (C i p.val))
    (a : ι × Bool) (z : NativeE m) :
    z ∈ (refinedChart I C D.sign D.locally_constant a).target ↔
      ((signEquiv (m := m) a.2).symm z ∈ (C a.1).target ∧
        ε a.1 ((signEquiv (m := m) a.2).symm z) = signValue a.2) := by
  let Q := refinedChart I C D.sign D.locally_constant a
  let w := (signEquiv (m := m) a.2).symm z
  constructor
  · intro hz
    have hw := P037OrientedMetric.refined_target_raw I C D.sign D.locally_constant a z hz
    refine ⟨hw,?_⟩
    have hp : Q.symm z ∈ signSource I C D.sign a.1 a.2 := by
      have h := Q.map_target hz
      rwa [refinedChart_source] at h
    have hs := signSource_value I C D.sign a.1 a.2 (Q.symm z) hp
    rw [hread] at hs
    change ε a.1 (C a.1 ((C a.1).symm w)) = signValue a.2 at hs
    exact (congrArg (ε a.1) ((C a.1).right_inv hw)).symm.trans hs
  · rintro ⟨hw,hs⟩
    let p := (C a.1).symm w
    have hp : p ∈ (C a.1).source := (C a.1).map_target hw
    have hsign : D.sign a.1 ⟨p,hp⟩ = signValue a.2 := by
      rw [hread]
      change ε a.1 (C a.1 ((C a.1).symm w)) = signValue a.2
      exact (congrArg (ε a.1) ((C a.1).right_inv hw)).trans hs
    have hpQ : p ∈ Q.source := by
      rw [refinedChart_source]
      exact ⟨⟨p,hp⟩,hsign,rfl⟩
    have hQ : Q p = z := by
      rw [refinedChart_value]
      change signEquiv a.2 (C a.1 ((C a.1).symm w)) = z
      exact (congrArg (fun t => (signEquiv a.2) t) ((C a.1).right_inv hw)).trans
        ((signEquiv a.2).apply_symm_apply z)
    simpa only [hQ] using Q.map_source hpQ
end RefinedDomain

open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product P037ActualNative
open Geometry.GG26CanonicalFibre Geometry.GG17 GG28Construction GG29Construction
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (D : GG41OriginalSelection x d n S hn anchor)

/-- Hausdorffness is transferred from the retained original boundary
homeomorphism, leaving its topology unchanged. -/
instance originalOutgoingBoundaryT2 : T2Space (OutgoingBoundary x d n) := by
  letI : T2Space (SourceCapBranchedCarrier.CapFilledCarrier x d n) :=
    SourceCapFilledHausdorff.capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space

local notation "inA" => P037ProductOriented.incomingCylinderAtlas
local notation "outA" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "inG" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "outG" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor D
local notation "V" => P037OriginalFlat.InitialFibre x d S hS hAb anchor
local notation "inB" => P037OriginalFlat.nativeCoefficients x d S hS hAb anchor inA
local notation "outB" => P037OriginalFlat.nativeCoefficients x d S hS hAb anchor outA
local notation "std" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

theorem incoming_domain_readback (i : IncomingChartIndex) (a : ℝ) (sgn : Bool) (z : E4) :
    z ∈ (inA).domain ((i,a),sgn) ↔
      ((signEquiv (m := 4) sgn).symm z ∈ incomingCylinderNativeAtlas.domain (i,a) ∧
       P037ProductCalibration.incomingCylinderSign (i,a) ((signEquiv (m := 4) sgn).symm z) = signValue sgn) :=
  refined_target_coordinate_sign SphereTimeModel incomingCylinderChartE4
    P037ProductCalibration.incomingCylinderData P037ProductCalibration.incomingCylinderSign
    (fun _ _ => rfl) ((i,a),sgn) z

theorem incoming_domain_translate (i : IncomingChartIndex) (a b : ℝ) (sgn : Bool) :
    (inA).domain ((i,a),sgn) = (inA).domain ((i,b),sgn) := by
  ext z
  rw [incoming_domain_readback, incoming_domain_readback,
    P053E28ActualCylinder.incoming_domain_translate i a b]
  rfl

theorem incoming_metric_translate (i : IncomingChartIndex) (a b : ℝ) (sgn : Bool)
    (z : E4) (hz : z ∈ (inA).domain ((i,a),sgn)) :
    (inG).tensor ((i,a),sgn) z = (inG).tensor ((i,b),sgn) z := by
  have hw := ((incoming_domain_readback i a sgn z).mp hz).1
  ext v w
  rw [P037ProductOriented.incomingCylinderMetric_all_slots,
    P037ProductOriented.incomingCylinderMetric_all_slots]
  exact P053E28ActualCylinder.incoming_metric_translate x d n hn S hS i a b _ hw _ _

theorem incoming_metric_germ (i : IncomingChartIndex) (a b : ℝ) (sgn : Bool)
    (z : E4) (hz : z ∈ (inA).domain ((i,a),sgn)) :
    (inG).tensor ((i,a),sgn) =ᶠ[𝓝 z] (inG).tensor ((i,b),sgn) := by
  filter_upwards [((inA).domain_open ((i,a),sgn)).mem_nhds hz] with y hy
  exact incoming_metric_translate x d n hn S hS i a b sgn y hy

theorem incoming_LC_translate (i : IncomingChartIndex) (a b : ℝ) (sgn : Bool)
    (z : E4) (hz : z ∈ (inA).domain ((i,a),sgn)) :
    P026LC.nativeLC inA inG ((i,a),sgn) z = P026LC.nativeLC inA inG ((i,b),sgn) z :=
  P053E28ActualCylinder.nativeLC_eq_of_metric_germ inA inG _ _ _
    (incoming_metric_germ x d n hn S hS i a b sgn z hz)

def incomingConnection : LocalConnectionCoefficients inA (fun _ => V) where
  coefficient := P037OriginalFlat.flatCoefficients x d S hS hAb anchor inA
  christoffel := P026LC.nativeLC inA inG

def incomingCoefficient (ia : IncomingChartIndex × Bool) (a : ℝ) (j : Fin 4) (z : E4) :=
  P053E28MetricFrames.coefficient (A := inA) inG inB std ((ia.1,a),ia.2) j z

def incomingZeroCoefficient (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4) :=
  P053E28MetricFrames.zeroCoefficient (A := inA) inG inB std
    (incomingConnection x d n hn S hS hAb anchor) ((ia.1,a),ia.2) z

def incomingPhysicalSource (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4) :=
  P053E28MetricFrames.physicalSource (A := inA) inG inB std ((ia.1,a),ia.2) z

def incomingPhysicalSourceInverse (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4) :=
  P053E28MetricFrames.physicalSourceInverse (A := inA) inG inB std ((ia.1,a),ia.2) z

def incomingPhysicalTargetInverse (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4) :=
  P053E28MetricFrames.physicalTargetInverse (A := inA) inG inB std ((ia.1,a),ia.2) z

theorem incoming_colour_translate (i : IncomingChartIndex) (a b : ℝ) (sgn : Bool) :
    P053E28MetricFrames.colour inB ((i,a),sgn) =
      P053E28MetricFrames.colour inB ((i,b),sgn) := rfl

theorem incoming_coefficient_translate (ia : IncomingChartIndex × Bool) (a b : ℝ)
    (j : Fin 4) (z : E4) (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) :
    incomingCoefficient x d n hn S hS hAb anchor ia a j z =
      incomingCoefficient x d n hn S hS hAb anchor ia b j z :=
  P053E28MetricFrames.coefficient_congr (A := inA) inG inB std _ _ z hz
    ((incoming_domain_translate ia.1 a b ia.2) ▸ hz)
    (incoming_metric_translate x d n hn S hS ia.1 a b ia.2 z hz)
    (incoming_colour_translate x d n S hS hAb anchor ia.1 a b ia.2) j

theorem incoming_zero_translate (ia : IncomingChartIndex × Bool) (a b : ℝ)
    (z : E4) (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) :
    incomingZeroCoefficient x d n hn S hS hAb anchor ia a z =
      incomingZeroCoefficient x d n hn S hS hAb anchor ia b z := by
  apply P053E28MetricFrames.zeroCoefficient_congr (A := inA) inG inB std
    (incomingConnection x d n hn S hS hAb anchor) _ _ z hz
    (incoming_domain_translate ia.1 a b ia.2)
    (fun y hy => incoming_metric_translate x d n hn S hS ia.1 a b ia.2 y hy)
    (incoming_colour_translate x d n S hS hAb anchor ia.1 a b ia.2)
  · rfl
  · exact incoming_LC_translate x d n hn S hS ia.1 a b ia.2 z hz

local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ (OutgoingBoundary x d n) :=
  outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

theorem outgoing_domain_readback (i : OutgoingChartIndex x d n hn) (a : ℝ) (sgn : Bool) (z : E4) :
    z ∈ (outA).domain ((i,a),sgn) ↔
      ((signEquiv (m := 4) sgn).symm z ∈ (outgoingCylinderNativeAtlas x d n hn).domain (i,a) ∧
       P037ProductCalibration.outgoingCylinderSign x d n hn (i,a)
         ((signEquiv (m := 4) sgn).symm z) = signValue sgn) :=
  refined_target_coordinate_sign OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
    (P037ProductCalibration.outgoingCylinderData x d n hn)
    (P037ProductCalibration.outgoingCylinderSign x d n hn)
    (fun _ _ => rfl) ((i,a),sgn) z

theorem outgoing_domain_translate (i : OutgoingChartIndex x d n hn) (a b : ℝ) (sgn : Bool) :
    (outA).domain ((i,a),sgn) = (outA).domain ((i,b),sgn) := by
  ext z
  rw [outgoing_domain_readback, outgoing_domain_readback,
    P053E28ActualCylinder.outgoing_domain_translate x d n hn i a b]
  rfl

theorem outgoing_metric_translate (i : OutgoingChartIndex x d n hn) (a b : ℝ) (sgn : Bool)
    (z : E4) (hz : z ∈ (outA).domain ((i,a),sgn)) :
    (outG).tensor ((i,a),sgn) z = (outG).tensor ((i,b),sgn) z := by
  have hw := ((outgoing_domain_readback x d n hn i a sgn z).mp hz).1
  ext v w
  rw [P037ProductOriented.outgoingCylinderMetric_all_slots,
    P037ProductOriented.outgoingCylinderMetric_all_slots]
  exact P053E28ActualCylinder.outgoing_metric_translate x d n hn S anchor D i a b _ hw _ _

theorem outgoing_metric_germ (i : OutgoingChartIndex x d n hn) (a b : ℝ) (sgn : Bool)
    (z : E4) (hz : z ∈ (outA).domain ((i,a),sgn)) :
    (outG).tensor ((i,a),sgn) =ᶠ[𝓝 z] (outG).tensor ((i,b),sgn) := by
  filter_upwards [((outA).domain_open ((i,a),sgn)).mem_nhds hz] with y hy
  exact outgoing_metric_translate x d n hn S anchor D i a b sgn y hy

theorem outgoing_LC_translate (i : OutgoingChartIndex x d n hn) (a b : ℝ) (sgn : Bool)
    (z : E4) (hz : z ∈ (outA).domain ((i,a),sgn)) :
    P026LC.nativeLC outA outG ((i,a),sgn) z = P026LC.nativeLC outA outG ((i,b),sgn) z :=
  P053E28ActualCylinder.nativeLC_eq_of_metric_germ outA outG _ _ _
    (outgoing_metric_germ x d n hn S anchor D i a b sgn z hz)

def outgoingConnection : LocalConnectionCoefficients outA (fun _ => V) where
  coefficient := P037OriginalFlat.flatCoefficients x d S hS hAb anchor outA
  christoffel := P026LC.nativeLC outA outG

def outgoingCoefficient (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (j : Fin 4) (z : E4) :=
  P053E28MetricFrames.coefficient (A := outA) outG outB std ((ia.1,a),ia.2) j z

def outgoingZeroCoefficient (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4) :=
  P053E28MetricFrames.zeroCoefficient (A := outA) outG outB std
    (outgoingConnection x d n hn S hS hAb anchor D) ((ia.1,a),ia.2) z

def outgoingPhysicalSource (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4) :=
  P053E28MetricFrames.physicalSource (A := outA) outG outB std ((ia.1,a),ia.2) z

def outgoingPhysicalSourceInverse (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4) :=
  P053E28MetricFrames.physicalSourceInverse (A := outA) outG outB std ((ia.1,a),ia.2) z

def outgoingPhysicalTargetInverse (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4) :=
  P053E28MetricFrames.physicalTargetInverse (A := outA) outG outB std ((ia.1,a),ia.2) z

theorem outgoing_colour_translate (i : OutgoingChartIndex x d n hn) (a b : ℝ) (sgn : Bool) :
    P053E28MetricFrames.colour outB ((i,a),sgn) =
      P053E28MetricFrames.colour outB ((i,b),sgn) := rfl

theorem outgoing_coefficient_translate (ia : OutgoingChartIndex x d n hn × Bool) (a b : ℝ)
    (j : Fin 4) (z : E4) (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) :
    outgoingCoefficient x d n hn S hS hAb anchor D ia a j z =
      outgoingCoefficient x d n hn S hS hAb anchor D ia b j z :=
  P053E28MetricFrames.coefficient_congr (A := outA) outG outB std _ _ z hz
    ((outgoing_domain_translate x d n hn ia.1 a b ia.2) ▸ hz)
    (outgoing_metric_translate x d n hn S anchor D ia.1 a b ia.2 z hz)
    (outgoing_colour_translate x d n hn S hS hAb anchor ia.1 a b ia.2) j

theorem outgoing_zero_translate (ia : OutgoingChartIndex x d n hn × Bool) (a b : ℝ)
    (z : E4) (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) :
    outgoingZeroCoefficient x d n hn S hS hAb anchor D ia a z =
      outgoingZeroCoefficient x d n hn S hS hAb anchor D ia b z := by
  apply P053E28MetricFrames.zeroCoefficient_congr (A := outA) outG outB std
    (outgoingConnection x d n hn S hS hAb anchor D) _ _ z hz
    (outgoing_domain_translate x d n hn ia.1 a b ia.2)
    (fun y hy => outgoing_metric_translate x d n hn S anchor D ia.1 a b ia.2 y hy)
    (outgoing_colour_translate x d n hn S hS hAb anchor ia.1 a b ia.2)
  · rfl
  · exact outgoing_LC_translate x d n hn S anchor D ia.1 a b ia.2 z hz




theorem incoming_PhysicalSource_translate (ia : IncomingChartIndex × Bool) (a b : ℝ)
    (z : E4) (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) :
    incomingPhysicalSource x d n hn S hS hAb anchor ia a z = incomingPhysicalSource x d n hn S hS hAb anchor ia b z :=
  P053E28MetricFrames.physicalSource_congr (A := inA) inG inB std _ _ z hz
    ((incoming_domain_translate ia.1 a b ia.2) ▸ hz)
    (incoming_metric_translate x d n hn S hS ia.1 a b ia.2 z hz)
    (incoming_colour_translate x d n S hS hAb anchor ia.1 a b ia.2)


theorem incoming_PhysicalSourceInverse_translate (ia : IncomingChartIndex × Bool) (a b : ℝ)
    (z : E4) (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) :
    incomingPhysicalSourceInverse x d n hn S hS hAb anchor ia a z = incomingPhysicalSourceInverse x d n hn S hS hAb anchor ia b z :=
  P053E28MetricFrames.physicalSourceInverse_congr (A := inA) inG inB std _ _ z hz
    ((incoming_domain_translate ia.1 a b ia.2) ▸ hz)
    (incoming_metric_translate x d n hn S hS ia.1 a b ia.2 z hz)
    (incoming_colour_translate x d n S hS hAb anchor ia.1 a b ia.2)


theorem incoming_PhysicalTargetInverse_translate (ia : IncomingChartIndex × Bool) (a b : ℝ)
    (z : E4) (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) :
    incomingPhysicalTargetInverse x d n hn S hS hAb anchor ia a z = incomingPhysicalTargetInverse x d n hn S hS hAb anchor ia b z :=
  P053E28MetricFrames.physicalTargetInverse_congr (A := inA) inG inB std _ _ z hz
    ((incoming_domain_translate ia.1 a b ia.2) ▸ hz)
    (incoming_metric_translate x d n hn S hS ia.1 a b ia.2 z hz)
    (incoming_colour_translate x d n S hS hAb anchor ia.1 a b ia.2)


def incomingRealLeading (ia : IncomingChartIndex × Bool) (a : ℝ) (j : Fin 4) (z : E4) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  P046.SymbolFourier.clmMatrix (incomingCoefficient x d n hn S hS hAb anchor ia a j z)

def incomingRealZero (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  P046.SymbolFourier.clmMatrix (incomingZeroCoefficient x d n hn S hS hAb anchor ia a z)

theorem incoming_coefficient_smooth (ia : IncomingChartIndex × Bool) (a : ℝ) (j : Fin 4) :
    ContDiffOn ℝ ∞ (incomingCoefficient x d n hn S hS hAb anchor ia a j) ((inA).domain ((ia.1,a),ia.2)) :=
  P053E28MetricFrames.coefficient_smooth (A := inA) inG inB std _ j

theorem incoming_zero_smooth (ia : IncomingChartIndex × Bool) (a : ℝ) :
    ContDiffOn ℝ ∞ (incomingZeroCoefficient x d n hn S hS hAb anchor ia a) ((inA).domain ((ia.1,a),ia.2)) :=
  P053E28MetricFrames.zeroCoefficient_smooth (A := inA) inG inB std
    (incomingConnection x d n hn S hS hAb anchor) ((ia.1,a),ia.2) contDiffOn_const
      (P026LC.nativeLC_smooth inA inG ((ia.1,a),ia.2))

theorem incoming_realLeading_smooth (ia : IncomingChartIndex × Bool) (a : ℝ) (j : Fin 4) :
    ContDiffOn ℝ ∞ (incomingRealLeading x d n hn S hS hAb anchor ia a j) ((inA).domain ((ia.1,a),ia.2)) :=
  P046.SymbolFourier.clmMatrixCLM.contDiff.comp_contDiffOn
    (incoming_coefficient_smooth x d n hn S hS hAb anchor ia a j)

theorem incoming_realZero_smooth (ia : IncomingChartIndex × Bool) (a : ℝ) :
    ContDiffOn ℝ ∞ (incomingRealZero x d n hn S hS hAb anchor ia a) ((inA).domain ((ia.1,a),ia.2)) :=
  P046.SymbolFourier.clmMatrixCLM.contDiff.comp_contDiffOn
    (incoming_zero_smooth x d n hn S hS hAb anchor ia a)

theorem incoming_realLeading_translate (ia : IncomingChartIndex × Bool) (a b : ℝ)
    (j : Fin 4) (z : E4) (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) :
    incomingRealLeading x d n hn S hS hAb anchor ia a j z = incomingRealLeading x d n hn S hS hAb anchor ia b j z :=
  congrArg P046.SymbolFourier.clmMatrix (incoming_coefficient_translate x d n hn S hS hAb anchor ia a b j z hz)

theorem incoming_realZero_translate (ia : IncomingChartIndex × Bool) (a b : ℝ)
    (z : E4) (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) :
    incomingRealZero x d n hn S hS hAb anchor ia a z = incomingRealZero x d n hn S hS hAb anchor ia b z :=
  congrArg P046.SymbolFourier.clmMatrix (incoming_zero_translate x d n hn S hS hAb anchor ia a b z hz)

section IncomingJets
variable {ι : Type*} [Fintype ι] (chart : ι → IncomingChartIndex × Bool)
  (K : ι → Set E4) (hK : ∀ i, IsCompact (K i))
  (hKU : ∀ i, K i ⊆ (inA).domain (((chart i).1,0),(chart i).2))

def incoming_actual_principal_finite_jets (m : ℕ) :=
  P053E28ActualCylinder.finite_stationary_coefficient_jets (E := E4)
    (H := Matrix (Fin 12) (Fin 12) ℝ)
    (fun i : ι × Fin 4 => (inA).domain (((chart i.1).1,0),(chart i.1).2))
    (fun i : ι × Fin 4 => K i.1)
    (fun i : ι × Fin 4 => fun a => incomingRealLeading x d n hn S hS hAb anchor (chart i.1) a i.2)
    (fun i => (inA).domain_open _) (fun i => hK i.1) (fun i => hKU i.1)
    (fun i => incoming_realLeading_smooth x d n hn S hS hAb anchor (chart i.1) 0 i.2)
    (fun i a z hz => incoming_realLeading_translate x d n hn S hS hAb anchor (chart i.1) a 0 i.2 z
      ((incoming_domain_translate (chart i.1).1 0 a (chart i.1).2) ▸ hz)) m

def incoming_actual_zero_finite_jets (m : ℕ) :=
  P053E28ActualCylinder.finite_stationary_coefficient_jets (E := E4)
    (H := Matrix (Fin 12) (Fin 12) ℝ)
    (fun i => (inA).domain (((chart i).1,0),(chart i).2)) K
    (fun i a => incomingRealZero x d n hn S hS hAb anchor (chart i) a)
    (fun i => (inA).domain_open _) hK hKU
    (fun i => incoming_realZero_smooth x d n hn S hS hAb anchor (chart i) 0)
    (fun i a z hz => incoming_realZero_translate x d n hn S hS hAb anchor (chart i) a 0 z
      ((incoming_domain_translate (chart i).1 0 a (chart i).2) ▸ hz)) m


def incoming_actual_PhysicalSource_finite_jets (m : ℕ) :=
  P053E28ActualCylinder.finite_stationary_coefficient_jets (E := E4)
    (fun i => (inA).domain (((chart i).1,0),(chart i).2)) K
    (fun i a => incomingPhysicalSource x d n hn S hS hAb anchor (chart i) a)
    (fun i => (inA).domain_open _) hK hKU
    (fun i => P053E28MetricFrames.physicalSource_smooth (A := inA) inG inB std _)
    (fun i a z hz => incoming_PhysicalSource_translate x d n hn S hS hAb anchor (chart i) a 0 z
      ((incoming_domain_translate (chart i).1 0 a (chart i).2) ▸ hz)) m


def incoming_actual_PhysicalSourceInverse_finite_jets (m : ℕ) :=
  P053E28ActualCylinder.finite_stationary_coefficient_jets (E := E4)
    (fun i => (inA).domain (((chart i).1,0),(chart i).2)) K
    (fun i a => incomingPhysicalSourceInverse x d n hn S hS hAb anchor (chart i) a)
    (fun i => (inA).domain_open _) hK hKU
    (fun i => P053E28MetricFrames.physicalSourceInverse_smooth (A := inA) inG inB std _)
    (fun i a z hz => incoming_PhysicalSourceInverse_translate x d n hn S hS hAb anchor (chart i) a 0 z
      ((incoming_domain_translate (chart i).1 0 a (chart i).2) ▸ hz)) m


def incoming_actual_PhysicalTargetInverse_finite_jets (m : ℕ) :=
  P053E28ActualCylinder.finite_stationary_coefficient_jets (E := E4)
    (fun i => (inA).domain (((chart i).1,0),(chart i).2)) K
    (fun i a => incomingPhysicalTargetInverse x d n hn S hS hAb anchor (chart i) a)
    (fun i => (inA).domain_open _) hK hKU
    (fun i => P053E28MetricFrames.physicalTargetInverse_smooth (A := inA) inG inB std _)
    (fun i a z hz => incoming_PhysicalTargetInverse_translate x d n hn S hS hAb anchor (chart i) a 0 z
      ((incoming_domain_translate (chart i).1 0 a (chart i).2) ▸ hz)) m


def incoming_actual_density_finite_jets (m : ℕ) :=
  P053E28ActualCylinder.finite_stationary_coefficient_jets (E := E4) (H := ℝ)
    (fun i => (inA).domain (((chart i).1,0),(chart i).2)) K
    (fun i a => halfDensity inG (((chart i).1,a),(chart i).2))
    (fun i => (inA).domain_open _) hK hKU
    (fun i => halfDensity_smooth inG _)
    (fun i a z hz => P053E28MetricFrames.halfDensity_congr inG _ _ z
      (incoming_metric_translate x d n hn S hS (chart i).1 a 0 (chart i).2 z
        ((incoming_domain_translate (chart i).1 0 a (chart i).2) ▸ hz))) m

end IncomingJets


theorem outgoing_PhysicalSource_translate (ia : OutgoingChartIndex x d n hn × Bool) (a b : ℝ)
    (z : E4) (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) :
    outgoingPhysicalSource x d n hn S hS hAb anchor D ia a z = outgoingPhysicalSource x d n hn S hS hAb anchor D ia b z :=
  P053E28MetricFrames.physicalSource_congr (A := outA) outG outB std _ _ z hz
    ((outgoing_domain_translate x d n hn ia.1 a b ia.2) ▸ hz)
    (outgoing_metric_translate x d n hn S anchor D ia.1 a b ia.2 z hz)
    (outgoing_colour_translate x d n hn S hS hAb anchor ia.1 a b ia.2)


theorem outgoing_PhysicalSourceInverse_translate (ia : OutgoingChartIndex x d n hn × Bool) (a b : ℝ)
    (z : E4) (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) :
    outgoingPhysicalSourceInverse x d n hn S hS hAb anchor D ia a z = outgoingPhysicalSourceInverse x d n hn S hS hAb anchor D ia b z :=
  P053E28MetricFrames.physicalSourceInverse_congr (A := outA) outG outB std _ _ z hz
    ((outgoing_domain_translate x d n hn ia.1 a b ia.2) ▸ hz)
    (outgoing_metric_translate x d n hn S anchor D ia.1 a b ia.2 z hz)
    (outgoing_colour_translate x d n hn S hS hAb anchor ia.1 a b ia.2)


theorem outgoing_PhysicalTargetInverse_translate (ia : OutgoingChartIndex x d n hn × Bool) (a b : ℝ)
    (z : E4) (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) :
    outgoingPhysicalTargetInverse x d n hn S hS hAb anchor D ia a z = outgoingPhysicalTargetInverse x d n hn S hS hAb anchor D ia b z :=
  P053E28MetricFrames.physicalTargetInverse_congr (A := outA) outG outB std _ _ z hz
    ((outgoing_domain_translate x d n hn ia.1 a b ia.2) ▸ hz)
    (outgoing_metric_translate x d n hn S anchor D ia.1 a b ia.2 z hz)
    (outgoing_colour_translate x d n hn S hS hAb anchor ia.1 a b ia.2)


def outgoingRealLeading (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (j : Fin 4) (z : E4) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  P046.SymbolFourier.clmMatrix (outgoingCoefficient x d n hn S hS hAb anchor D ia a j z)

def outgoingRealZero (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  P046.SymbolFourier.clmMatrix (outgoingZeroCoefficient x d n hn S hS hAb anchor D ia a z)

theorem outgoing_coefficient_smooth (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (j : Fin 4) :
    ContDiffOn ℝ ∞ (outgoingCoefficient x d n hn S hS hAb anchor D ia a j) ((outA).domain ((ia.1,a),ia.2)) :=
  P053E28MetricFrames.coefficient_smooth (A := outA) outG outB std _ j

theorem outgoing_zero_smooth (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) :
    ContDiffOn ℝ ∞ (outgoingZeroCoefficient x d n hn S hS hAb anchor D ia a) ((outA).domain ((ia.1,a),ia.2)) :=
  P053E28MetricFrames.zeroCoefficient_smooth (A := outA) outG outB std
    (outgoingConnection x d n hn S hS hAb anchor D) ((ia.1,a),ia.2) contDiffOn_const
      (P026LC.nativeLC_smooth outA outG ((ia.1,a),ia.2))

theorem outgoing_realLeading_smooth (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (j : Fin 4) :
    ContDiffOn ℝ ∞ (outgoingRealLeading x d n hn S hS hAb anchor D ia a j) ((outA).domain ((ia.1,a),ia.2)) :=
  P046.SymbolFourier.clmMatrixCLM.contDiff.comp_contDiffOn
    (outgoing_coefficient_smooth x d n hn S hS hAb anchor D ia a j)

theorem outgoing_realZero_smooth (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) :
    ContDiffOn ℝ ∞ (outgoingRealZero x d n hn S hS hAb anchor D ia a) ((outA).domain ((ia.1,a),ia.2)) :=
  P046.SymbolFourier.clmMatrixCLM.contDiff.comp_contDiffOn
    (outgoing_zero_smooth x d n hn S hS hAb anchor D ia a)

theorem outgoing_realLeading_translate (ia : OutgoingChartIndex x d n hn × Bool) (a b : ℝ)
    (j : Fin 4) (z : E4) (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) :
    outgoingRealLeading x d n hn S hS hAb anchor D ia a j z = outgoingRealLeading x d n hn S hS hAb anchor D ia b j z :=
  congrArg P046.SymbolFourier.clmMatrix (outgoing_coefficient_translate x d n hn S hS hAb anchor D ia a b j z hz)

theorem outgoing_realZero_translate (ia : OutgoingChartIndex x d n hn × Bool) (a b : ℝ)
    (z : E4) (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) :
    outgoingRealZero x d n hn S hS hAb anchor D ia a z = outgoingRealZero x d n hn S hS hAb anchor D ia b z :=
  congrArg P046.SymbolFourier.clmMatrix (outgoing_zero_translate x d n hn S hS hAb anchor D ia a b z hz)

section OutgoingJets
variable {ι : Type*} [Fintype ι] (chart : ι → OutgoingChartIndex x d n hn × Bool)
  (K : ι → Set E4)

theorem outgoing_actual_principal_finite_jets
    (hK : ∀ i, IsCompact (K i))
    (hKU : ∀ i, K i ⊆ (outA).domain (((chart i).1,0),(chart i).2)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ shift : ι × Fin 4 → ℝ, ∀ j ≤ m, ∀ z : E4,
      (∑ i : ι × Fin 4, if z ∈ K i.1 then
        ‖iteratedFDeriv ℝ j (outgoingRealLeading x d n hn S hS hAb anchor D (chart i.1) (shift i) i.2) z‖ else 0) ≤ C :=
  P053E28ActualCylinder.finite_stationary_coefficient_jets (E := E4)
    (H := Matrix (Fin 12) (Fin 12) ℝ)
    (fun i : ι × Fin 4 => (outA).domain (((chart i.1).1,0),(chart i.1).2))
    (fun i : ι × Fin 4 => K i.1)
    (fun i : ι × Fin 4 => fun a => outgoingRealLeading x d n hn S hS hAb anchor D (chart i.1) a i.2)
    (fun i => (outA).domain_open _) (fun i => hK i.1) (fun i => hKU i.1)
    (fun i => outgoing_realLeading_smooth x d n hn S hS hAb anchor D (chart i.1) 0 i.2)
    (fun i a z hz => outgoing_realLeading_translate x d n hn S hS hAb anchor D (chart i.1) a 0 i.2 z
      ((outgoing_domain_translate x d n hn (chart i.1).1 0 a (chart i.1).2) ▸ hz)) m

theorem outgoing_actual_zero_finite_jets
    (hK : ∀ i, IsCompact (K i))
    (hKU : ∀ i, K i ⊆ (outA).domain (((chart i).1,0),(chart i).2)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ shift : ι → ℝ, ∀ j ≤ m, ∀ z : E4,
      (∑ i : ι, if z ∈ K i then
        ‖iteratedFDeriv ℝ j (outgoingRealZero x d n hn S hS hAb anchor D (chart i) (shift i)) z‖ else 0) ≤ C :=
  P053E28ActualCylinder.finite_stationary_coefficient_jets (E := E4)
    (H := Matrix (Fin 12) (Fin 12) ℝ)
    (fun i => (outA).domain (((chart i).1,0),(chart i).2)) K
    (fun i a => outgoingRealZero x d n hn S hS hAb anchor D (chart i) a)
    (fun i => (outA).domain_open _) hK hKU
    (fun i => outgoing_realZero_smooth x d n hn S hS hAb anchor D (chart i) 0)
    (fun i a z hz => outgoing_realZero_translate x d n hn S hS hAb anchor D (chart i) a 0 z
      ((outgoing_domain_translate x d n hn (chart i).1 0 a (chart i).2) ▸ hz)) m


theorem outgoing_actual_PhysicalSource_finite_jets
    (hK : ∀ i, IsCompact (K i))
    (hKU : ∀ i, K i ⊆ (outA).domain (((chart i).1,0),(chart i).2)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ shift : ι → ℝ, ∀ j ≤ m, ∀ z : E4,
      (∑ i : ι, if z ∈ K i then
        ‖iteratedFDeriv ℝ j (outgoingPhysicalSource x d n hn S hS hAb anchor D (chart i) (shift i)) z‖ else 0) ≤ C :=
  P053E28ActualCylinder.finite_stationary_coefficient_jets (E := E4)
    (fun i => (outA).domain (((chart i).1,0),(chart i).2)) K
    (fun i a => outgoingPhysicalSource x d n hn S hS hAb anchor D (chart i) a)
    (fun i => (outA).domain_open _) hK hKU
    (fun i => P053E28MetricFrames.physicalSource_smooth (A := outA) outG outB std _)
    (fun i a z hz => outgoing_PhysicalSource_translate x d n hn S hS hAb anchor D (chart i) a 0 z
      ((outgoing_domain_translate x d n hn (chart i).1 0 a (chart i).2) ▸ hz)) m


theorem outgoing_actual_PhysicalSourceInverse_finite_jets
    (hK : ∀ i, IsCompact (K i))
    (hKU : ∀ i, K i ⊆ (outA).domain (((chart i).1,0),(chart i).2)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ shift : ι → ℝ, ∀ j ≤ m, ∀ z : E4,
      (∑ i : ι, if z ∈ K i then
        ‖iteratedFDeriv ℝ j (outgoingPhysicalSourceInverse x d n hn S hS hAb anchor D (chart i) (shift i)) z‖ else 0) ≤ C :=
  P053E28ActualCylinder.finite_stationary_coefficient_jets (E := E4)
    (fun i => (outA).domain (((chart i).1,0),(chart i).2)) K
    (fun i a => outgoingPhysicalSourceInverse x d n hn S hS hAb anchor D (chart i) a)
    (fun i => (outA).domain_open _) hK hKU
    (fun i => P053E28MetricFrames.physicalSourceInverse_smooth (A := outA) outG outB std _)
    (fun i a z hz => outgoing_PhysicalSourceInverse_translate x d n hn S hS hAb anchor D (chart i) a 0 z
      ((outgoing_domain_translate x d n hn (chart i).1 0 a (chart i).2) ▸ hz)) m


theorem outgoing_actual_PhysicalTargetInverse_finite_jets
    (hK : ∀ i, IsCompact (K i))
    (hKU : ∀ i, K i ⊆ (outA).domain (((chart i).1,0),(chart i).2)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ shift : ι → ℝ, ∀ j ≤ m, ∀ z : E4,
      (∑ i : ι, if z ∈ K i then
        ‖iteratedFDeriv ℝ j (outgoingPhysicalTargetInverse x d n hn S hS hAb anchor D (chart i) (shift i)) z‖ else 0) ≤ C :=
  P053E28ActualCylinder.finite_stationary_coefficient_jets (E := E4)
    (fun i => (outA).domain (((chart i).1,0),(chart i).2)) K
    (fun i a => outgoingPhysicalTargetInverse x d n hn S hS hAb anchor D (chart i) a)
    (fun i => (outA).domain_open _) hK hKU
    (fun i => P053E28MetricFrames.physicalTargetInverse_smooth (A := outA) outG outB std _)
    (fun i a z hz => outgoing_PhysicalTargetInverse_translate x d n hn S hS hAb anchor D (chart i) a 0 z
      ((outgoing_domain_translate x d n hn (chart i).1 0 a (chart i).2) ▸ hz)) m


theorem outgoing_actual_density_finite_jets
    (hK : ∀ i, IsCompact (K i))
    (hKU : ∀ i, K i ⊆ (outA).domain (((chart i).1,0),(chart i).2)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ shift : ι → ℝ, ∀ j ≤ m, ∀ z : E4,
      (∑ i : ι, if z ∈ K i then
        ‖iteratedFDeriv ℝ j (halfDensity outG (((chart i).1,shift i),(chart i).2)) z‖ else 0) ≤ C :=
  P053E28ActualCylinder.finite_stationary_coefficient_jets (E := E4) (H := ℝ)
    (fun i => (outA).domain (((chart i).1,0),(chart i).2)) K
    (fun i a => halfDensity outG (((chart i).1,a),(chart i).2))
    (fun i => (outA).domain_open _) hK hKU
    (fun i => halfDensity_smooth outG _)
    (fun i a z hz => P053E28MetricFrames.halfDensity_congr outG _ _ z
      (outgoing_metric_translate x d n hn S anchor D (chart i).1 a 0 (chart i).2 z
        ((outgoing_domain_translate x d n hn (chart i).1 0 a (chart i).2) ▸ hz))) m

end OutgoingJets


/-- The actual original calibrated raw Hodge is transported by the proved
reflection, rather than replaced by a positive-coordinate convention. -/
def incoming_actual_hodge_readback (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4)
    (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) (T : NativeAlternating 4 2 V) :=
  P037RefinedHodge.actual_hodge_readback SphereTimeModel incomingCylinderChartE4
    P037ProductCalibration.incomingCylinderData.sign P037ProductCalibration.incomingCylinderData.locally_constant (P037ProductCalibration.incomingCylinderSign)
    (fun _ _ => rfl) incomingCylinderCharts_cover (P037CylinderMetric.incomingCylinder x d n hn S hS) ((ia.1,a),ia.2) z hz T

/-- The calibrated original Hodge in the actual positive unit frame. Both
change-of-frame identities are the retained P030 tensor readbacks; the
orientation factor remains the literal positive calibration 1. -/
theorem calibratedHodge_unitFrame {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (b : Module.Basis (Fin 4) ℝ E4) (g : E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (f : E4 ≃L[ℝ] E4) (hf : 0 < (P026Hodge.baseMatrix b f).det)
    (hg : P026Hodge.metricGram (b.map f.toLinearEquiv) g = 1)
    (T : E4 [⋀^Fin 2]→L[ℝ] W) :
    actualTwoFormFrameCoefficient (P037Hodge.calibratedHodge b g 1 T)
        (b.map f.toLinearEquiv) =
      actualTwoFormCoefficientHodge (actualTwoFormFrameCoefficient T (b.map f.toLinearEquiv)) := by
  have hc := P037Hodge.calibratedCoefficients_pullback (P026Hodge.baseMatrix b f)
    (P026Hodge.metricGram (b.map f.toLinearEquiv) g) (P026Hodge.metricGram b g)
    1 1 (by norm_num) (by norm_num) (by simpa only [one_mul,mul_one] using hf)
    (P030ExactHodge.hodgeGram_mappedBasis b f g) (actualTwoFormFrameCoefficient T b)
  rw [P030ExactHodge.hodgeCoefficients_mappedBasis,P037Hodge.calibratedHodge_coefficients,hc,
    ← P030ExactHodge.hodgeCoefficients_mappedBasis]
  unfold P037Hodge.calibratedCoefficients
  rw [hg]
  funext k
  simp only [Matrix.det_one,inv_one,Real.sqrt_one,one_mul,one_smul,coefficientPullback_identity]

theorem incoming_hodge_smoothFrame (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4)
    (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) (T : NativeAlternating 4 2 V) :
    actualTwoFormFrameCoefficient (P037Hodge.calibratedHodge std ((inG).tensor ((ia.1,a),ia.2) z) 1 T)
        (actualTangentBasis (A := inA) inG ((ia.1,a),ia.2) z) =
      actualTwoFormCoefficientHodge (actualTwoFormFrameCoefficient T
        (actualTangentBasis (A := inA) inG ((ia.1,a),ia.2) z)) := by
  have hd : 0 < (P026Hodge.baseMatrix std
      (actualTangentFrameCLE (A := inA) inG ((ia.1,a),ia.2) z)).det := by
    have he : P026Hodge.baseMatrix std (actualTangentFrameCLE (A := inA) inG ((ia.1,a),ia.2) z) =
        (std).toMatrix (actualTangentBasis (A := inA) inG ((ia.1,a),ia.2) z) := by
      ext j k
      simp only [P026Hodge.baseMatrix,actualTangentBasis,LinearMap.toMatrix_apply,
        Module.Basis.toMatrix_apply,Module.Basis.map_apply,ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.coe_coe,ContinuousLinearEquiv.coe_toLinearEquiv]
      rfl
    rw [he]
    exact actualTangentFrameCLE_det_pos (A := inA) inG ((ia.1,a),ia.2) z hz
  have hg : P026Hodge.metricGram (actualTangentBasis (A := inA) inG ((ia.1,a),ia.2) z)
      ((inG).tensor ((ia.1,a),ia.2) z) = 1 := by
    have he : P026Hodge.metricGram (actualTangentBasis (A := inA) inG ((ia.1,a),ia.2) z)
        ((inG).tensor ((ia.1,a),ia.2) z) =
        KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram.metricGram
          (actualTangentBasis (A := inA) inG ((ia.1,a),ia.2) z) ((inG).tensor ((ia.1,a),ia.2) z) := by
      ext j k
      simp only [P026Hodge.metricGram,LinearMap.BilinForm.toMatrix_apply,
        ContinuousLinearMap.toBilinForm_apply,
        KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram.metricGram]
      rfl
    rw [he]
    exact actualTangentBasis_metricGram (A := inA) inG ((ia.1,a),ia.2) z hz
  exact calibratedHodge_unitFrame std ((inG).tensor ((ia.1,a),ia.2) z)
    (actualTangentFrameCLE (A := inA) inG ((ia.1,a),ia.2) z) hd hg T

theorem incoming_targetInverse_twoFrame (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4)
    (w : EuclideanSpace ℝ (Fin 12)) :
    P053E28MetricFrames.twoFrame (A := inA) inG inB std ((ia.1,a),ia.2) z
      ((P053E28MetricFrames.targetInverse (A := inA) inG inB std ((ia.1,a),ia.2) z w).2) =
    plusCoefficients (((normalizedTargetComponents
      (P053E28MetricFrames.colour inB ((ia.1,a),ia.2))).symm w).2) :=
  (P053E28MetricFrames.twoFrame (A := inA) inG inB std ((ia.1,a),ia.2) z).apply_symm_apply _

theorem incoming_targetInverse_genuine (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4)
    (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) (w : EuclideanSpace ℝ (Fin 12)) :
    P037Hodge.calibratedHodge std ((inG).tensor ((ia.1,a),ia.2) z) 1
      ((P053E28MetricFrames.targetInverse (A := inA) inG inB std ((ia.1,a),ia.2) z w).2) =
      ((P053E28MetricFrames.targetInverse (A := inA) inG inB std ((ia.1,a),ia.2) z w).2) := by
  let T : NativeAlternating 4 2 V :=
    (P053E28MetricFrames.targetInverse (A := inA) inG inB std ((ia.1,a),ia.2) z w).2
  have ht := incoming_targetInverse_twoFrame x d n hn S hS hAb anchor ia a z w
  have hh :
      P053E28MetricFrames.twoFrame (A := inA) inG inB std ((ia.1,a),ia.2) z
        (P037Hodge.calibratedHodge std ((inG).tensor ((ia.1,a),ia.2) z) 1 T) =
      actualTwoFormCoefficientHodge
        (P053E28MetricFrames.twoFrame (A := inA) inG inB std ((ia.1,a),ia.2) z T) :=
    incoming_hodge_smoothFrame x d n hn S hS hAb anchor ia a z hz T
  apply (P053E28MetricFrames.twoFrame (A := inA) inG inB std ((ia.1,a),ia.2) z).injective
  exact hh.trans ((congrArg actualTwoFormCoefficientHodge ht).trans
    ((plusCoefficients_hodge _).trans ht.symm))

theorem incoming_physicalTargetInverse_genuine (ia : IncomingChartIndex × Bool) (a : ℝ) (z : E4)
    (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) (w : EuclideanSpace ℝ (Fin 12)) :
    P037Hodge.calibratedHodge std ((inG).tensor ((ia.1,a),ia.2) z) 1
      ((incomingPhysicalTargetInverse x d n hn S hS hAb anchor ia a z w).2) =
      ((incomingPhysicalTargetInverse x d n hn S hS hAb anchor ia a z w).2) := by
  have he : incomingPhysicalTargetInverse x d n hn S hS hAb anchor ia a z w =
      P053E28MetricFrames.targetInverse (A := inA) inG inB std ((ia.1,a),ia.2) z
        (inverseHalfDensity inG ((ia.1,a),ia.2) z • w) := by
    change inverseHalfDensity inG ((ia.1,a),ia.2) z •
      P053E28MetricFrames.targetInverse (A := inA) inG inB std ((ia.1,a),ia.2) z w = _
    rw [map_smul]
  rw [he]
  exact incoming_targetInverse_genuine x d n hn S hS hAb anchor ia a z hz _


/-- The actual original calibrated raw Hodge is transported by the proved
reflection, rather than replaced by a positive-coordinate convention. -/
def outgoing_actual_hodge_readback (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4)
    (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) (T : NativeAlternating 4 2 V) :=
  P037RefinedHodge.actual_hodge_readback OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
    (P037ProductCalibration.outgoingCylinderData x d n hn).sign (P037ProductCalibration.outgoingCylinderData x d n hn).locally_constant (P037ProductCalibration.outgoingCylinderSign x d n hn)
    (fun _ _ => rfl) (outgoingCylinderCharts_cover x d hn) (P037CylinderMetric.outgoingCylinder x d n hn S anchor D) ((ia.1,a),ia.2) z hz T

theorem outgoing_hodge_smoothFrame (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4)
    (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) (T : NativeAlternating 4 2 V) :
    actualTwoFormFrameCoefficient (P037Hodge.calibratedHodge std ((outG).tensor ((ia.1,a),ia.2) z) 1 T)
        (actualTangentBasis (A := outA) outG ((ia.1,a),ia.2) z) =
      actualTwoFormCoefficientHodge (actualTwoFormFrameCoefficient T
        (actualTangentBasis (A := outA) outG ((ia.1,a),ia.2) z)) := by
  have hd : 0 < (P026Hodge.baseMatrix std
      (actualTangentFrameCLE (A := outA) outG ((ia.1,a),ia.2) z)).det := by
    have he : P026Hodge.baseMatrix std (actualTangentFrameCLE (A := outA) outG ((ia.1,a),ia.2) z) =
        (std).toMatrix (actualTangentBasis (A := outA) outG ((ia.1,a),ia.2) z) := by
      ext j k
      simp only [P026Hodge.baseMatrix,actualTangentBasis,LinearMap.toMatrix_apply,
        Module.Basis.toMatrix_apply,Module.Basis.map_apply,ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.coe_coe,ContinuousLinearEquiv.coe_toLinearEquiv]
      rfl
    rw [he]
    exact actualTangentFrameCLE_det_pos (A := outA) outG ((ia.1,a),ia.2) z hz
  have hg : P026Hodge.metricGram (actualTangentBasis (A := outA) outG ((ia.1,a),ia.2) z)
      ((outG).tensor ((ia.1,a),ia.2) z) = 1 := by
    have he : P026Hodge.metricGram (actualTangentBasis (A := outA) outG ((ia.1,a),ia.2) z)
        ((outG).tensor ((ia.1,a),ia.2) z) =
        KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram.metricGram
          (actualTangentBasis (A := outA) outG ((ia.1,a),ia.2) z) ((outG).tensor ((ia.1,a),ia.2) z) := by
      ext j k
      simp only [P026Hodge.metricGram,LinearMap.BilinForm.toMatrix_apply,
        ContinuousLinearMap.toBilinForm_apply,
        KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram.metricGram]
      rfl
    rw [he]
    exact actualTangentBasis_metricGram (A := outA) outG ((ia.1,a),ia.2) z hz
  exact calibratedHodge_unitFrame std ((outG).tensor ((ia.1,a),ia.2) z)
    (actualTangentFrameCLE (A := outA) outG ((ia.1,a),ia.2) z) hd hg T

theorem outgoing_targetInverse_twoFrame (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4)
    (w : EuclideanSpace ℝ (Fin 12)) :
    P053E28MetricFrames.twoFrame (A := outA) outG outB std ((ia.1,a),ia.2) z
      ((P053E28MetricFrames.targetInverse (A := outA) outG outB std ((ia.1,a),ia.2) z w).2) =
    plusCoefficients (((normalizedTargetComponents
      (P053E28MetricFrames.colour outB ((ia.1,a),ia.2))).symm w).2) :=
  (P053E28MetricFrames.twoFrame (A := outA) outG outB std ((ia.1,a),ia.2) z).apply_symm_apply _

theorem outgoing_targetInverse_genuine (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4)
    (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) (w : EuclideanSpace ℝ (Fin 12)) :
    P037Hodge.calibratedHodge std ((outG).tensor ((ia.1,a),ia.2) z) 1
      ((P053E28MetricFrames.targetInverse (A := outA) outG outB std ((ia.1,a),ia.2) z w).2) =
      ((P053E28MetricFrames.targetInverse (A := outA) outG outB std ((ia.1,a),ia.2) z w).2) := by
  let T : NativeAlternating 4 2 V :=
    (P053E28MetricFrames.targetInverse (A := outA) outG outB std ((ia.1,a),ia.2) z w).2
  have ht := outgoing_targetInverse_twoFrame x d n hn S hS hAb anchor D ia a z w
  have hh :
      P053E28MetricFrames.twoFrame (A := outA) outG outB std ((ia.1,a),ia.2) z
        (P037Hodge.calibratedHodge std ((outG).tensor ((ia.1,a),ia.2) z) 1 T) =
      actualTwoFormCoefficientHodge
        (P053E28MetricFrames.twoFrame (A := outA) outG outB std ((ia.1,a),ia.2) z T) :=
    outgoing_hodge_smoothFrame x d n hn S hS hAb anchor D ia a z hz T
  apply (P053E28MetricFrames.twoFrame (A := outA) outG outB std ((ia.1,a),ia.2) z).injective
  exact hh.trans ((congrArg actualTwoFormCoefficientHodge ht).trans
    ((plusCoefficients_hodge _).trans ht.symm))

theorem outgoing_physicalTargetInverse_genuine (ia : OutgoingChartIndex x d n hn × Bool) (a : ℝ) (z : E4)
    (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) (w : EuclideanSpace ℝ (Fin 12)) :
    P037Hodge.calibratedHodge std ((outG).tensor ((ia.1,a),ia.2) z) 1
      ((outgoingPhysicalTargetInverse x d n hn S hS hAb anchor D ia a z w).2) =
      ((outgoingPhysicalTargetInverse x d n hn S hS hAb anchor D ia a z w).2) := by
  have he : outgoingPhysicalTargetInverse x d n hn S hS hAb anchor D ia a z w =
      P053E28MetricFrames.targetInverse (A := outA) outG outB std ((ia.1,a),ia.2) z
        (inverseHalfDensity outG ((ia.1,a),ia.2) z • w) := by
    change inverseHalfDensity outG ((ia.1,a),ia.2) z •
      P053E28MetricFrames.targetInverse (A := outA) outG outB std ((ia.1,a),ia.2) z w = _
    rw [map_smul]
  rw [he]
  exact outgoing_targetInverse_genuine x d n hn S hS hAb anchor D ia a z hz _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductFrames
end




/- Recursive checks for the repaired original jet and genuine-target declarations. -/
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductFrames.outgoing_actual_principal_finite_jets
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductFrames.outgoing_actual_zero_finite_jets
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductFrames.outgoing_actual_PhysicalSource_finite_jets
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductFrames.outgoing_actual_PhysicalSourceInverse_finite_jets
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductFrames.outgoing_actual_PhysicalTargetInverse_finite_jets
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductFrames.outgoing_actual_density_finite_jets
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductFrames.incoming_targetInverse_genuine
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28ProductFrames.outgoing_targetInverse_genuine
