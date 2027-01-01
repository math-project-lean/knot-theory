import CoverReindex
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Atlas
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037OriginalFlat P037NativeAtlas NativeCompactCore
universe u v w r

variable {n : ℕ} [NeZero n]
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {m : ℕ} {ι : Type v}
  {C : ι → PartialDiffeomorph I 𝓘(ℝ, NativeE m) M (NativeE m) ∞}
  {base : ZMod n → Diffeomorph I I M M ∞}


open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
namespace Move
variable (L : Move C base)
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  (cov : ∀ p : M, ∃ i, p ∈ (C i).source) (q : ℕ)
local notation "A" => ofDiffeomorphicCover I C cov
local notation "Sec" => AtlasCore x d S hS hAb anchor I C cov q
local notation "Phys" => physicalCore x d S hS hAb anchor D26 I C cov base q
local notation "Fiber" => InitialFibre x d S hS hAb anchor

include L
def pullAtlas (s : Sec) : Sec := by
  refine ⟨(fun i z => s.val (L.r i) z), ?_, ?_, ?_, ?_⟩
  · intro i
    have hs : ContDiffOn ℝ ∞ (s.val (L.r i)) (C (L.r i)).target := core_smooth s (L.r i)
    rw [L.target] at hs
    exact hs
  · constructor
    · intro i g z hz
      have hz' : z ∈ (C (L.r i)).target := by rw [L.target]; exact hz
      exact (core_compatible s).1 (L.r i) g z hz'
    · rintro ⟨i,j⟩ z hz
      have hz' : z ∈ (overlap I C (L.r i) (L.r j)).source :=
        (L.overlap_source i j).symm ▸ (show z ∈ (overlap I C i j).source from hz)
      have hh := (core_compatible s).2 (L.r i,L.r j) z hz'
      have hg := L.overlap_derivative cov i j z hz
      have hval : (A).arrow (L.r i,L.r j) z = (A).arrow (i,j) z :=
        congrFun (L.overlap_eq i j) z
      apply ContinuousAlternatingMap.ext
      intro v
      have hv := congrArg (fun t : NativeAlternating m q (Fiber) => t v) hh
      change (s.val (L.r j) ((A).arrow (i,j) z)) v = _
      change (s.val (L.r j) ((A).arrow (L.r i,L.r j) z)) v =
        ((nativeAlternating x d S hS hAb anchor A q).overlap (L.r i,L.r j) z
          (s.val (L.r i) z)) v at hv
      rw [nativeAlternating_arrow_all_slots x d S hS hAb anchor A q (L.r i,L.r j) z hz', hg, hval] at hv
      exact hv.trans (nativeAlternating_arrow_all_slots x d S hS hAb anchor A q (i,j) z hz
        (s.val (L.r i) z) v).symm
  · obtain ⟨K,hK,hs⟩ := core_compactlySupported s
    refine ⟨L.h ⁻¹' K, L.h.isCompact_preimage.mpr hK,?_⟩
    intro i z hz hout
    have hz' : z ∈ (C (L.r i)).target := by rw [L.target]; exact hz
    apply hs (L.r i) z hz'
    change (C (L.r i)).symm z ∉ K
    rw [L.proj]
    exact hout
  · intro i z hz
    apply s.property.2.2.2 (L.r i) z
    change z ∉ (C (L.r i)).target
    rw [L.target]
    exact hz

theorem pullAtlas_read (s : Sec) (i : ι) (z : NativeE m) :
    (L.pullAtlas x d S hS hAb anchor cov q s).val i z = s.val (L.r i) z := rfl

def pull (s : Phys) : Phys := by
  refine ⟨L.pullAtlas x d S hS hAb anchor cov q s.val, ?_⟩
  intro k i j z hz
  have hz' : z ∈ (globalDeckChange I C base k (L.r i) (L.r j)).source := by
    rw [L.signed_source]; exact hz
  have h := s.property k (L.r i) (L.r j) z hz'
  have he : ⇑(globalDeckChange I C base k (L.r i) (L.r j)).toPartialEquiv =
      ⇑(globalDeckChange I C base k i j).toPartialEquiv := L.signed_eq k i j
  rw [he] at h
  exact h

theorem pull_read (s : Phys) (i : ι) (z : NativeE m) :
    (L.pull x d S hS hAb anchor D26 cov q s).val.val i z = s.val.val (L.r i) z := rfl

def pullLinear : (Phys) →ₗ[ℝ] (Phys) where
  toFun := L.pull x d S hS hAb anchor D26 cov q
  map_add' _ _ := by apply Subtype.ext; apply Subtype.ext; rfl
  map_smul' _ _ := by apply Subtype.ext; apply Subtype.ext; rfl

#print axioms pullAtlas
#print axioms pull
#print axioms pull_read
#print axioms pullLinear
end Move
end Knot036.Atlas
end
