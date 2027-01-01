import P043NativeScalarCoverBounds

/-! Combine two genuine compact-exterior scalar covariant estimates on
one unchanged native atlas. No derivative bound is an input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
open Set
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeScalarExteriorPairBounds
open P043NativeScalarJets P043NativeTensorAlgebra
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]

theorem bounds (A : NativeAtlasData M)
    (hLift : ∀i j z y,z∈A.domain i→y∈A.domain j→A.projection i z=A.projection j y→
      ∃a,A.sourceChart a=i ∧ A.targetChart a=j ∧ z∈A.arrowDomain a ∧ A.arrow a z=y)
    (metric : NativeMetricData A) (f g : M→ℝ)
    (hf : ∀i,ContDiffOn ℝ ∞ (fun z=>f (A.projection i z)) (A.domain i))
    (hg : ∀i,ContDiffOn ℝ ∞ (fun z=>g (A.projection i z)) (A.domain i))
    (K : Set M) (hK : IsCompact K) (hout : ∀p,p∉K→f p=1 ∧ g p=0) (m : ℕ) :
    ∃B0 : ℝ,0≤B0 ∧ ∀k≤m,∀i z,z∈A.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame A metric i z) (field A metric f k i z)≤B0 ∧
      coefficientL1 (Geometry.GG37.nativeMetricFrame A metric i z) (field A metric g k i z)≤B0 := by
  obtain ⟨Bf,hBf,hef⟩ := P043NativeScalarCoverBounds.exterior_bounds A hLift metric
    f hf K hK 1 (fun p hp=>(hout p hp).1) m
  obtain ⟨Bg,hBg,heg⟩ := P043NativeScalarCoverBounds.exterior_bounds A hLift metric
    g hg K hK 0 (fun p hp=>(hout p hp).2) m
  refine ⟨max Bf Bg,hBf.trans (le_max_left _ _),?_⟩
  intro k hk i z hz
  exact ⟨(hef k hk i z hz).trans (le_max_left _ _),
    (heg k hk i z hz).trans (le_max_right _ _)⟩

#print axioms bounds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeScalarExteriorPairBounds
