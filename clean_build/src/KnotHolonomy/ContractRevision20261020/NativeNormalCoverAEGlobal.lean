import KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
import Mathlib.Topology.Compactness.SigmaCompact

/-! Arbitrary a.e. assertions on the full actual normal source follow
from its compact restrictions. The countable compact cover is genuine;
neither a measurable-predicate premise nor a new covering object is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint

theorem nativeOpen_ae_of_compact {n : ℕ}
    (U : Set (Model n)) (hU : IsOpen U) (P : Model n → Prop)
    (hP : ∀ C : Set (Model n), IsCompact C → C ⊆ U → ∀ᵐ z ∂volume.restrict C, P z) :
    ∀ᵐ z ∂volume, z ∈ U → P z := by
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  have hSigma : IsSigmaCompact U := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨C,hC,hcover⟩ := hSigma
  have hCU (N : ℕ) : C N ⊆ U := by
    intro z hz
    rw [← hcover]
    exact Set.mem_iUnion.mpr ⟨N,hz⟩
  have hN (N : ℕ) : ∀ᵐ z ∂volume, z ∈ C N → P z :=
    ae_imp_of_ae_restrict (hP (C N) (hC N) (hCU N))
  have hall : ∀ᵐ z ∂volume, ∀ N : ℕ, z ∈ C N → P z := ae_all_iff.mpr hN
  filter_upwards [hall] with z hz
  intro hzU
  have hzcover : z ∈ ⋃ N, C N := by rwa [hcover]
  obtain ⟨N,hzN⟩ := Set.mem_iUnion.mp hzcover
  exact hz N hzN

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance nativeNormalCoverAEGlobalMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance nativeNormalCoverAEGlobalBorel : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
theorem nativeNormalCover_ae_source
    (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
    (R : ASDGeometry.Complement S.completion → Prop) (hR : ∀ᵐ q ∂S.measure, R q) :
    ∀ᵐ z ∂volume, z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      ∃ hz : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        R (coverPoint nu (S.atlas.charts s).chart ⟨z,hz⟩) := by
  apply nativeOpen_ae_of_compact
    (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart)
  intro C hC hCU
  exact nativeNormalCover_ae_compact S hS q₀ s C hC hCU R hR

end KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
