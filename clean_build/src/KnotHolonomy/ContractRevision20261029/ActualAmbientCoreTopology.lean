import KnotHolonomy.ContractRevision20261029.ActualSurfaceCoreDecomposition
import KnotHolonomy.ContractRevision20261029.ActualAmbientC2CoreOrientation

/-! Exact topology of the ORIGINAL compact-core inclusion. The core
interior is open in the actual completion; the singular-surface preimage
is the original proper transform. These are consequences of the original
adjunction relation, not replacement spaces or extra geometric inputs. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261029.ActualAmbientCoreTopology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261029.ActualSurfaceCoreDecomposition

theorem originalCore_image_eq_retraction_preimage {M : Type*} (A U : Set M)
    (h : Disjoint U A) : core A '' U = originalAttachRetraction A ⁻¹' U := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact hq
  · refine Quotient.inductionOn p ?_
    intro a
    cases a with
    | inl q => exact fun hq => ⟨q,hq,rfl⟩
    | inr q =>
        intro hq
        exact (Set.disjoint_left.mp h (show q.1.val ∈ U from hq) q.1.property).elim

theorem originalCore_image_isOpen {M : Type*} [TopologicalSpace M]
    (A U : Set M) (hU : IsOpen U) (h : Disjoint U A) : IsOpen (core A '' U) := by
  rw [originalCore_image_eq_retraction_preimage A U h]
  exact hU.preimage (originalAttachRetraction_continuous A)

theorem originalAttachRetraction_attachMap {M N : Type*} {A : Set M} {B : Set N}
    (f : M → N) (hf : MapsTo f A B) (p : Attach M A) :
    originalAttachRetraction B (attachMap f hf p) = f (originalAttachRetraction A p) := by
  refine Quotient.inductionOn p ?_
  intro a
  cases a <;> rfl

variable {K : Representative} {d : ImmersedDisk K}

theorem originalAmbientCore_surface_preimage :
    (ambientCore d) ⁻¹' range (surfaceMap d) = range (globalProperTransform d) := by
  ext p
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨originalAttachRetraction (SourceBoundary d) s,?_⟩
    have h := congrArg (originalAttachRetraction (AmbientBoundary d)) hs
    rw [surfaceMap,originalAttachRetraction_attachMap] at h
    exact h
  · rintro ⟨s,rfl⟩
    exact ⟨surfaceCore d s,rfl⟩

theorem originalAmbientCoreInterior_isOpen :
    IsOpen (ambientCore d '' (AmbientBoundary d)ᶜ) := by
  apply originalCore_image_isOpen
  · exact ((𝓡∂ 4).isClosed_boundary (n := ∞) (M := GlobalBlowup d) (by simp)).isOpen_compl
  · exact disjoint_compl_left

theorem originalAmbientCore_isClosedEmbedding (G : Geometry d) :
    IsClosedEmbedding (ambientCore d) := by
  letI := G.ambientT2
  exact (core_continuous (AmbientBoundary d)).isClosedEmbedding (originalCore_injective _)

theorem originalAmbientCore_complement_preimage_isOpen (G : Geometry d) :
    IsOpen ((ambientCore d) ⁻¹' (range (surfaceMap d))ᶜ) :=
  G.surfaceClosed.isOpen_compl.preimage (core_continuous _)

#print axioms originalCore_image_isOpen
#print axioms originalAmbientCore_surface_preimage
#print axioms originalAmbientCoreInterior_isOpen
#print axioms originalAmbientCore_isClosedEmbedding
end KnotHolonomy.ContractRevision20261029.ActualAmbientCoreTopology
end
