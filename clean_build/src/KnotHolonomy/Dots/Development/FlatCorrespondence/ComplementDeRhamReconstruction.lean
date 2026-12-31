import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementFormReconstruction
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeOriginalFlatComplex
import Mathlib.Algebra.Module.Submodule.Equiv

/-! Reconstruction on the actual native closed/exact quotient at the original flat connection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable (K : Representative)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hflat : ∀ p, complementCurvature K A p = 0)
  (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)

local instance deRhamReconstructionComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- The unchanged original smooth Hom(TM,su2) section carrier. -/
abbrev ComplementOriginalSmoothOneForms :=
  ContMDiffSection (𝓡 3) (ComplementCoordinates →L[ℝ] su2) ∞
    (fun x : Complement K => TangentSpace (𝓡 3) x →L[ℝ] su2)

/-- The already existing native D0 on the original trivial adjoint bundle. -/
def complementOriginalSmoothD0 :
    ContMDiffSection (𝓡 3) su2 ∞ (Bundle.Trivial (Complement K) su2) →ₗ[ℝ]
      ComplementOriginalSmoothOneForms K :=
  nativeSmoothD0 (nativeAdjointConnection (𝓡 3) A hA)
    (nativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)

/-- Literal closedness for the original actual native connection. -/
def complementOriginalClosedOneForms : Submodule ℝ (ComplementOriginalSmoothOneForms K) :=
  LinearMap.ker (nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA))

/-- Exact directions viewed in the actual native closed kernel. -/
def complementOriginalExactOneForms : Submodule ℝ (complementOriginalClosedOneForms K A hA) :=
  (LinearMap.range (complementOriginalSmoothD0 K A hA hreg)).comap
    (complementOriginalClosedOneForms K A hA).subtype

/-- The literal native closed/exact quotient. At the flat connections used below,
the entire native derivative range lies in the closed kernel. -/
abbrev ComplementOriginalNativeDeRhamH1 :=
  (complementOriginalClosedOneForms K A hA) ⧸ complementOriginalExactOneForms K A hA hreg

include hflat in
/-- Actual flatness places the whole native exact range in the actual closed kernel. -/
theorem complementOriginalSmoothD0_range_le_closed :
    LinearMap.range (complementOriginalSmoothD0 K A hA hreg) ≤
      complementOriginalClosedOneForms K A hA :=
  nativeOriginal_smooth_range_le_ker K A hA hreg hflat

/-- Reconstruction restricts to an exact real-linear equivalence of native closed forms. -/
def complementClosedReconstruction :
    complementClosedOneForms K b p (complementFlatHolonomy K A hA hreg hflat b) ≃ₗ[ℝ]
      complementOriginalClosedOneForms K A hA := by
  let e := complementAdjointSmoothFormReconstruction K A hA hreg hflat b p
  apply e.ofSubmodules
  ext B
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact (complementAdjointSmoothReconstruction_closed_iff K A hA hreg hflat b p α).mpr hα
  · intro hB
    refine ⟨e.symm B, ?_, e.apply_symm_apply B⟩
    apply (complementAdjointSmoothReconstruction_closed_iff K A hA hreg hflat b p (e.symm B)).mp
    change nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA) (e (e.symm B)) = 0
    rw [e.apply_symm_apply]
    exact hB

/-- The restricted closed-form equivalence retains the literal underlying form map. -/
@[simp] theorem complementClosedReconstruction_apply
    (B : complementClosedOneForms K b p (complementFlatHolonomy K A hA hreg hflat b)) :
    (complementClosedReconstruction K A hA hreg hflat b p B).val =
      complementAdjointSmoothFormReconstruction K A hA hreg hflat b p B.val := rfl

/-- The inverse restricted equivalence retains the literal underlying inverse form map. -/
@[simp] theorem complementClosedReconstruction_symm_apply
    (B : complementOriginalClosedOneForms K A hA) :
    ((complementClosedReconstruction K A hA hreg hflat b p).symm B).val =
      (complementAdjointSmoothFormReconstruction K A hA hreg hflat b p).symm B.val := rfl

/-- The actual native derivative images correspond inside the actual closed kernels. -/
theorem complementClosedReconstruction_exact_map :
    (complementExactOneForms K b p (complementFlatHolonomy K A hA hreg hflat b)).map
      (complementClosedReconstruction K A hA hreg hflat b p).toLinearMap =
      complementOriginalExactOneForms K A hA hreg := by
  let e0 := complementAdjointSmoothReconstruction K A hA hreg hflat b p
  let e1 := complementAdjointSmoothFormReconstruction K A hA hreg hflat b p
  let ec := complementClosedReconstruction K A hA hreg hflat b p
  ext B
  constructor
  · rintro ⟨α, hα, rfl⟩
    change ∃ σ, complementOriginalSmoothD0 K A hA hreg σ = (ec α).val
    obtain ⟨σ, hσ⟩ := hα
    refine ⟨e0 σ, ?_⟩
    change nativeSmoothD0 (nativeAdjointConnection (𝓡 3) A hA)
      (nativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) (e0 σ) = e1 α.val
    rw [complementAdjointSmoothReconstruction_D0 K A hA hreg hflat b p σ, hσ]
    rfl
  · intro hB
    obtain ⟨σ, hσ⟩ := hB
    refine ⟨ec.symm B, ?_, ec.apply_symm_apply B⟩
    change ∃ τ, complementSmoothD0 K b p (complementFlatHolonomy K A hA hreg hflat b) τ =
      (ec.symm B).val
    refine ⟨e0.symm σ, ?_⟩
    rw [complementClosedReconstruction_symm_apply]
    apply e1.injective
    have hd := complementAdjointSmoothReconstruction_D0 K A hA hreg hflat b p (e0.symm σ)
    change complementOriginalSmoothD0 K A hA hreg (e0 (e0.symm σ)) =
      e1 (complementSmoothD0 K b p (complementFlatHolonomy K A hA hreg hflat b) (e0.symm σ)) at hd
    rw [e0.apply_symm_apply] at hd
    calc
      e1 (complementSmoothD0 K b p (complementFlatHolonomy K A hA hreg hflat b) (e0.symm σ)) =
          complementOriginalSmoothD0 K A hA hreg σ := hd.symm
      _ = B.val := hσ
      _ = e1 (e1.symm B.val) := (e1.apply_symm_apply B.val).symm

/-- The original fixed flat connection and its recovered representation have
exactly the same genuine native smooth degree-one de Rham quotient. -/
def complementNativeDeRhamReconstruction :
    ComplementNativeDeRhamH1 K b p (complementFlatHolonomy K A hA hreg hflat b) ≃ₗ[ℝ]
      ComplementOriginalNativeDeRhamH1 K A hA hreg :=
  Submodule.Quotient.equiv _ _ (complementClosedReconstruction K A hA hreg hflat b p)
    (complementClosedReconstruction_exact_map K A hA hreg hflat b p)

/-- The existing genuine group-H1 injection now applies to the actual original
smooth flat connection, by the proved native quotient reconstruction. -/
def complementOriginalDeRhamToGroupH1 :
    ComplementOriginalNativeDeRhamH1 K A hA hreg →ₗ[ℝ]
      groupCohomology.H1 (adjointRep (complementFlatHolonomy K A hA hreg hflat b)) :=
  (complementDeRhamToGroupH1 K b p (complementFlatHolonomy K A hA hreg hflat b)).comp
    (complementNativeDeRhamReconstruction K A hA hreg hflat b p).symm.toLinearMap

/-- The constructed original-connection comparison is injective. This alone
makes no H1 surjectivity or singular Hessian-domain assertion. -/
theorem complementOriginalDeRhamToGroupH1_injective :
    Function.Injective (complementOriginalDeRhamToGroupH1 K A hA hreg hflat b p) :=
  (complementDeRhamToGroupH1_injective K b p (complementFlatHolonomy K A hA hreg hflat b)).comp
    (complementNativeDeRhamReconstruction K A hA hreg hflat b p).symm.injective

end KnotHolonomy.Dots.Development.FlatCorrespondence
