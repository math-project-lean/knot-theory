import KnotHolonomy.Geometry.SurfaceRegularSublevelAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

noncomputable section
open Set Function Manifold IsManifold
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304NativeSublevelMaximalRechart
open KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceRegularLevelAtlas SurfaceRegularSublevelAtlas

variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]

/-- The complete scalar-normal donor rechart belongs to the unchanged native
regular-sublevel maximal atlas. No orientation or Jacobian sign is asserted. -/
theorem exists_native_sublevel_maximal_rechart_within
    (h : C^∞⟮boundaryModel,S;𝓘(ℝ),ℝ⟯)
    (hBoundary : ∀ q : S, boundaryModel.IsBoundaryPoint q → h q = 1)
    (d : ℝ) (hd : d < 1) (hRegular : ∀ q : S, h q = d → ¬IsCritical h q)
    (q : Sublevel h d) (U : Set S) (hU : U ∈ 𝓝 q.val) :
    letI := nativeSublevelChartedSpace h hBoundary d hd hRegular
    ∃ (χ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
      (η : OpenPartialHomeomorph (Sublevel h d) HalfPlane),
      sublevelToInterior h hBoundary d hd q ∈ χ.source ∧ q ∈ η.source ∧
      IsOpen ((Subtype.val : SurfaceInterior S → S) '' χ.source) ∧
      ((Subtype.val : SurfaceInterior S → S) '' χ.source) ⊆ U ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ χ χ.source ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ χ.symm χ.target ∧
      (∀ p ∈ χ.source, h (p : S) ≤ d ↔ 0 ≤ normalCoordinate (χ p)) ∧
      η.source = (sublevelToInterior h hBoundary d hd) ⁻¹' χ.source ∧
      η.target = boundaryModel ⁻¹' χ.target ∧
      (∀ r ∈ η.source, boundaryModel (η r) = χ (sublevelToInterior h hBoundary d hd r)) ∧
      (∀ y ∈ η.target, sublevelToInterior h hBoundary d hd (η.symm y) =
        χ.symm (boundaryModel y)) ∧
      ContMDiffOn boundaryModel ordinaryModel ∞
        (fun y : HalfPlane => sublevelToInterior h hBoundary d hd (η.symm y)) η.target ∧
      ((h q.val = d ∧ χ (sublevelToInterior h hBoundary d hd q) = 0 ∧
        ∀ p ∈ χ.source, normalCoordinate (χ p) = d-h (p : S)) ∨
       (h q.val < d ∧ χ (sublevelToInterior h hBoundary d hd q) = normalVector ∧
        ∀ p ∈ χ.source, h (p : S) < d ∧ 0 < normalCoordinate (χ p))) ∧
      η ∈ IsManifold.maximalAtlas boundaryModel ∞ (Sublevel h d) := by
  classical
  let _ := nativeSublevelChartedSpace h hBoundary d hd hRegular
  let _ : IsManifold boundaryModel ∞ (Sublevel h d) :=
    native_sublevel_isManifold h hBoundary d hd hRegular
  obtain ⟨χ, η, hχq, hηq, hopen, hsubset, hχ, hχinv, hside,
    hsource, htarget, hforward, hinverse, hinverseSmooth, hcases⟩ :=
    exists_sublevel_rechart_within h hBoundary d hd hRegular q U hU
  have hj : ContMDiff boundaryModel ordinaryModel ∞
      (sublevelToInterior h hBoundary d hd) :=
    native_sublevel_inclusion_contMDiff h hBoundary d hd hRegular
  have hcoord : ContMDiffOn boundaryModel ordinaryModel ∞
      (fun r : Sublevel h d => χ (sublevelToInterior h hBoundary d hd r))
      η.source := by
    apply hχ.comp hj.contMDiffOn
    intro r hr
    rw [hsource] at hr
    exact hr
  have hmodel : ContMDiffOn boundaryModel ordinaryModel ∞
      (fun r : Sublevel h d => boundaryModel (η r)) η.source :=
    hcoord.congr (fun r hr => hforward r hr)
  have hforwardNative : ContMDiffOn boundaryModel boundaryModel ∞ η η.source := by
    have hm : ContMDiffOn boundaryModel boundaryModel ∞
        (fun r : Sublevel h d => boundaryModel.symm (boundaryModel (η r)))
        η.source :=
      (boundaryModel.contMDiffOn_symm (n := ∞)).comp hmodel
        (fun r _ => ⟨η r, rfl⟩)
    exact hm.congr (fun r _ => (boundaryModel.left_inv (η r)).symm)
  let V : TopologicalSpace.Opens HalfPlane := ⟨η.target, η.open_target⟩
  have hrestricted : ContMDiff boundaryModel ordinaryModel ∞
      (fun y : ↥V => sublevelToInterior h hBoundary d hd (η.symm y.val)) :=
    hinverseSmooth.comp_contMDiff contMDiff_subtype_val (fun y => y.property)
  have hrestrictedOriginal : ContMDiff boundaryModel boundaryModel ∞
      (fun y : ↥V => (η.symm y.val).val) :=
    (interior_inclusion_contMDiff (S := S)).comp hrestricted
  have hlift : ContMDiff boundaryModel boundaryModel ∞
      (fun y : ↥V => η.symm y.val) :=
    (native_sublevel_lift_contMDiff_iff_original h hBoundary d hd hRegular
      boundaryModel (fun y : ↥V => η.symm y.val)).2 hrestrictedOriginal
  have hinverseNative : ContMDiffOn boundaryModel boundaryModel ∞ η.symm η.target := by
    intro y hy
    have hlocal : ContMDiffAt boundaryModel boundaryModel ∞
        (fun v : ↥V => η.symm v.val) ⟨y, hy⟩ := hlift.contMDiffAt
    exact ((contMDiffAt_subtype_iff (I := boundaryModel) (I' := boundaryModel)
      (U := V) (f := η.symm) (x := ⟨y, hy⟩)).mp hlocal).contMDiffWithinAt
  refine ⟨χ, η, hχq, hηq, hopen, hsubset, hχ, hχinv, hside,
    hsource, htarget, hforward, hinverse, hinverseSmooth, hcases, ?_⟩
  exact η.mem_maximalAtlas_of_contMDiffOn hforwardNative hinverseNative

end KnotHolonomy.ProofExecution20261021.Task0304NativeSublevelMaximalRechart