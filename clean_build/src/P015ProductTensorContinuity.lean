import P015OutgoingBoundaryTransport
import P015ProductCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open GG41Product

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace BoundaryCoord Y]
  [IsManifold (modelWithCornersSelf ℝ BoundaryCoord) ∞ Y]
  (T : TopologicalSpace.Opens ℝ)

/-- The literal raw-clock product tensor is continuous as an intrinsic
quadratic function on the entire tangent bundle. -/
theorem rawProductTensor_quadratic_continuous
    (g : Y → BoundaryCoord →L[ℝ] BoundaryCoord →L[ℝ] ℝ)
    (hg : Continuous (fun z : TangentBundle (modelWithCornersSelf ℝ BoundaryCoord) Y =>
      g z.proj z.snd z.snd)) :
    Continuous (fun z : TangentBundle
        ((modelWithCornersSelf ℝ BoundaryCoord).prod (modelWithCornersSelf ℝ ℝ)) (Y × T) =>
      productForm (g z.proj.1) z.snd z.snd) := by
  let I := (modelWithCornersSelf ℝ BoundaryCoord).prod (modelWithCornersSelf ℝ ℝ)
  have hfst : ContMDiff I (modelWithCornersSelf ℝ BoundaryCoord) ∞ (Prod.fst : Y×T → Y) := contMDiff_fst
  have hs : Continuous (fun z : TangentBundle I (Y×T) =>
      g z.proj.1 z.snd.1 z.snd.1) := by
    have h := hg.comp (hfst.contMDiff_tangentMap (m := ∞) (by simp)).continuous
    change Continuous (fun z : TangentBundle I (Y×T) =>
      g z.proj.1 (mfderiv I (modelWithCornersSelf ℝ BoundaryCoord) Prod.fst z.proj z.snd)
        (mfderiv I (modelWithCornersSelf ℝ BoundaryCoord) Prod.fst z.proj z.snd)) at h
    have he : (fun z : TangentBundle I (Y×T) =>
      g z.proj.1 (mfderiv I (modelWithCornersSelf ℝ BoundaryCoord) Prod.fst z.proj z.snd)
        (mfderiv I (modelWithCornersSelf ℝ BoundaryCoord) Prod.fst z.proj z.snd)) =
        (fun z => g z.proj.1 z.snd.1 z.snd.1) := by
      funext z
      rw [mfderiv_fst]
      rfl
    exact he ▸ h
  let time : Y×T → ℝ := fun p => p.2.val
  have htime : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ time :=
    contMDiff_subtype_val.comp contMDiff_snd
  have hD (p : Y×T) : mfderiv I (modelWithCornersSelf ℝ ℝ) time p =
      ContinuousLinearMap.snd ℝ BoundaryCoord ℝ := by
    have h' := mfderiv_comp p
      (((contMDiff_subtype_val (I := modelWithCornersSelf ℝ ℝ) (U := T) (n := ∞)) p.2).mdifferentiableAt (by simp))
      (((contMDiff_snd (I := modelWithCornersSelf ℝ BoundaryCoord)
        (J := modelWithCornersSelf ℝ ℝ) (n := ∞)) p).mdifferentiableAt (by simp))
    rw [GC01.openSubtype_mfderiv_identity,mfderiv_snd] at h'
    ext u
    exact congrArg (fun L => L u) h'
  have ht : Continuous (fun z : TangentBundle I (Y×T) => z.snd.2) := by
    have h := (tangentBundleModelSpaceHomeomorph (modelWithCornersSelf ℝ ℝ)).continuous.snd.comp
      (htime.contMDiff_tangentMap (m := ∞) (by simp)).continuous
    have he : (fun z : TangentBundle I (Y×T) =>
        (tangentBundleModelSpaceHomeomorph (modelWithCornersSelf ℝ ℝ)
          (tangentMap I (modelWithCornersSelf ℝ ℝ) time z)).2) = (fun z => z.snd.2) := by
      funext z
      change mfderiv I (modelWithCornersSelf ℝ ℝ) time z.proj z.snd = z.snd.2
      rw [hD]
      rfl
    exact he ▸ h
  exact hs.add (ht.mul ht)

#print axioms rawProductTensor_quadratic_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
