import P037MetricNative
import P015FixedMetricSmooth
import P015ProductTensorContinuity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037MetricGluing

variable {M E EM HM : Type*}
  [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM] [ChartedSpace HM M]
  (I : ModelWithCorners ℝ EM HM) [IsManifold I ∞ M]

/-- Smoothness in every actual partial diffeomorphic chart follows from
smoothness of the original quadratic tensor on its tangent bundle. -/
theorem chartTensor_smooth_of_quadratic
    (g : M → EM →L[ℝ] EM →L[ℝ] ℝ)
    (symmetric : ∀ p v w, g p v w = g p w v)
    (quadratic : ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M => g z.proj z.snd z.snd))
    (f : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) :
    ContDiffOn ℝ ∞ (chartTensor I g f) f.target := by
  have hquad (v : E) : ContDiffOn ℝ ∞ (fun z => chartTensor I g f z v v) f.target := by
    have hsec : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E).tangent ∞
        (fun z : E => (⟨z,v⟩ : TangentBundle 𝓘(ℝ,E) E)) f.target :=
      contMDiffOn_vectorSpace_iff_contDiffOn.mpr contDiffOn_const
    have hmap := f.contMDiffOn_invFun.contMDiffOn_tangentMapWithin
      (m := ∞) (by simp) f.open_target.uniqueMDiffOn
    have h := quadratic.comp_contMDiffOn (hmap.comp hsec (fun _ hz => hz))
    apply h.contDiffOn.congr
    intro z hz
    symm
    change g (f.symm z) (mfderivWithin 𝓘(ℝ,E) I f.symm f.target z v)
      (mfderivWithin 𝓘(ℝ,E) I f.symm f.target z v) = _
    rw [mfderivWithin_of_isOpen f.open_target hz]
    rfl
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  have h := (((hquad (v+w)).sub (hquad v)).sub (hquad w)).div_const (2 : ℝ)
  apply h.congr
  intro z _
  simp only [map_add, ContinuousLinearMap.add_apply]
  rw [chartTensor_symmetric I g symmetric f z w v]
  ring

open Geometry.GG41Original Geometry.GG41Product

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace BoundaryCoord Y]
  [IsManifold 𝓘(ℝ,BoundaryCoord) ∞ Y]

/-- The actual boundary tensor times the literal real-time metric is smooth
on the complete native tangent bundle, including the whole original boundary. -/
theorem rawProductTensor_quadratic_smooth (T : TopologicalSpace.Opens ℝ)
    (g : Y → BoundaryCoord →L[ℝ] BoundaryCoord →L[ℝ] ℝ)
    (hg : ContMDiff 𝓘(ℝ,BoundaryCoord).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle 𝓘(ℝ,BoundaryCoord) Y => g z.proj z.snd z.snd)) :
    ContMDiff (𝓘(ℝ,BoundaryCoord).prod 𝓘(ℝ,ℝ)).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓘(ℝ,BoundaryCoord).prod 𝓘(ℝ,ℝ)) (Y × T) =>
        productForm (g z.proj.1) z.snd z.snd) := by
  let J := 𝓘(ℝ,BoundaryCoord).prod 𝓘(ℝ,ℝ)
  have hfst : ContMDiff J 𝓘(ℝ,BoundaryCoord) ∞ (Prod.fst : Y×T → Y) := contMDiff_fst
  have hs : ContMDiff J.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle J (Y×T) => g z.proj.1 z.snd.1 z.snd.1) := by
    have h := hg.comp (hfst.contMDiff_tangentMap (m := ∞) (by simp))
    convert h using 1
    funext z
    change g z.proj.1 z.snd.1 z.snd.1 =
      g z.proj.1 (mfderiv (𝓘(ℝ,BoundaryCoord).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,BoundaryCoord) Prod.fst z.proj z.snd)
        (mfderiv (𝓘(ℝ,BoundaryCoord).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,BoundaryCoord) Prod.fst z.proj z.snd)
    rw [mfderiv_fst]
    rfl
  let time : Y×T → ℝ := fun p => p.2.val
  have htime : ContMDiff J 𝓘(ℝ,ℝ) ∞ time := contMDiff_subtype_val.comp contMDiff_snd
  have hD (p : Y×T) : mfderiv J 𝓘(ℝ,ℝ) time p = ContinuousLinearMap.snd ℝ BoundaryCoord ℝ := by
    have h := mfderiv_comp p
      (((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := T) (n := ∞)) p.2).mdifferentiableAt (by simp))
      (((contMDiff_snd (I := 𝓘(ℝ,BoundaryCoord)) (J := 𝓘(ℝ,ℝ)) (n := ∞)) p).mdifferentiableAt (by simp))
    rw [GC01.openSubtype_mfderiv_identity,mfderiv_snd] at h
    exact h
  have ht : ContMDiff J.tangent 𝓘(ℝ,ℝ) ∞ (fun z : TangentBundle J (Y×T) => z.snd.2) := by
    have h := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ) (n := ∞)).comp
      (htime.contMDiff_tangentMap (m := ∞) (by simp))
    convert h using 1
    funext z
    change z.snd.2 = mfderiv J 𝓘(ℝ,ℝ) time z.proj z.snd
    rw [hD]
    rfl
  exact hs.add (ht.mul ht)

#print axioms chartTensor_smooth_of_quadratic
#print axioms rawProductTensor_quadratic_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037MetricGluing
