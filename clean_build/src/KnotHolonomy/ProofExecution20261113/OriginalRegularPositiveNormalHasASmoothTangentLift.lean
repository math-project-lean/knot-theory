import KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Topology Bundle ContinuousLinearMap
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
open KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform
open private regular_differential_bijective actual_blowdown_value from KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform

namespace KnotHolonomy.ProofExecution20261113.OriginalRegularPositiveNormalHasASmoothTangentLift

universe u

private theorem lift_smooth {M P : Type} [TopologicalSpace M] [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
    [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) ∞ P]
    (f : M → E4) (g : P → M) (W : P → E4) (x : P)
    (hf : ContMDiff (𝓡∂ 4) 𝓘(ℝ,E4) ∞ f)
    (hg : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ g)
    (hw : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,E4) ∞ W x)
    (hi : Bijective (mvfderiv (𝓡∂ 4) f (g x))) :
    let D := mfderiv (𝓡∂ 4) 𝓘(ℝ,E4) f
    let v := fun p => (D (g p)).inverse ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (g p))).symm (W p))
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 4).tangent ∞
      (fun p => (⟨g p,v p⟩ : TangentBundle (𝓡∂ 4) M)) x ∧
      mvfderiv (𝓡∂ 4) f (g x) (v x) = W x := by
  intro D v
  have hbij : Bijective (D (g x)) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (g x))).symm.bijective.comp hi
  have hinv : (D (g x)).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (D (g x)).toLinearMap hbij).toContinuousLinearEquiv,rfl⟩
  constructor
  · let w := fun p => (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (g p))).symm (W p)
    have hw' : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,E4).tangent ∞
        (fun p => (⟨f (g p),w p⟩ : TangentBundle 𝓘(ℝ,E4) E4)) x := by
      refine Bundle.contMDiffAt_totalSpace.mpr ⟨(hf.comp hg) x,?_⟩
      simpa only [trivializationAt_model_space_apply] using! hw
    let C := fun y => inCoordinates E4 (TangentSpace (𝓡∂ 4) (M := M))
      E4 (TangentSpace 𝓘(ℝ,E4) (M := E4)) (g x) y (f (g x)) (f y) (D y)
    have hc : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,E4 →L[ℝ] E4) ∞ C (g x) :=
      (hf (g x)).mfderiv_const (by simp)
    have hc' : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,E4 →L[ℝ] E4) ∞
        (ContinuousLinearMap.inverse ∘ C) (g x) := by
      refine ContMDiffAt.comp _ (ContDiffAt.contMDiffAt (IsInvertible.contDiffAt_map_inverse ?_)) hc
      unfold C
      rw [inCoordinates_eq (FiberBundle.mem_baseSet_trivializationAt' (g x))
        (FiberBundle.mem_baseSet_trivializationAt' (f (g x)))]
      exact isInvertible_equiv.comp (hinv.comp isInvertible_equiv)
    have hD : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,E4 →L[ℝ] E4) ∞
        (fun y => inCoordinates E4 (TangentSpace 𝓘(ℝ,E4) (M := E4))
          E4 (TangentSpace (𝓡∂ 4) (M := M)) (f (g x)) (f y) (g x) y (D y).inverse) (g x) := by
      apply hc'.congr_of_eventuallyEq
      have A := (trivializationAt E4 (TangentSpace (𝓡∂ 4)) (g x)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (g x))
      have B := (hf (g x)).continuousAt.preimage_mem_nhds
        ((trivializationAt E4 (TangentSpace 𝓘(ℝ,E4)) (f (g x))).open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt' (f (g x))))
      filter_upwards [A,B] with y hy hz
      simp only [Function.comp_apply,C]
      rw [inCoordinates_eq hz hy, inCoordinates_eq hy hz]
      simp only [inverse_equiv_comp,inverse_comp_equiv,ContinuousLinearEquiv.symm_symm]
      rfl
    exact ContMDiffAt.clm_apply_of_inCoordinates
      (ϕ := fun p => (D (g p)).inverse) (v := w) (b₁ := f ∘ g) (b₂ := g)
      (hD.comp x (hg x)) hw' (hg x)
  · unfold mvfderiv
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (g x))) (D (g x) (v x)) = W x
    unfold v
    rw [hinv.self_apply_inverse,ContinuousLinearEquiv.apply_symm_apply]

private theorem regular_lift {M P : Type} [TopologicalSpace M] [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
    [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) ∞ P]
    (f : M → E4) (g : P → M) (W : P → E4) (U : Set P)
    (hf : ContMDiff (𝓡∂ 4) 𝓘(ℝ,E4) ∞ f)
    (hg : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ g)
    (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ,E4) ∞ W)
    (hi : ∀ x ∈ U, Bijective (mvfderiv (𝓡∂ 4) f (g x))) :
    ∃ v : ∀ p, TangentSpace (𝓡∂ 4) (g p),
      ContMDiffOn (𝓡∂ 2) (𝓡∂ 4).tangent ∞
        (fun p => (⟨g p,v p⟩ : TangentBundle (𝓡∂ 4) M)) U ∧
      (∀ p, p ∉ U → v p = 0) ∧ ∀ p ∈ U, mvfderiv (𝓡∂ 4) f (g p) (v p) = W p := by
  classical
  let w := fun p => (mfderiv (𝓡∂ 4) 𝓘(ℝ,E4) f (g p)).inverse
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (g p))).symm (W p))
  let v := fun p => if p ∈ U then w p else 0
  refine ⟨v,?_,fun p hp => ite_eq_right hp,?_⟩
  · have hs : ContMDiffOn (𝓡∂ 2) (𝓡∂ 4).tangent ∞
        (fun p => (⟨g p,w p⟩ : TangentBundle (𝓡∂ 4) M)) U :=
      fun p hp => (lift_smooth f g W p hf hg (hw p) (hi p hp)).1.contMDiffWithinAt
    exact hs.congr fun p hp => by simp only [v,ite_eq_left hp]
  · intro p hp
    rw [show v p = w p from ite_eq_left hp]
    exact (lift_smooth f g W p hf hg (hw p) (hi p hp)).2

theorem the_actual_regular_positive_normal_has_a_smooth_tangent_lift :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let U := {p : PuncturedSource d | d.map (p : E2) ∉ doubleImages d.map}
    IsOpen U ∧ ∃ v : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 4) (globalProperTransform d p),
      ContMDiffOn (𝓡∂ 2) (𝓡∂ 4).tangent ∞ (fun p =>
        (⟨globalProperTransform d p, v p⟩ : TangentBundle (𝓡∂ 4) (GlobalBlowup d))) U ∧
      (∀ p, p ∉ U → v p = 0) ∧
      ∀ (p : PuncturedSource d) (hp : d.map (p : E2) ∉ doubleImages d.map),
        blowdownDifferential d p (v p) = positiveVector d p ∧
        (properTangentImage d p).mkQ (v p) = actualPositiveNormal d p hp ∧
        actualPositiveNormal d p hp ≠ 0 := by
  intro K d U
  have hopen : IsOpen U :=
    d.finiteDoubleImages.isClosed.isOpen_compl.preimage
      (d.smooth.continuous.comp (continuous_subtype_val : Continuous (Subtype.val : PuncturedSource d → E2)))
  have hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ,E4) ∞ (positiveVector d) := by
    intro p
    let H := original_immersed_disk_has_its_actual_positive_radial_normal_frame d
    let F := Classical.choose H
    have hF : ContDiffAt ℝ ∞ F (p : E2) :=
      ((Classical.choose_spec (Classical.choose_spec H)) (p : E2) p.property.1).1
    have hW : ContDiffAt ℝ ∞ (fun y => F y (basis2 0)) (p : E2) :=
      hF.clm_apply contDiffAt_const
    exact hW.contMDiffAt.comp p (puncturedSource_inclusion_smooth d p)
  have hi : ∀ p ∈ U, Bijective (blowdownDifferential d p) := by
    intro p hp
    apply regular_differential_bijective
    rw [actual_blowdown_value]
    exact hp
  obtain ⟨v,hv,hz,hd⟩ := regular_lift (globalBlowdown d) (globalProperTransform d)
    (positiveVector d) U (globalBlowdown_smooth d) (globalProperTransform_smooth d) hw hi
  refine ⟨hopen,v,hv,hz,?_⟩
  intro p hp
  obtain ⟨hQ,hN,hn⟩ :=
    the_regular_normal_blowdown_reads_the_original_differential_and_positive_vector d p hp
  have h : blowdownDifferential d p (v p) = positiveVector d p := hd p hp
  refine ⟨h,?_,hn⟩
  apply (normalBlowdown d p hp).injective
  rw [hQ,hN,h]

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let U := {p : PuncturedSource d | d.map (p : E2) ∉ doubleImages d.map}
    IsOpen U ∧ ∃ v : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 4) (globalProperTransform d p),
      ContMDiffOn (𝓡∂ 2) (𝓡∂ 4).tangent ∞ (fun p =>
        (⟨globalProperTransform d p, v p⟩ : TangentBundle (𝓡∂ 4) (GlobalBlowup d))) U ∧
      (∀ p, p ∉ U → v p = 0) ∧
      ∀ (p : PuncturedSource d) (hp : d.map (p : E2) ∉ doubleImages d.map),
        blowdownDifferential d p (v p) = positiveVector d p ∧
        (properTangentImage d p).mkQ (v p) = actualPositiveNormal d p hp ∧
        actualPositiveNormal d p hp ≠ 0 := the_actual_regular_positive_normal_has_a_smooth_tangent_lift

end KnotHolonomy.ProofExecution20261113.OriginalRegularPositiveNormalHasASmoothTangentLift
