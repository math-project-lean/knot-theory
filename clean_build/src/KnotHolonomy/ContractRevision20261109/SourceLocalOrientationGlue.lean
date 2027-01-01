/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license, preserved with the pinned source.
The local orientation descent proof is derived from the precise d2083f0f
Orientation/Pullback.lean declaration, in a new SOURCE namespace.
-/
import KnotHolonomy.ContractRevision20261109.SourceTangentOrientationPullback
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Bundle Filter Module Set
open scoped Manifold Topology
namespace KnotHolonomy.ContractRevision20261109.SourceLocalOrientationGlue
open TauCeti TauCeti.Manifold.Orientation SourceTangentOrientationPullback
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [FiniteDimensional ℝ E]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' 1 M'] [FiniteDimensional ℝ E']
  {ι : Type*} [Fintype ι]
theorem locally_constant_carried_orientation {n : WithTop ℕ∞} [NeZero n]
    {f : M → M'} {a : M} (hf : IsLocalDiffeomorphAt I I' n f a) (o : TauCeti.Manifold.Orientation I M ι)
    (ω : ∀ y, _root_.Orientation ℝ (TangentSpace I' y) ι)
    (hω : ∀ᶠ x in 𝓝 a, ∃ D : TangentSpace I x ≃L[ℝ] TangentSpace I' (f x),
      (D : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) = mfderiv I I' f x ∧
        _root_.Orientation.map ι D.toLinearEquiv (o.orientationAt x) = ω (f x)) :
    ∀ᶠ y in 𝓝 (f a), ∀ hy : y ∈ (trivializationAt E' (TangentSpace I') (f a)).baseSet,
      (trivializationAt E' (TangentSpace I') (f a)).mapOrientation ι hy (ω y) =
        (trivializationAt E' (TangentSpace I') (f a)).mapOrientation ι
          (FiberBundle.mem_baseSet_trivializationAt' (f a)) (ω (f a)) := by
  have hn : n ≠ 0 := NeZero.ne n
  have hn1 : 1 ≤ n := ENat.one_le_iff_ne_zero_withTop.mpr hn
  set g := hf.localInverse
  have hga : g (f a) = a := hf.localInverse_left_inv hf.localInverse_mem_target
  have hg : ContinuousAt g (f a) := hf.continuousAt_localInverse
  have hgt : Tendsto g (𝓝 (f a)) (𝓝 a) := by
    have := hg.tendsto
    rwa [hga] at this
  have hsrc : ∀ᶠ y in 𝓝 (f a), y ∈ g.source :=
    hf.localInverse_open_source.mem_nhds hf.localInverse_mem_source
  -- The derivative of the local inverse `g`, an equivalence at every point of its source; off the
  -- source any equivalence will do, and we use the one at `f a`.
  classical
  let D : ∀ y, TangentSpace I' y ≃L[ℝ] TangentSpace I (g y) := fun y ↦
    if hy : y ∈ g.source then (g.isLocalDiffeomorphAt I' I n hy).mfderivToContinuousLinearEquiv hn
    else hf.localInverse_isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv hn
  have hD : ∀ᶠ y in 𝓝 (f a), (D y : TangentSpace I' y →L[ℝ] TangentSpace I (g y)) =
      mfderiv I' I g y := hsrc.mono fun y hy ↦ by simp [D, hy]
  have hι : Fintype.card ι = finrank ℝ E' :=
    o.card_eq.trans (hf.mfderivToContinuousLinearEquiv hn).toLinearEquiv.finrank_eq
  -- Read back along `g`, the tangent orientations of `o` are locally constant near `f a`.
  have hloc := o.toVectorBundleOrientation.eventually_mapOrientation_eq o.card_eq
    (trivializationAt E (TangentSpace I) (g (f a)))
    (FiberBundle.mem_baseSet_trivializationAt' (g (f a)))
  simp only [toVectorBundleOrientation_apply] at hloc
  have hback := eventually_mapOrientation_map_symm_eq (hf.contMDiffAt_localInverse.of_le hn1)
    D hD hι (fun y ↦ o.orientationAt (g y)) (hg.tendsto.eventually hloc)
  -- Near `f a`, reading `o` back along `g` gives `ω`, since `D y` inverts the derivative of `f`.
  have hkey : ∀ᶠ y in 𝓝 (f a), _root_.Orientation.map ι (D y).symm.toLinearEquiv
      (o.orientationAt (g y)) = ω y := by
    filter_upwards [hsrc, hD, hgt.eventually hω, hgt.eventually ((contMDiffAt_iff_contMDiffAt_nhds
      (by simp)).1 (hf.contMDiffAt.of_le hn1))] with y hy hDy ⟨D₀, hD₀, hmap⟩ hfy
    have hfg : f (g y) = y := hf.localInverse_right_inv hy
    have hfd : MDifferentiableAt I I' f (g y) := hfy.mdifferentiableAt one_ne_zero
    have hgd : MDifferentiableAt I' I g y :=
      (g.isLocalDiffeomorphAt I' I n hy).mdifferentiableAt hn
    have hcomp : (mfderiv I I' f (g y)).comp (mfderiv I' I g y) = ContinuousLinearMap.id ℝ _ := by
      rw [← mfderiv_comp y hfd hgd, (Filter.eventuallyEq_of_mem
        (hf.localInverse_open_source.mem_nhds hy) hf.localInverse_eqOn_right).mfderiv_eq,
        mfderiv_id]
      -- `EventuallyEq.mfderiv_eq` composes with `tangentSpaceCast`, the identification of the
      -- tangent spaces at `y` and `f (g y)`, which is the identity map.
      rfl
    have hinv : (D y).symm.toLinearEquiv = D₀.toLinearEquiv := by
      ext v
      obtain ⟨w, rfl⟩ := (D y).surjective v
      have := congrArg (fun L ↦ L w) hcomp
      simp only [ContinuousLinearMap.comp_apply] at this
      have h : (D₀ : TangentSpace I (g y) →L[ℝ] TangentSpace I' (f (g y)))
          ((D y : TangentSpace I' y →L[ℝ] TangentSpace I (g y)) w) = w := by
        rw [hD₀, hDy]
        exact this
      exact ((D y).symm_apply_apply w).trans h.symm
    have hωy : ω (f (g y)) = ω y := by rw [hfg]
    exact (congrArg (fun L ↦ _root_.Orientation.map ι L (o.orientationAt (g y))) hinv).trans
      (hmap.trans hωy)
  filter_upwards [hback, hkey] with y hby hky hy
  rw [← hky, hby hy, hkey.self_of_nhds]

#print axioms locally_constant_carried_orientation
end KnotHolonomy.ContractRevision20261109.SourceLocalOrientationGlue
