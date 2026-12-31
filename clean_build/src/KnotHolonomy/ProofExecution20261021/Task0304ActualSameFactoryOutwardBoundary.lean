import KnotHolonomy.ProofExecution20261021.Task0304ActualRecoveredFactoryPositiveAtlas
import Batteries.Tactic.OpenPrivate
import KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPageBoundaryAtlas
import KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPageCoorientation
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! M660 source-only draft. Same recovered page/component, literal OpensCS,
actual one-sided tangent velocity and fixed arbitrary-e boundary frame sign.
No Lean/native execution has been performed. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
universe u
open Set Function Filter Module
open scoped Manifold ContDiff Topology RealInnerProductSpace
open KnotHolonomy.Unknotting.SphereChart (E4)
open KnotHolonomy.Geometry.SurfaceLocalGeometry (Plane)
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes

open KnotHolonomy.Unknotting
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open private actual_positive_page_collar
  from KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPageBoundaryAtlas
open private M510PositiveRotatedNormalBasis.samePositiveRotatedNormalBasis_at_all_points
  from KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPageCoorientation

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSameFactoryOutwardBoundary

private def radiusCap (sigma r : ℝ) : ℝ := min (sigma / 2) (max 0 r)

private theorem radiusCap_bounds {sigma : ℝ} (hsigma : 0 < sigma) (r : ℝ) :
    0 ≤ radiusCap sigma r ∧ radiusCap sigma r < sigma := by
  constructor
  · exact le_min (le_of_lt (half_pos hsigma)) (le_max_left 0 r)
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

private theorem radiusCap_zero {sigma : ℝ} (hsigma : 0 < sigma) :
    radiusCap sigma 0 = 0 := by
  dsimp [radiusCap]
  rw [max_self,min_eq_right (le_of_lt (half_pos hsigma))]

private theorem radiusCap_eq {sigma r : ℝ} (hr : 0 ≤ r) (hrhalf : r < sigma / 2) :
    radiusCap sigma r = r := by
  dsimp [radiusCap]
  rw [max_eq_right hr,min_eq_right hrhalf.le]

private theorem continuous_radiusCap (sigma : ℝ) : Continuous (radiusCap sigma) :=
  continuous_const.min (continuous_const.max continuous_id)

/-- A fixed-base collar interval stays in the component of its boundary point.
No compactness, metric or nonempty hypothesis is added. -/
private theorem positive_collar_mem_component
    {X W : Type u} [TopologicalSpace X] [TopologicalSpace W]
    (sigma : ℝ) (hsigma : 0 < sigma)
    (collar : X × {r : ℝ // 0 ≤ r ∧ r < sigma} → W)
    (hcollar : Continuous collar) (b : X → W)
    (hzero : ∀ p : X, collar (p,⟨0,⟨le_refl 0,hsigma⟩⟩) = b p)
    (C0 : Set W) (hcomponent : ∀ p : X, C0 = connectedComponent (b p))
    (p : X) (r : {r : ℝ // 0 ≤ r ∧ r < sigma}) :
    collar (p,r) ∈ C0 := by
  let gamma : ↥(Set.Icc (0 : ℝ) r.val) → W := fun t =>
    collar (p,⟨t.val,⟨t.property.1,t.property.2.trans_lt r.property.2⟩⟩)
  have hgamma : Continuous gamma :=
    hcollar.comp (continuous_const.prodMk
      (continuous_subtype_val.subtype_mk
        (fun t => ⟨t.property.1,t.property.2.trans_lt r.property.2⟩)))
  letI : PreconnectedSpace ↥(Set.Icc (0 : ℝ) r.val) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hconn : IsPreconnected (Set.range gamma) := isPreconnected_range hgamma
  have hb : b p ∈ Set.range gamma := by
    refine ⟨⟨0,⟨le_refl 0,r.property.1⟩⟩,?_⟩
    exact hzero p
  have hr : collar (p,r) ∈ Set.range gamma := by
    exact ⟨⟨r.val,⟨r.property.1,le_refl r.val⟩⟩,rfl⟩
  rw [hcomponent p]
  exact hconn.subset_connectedComponent hb hr

private def actualCappedCollar
    {X W : Type u} [TopologicalSpace X] [TopologicalSpace W]
    (sigma : ℝ) (hsigma : 0 < sigma)
    (collar : X × {r : ℝ // 0 ≤ r ∧ r < sigma} → W)
    (hcollar : Continuous collar) (b : X → W)
    (hzero : ∀ p : X, collar (p,⟨0,⟨le_refl 0,hsigma⟩⟩) = b p)
    (C0 : Set W) (hcomponent : ∀ p : X, C0 = connectedComponent (b p)) :
    X × ℝ → ↥C0 := fun pr =>
  ⟨collar (pr.1,⟨radiusCap sigma pr.2,radiusCap_bounds hsigma pr.2⟩),
    positive_collar_mem_component sigma hsigma collar hcollar b hzero C0 hcomponent
      pr.1 ⟨radiusCap sigma pr.2,radiusCap_bounds hsigma pr.2⟩⟩

private theorem actualCappedCollar_continuous
    {X W : Type u} [TopologicalSpace X] [TopologicalSpace W]
    (sigma : ℝ) (hsigma : 0 < sigma)
    (collar : X × {r : ℝ // 0 ≤ r ∧ r < sigma} → W)
    (hcollar : Continuous collar) (b : X → W)
    (hzero : ∀ p : X, collar (p,⟨0,⟨le_refl 0,hsigma⟩⟩) = b p)
    (C0 : Set W) (hcomponent : ∀ p : X, C0 = connectedComponent (b p)) :
    Continuous (actualCappedCollar sigma hsigma collar hcollar b hzero C0 hcomponent) := by
  have hcap : Continuous (fun pr : X × ℝ =>
      (⟨radiusCap sigma pr.2,radiusCap_bounds hsigma pr.2⟩ :
        {r : ℝ // 0 ≤ r ∧ r < sigma})) :=
    ((continuous_radiusCap sigma).comp continuous_snd).subtype_mk _
  exact (hcollar.comp (continuous_fst.prodMk hcap)).subtype_mk _


namespace KnotTheoryM660RadialLinearAlgebra

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The two tail coordinates, as an actual linear end-target in E2. -/
private def tail3 : E3 →ₗ[ℝ] E2 where
  toFun x := WithLp.toLp 2 (fun i : Fin 2 => x i.succ)
  map_add' x y := by
    apply PiLp.ext
    intro i
    rfl
  map_smul' r x := by
    apply PiLp.ext
    intro i
    rfl

/-- Head and tail determine an actual three-dimensional Euclidean vector. -/
private theorem e3_eq_of_head_tail {x y : E3}
    (h0 : x 0 = y 0) (ht : tail3 x = tail3 y) : x = y := by
  apply PiLp.ext
  intro i
  refine Fin.cases h0 (fun j => ?_) i
  have hj := congrArg (fun z : E2 => z j) ht
  change x j.succ = y j.succ at hj
  exact hj

/--
An injective two-dimensional tangent plane whose first coordinate vanishes
contains every E3 vector whose first coordinate vanishes.

The needed range inclusion is proved here, rather than supplied as a premise.
-/
private theorem exists_preimage_of_head_eq_zero
    (T : E2 →L[ℝ] E3) (hT : Function.Injective T)
    (hT0 : ∀ a : E2, (T a) 0 = 0)
    (x : E3) (hx : x 0 = 0) : ∃ a : E2, T a = x := by
  let A : E2 →ₗ[ℝ] E2 := tail3.comp T.toLinearMap
  have hA : Function.Injective A := by
    intro a b hab
    apply hT
    apply e3_eq_of_head_tail
    · rw [hT0 a, hT0 b]
    · exact hab
  have hsurj : Function.Surjective A :=
    LinearMap.surjective_of_injective hA
  obtain ⟨a, ha⟩ := hsurj (tail3 x)
  refine ⟨a, ?_⟩
  apply e3_eq_of_head_tail
  · rw [hT0 a, hx]
  · exact ha

/--
If L maps v to a nonzero vector orthogonal to L applied to the tangent plane,
then a nonnegative first coordinate of v is strictly positive.

No injectivity of L, range/kernel equality, orientation premise, or supplied
positive-radial conclusion is used.
-/
private theorem radial_head_pos
    (T : E2 →L[ℝ] E3) (hT : Function.Injective T)
    (hT0 : ∀ a : E2, (T a) 0 = 0)
    (L : E3 →L[ℝ] E4)
    (ν : E4) (hν : ν ≠ 0)
    (horth : ∀ a : E2, inner ℝ ν (L (T a)) = 0)
    (v : E3) (hv : L v = ν) (hv0 : 0 ≤ v 0) : 0 < v 0 := by
  have hv0_ne : v 0 ≠ 0 := by
    intro hz
    obtain ⟨a, ha⟩ := exists_preimage_of_head_eq_zero T hT hT0 v hz
    have hself : inner ℝ ν ν = 0 := by
      simpa only [ha, hv] using horth a
    exact hν ((inner_self_eq_zero (𝕜 := ℝ)).mp hself)
  exact lt_of_le_of_ne hv0 (Ne.symm hv0_ne)

end KnotTheoryM660RadialLinearAlgebra

private theorem m660_smoothWithin_from_actual_ambient_recovery
    {W : Type u}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
    (incl : W → E4) (F : ℝ → W)
    (hF : ContinuousWithinAt F (Set.Ici 0) 0)
    (g : ℝ → E4) (hg : ContDiffAt ℝ ∞ g 0)
    (h0 : incl (F 0) = g 0)
    (hPhysical : (incl ∘ F) =ᶠ[𝓝[Set.Ici 0] 0] g)
    (Rambient : E4 → EuclideanSpace ℝ (Fin 3))
    (hR : ContDiffAt ℝ ∞ Rambient (incl (F 0)))
    (hRecovery : (fun q : W => Rambient (incl q)) =ᶠ[𝓝 (F 0)]
      extChartAt (𝓡∂ 3) (F 0)) :
    ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡∂ 3) ∞ F (Set.Ici 0) 0 := by
  have hRg : ContDiffAt ℝ ∞ Rambient (g 0) := by
    rw [← h0]
    exact hR
  have hPull := (Filter.EventuallyEq.comp_tendsto hRecovery
    (hF : Tendsto F (𝓝[Set.Ici 0] 0) (𝓝 (F 0)))).symm
  change (extChartAt (𝓡∂ 3) (F 0) ∘ F) =ᶠ[𝓝[Set.Ici 0] 0]
    (Rambient ∘ (incl ∘ F)) at hPull
  have hPhysR : (Rambient ∘ (incl ∘ F)) =ᶠ[𝓝[Set.Ici 0] 0]
      (Rambient ∘ g) := by
    filter_upwards [hPhysical] with t ht
    exact congrArg Rambient ht
  have hgM : ContMDiffWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E4) ∞ g (Set.Ici 0) 0 :=
    hg.contMDiffAt.contMDiffWithinAt
  have hChart : ContMDiffWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (extChartAt (𝓡∂ 3) (F 0) ∘ F) (Set.Ici 0) 0 :=
    (hRg.comp_contMDiffWithinAt hgM).congr_of_eventuallyEq_of_mem
      (hPull.trans hPhysR) (by simp)
  exact (contMDiffWithinAt_iff_target
    (I := 𝓘(ℝ,ℝ)) (I' := (𝓡∂ 3))).2 ⟨hF, hChart⟩

private theorem m660_smoothWithin_lift_to_open
    {W : Type u}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
    (U : TopologicalSpace.Opens W) (F : ℝ → U)
    (hF : ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡∂ 3) ∞
      (Subtype.val ∘ F) (Set.Ici 0) 0) :
    ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡∂ 3) ∞ F (Set.Ici 0) 0 :=
  (ContMDiffWithinAt.subtypeVal_comp_iff
    (I := 𝓘(ℝ,ℝ)) (I' := (𝓡∂ 3)) U F (Set.Ici 0) 0).1 hF

private theorem m660_physical_derivative_of_smooth_curve
    {W : Type u}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
    (incl : W → E4) (hIncl : ContMDiff (𝓡∂ 3) 𝓘(ℝ,E4) ∞ incl)
    (F : ℝ → W)
    (hFm : ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡∂ 3) ∞ F (Set.Ici 0) 0)
    (i0 nu : E4) (h0 : incl (F 0) = i0)
    (hPhysical : (incl ∘ F) =ᶠ[𝓝[Set.Ici 0] 0] (fun t : ℝ => i0 + t • nu)) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (incl (F 0))
      ((mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl (F 0))
        ((mfderivWithin 𝓘(ℝ,ℝ) (𝓡∂ 3) F (Set.Ici 0) 0)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1))) = nu := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ,ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ) :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).uniqueMDiffWithinAt
  let L : ℝ →L[ℝ] E4 := ContinuousLinearMap.toSpanSingleton ℝ nu
  have hDL : HasFDerivAt (fun t : ℝ => i0 + t • nu) L 0 := by
    change HasFDerivAt (fun t : ℝ => i0 + L t) L 0
    exact L.hasFDerivAt.const_add i0
  have hDphysical : HasFDerivWithinAt (incl ∘ F) L (Set.Ici 0) 0 :=
    hDL.hasFDerivWithinAt.congr_of_eventuallyEq hPhysical (by simpa using h0)
  have hMphysical : HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E4)
      (incl ∘ F) (Set.Ici 0) 0 L := hDphysical.hasMFDerivWithinAt
  have hD : mfderivWithin 𝓘(ℝ,ℝ) 𝓘(ℝ,E4) (incl ∘ F) (Set.Ici 0) 0 = L :=
    hMphysical.mfderivWithin hu
  have hChain := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ,ℝ))
    (I' := (𝓡∂ 3)) (I'' := 𝓘(ℝ,E4)) (0 : ℝ)
    (hIncl.mdifferentiableAt (by simp)) (hFm.mdifferentiableWithinAt (by simp)) hu
  rw [← ContinuousLinearMap.comp_apply, ← hChain, hD]
  change (1 : ℝ) • nu = nu
  exact one_smul ℝ nu

private theorem m660_within_deriv_nonneg_of_eventually_nonneg
    (f : ℝ → ℝ) (d : ℝ)
    (hd : HasDerivWithinAt f d (Set.Ici 0) 0)
    (hzero : f 0 = 0)
    (hNonneg : ∀ᶠ r in 𝓝[Set.Ici 0] 0, 0 ≤ f r) :
    0 ≤ d := by
  have hlim : Tendsto (slope f 0) (𝓝[Set.Ioi 0] 0) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope'
      (by simp : (0 : ℝ) ∉ Set.Ioi 0)).1 hd.Ioi_of_Ici
  have hfn : ∀ᶠ r in 𝓝[Set.Ioi 0] 0, 0 ≤ f r :=
    hNonneg.filter_mono (nhdsWithin_mono (0 : ℝ) Set.Ioi_subset_Ici_self)
  apply ge_of_tendsto hlim
  filter_upwards [hfn, self_mem_nhdsWithin] with r hr hrpos
  rw [slope_def_field, hzero, sub_zero, sub_zero]
  exact div_nonneg hr (le_of_lt hrpos)

private theorem m660_chart_radial_velocity_nonneg
    {W : Type u}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
    (F : ℝ → W)
    (hF : ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡∂ 3) ∞ F (Set.Ici 0) 0)
    (Fc : W → EuclideanSpace ℝ (Fin 3))
    (hFc : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ Fc (F 0))
    (hzero : (Fc (F 0)) 0 = 0)
    (hNonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ (Fc (F r)) 0) :
    let v := (mfderivWithin 𝓘(ℝ,ℝ) (𝓡∂ 3) F (Set.Ici 0) 0)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)
    let D := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Fc (F 0))).toContinuousLinearMap.comp
      (mfderiv (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) Fc (F 0))
    0 ≤ (D v) 0 := by
  let v := (mfderivWithin 𝓘(ℝ,ℝ) (𝓡∂ 3) F (Set.Ici 0) 0)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)
  let D := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Fc (F 0))).toContinuousLinearMap.comp
    (mfderiv (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) Fc (F 0))
  change 0 ≤ (D v) 0
  have hu : UniqueMDiffWithinAt 𝓘(ℝ,ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ) :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).uniqueMDiffWithinAt
  have hChain := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ,ℝ))
    (I' := (𝓡∂ 3)) (I'' := 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))) (0 : ℝ)
    (hFc.mdifferentiableAt (by simp)) (hF.mdifferentiableWithinAt (by simp)) hu
  have hVec : D v = fderivWithin ℝ (Fc ∘ F) (Set.Ici 0) 0 1 := by
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) (Fc (F 0))
      ((mfderiv (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) Fc (F 0))
        ((mfderivWithin 𝓘(ℝ,ℝ) (𝓡∂ 3) F (Set.Ici 0) 0)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1))) = _
    calc
      _ = NormedSpace.fromTangentSpace (𝕜 := ℝ) (Fc (F 0))
          ((mfderivWithin 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))
            (Fc ∘ F) (Set.Ici 0) 0)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)) := by
        rw [hChain]
        rfl
      _ = fderivWithin ℝ (Fc ∘ F) (Set.Ici 0) 0 1 := by
        rw [mfderivWithin_eq_fderivWithin]
        simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  have hComp : ContMDiffWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (Fc ∘ F) (Set.Ici 0) 0 :=
    hFc.comp_contMDiffWithinAt 0 hF
  have hRaw : HasFDerivWithinAt (Fc ∘ F)
      (fderivWithin ℝ (Fc ∘ F) (Set.Ici 0) 0) (Set.Ici 0) 0 :=
    (hComp.contDiffWithinAt.differentiableWithinAt (by simp)).hasFDerivWithinAt
  let P0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (β := fun _ : Fin 3 => ℝ) (𝕜 := ℝ) 0
  have hScalar : HasDerivWithinAt (fun r : ℝ => (Fc (F r)) 0)
      ((fderivWithin ℝ (Fc ∘ F) (Set.Ici 0) 0 1) 0) (Set.Ici 0) 0 := by
    change HasDerivWithinAt (P0 ∘ (Fc ∘ F))
      ((P0.comp (fderivWithin ℝ (Fc ∘ F) (Set.Ici 0) 0)) 1) (Set.Ici 0) 0
    exact (P0.hasFDerivAt.comp_hasFDerivWithinAt (0 : ℝ) hRaw).hasDerivWithinAt
  rw [hVec]
  apply m660_within_deriv_nonneg_of_eventually_nonneg _ _ hScalar hzero
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact hNonneg r hr

/-- Actual tangent input and actual E3 chart derivative. Its injectivity is
provided by the same maximal chart. No inverse or model-space identification
of the W tangent is chosen. -/
private theorem m660_strict_radial_from_actual_surface
    {Tw : Type*} [TopologicalSpace Tw] [AddCommGroup Tw] [Module ℝ Tw]
    [IsTopologicalAddGroup Tw] [ContinuousSMul ℝ Tw]
    (coordinate : Tw →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hcoordinate : Function.Injective coordinate)
    (physical : Tw →L[ℝ] E4)
    (surface : Plane →L[ℝ] Tw) (D : Plane →L[ℝ] E4)
    (hD : Function.Injective D)
    (hchain : physical.comp surface = D)
    (hhead : ∀ a : Plane, (coordinate (surface a)) 0 = 0)
    (nu : E4) (hnu : nu ≠ 0)
    (hnormal : ∀ a : Plane, inner ℝ nu (D a) = 0)
    (v : Tw) (hv : physical v = nu)
    (hNonneg : 0 ≤ (coordinate v) 0) :
    0 < (coordinate v) 0 ∧ (coordinate (-v)) 0 < 0 := by
  have heval (a : Plane) : physical (surface a) = D a :=
    congrArg (fun L : Plane →L[ℝ] E4 => L a) hchain
  have hsurface : Function.Injective surface := by
    intro a b hab
    apply hD
    rw [← heval a,← heval b,hab]
  let T : Plane →L[ℝ] EuclideanSpace ℝ (Fin 3) := coordinate.comp surface
  have hT : Function.Injective T := hcoordinate.comp hsurface
  have hT0 : ∀ a : Plane, (T a) 0 = 0 := hhead
  have hhead_ne : (coordinate v) 0 ≠ 0 := by
    intro hzero
    obtain ⟨a,ha⟩ := KnotTheoryM660RadialLinearAlgebra.exists_preimage_of_head_eq_zero
      T hT hT0 (coordinate v) hzero
    have hsurface_eq : surface a = v := hcoordinate ha
    have hself : inner ℝ nu nu = 0 := by
      have h := hnormal a
      rw [← heval a,hsurface_eq,hv] at h
      exact h
    exact hnu ((inner_self_eq_zero (𝕜 := ℝ)).mp hself)
  have hpos : 0 < (coordinate v) 0 := lt_of_le_of_ne hNonneg (Ne.symm hhead_ne)
  refine ⟨hpos,?_⟩
  rw [map_neg]
  change -((coordinate v) 0) < 0
  exact neg_neg_of_pos hpos

/-- The actual ordinary derivative of a vector-valued surface parametrization
is obtained from its manifold derivative with standard normed-source/target
identifications only. -/
private theorem m660_parameter_derivative_chain
    {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (beta : Plane → W) (x : Plane)
    (hbeta : MDifferentiableAt 𝓘(ℝ,Plane) (𝓡∂ 3) beta x)
    (G : W → E) (hG : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,E) G (beta x)) :
    let surface := (mfderiv 𝓘(ℝ,Plane) (𝓡∂ 3) beta x).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap
    let physical := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (G (beta x))).toContinuousLinearMap.comp
      (mfderiv (𝓡∂ 3) 𝓘(ℝ,E) G (beta x))
    physical.comp surface = fderiv ℝ (G ∘ beta) x := by
  dsimp only
  have h := mvfderiv_comp x hG hbeta
  rw [mvfderiv_eq_fderiv] at h
  ext a
  have ha := congrArg
    (fun L : TangentSpace 𝓘(ℝ,Plane) x →L[ℝ] E =>
      L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm a)) h
  simpa only [mvfderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using ha.symm

/-- This generic point has an actual proved equality beta x=w. Substitution
uses that equality, not a model-space or unproved-point identification. -/
private theorem m660_strict_radial_via_actual_parameter
    {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
    (incl : W → E4) (Fc : W → EuclideanSpace ℝ (Fin 3))
    (w : W) (beta : Plane → W) (x : Plane) (hpoint : beta x = w)
    (hbeta : MDifferentiableAt 𝓘(ℝ,Plane) (𝓡∂ 3) beta x)
    (hincl : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,E4) incl w)
    (hFc : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) Fc w)
    (hinj : Function.Injective (fderiv ℝ (incl ∘ beta) x))
    (hrow : ∀ a : Plane, (fderiv ℝ (Fc ∘ beta) x a) 0 = 0)
    (nu : E4) (hnu : nu ≠ 0)
    (hnormal : ∀ a : Plane, inner ℝ nu (fderiv ℝ (incl ∘ beta) x a) = 0)
    (v : TangentSpace (𝓡∂ 3) w) :
    let coordinate := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Fc w)).toContinuousLinearMap.comp
      (mfderiv (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) Fc w)
    let physical := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (incl w)).toContinuousLinearMap.comp
      (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl w)
    Function.Injective coordinate → physical v = nu → 0 ≤ (coordinate v) 0 →
      0 < (coordinate v) 0 ∧ (coordinate (-v)) 0 < 0 := by
  subst w
  dsimp only
  intro hcoordinate hv hNonneg
  let surface : Plane →L[ℝ] TangentSpace (𝓡∂ 3) (beta x) :=
    (mfderiv 𝓘(ℝ,Plane) (𝓡∂ 3) beta x).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap
  have hphysical := m660_parameter_derivative_chain beta x hbeta incl hincl
  have hcoordinateJet := m660_parameter_derivative_chain beta x hbeta Fc hFc
  apply m660_strict_radial_from_actual_surface _ hcoordinate _ surface
    (fderiv ℝ (incl ∘ beta) x) hinj hphysical ?_ nu hnu hnormal v hv hNonneg
  intro a
  have h := congrArg
    (fun L : Plane →L[ℝ] EuclideanSpace ℝ (Fin 3) => (L a) 0) hcoordinateJet
  exact h.trans (hrow a)

private theorem m660_actual_chart_contMDiffAt
    {W : Type u}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
    [IsManifold (𝓡∂ 3) ∞ W]
    (d : OpenPartialHomeomorph W (EuclideanHalfSpace 3))
    (hd : d ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ W)
    (w : W) (hw : w ∈ d.source) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun z : W => (𝓡∂ 3) (d z)) w := by
  change ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
    (d.extend (𝓡∂ 3)) w
  exact d.contMDiffAt_extend hd hw

private theorem m660_actual_chart_physical_deriv_invertible
    {W : Type u}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
    [IsManifold (𝓡∂ 3) ∞ W]
    (d : OpenPartialHomeomorph W (EuclideanHalfSpace 3))
    (hd : d ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ W)
    (w : W) (hw : w ∈ d.source) :
    let Fc : W → EuclideanSpace ℝ (Fin 3) := fun z => (𝓡∂ 3) (d z)
    let D := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Fc w)).toContinuousLinearMap.comp
      (mfderiv (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) Fc w)
    D.IsInvertible ∧ Function.Injective D ∧ Function.Surjective D := by
  let Fc : W → EuclideanSpace ℝ (Fin 3) := fun z => (𝓡∂ 3) (d z)
  let D := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Fc w)).toContinuousLinearMap.comp
    (mfderiv (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) Fc w)
  change D.IsInvertible ∧ Function.Injective D ∧ Function.Surjective D
  have hd1 : d ∈ IsManifold.maximalAtlas (𝓡∂ 3) 1 W :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hd
  have hA : (mfderiv (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) Fc w).IsInvertible := by
    change (mfderiv (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))
      (d.extend (𝓡∂ 3)) w).IsInvertible
    exact isInvertible_mfderiv_extend hd1 hw
  have hC : ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (Fc w)).toContinuousLinearMap).IsInvertible :=
    ⟨NormedSpace.fromTangentSpace (𝕜 := ℝ) (Fc w), rfl⟩
  have hD : D.IsInvertible := hC.comp hA
  exact ⟨hD, hD.injective, hD.surjective⟩

private theorem m660_actual_chart_boundary_coordinate_zero
    {W : Type u}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
    [IsManifold (𝓡∂ 3) ∞ W]
    (d : OpenPartialHomeomorph W (EuclideanHalfSpace 3))
    (hd : d ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ W)
    (w : W) (hw : w ∈ d.source)
    (hboundary : w ∈ (𝓡∂ 3).boundary W) :
    ((𝓡∂ 3) (d w)) 0 = 0 := by
  have hd1 : d ∈ IsManifold.maximalAtlas (𝓡∂ 3) 1 W :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hd
  have hDiff : d.MDifferentiable (𝓡∂ 3) (𝓡∂ 3) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      exact (mdifferentiableAt_of_mem_maximalAtlas hd1 hx).mdifferentiableWithinAt
    · intro x hx
      exact (mdifferentiableAt_symm_of_mem_maximalAtlas hd1 hx).mdifferentiableWithinAt
  have hBW : (𝓡∂ 3).IsBoundaryPoint w := hboundary
  have hNotInterior : ¬ (𝓡∂ 3).IsInteriorPoint (d w) := by
    intro hi
    have hiW : (𝓡∂ 3).IsInteriorPoint (d.symm (d w)) :=
      (hDiff.mdifferentiableAt_symm (d.map_source hw)).isInteriorPoint_of_surjective_mfderiv
        (hDiff.symm.mfderiv_surjective (d.map_source hw)) hi
    rw [d.left_inv hw] at hiW
    exact ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint w).1 hBW hiW
  have hBd : (𝓡∂ 3).IsBoundaryPoint (d w) :=
    ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint (d w)).2 hNotInterior
  have hFront : (𝓡∂ 3) (d w) ∈ frontier (Set.range (𝓡∂ 3)) := by
    simpa only [ModelWithCorners.IsBoundaryPoint, mfld_simps] using hBd
  have hZero : (0 : ℝ) = ((𝓡∂ 3) (d w)) 0 := by
    simpa only [frontier_range_modelWithCornersEuclideanHalfSpace, Set.mem_setOf_eq] using hFront
  exact hZero.symm

namespace KnotTheoryM660BoundaryDeterminantAlgebra

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev P := E2 × E2

private abbrev std2 : Basis (Fin 2) ℝ E2 := PiLp.basisFun 2 ℝ (Fin 2)

private def orderedProductBasis : Basis (Fin 4) ℝ P :=
  (std2.prod std2).reindex
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)

private def boundaryBasis (e : P ≃L[ℝ] E4) : Basis (Fin 4) ℝ E4 :=
  orderedProductBasis.map e.toLinearEquiv

private def columns (ν n : E4) : E2 →L[ℝ] E4 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) (0 : Fin 2)).smulRight ν +
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) (1 : Fin 2)).smulRight n

private def blockMap (D : E2 →L[ℝ] E4) (ν n : E4) : P →L[ℝ] E4 :=
  D.comp (ContinuousLinearMap.fst ℝ E2 E2) +
    (columns ν n).comp (ContinuousLinearMap.snd ℝ E2 E2)

private def four (a0 a1 a2 a3 : E4) : Fin 4 → E4 :=
  Fin.cons a0 (Fin.cons a1 (Fin.cons a2 (fun _ : Fin 1 => a3)))

private theorem orderedProductBasis_zero :
    orderedProductBasis (0 : Fin 4) = (std2 0, 0) := by
  have hi :
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm (0 : Fin 4) =
        Sum.inl (0 : Fin 2) := by decide
  unfold orderedProductBasis
  rw [Basis.reindex_apply, hi]
  exact Prod.ext (std2.prod_apply_inl_fst std2 0) (std2.prod_apply_inl_snd std2 0)

private theorem orderedProductBasis_one :
    orderedProductBasis (1 : Fin 4) = (std2 1, 0) := by
  have hi :
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm (1 : Fin 4) =
        Sum.inl (1 : Fin 2) := by decide
  unfold orderedProductBasis
  rw [Basis.reindex_apply, hi]
  exact Prod.ext (std2.prod_apply_inl_fst std2 1) (std2.prod_apply_inl_snd std2 1)

private theorem orderedProductBasis_two :
    orderedProductBasis (2 : Fin 4) = (0, std2 0) := by
  have hi :
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm (2 : Fin 4) =
        Sum.inr (0 : Fin 2) := by decide
  unfold orderedProductBasis
  rw [Basis.reindex_apply, hi]
  exact Prod.ext (std2.prod_apply_inr_fst std2 0) (std2.prod_apply_inr_snd std2 0)

private theorem orderedProductBasis_three :
    orderedProductBasis (3 : Fin 4) = (0, std2 1) := by
  have hi :
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm (3 : Fin 4) =
        Sum.inr (1 : Fin 2) := by decide
  unfold orderedProductBasis
  rw [Basis.reindex_apply, hi]
  exact Prod.ext (std2.prod_apply_inr_fst std2 1) (std2.prod_apply_inr_snd std2 1)

/-- The displayed block map has exactly the four ordered input-basis columns. -/
private theorem blockMap_on_orderedProductBasis
    (D : E2 →L[ℝ] E4) (ν n : E4) :
    (fun i : Fin 4 => blockMap D ν n (orderedProductBasis i)) =
      four (D (std2 0)) (D (std2 1)) ν n := by
  funext i
  fin_cases i
  · change blockMap D ν n (orderedProductBasis 0) = D (std2 0)
    rw [orderedProductBasis_zero]
    simp [blockMap, columns]
  · change blockMap D ν n (orderedProductBasis 1) = D (std2 1)
    rw [orderedProductBasis_one]
    simp [blockMap, columns]
  · change blockMap D ν n (orderedProductBasis 2) = ν
    rw [orderedProductBasis_two]
    simp [blockMap, columns, std2, EuclideanSpace.coe_proj]
  · change blockMap D ν n (orderedProductBasis 3) = n
    rw [orderedProductBasis_three]
    simp [blockMap, columns, std2, EuclideanSpace.coe_proj]

/-- Determinant coordinates transported through the very same arbitrary e. -/
private theorem det_symm_comp_eq_boundaryBasis_det
    (e : P ≃L[ℝ] E4) (L : P →L[ℝ] E4) :
    LinearMap.det (e.symm.toContinuousLinearMap.comp L).toLinearMap =
      (boundaryBasis e).det (fun i : Fin 4 => L (orderedProductBasis i)) := by
  let A : P →ₗ[ℝ] P := (e.symm.toContinuousLinearMap.comp L).toLinearMap
  have hdet : orderedProductBasis.det (A ∘ orderedProductBasis) = LinearMap.det A := by
    simpa only [Basis.det_self, mul_one] using
      orderedProductBasis.det_comp A orderedProductBasis
  calc
    LinearMap.det (e.symm.toContinuousLinearMap.comp L).toLinearMap =
        orderedProductBasis.det (A ∘ orderedProductBasis) := hdet.symm
    _ = (boundaryBasis e).det (fun i : Fin 4 => L (orderedProductBasis i)) := by
      unfold boundaryBasis
      rw [Basis.det_map]
      rfl

/--
The exact requested determinant identity for L = D ∘ fst + columns ν n ∘ snd.
The right hand basis is ((std2.prod std2).reindex finSumFinEquiv).map e.
-/
private theorem block_det_eq_boundaryBasis_columns
    (e : P ≃L[ℝ] E4) (D : E2 →L[ℝ] E4) (ν n : E4) :
    LinearMap.det (e.symm.toContinuousLinearMap.comp (blockMap D ν n)).toLinearMap =
      (boundaryBasis e).det
        (Fin.cons (D (std2 0))
          (Fin.cons (D (std2 1)) (Fin.cons ν (fun _ : Fin 1 => n)))) := by
  calc
    LinearMap.det (e.symm.toContinuousLinearMap.comp (blockMap D ν n)).toLinearMap =
        (boundaryBasis e).det
          (fun i : Fin 4 => blockMap D ν n (orderedProductBasis i)) :=
      det_symm_comp_eq_boundaryBasis_det e (blockMap D ν n)
    _ = (boundaryBasis e).det
        (Fin.cons (D (std2 0))
          (Fin.cons (D (std2 1)) (Fin.cons ν (fun _ : Fin 1 => n)))) :=
      congrArg (fun f : Fin 4 → E4 => (boundaryBasis e).det f)
        (blockMap_on_orderedProductBasis D ν n)

/-- The outward order differs by three swaps and one input negation. -/
private theorem det_outward_permutation
    (b : Basis (Fin 4) ℝ E4) (n ν t0 t1 : E4) :
    b.det (Fin.cons n (Fin.cons (-ν) (Fin.cons t0 (fun _ : Fin 1 => t1)))) =
      b.det (Fin.cons t0 (Fin.cons t1 (Fin.cons ν (fun _ : Fin 1 => n)))) := by
  change b.det (four n (-ν) t0 t1) = b.det (four t0 t1 ν n)
  have hfour0 (a0 a1 a2 a3 : E4) :
      four a0 a1 a2 a3 (0 : Fin 4) = a0 := by
    simp only [four, Fin.cons_zero]
  have hfour1 (a0 a1 a2 a3 : E4) :
      four a0 a1 a2 a3 (1 : Fin 4) = a1 := by
    change four a0 a1 a2 a3 (Fin.succ (0 : Fin 3)) = a1
    simp only [four, Fin.cons_succ, Fin.cons_zero]
  have hfour2 (a0 a1 a2 a3 : E4) :
      four a0 a1 a2 a3 (2 : Fin 4) = a2 := by
    change four a0 a1 a2 a3 (Fin.succ (Fin.succ (0 : Fin 2))) = a2
    simp only [four, Fin.cons_succ, Fin.cons_zero]
  have hfour3 (a0 a1 a2 a3 : E4) :
      four a0 a1 a2 a3 (3 : Fin 4) = a3 := by
    change four a0 a1 a2 a3 (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))) = a3
    simp only [four, Fin.cons_succ, Fin.cons_zero]
  have hupdateNeg :
      Function.update (four n ν t0 t1) (1 : Fin 4) (-ν) = four n (-ν) t0 t1 := by
    funext i
    fin_cases i
    · change four n ν t0 t1 (0 : Fin 4) = four n (-ν) t0 t1 (0 : Fin 4)
      simp only [hfour0]
    · change -ν = four n (-ν) t0 t1 (1 : Fin 4)
      exact (hfour1 n (-ν) t0 t1).symm
    · change four n ν t0 t1 (2 : Fin 4) = four n (-ν) t0 t1 (2 : Fin 4)
      simp only [hfour2]
    · change four n ν t0 t1 (3 : Fin 4) = four n (-ν) t0 t1 (3 : Fin 4)
      simp only [hfour3]
  have hupdate :
      Function.update (four n ν t0 t1) (1 : Fin 4) ν = four n ν t0 t1 := by
    simpa only [hfour1] using
      Function.update_eq_self (1 : Fin 4) (four n ν t0 t1)
  have hneg : b.det (four n (-ν) t0 t1) = -b.det (four n ν t0 t1) := by
    simpa only [hupdateNeg, hupdate] using
      b.det.map_update_neg (four n ν t0 t1) (1 : Fin 4) ν
  have hs02 :
      four t0 ν n t1 = four n ν t0 t1 ∘ Equiv.swap (0 : Fin 4) 2 := by
    funext i
    fin_cases i
    · change four t0 ν n t1 (0 : Fin 4) = four n ν t0 t1 (2 : Fin 4)
      simp only [hfour0, hfour2]
    · change four t0 ν n t1 (1 : Fin 4) = four n ν t0 t1 (1 : Fin 4)
      simp only [hfour1]
    · change four t0 ν n t1 (2 : Fin 4) = four n ν t0 t1 (0 : Fin 4)
      simp only [hfour2, hfour0]
    · change four t0 ν n t1 (3 : Fin 4) = four n ν t0 t1 (3 : Fin 4)
      simp only [hfour3]
  have h02 : b.det (four t0 ν n t1) = -b.det (four n ν t0 t1) := by
    rw [hs02]
    exact b.det.map_swap (four n ν t0 t1) (by decide : (0 : Fin 4) ≠ 2)
  have hs13 :
      four t0 t1 n ν = four t0 ν n t1 ∘ Equiv.swap (1 : Fin 4) 3 := by
    funext i
    fin_cases i
    · change four t0 t1 n ν (0 : Fin 4) = four t0 ν n t1 (0 : Fin 4)
      simp only [hfour0]
    · change four t0 t1 n ν (1 : Fin 4) = four t0 ν n t1 (3 : Fin 4)
      simp only [hfour1, hfour3]
    · change four t0 t1 n ν (2 : Fin 4) = four t0 ν n t1 (2 : Fin 4)
      simp only [hfour2]
    · change four t0 t1 n ν (3 : Fin 4) = four t0 ν n t1 (1 : Fin 4)
      simp only [hfour3, hfour1]
  have h13 : b.det (four t0 t1 n ν) = -b.det (four t0 ν n t1) := by
    rw [hs13]
    exact b.det.map_swap (four t0 ν n t1) (by decide : (1 : Fin 4) ≠ 3)
  have hs23 :
      four t0 t1 ν n = four t0 t1 n ν ∘ Equiv.swap (2 : Fin 4) 3 := by
    funext i
    fin_cases i
    · change four t0 t1 ν n (0 : Fin 4) = four t0 t1 n ν (0 : Fin 4)
      simp only [hfour0]
    · change four t0 t1 ν n (1 : Fin 4) = four t0 t1 n ν (1 : Fin 4)
      simp only [hfour1]
    · change four t0 t1 ν n (2 : Fin 4) = four t0 t1 n ν (3 : Fin 4)
      simp only [hfour2, hfour3]
    · change four t0 t1 ν n (3 : Fin 4) = four t0 t1 n ν (2 : Fin 4)
      simp only [hfour3, hfour2]
  have h23 : b.det (four t0 t1 ν n) = -b.det (four t0 t1 n ν) := by
    rw [hs23]
    exact b.det.map_swap (four t0 t1 n ν) (by decide : (2 : Fin 4) ≠ 3)
  calc
    b.det (four n (-ν) t0 t1) = -b.det (four n ν t0 t1) := hneg
    _ = b.det (four t0 t1 ν n) := by
      simpa only [h13, h02, neg_neg] using h23.symm

/-- Existing tangent-normal positivity gives outward positivity in any basis. -/
private theorem det_outward_pos
    (b : Basis (Fin 4) ℝ E4) (n ν t0 t1 : E4)
    (hpos : 0 < b.det
      (Fin.cons t0 (Fin.cons t1 (Fin.cons ν (fun _ : Fin 1 => n))))) :
    0 < b.det
      (Fin.cons n (Fin.cons (-ν) (Fin.cons t0 (fun _ : Fin 1 => t1)))) := by
  rw [det_outward_permutation b n ν t0 t1]
  exact hpos

/-- The exact tangent-normal positivity already supplied by the geometry suffices. -/
private theorem block_det_pos
    (e : P ≃L[ℝ] E4) (D : E2 →L[ℝ] E4) (ν n : E4)
    (hpos : 0 < (boundaryBasis e).det
      (Fin.cons (D (std2 0))
        (Fin.cons (D (std2 1)) (Fin.cons ν (fun _ : Fin 1 => n))))) :
    0 < LinearMap.det
      (e.symm.toContinuousLinearMap.comp (blockMap D ν n)).toLinearMap := by
  rw [block_det_eq_boundaryBasis_columns e D ν n]
  exact hpos

/-- The equivalent outward order also gives the same determinant positivity. -/
private theorem block_det_pos_of_outward_pos
    (e : P ≃L[ℝ] E4) (D : E2 →L[ℝ] E4) (ν n : E4)
    (hpos : 0 < (boundaryBasis e).det
      (Fin.cons n (Fin.cons (-ν)
        (Fin.cons (D (std2 0)) (fun _ : Fin 1 => D (std2 1)))))) :
    0 < LinearMap.det
      (e.symm.toContinuousLinearMap.comp (blockMap D ν n)).toLinearMap := by
  apply block_det_pos e D ν n
  rw [det_outward_permutation (boundaryBasis e) n ν (D (std2 0)) (D (std2 1))] at hpos
  exact hpos

end KnotTheoryM660BoundaryDeterminantAlgebra

private theorem m660_fderiv_head_zero_of_eventually_zero
    (f : Plane → EuclideanSpace ℝ (Fin 3)) (x : Plane)
    (hf : DifferentiableAt ℝ f x)
    (hzero : (fun a : Plane => (f a) 0) =ᶠ[𝓝 x] (fun _ => (0 : ℝ))) :
    ∀ a : Plane, (fderiv ℝ f x a) 0 = 0 := by
  let P0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (β := fun _ : Fin 3 => ℝ) (𝕜 := ℝ) 0
  have hScalar : fderiv ℝ (P0 ∘ f) x = 0 := by
    change fderiv ℝ (fun a : Plane => (f a) 0) x = 0
    rw [hzero.fderiv_eq]
    exact fderiv_const_apply (0 : ℝ)
  have hchain : fderiv ℝ (P0 ∘ f) x = P0.comp (fderiv ℝ f x) :=
    (P0.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  intro a
  have h := congrArg (fun L : Plane →L[ℝ] ℝ => L a) (hchain.symm.trans hScalar)
  exact h

private theorem m660_parameter_jets_at_proved_point
    {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
    (beta : Plane → W) (x : Plane) (w : W) (hpoint : beta x = w)
    (hbeta : MDifferentiableAt 𝓘(ℝ,Plane) (𝓡∂ 3) beta x)
    (incl : W → E4) (hincl : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,E4) incl w)
    (Fc : W → EuclideanSpace ℝ (Fin 3))
    (hFc : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) Fc w) :
    ∃ surface : Plane →L[ℝ] TangentSpace (𝓡∂ 3) w,
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (incl w)).toContinuousLinearMap.comp
        (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl w)).comp surface =
          fderiv ℝ (incl ∘ beta) x ∧
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (Fc w)).toContinuousLinearMap.comp
        (mfderiv (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) Fc w)).comp surface =
          fderiv ℝ (Fc ∘ beta) x := by
  subst w
  refine ⟨(mfderiv 𝓘(ℝ,Plane) (𝓡∂ 3) beta x).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap,?_,?_⟩
  · exact m660_parameter_derivative_chain beta x hbeta incl hincl
  · exact m660_parameter_derivative_chain beta x hbeta Fc hFc

/-- The actual surface chart supplies the two-dimensional coordinate tangent
plane. Its radial row is zero because the ENTIRE b-image is actual boundary. -/
private theorem m660_actual_boundary_surface_jets
    {Sigma W : Type u} [TopologicalSpace Sigma] [ChartedSpace Plane Sigma]
    [IsManifold (𝓡 2) ∞ Sigma]
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
    [IsManifold (𝓡∂ 3) ∞ W]
    (i : Sigma → E4) (hi : ContMDiff (𝓡 2) 𝓘(ℝ,E4) ∞ i)
    (hiImm : ∀ p : Sigma, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ,E4) i p))
    (incl : W → E4) (hIncl : ContMDiff (𝓡∂ 3) 𝓘(ℝ,E4) ∞ incl)
    (b : Sigma → W) (hb : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ b)
    (hPhysical : ∀ p : Sigma, incl (b p) = i p)
    (hBoundary : ∀ p : Sigma, b p ∈ (𝓡∂ 3).boundary W)
    (e : OpenPartialHomeomorph Sigma Plane)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma)
    (p : Sigma) (hp : p ∈ e.source)
    (d : OpenPartialHomeomorph W (EuclideanHalfSpace 3))
    (hd : d ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ W)
    (w : W) (hpoint : b p = w) (hw : w ∈ d.source) :
    let Fc : W → EuclideanSpace ℝ (Fin 3) := fun z => (𝓡∂ 3) (d z)
    let physical := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (incl w)).toContinuousLinearMap.comp
      (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl w)
    let coordinate := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Fc w)).toContinuousLinearMap.comp
      (mfderiv (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) Fc w)
    let D := fderiv ℝ (fun a : Plane => i (e.symm a)) (e p)
    ∃ surface : Plane →L[ℝ] TangentSpace (𝓡∂ 3) w,
      physical.comp surface = D ∧ Function.Injective D ∧
        D.range = tangentPlane Sigma i p ∧
        ∀ a : Plane, (coordinate (surface a)) 0 = 0 := by
  let Fc : W → EuclideanSpace ℝ (Fin 3) := fun z => (𝓡∂ 3) (d z)
  let beta : Plane → W := fun a => b (e.symm a)
  have hBetaPoint : beta (e p) = w :=
    (congrArg b (e.left_inv hp)).trans hpoint
  have hBeta : ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 3) ∞ beta (e p) :=
    hb.contMDiffAt.comp (e p) (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hp))
  have hFc : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ Fc w :=
    m660_actual_chart_contMDiffAt d hd w hw
  obtain ⟨surface,hPhysicalJet,hCoordinateJet⟩ :=
    m660_parameter_jets_at_proved_point beta (e p) w hBetaPoint
      (hBeta.mdifferentiableAt (by simp)) incl (hIncl.mdifferentiableAt (by simp))
      Fc (hFc.mdifferentiableAt (by simp))
  have hFun : incl ∘ beta = (fun a : Plane => i (e.symm a)) :=
    funext (fun a => hPhysical (e.symm a))
  rw [hFun] at hPhysicalJet
  have hD := (fixedChart_derivative_family Sigma i hi hiImm e he).2 (e p) (e.map_source hp)
  rw [e.left_inv hp] at hD
  have hFcBeta : ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (Fc ∘ beta) (e p) := by
    have hFc' : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ Fc (beta (e p)) := by
      rw [hBetaPoint]
      exact hFc
    exact hFc'.comp (e p) hBeta
  have hSource : ∀ᶠ a in 𝓝 (e p), beta a ∈ d.source :=
    hBeta.continuousAt.preimage_mem_nhds (by
      rw [hBetaPoint]
      exact d.open_source.mem_nhds hw)
  have hZero : (fun a : Plane => (Fc (beta a)) 0) =ᶠ[𝓝 (e p)] (fun _ => (0 : ℝ)) := by
    filter_upwards [hSource] with a ha
    exact m660_actual_chart_boundary_coordinate_zero d hd (beta a) ha (hBoundary (e.symm a))
  have hRow : ∀ a : Plane, (fderiv ℝ (Fc ∘ beta) (e p) a) 0 = 0 :=
    m660_fderiv_head_zero_of_eventually_zero (Fc ∘ beta) (e p)
      (hFcBeta.contDiffAt.differentiableAt (by simp)) hZero
  refine ⟨surface,hPhysicalJet,hD.1,hD.2,?_⟩
  intro a
  have h := congrArg (fun L : Plane →L[ℝ] EuclideanSpace ℝ (Fin 3) => (L a) 0) hCoordinateJet
  exact h.trans (hRow a)


/-- The actual boundary surface fills the radial-zero tangent hyperplane.
The one-sided collar has nonnegative radial derivative; its nonzero actual
normal velocity excludes zero. Only within derivatives are used at r=0. -/
private theorem m660_actual_radial_coordinate_strict
    {Sigma W : Type u} [TopologicalSpace Sigma] [ChartedSpace Plane Sigma]
    [IsManifold (𝓡 2) ∞ Sigma]
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
    [IsManifold (𝓡∂ 3) ∞ W]
    (i : Sigma → E4) (hi : ContMDiff (𝓡 2) 𝓘(ℝ,E4) ∞ i)
    (hiImm : ∀ p : Sigma, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ,E4) i p))
    (C : Set (OpenPartialHomeomorph Sigma Plane))
    (hCover : ∀ p : Sigma, ∃ e ∈ C, p ∈ e.source)
    (hMax : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma)
    (incl : W → E4) (hIncl : ContMDiff (𝓡∂ 3) 𝓘(ℝ,E4) ∞ incl)
    (b : Sigma → W) (hb : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ b)
    (hPhysical : ∀ p : Sigma, incl (b p) = i p)
    (hBoundary : ∀ p : Sigma, b p ∈ (𝓡∂ 3).boundary W)
    (nu : Sigma → E4)
    (hNu : ∀ p : Sigma, nu p ∈ normalPlane Sigma i p ∧ ‖nu p‖ = 1)
    (p : Sigma) (F : ℝ → W) (hPoint : F 0 = b p)
    (hF : ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡∂ 3) ∞ F (Set.Ici 0) 0)
    (hVelocity :
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (incl (F 0))).toContinuousLinearMap.comp
        (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl (F 0)))
        ((mfderivWithin 𝓘(ℝ,ℝ) (𝓡∂ 3) F (Set.Ici 0) 0)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)) = nu p)
    (d : OpenPartialHomeomorph W (EuclideanHalfSpace 3))
    (hd : d ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ W)
    (hw : F 0 ∈ d.source) :
    let v := (mfderivWithin 𝓘(ℝ,ℝ) (𝓡∂ 3) F (Set.Ici 0) 0)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)
    let Fc : W → EuclideanSpace ℝ (Fin 3) := fun z => (𝓡∂ 3) (d z)
    let Dd := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Fc (F 0))).toContinuousLinearMap.comp
      (mfderiv (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) Fc (F 0))
    0 < (Dd v) 0 ∧ (Dd (-v)) 0 < 0 := by
  let w := F 0
  let v := (mfderivWithin 𝓘(ℝ,ℝ) (𝓡∂ 3) F (Set.Ici 0) 0)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)
  let Fc : W → EuclideanSpace ℝ (Fin 3) := fun z => (𝓡∂ 3) (d z)
  let Dd := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Fc w)).toContinuousLinearMap.comp
    (mfderiv (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) Fc w)
  let physical := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (incl w)).toContinuousLinearMap.comp
    (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl w)
  have hBoundaryW : w ∈ (𝓡∂ 3).boundary W := by
    change F 0 ∈ (𝓡∂ 3).boundary W
    rw [hPoint]
    exact hBoundary p
  have hzero : (Fc w) 0 = 0 :=
    m660_actual_chart_boundary_coordinate_zero d hd w hw hBoundaryW
  have hFc : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ Fc w :=
    m660_actual_chart_contMDiffAt d hd w hw
  have hnonneg : 0 ≤ (Dd v) 0 :=
    m660_chart_radial_velocity_nonneg F hF Fc hFc hzero
      (fun r _ => (d (F r)).property)
  obtain ⟨e,he,hp⟩ := hCover p
  obtain ⟨surface,hPhysicalJet,hDinj,hRange,hHead⟩ :=
    m660_actual_boundary_surface_jets i hi hiImm incl hIncl b hb hPhysical hBoundary
      e (hMax he) p hp d hd w hPoint.symm hw
  let D := fderiv ℝ (fun a : Plane => i (e.symm a)) (e p)
  have hOrth : ∀ a : Plane, inner ℝ (nu p) (D a) = 0 := by
    intro a
    have ha : D a ∈ tangentPlane Sigma i p := by
      rw [← hRange]
      exact ⟨a,rfl⟩
    exact (Submodule.mem_orthogonal' (tangentPlane Sigma i p) (nu p)).1 (hNu p).1 (D a) ha
  have hNuNZ : nu p ≠ 0 := by
    intro hz
    have hnorm := (hNu p).2
    rw [hz,norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hDdInj : Function.Injective Dd :=
    (m660_actual_chart_physical_deriv_invertible d hd w hw).2.1
  exact m660_strict_radial_from_actual_surface Dd hDdInj physical surface D hDinj
    hPhysicalJet hHead (nu p) hNuNZ hOrth v hVelocity hnonneg


private theorem m660_gamma_from_actual_positive_page_collar
    {X : Type u} [TopologicalSpace X]
    (S Usigma : Set E4) (i nu : X → E4)
    (sigma : ℝ) (hsigma : 0 < sigma)
    (C : (X × {r : ℝ // 0 ≤ r ∧ r < sigma}) ≃ₜ
      {x : ↥S // x.val ∈ Usigma})
    (hC : ∀ pr, (C pr).val.val = i pr.1 + pr.2.val • nu pr.1)
    (b : X → ULift.{u} ↥S)
    (hbPhysical : ∀ p : X, (b p).down.val = i p)
    (C0 : Set (ULift.{u} ↥S))
    (hcomponent : ∀ p : X, C0 = connectedComponent (b p))
    (bC : X → ↥C0) (hbC : ∀ p : X, (bC p).val = b p) :
    ∃ Gamma : X × ℝ → ↥C0,
      Continuous Gamma ∧
      (∀ p : X, Gamma (p,0) = bC p) ∧
      ∀ (p : X) (r : ℝ), 0 ≤ r → r < sigma / 2 →
        (Gamma (p,r)).val.down.val = i p + r • nu p := by
  let collarW : X × {r : ℝ // 0 ≤ r ∧ r < sigma} → ULift.{u} ↥S :=
    fun pr => ULift.up (C pr).val
  have hcollarW : Continuous collarW :=
    continuous_uliftUp.comp (continuous_subtype_val.comp C.continuous_toFun)
  have hzeroW : ∀ p : X,
      collarW (p,⟨0,⟨le_refl 0,hsigma⟩⟩) = b p := by
    intro p
    apply ULift.ext
    apply Subtype.ext
    change (C (p,⟨0,⟨le_refl 0,hsigma⟩⟩)).val.val = (b p).down.val
    rw [hC]
    simp only [zero_smul, add_zero]
    exact (hbPhysical p).symm
  let Gamma : X × ℝ → ↥C0 :=
    actualCappedCollar sigma hsigma collarW hcollarW b hzeroW C0 hcomponent
  refine ⟨Gamma, ?_, ?_, ?_⟩
  · exact actualCappedCollar_continuous sigma hsigma collarW hcollarW b hzeroW C0 hcomponent
  · intro p
    apply Subtype.ext
    change collarW (p,⟨radiusCap sigma 0,radiusCap_bounds hsigma 0⟩) = (bC p).val
    rw [hbC p]
    simpa only [radiusCap_zero hsigma] using hzeroW p
  · intro p r hr hrhalf
    change (C (p,⟨radiusCap sigma r,radiusCap_bounds hsigma r⟩)).val.val = i p + r • nu p
    calc
      _ = i p + radiusCap sigma r • nu p := hC _
      _ = i p + r • nu p := by rw [radiusCap_eq hr hrhalf]

namespace M660PositiveNormalBoundaryBridge

/-- The actual chart derivative already occurring in M619's detTN definition. -/
private def chartTangentDerivative
    {Sigma : Type u} [TopologicalSpace Sigma]
    (i : Sigma → SphereChart.E4)
    (d : OpenPartialHomeomorph Sigma Plane) (p : Sigma) :
    Plane →L[ℝ] SphereChart.E4 :=
  fderiv ℝ (fun z : Plane => i (d.symm z)) (d p)

/-- M619's SAME detTN, with the SAME arbitrary e and ordered product coordinates. -/
private def sameDetTN
    {Sigma : Type u} [TopologicalSpace Sigma]
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (i : Sigma → SphereChart.E4)
    (d : OpenPartialHomeomorph Sigma Plane) (p : Sigma)
    (a b : SphereChart.E4) : ℝ :=
  LinearMap.det
    (e.symm.toContinuousLinearMap.comp
      (KnotTheoryM660BoundaryDeterminantAlgebra.blockMap
        (chartTangentDerivative i d p) a b)).toLinearMap

/--
The actual SAME rotated ν has a positive outward-order determinant at every
chart point. Normal rank is derived from the actual immersion; an oriented
rotated normal basis is obtained from the existing M534 theorem, not supplied.
-/
private theorem same_rotated_normal_boundary_det_pos
    {Sigma : Type u} [TopologicalSpace Sigma] [ChartedSpace Plane Sigma]
    [IsManifold (𝓡 2) ∞ Sigma]
    (i : Sigma → SphereChart.E4)
    (_hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ, SphereChart.E4) ∞ i)
    (hiImm : ∀ p : Sigma, Function.Injective
      (mfderiv (𝓡 2) 𝓘(ℝ, SphereChart.E4) i p))
    (C : Set (OpenPartialHomeomorph Sigma Plane))
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (oN : (p : Sigma) → Orientation ℝ (normalPlane Sigma i p) (Fin 2))
    (J : Sigma → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (s ν : Sigma → SphereChart.E4) (theta : Sigma → ℝ)
    (hOrientation : ∀ (p : Sigma) (d : OpenPartialHomeomorph Sigma Plane),
      d ∈ C → p ∈ d.source →
      ∀ b : Basis (Fin 2) ℝ (normalPlane Sigma i p),
        b.orientation = oN p ↔
          0 < sameDetTN e i d p (b 0 : SphereChart.E4) (b 1 : SphereChart.E4))
    (hJformula : ∀ (p : Sigma)
      (B : OrthonormalBasis (Fin 2) ℝ (normalPlane Sigma i p)),
      B.toBasis.orientation = oN p →
        J p = InnerProductSpace.rankOne ℝ (B 1 : SphereChart.E4) (B 0 : SphereChart.E4) -
          InnerProductSpace.rankOne ℝ (B 0 : SphereChart.E4) (B 1 : SphereChart.E4))
    (hPointBasis : ∀ p : Sigma,
      ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane Sigma i p),
        (B 0 : SphereChart.E4) = s p ∧
        (B 1 : SphereChart.E4) = J p (s p) ∧ B.toBasis.orientation = oN p)
    (hν : ∀ p : Sigma,
      ν p = Real.cos (theta p) • s p + Real.sin (theta p) • J p (s p)) :
    ∀ (p : Sigma) (d : OpenPartialHomeomorph Sigma Plane),
      d ∈ C → p ∈ d.source →
      0 < (KnotTheoryM660BoundaryDeterminantAlgebra.boundaryBasis e).det
        (Fin.cons (J p (ν p)) (Fin.cons (-(ν p))
          (Fin.cons
            (chartTangentDerivative i d p
              (KnotTheoryM660BoundaryDeterminantAlgebra.std2 0))
            (fun _ : Fin 1 => chartTangentDerivative i d p
              (KnotTheoryM660BoundaryDeterminantAlgebra.std2 1))))) := by
  letI : ∀ p : Sigma, FiniteDimensional ℝ (normalPlane Sigma i p) :=
    fun p => inferInstance
  have hfin : ∀ p : Sigma, Module.finrank ℝ (normalPlane Sigma i p) = 2 := by
    intro p
    exact normalPlane_finrank Sigma i p (hiImm p)
  have hRotated : ∀ p : Sigma,
      ∃ Bν : OrthonormalBasis (Fin 2) ℝ (normalPlane Sigma i p),
        (Bν 0 : SphereChart.E4) = ν p ∧
        (Bν 1 : SphereChart.E4) = J p (ν p) ∧
        Bν.toBasis.orientation = oN p :=
    M510PositiveRotatedNormalBasis.samePositiveRotatedNormalBasis_at_all_points
      (normalPlane Sigma i) hfin oN J s (fun p => J p (s p)) ν theta
      hPointBasis hJformula hν
  intro p d hd hp
  obtain ⟨Bν, hB0, hB1, hBo⟩ := hRotated p
  have hTN : 0 < sameDetTN e i d p (ν p) (J p (ν p)) := by
    have hBpos := (hOrientation p d hd hp Bν.toBasis).mp hBo
    simpa only [OrthonormalBasis.coe_toBasis, hB0, hB1] using hBpos
  apply KnotTheoryM660BoundaryDeterminantAlgebra.det_outward_pos
    (KnotTheoryM660BoundaryDeterminantAlgebra.boundaryBasis e)
    (J p (ν p)) (ν p)
    (chartTangentDerivative i d p (KnotTheoryM660BoundaryDeterminantAlgebra.std2 0))
    (chartTangentDerivative i d p (KnotTheoryM660BoundaryDeterminantAlgebra.std2 1))
  change 0 < LinearMap.det
    (e.symm.toContinuousLinearMap.comp
      (KnotTheoryM660BoundaryDeterminantAlgebra.blockMap
        (chartTangentDerivative i d p) (ν p) (J p (ν p)))).toLinearMap at hTN
  rw [KnotTheoryM660BoundaryDeterminantAlgebra.block_det_eq_boundaryBasis_columns
    e (chartTangentDerivative i d p) (ν p) (J p (ν p))] at hTN
  exact hTN

end M660PositiveNormalBoundaryBridge


/-- Same recovered factory, literal Opens component and original arbitrary-e
orientation: actual inward/outward tangent signs and boundary frame order. -/
theorem ball_safe_packet_actual_same_factory_outward_boundary :
∀ (e : (Plane × Plane) ≃L[ℝ] E4) (c : Plane ≃L[ℝ] ℂ)
  (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
  (w : ClassicalSliceWitness.{u} (targetKnot m))
  (P : BallSafeChosenPacket m hm h2 w),
  ∃ cSigma : ChartedSpace Plane P.Sigma,
    letI : ChartedSpace Plane P.Sigma := cSigma
    ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
      letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
      ContMDiff (𝓡 2) 𝓘(ℝ,E4) ∞ P.iSigma ∧
      (∀ p : P.Sigma, Function.Injective
        (mfderiv (𝓡 2) 𝓘(ℝ,E4) P.iSigma p)) ∧
      ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
        (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
        C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
        (∀ d1 ∈ C, ∀ d2 ∈ C, ∀ y ∈ (d1.symm.trans d2).source,
          0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
      ∃ (nu : P.Sigma → E4) (J : P.Sigma → (E4 →L[ℝ] E4))
        (PsiReg : C(ULift.{u} {x : E4 // x ∉ P.K}, Circle)),
        ContMDiff (𝓡 2) 𝓘(ℝ,E4) ∞ nu ∧
        (∀ p : P.Sigma, nu p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖nu p‖ = 1) ∧
        let S : Set E4 := P.K ∪ {x : E4 | ∃ hx : x ∉ P.K,
          PsiReg (ULift.up (⟨x,hx⟩ : {x : E4 // x ∉ P.K})) = 1}
        let W : Type u := ULift.{u} ↥S
        let incl : W → E4 := fun z => z.down.val
        ∃ csW : ChartedSpace (EuclideanHalfSpace 3) W,
          letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
          ∃ hMW : IsManifold (𝓡∂ 3) ∞ W,
            letI : IsManifold (𝓡∂ 3) ∞ W := hMW
            ∃ (C0 : Set W) (hC0 : IsClopen C0),
              let W0 : Type u := ↥C0
              let incl0 : W0 → E4 := fun z => incl z.val
              let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
                TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 3)
                  (s := (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W))
              letI : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
              ∃ hM0 : IsManifold (𝓡∂ 3) ∞ W0,
                letI : IsManifold (𝓡∂ 3) ∞ W0 := hM0
                CompactSpace W0 ∧ PathConnectedSpace W0 ∧
                Topology.IsEmbedding incl0 ∧ (∀ z : W0, ‖incl0 z‖ ≤ 1) ∧
                ContMDiff (𝓡∂ 3) 𝓘(ℝ,E4) ∞ incl0 ∧
                (∀ z : W0, Function.Injective
                  (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 z)) ∧
                ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0 =
                  {z : W0 | incl0 z ∈ P.K} ∧
                ∃ bC : P.Sigma ≃ₜ ↥(ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0),
                  (∀ p : P.Sigma, incl0 (bC p).val = P.iSigma p) ∧
                  ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (fun p : P.Sigma => (bC p).val) ∧
                ∃ alpha0 : W0 → (E4 →L[ℝ] ℝ),
                  Continuous alpha0 ∧ (∀ z : W0, alpha0 z ≠ 0) ∧
                  (∀ z : W0, (alpha0 z).comp
                    (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 z) = 0) ∧
                  (∀ p : P.Sigma, 0 < alpha0 (bC p).val (J p (nu p))) ∧
                  let ambient : Module.Basis (Fin 4) ℝ E4 :=
                    (((PiLp.basisFun 2 ℝ (Fin 2)).prod
                      (PiLp.basisFun 2 ℝ (Fin 2))).reindex
                        (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).map e.toLinearEquiv
                  let std2 : Module.Basis (Fin 2) ℝ Plane := PiLp.basisFun 2 ℝ (Fin 2)
                  let std3 : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
                    PiLp.basisFun 2 ℝ (Fin 3)
                  ∃ Cw0 : Set (OpenPartialHomeomorph W0 (EuclideanHalfSpace 3)),
                    Cw0 ⊆ IsManifold.maximalAtlas (𝓡∂ 3) ∞ W0 ∧
                    (∀ z : W0, ∃ d ∈ Cw0, z ∈ d.source) ∧
                    (∀ d1 ∈ Cw0, ∀ d2 ∈ Cw0,
                      ∀ y ∈ (d1.symm.trans d2).source,
                        0 < LinearMap.det
                          (mfderiv (𝓡∂ 3) (𝓡∂ 3) (d1.symm.trans d2) y).toLinearMap) ∧
                    (∀ d ∈ Cw0, ∀ z ∈ d.source, ∀ n : E4, 0 < alpha0 z n →
                      0 < ambient.det (Fin.cons n (fun j : Fin 3 =>
                        (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) (incl0 ∘ d.symm) (d z)) (std3 j)))) ∧
                    ∃ (eta : ℝ) (Gamma : P.Sigma × ℝ → W0),
                      0 < eta ∧ Continuous Gamma ∧
                      (∀ p : P.Sigma, Gamma (p,0) = (bC p).val) ∧
                      (∀ (p : P.Sigma) (r : ℝ), 0 ≤ r → r < eta →
                        incl0 (Gamma (p,r)) = P.iSigma p + r • nu p) ∧
                      (∀ p : P.Sigma,
                        ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡∂ 3) ∞
                          (fun r : ℝ => Gamma (p,r)) (Set.Ici 0) 0) ∧
                      (∀ p : P.Sigma,
                        let v := mfderivWithin 𝓘(ℝ,ℝ) (𝓡∂ 3)
                          (fun r : ℝ => Gamma (p,r)) (Set.Ici 0) 0
                          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)
                        let physicalD :=
                          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (incl0 (Gamma (p,0)))).toContinuousLinearMap.comp
                            (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 (Gamma (p,0)))
                        physicalD v = nu p ∧ physicalD (-v) = -nu p ∧
                        ∀ d ∈ Cw0, Gamma (p,0) ∈ d.source →
                          let Fd : W0 → EuclideanSpace ℝ (Fin 3) :=
                            fun z => (𝓡∂ 3) (d z)
                          let Dd := (NormedSpace.fromTangentSpace (𝕜 := ℝ)
                            (Fd (Gamma (p,0)))).toContinuousLinearMap.comp
                              (mfderiv (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) Fd (Gamma (p,0)))
                          0 < (Dd v) 0 ∧ (Dd (-v)) 0 < 0) ∧
                      ∀ d ∈ C, ∀ p ∈ d.source,
                        0 < ambient.det (Fin.cons (J p (nu p))
                          (Fin.cons (-nu p) (fun j : Fin 2 =>
                            (fderiv ℝ (fun y : Plane => P.iSigma (d.symm y))
                              (d p)) (std2 j)))) := by
  classical
  intro e c m hm h2 w P
  have hParent :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualRecoveredFactoryPositiveAtlas.ball_safe_packet_actual_recovered_factory_positive_atlas
      e c m hm h2 w P
  as_aux_lemma =>
    rcases hParent with ⟨cSigma,hParent⟩
    letI : ChartedSpace Plane P.Sigma := cSigma
    refine ⟨cSigma,?_⟩
    as_aux_lemma =>
      rcases hParent with ⟨hM,hParent⟩
      letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
      refine ⟨hM,?_⟩
      as_aux_lemma =>
        rcases hParent with ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,hParent⟩
        refine ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,?_⟩
        rcases hParent with ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDeltaC,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,epsilonTube,hParent⟩
        as_aux_lemma =>
          rcases hParent with ⟨hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,E,hParent⟩
          rcases hParent with ⟨hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,hParent⟩
          as_aux_lemma =>
            rcases hParent with ⟨unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,hParent⟩
            rcases hParent with ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,Gpolar,hGpolar,hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,hParent⟩
            as_aux_lemma =>
              rcases hParent with ⟨hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,aComplex,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,hParent⟩
              rcases hParent with ⟨hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed,outIncl,hOutIncl,L,hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,hNuSmooth,hNuNormal,hParent⟩
              as_aux_lemma =>
                rcases hParent with ⟨hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage,Lbar,hLbar,hLbarAgree,Mbar,hMbar,hMbarFixed,rho,hRho,hRhoDelta,hRhoEps,gauge,hParent⟩
                rcases hParent with ⟨hGaugeSmooth,hGaugePoint,hGaugeOutside,dSmooth,hDSmooth,hDprotect,PsiRot,hPsiRotLiteral,PsiSafe,hSafeSmooth,hSafeLiteral,hSafeGerm,hSafeRay,hAvoid,Lsafe,hLsafePhase,hParent⟩
                as_aux_lemma =>
                  rcases hParent with ⟨hSafeSheet,homRotate,hHomRotateLiteral,homSafe,hHomSafeLiteral,hHomSafeFixed,
                    sigmaProtect,hSigma,hTwoSigma,hCsigma,hCsigmaClosed,hUsigma,kappa,hKappa,hKappaCompact,
                    hKappaSupport,hParent⟩
                  rcases hParent with ⟨hKappaExterior,hKappaProtected,PsiReg,hRegSmooth,hRegLiteral,hRegFixed,
                    hRegGerm,hRegRay,hRegAvoid,homReg,hHomRegLiteral,hHomRegFixed,V,hV,hVO,hFibre,hParent⟩
                  let nuInward : P.Sigma → E4 := fun p =>
                    Real.cos (2 * Real.pi * angleInfinity p) • sInfinity p +
                      Real.sin (2 * Real.pi * angleInfinity p) • quarterTurn p (sInfinity p)
                  refine ⟨nuInward,quarterTurn,PsiReg,hNuSmooth,hNuNormal,?_⟩
                  as_aux_lemma =>
                    rcases hParent with ⟨fReg,hfReg,hfPhase,hfBound,hZeroiff,hRegDf,hParent⟩
                    let S : Set E4 := P.K ∪ {x : E4 | ∃ hx : x ∉ P.K,
                      PsiReg (ULift.up (⟨x,hx⟩ : {x : E4 // x ∉ P.K})) = 1}
                    let W : Type u := ULift.{u} ↥S
                    let incl : W → E4 := fun z => z.down.val
                    rcases hParent with ⟨hClosedPage,hCompactPage,hBallPage,hCompactW,hEmbeddingW,csW,hParent⟩
                    letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
                    letI : CompactSpace W := hCompactW
                    refine ⟨csW,?_⟩
                    rcases hParent with ⟨hManifoldW,hSmoothIncl,hBoundaryW,boundaryMap,hBoundaryMap,hParent⟩
                    letI : IsManifold (𝓡∂ 3) ∞ W := hManifoldW
                    refine ⟨hManifoldW,?_⟩
                    as_aux_lemma =>
                      rcases hParent with ⟨ePage,Fd,Gd,hPageCover,hGdOpen,hFdSmooth,hAmbient,hForwardPage,hParent⟩
                      let eLift : W → OpenPartialHomeomorph W (EuclideanHalfSpace 3) :=
                        fun z => (Homeomorph.ulift : W ≃ₜ ↥S).toOpenPartialHomeomorph.trans (ePage z.down)
                      rcases hParent with ⟨hAtlas,hChosen,hParent⟩
                      let Rambient : W → E4 → EuclideanSpace ℝ (Fin 3) := fun z => Fd z.down
                      rcases hParent with ⟨hRAt,hRLocal,hSmoothBoundary,C0,hC0,hComponentAt,hAllBoundary,
                        hCompactC0,hPathC0,hParent⟩
                      refine ⟨C0,hC0,?_⟩
                      let W0 : Type u := ↥C0
                      let incl0 : W0 → E4 := fun z => incl z.val
                      rcases hParent with ⟨hCompactW0,hPathW0,hEmbedding0,hBall0,hParent⟩
                      let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
                        TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 3)
                          (s := (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W))
                      letI : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
                      rcases hParent with ⟨hM0,hSmooth0,hBoundary0,hBoundaryPhysical0,bC,hDoubleVal,
                        hPhysical0,hSmoothBoundary0,hRankW,hRank0,alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaBoundary,hParent⟩
                      letI : IsManifold (𝓡∂ 3) ∞ W0 := hM0
                      let alpha0 : W0 → (E4 →L[ℝ] ℝ) := fun z => alpha z.val
                      let ambient : Module.Basis (Fin 4) ℝ E4 :=
                        (((PiLp.basisFun 2 ℝ (Fin 2)).prod
                          (PiLp.basisFun 2 ℝ (Fin 2))).reindex
                            (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).map e.toLinearEquiv
                      let std3 : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
                        PiLp.basisFun 2 ℝ (Fin 3)
                      rcases hParent with ⟨Cw,hCwMax,hCwCover,hCwTransition,hCwFrame,
                        hAlpha0Cont,hAlpha0NZ,hAlpha0Ann,hAlphaBoundary0,
                        Cw0,hCw0Max,hCw0Cover,hCw0Transition,hCw0Frame⟩
                      refine ⟨hM0,hCompactW0,hPathW0,hEmbedding0,hBall0,hSmooth0,hRank0,
                        hBoundaryPhysical0,bC,hPhysical0,hSmoothBoundary0,alpha0,
                        hAlpha0Cont,hAlpha0NZ,hAlpha0Ann,hAlphaBoundary0,
                        Cw0,hCw0Max,hCw0Cover,hCw0Transition,hCw0Frame,?_⟩
                      as_aux_lemma =>
                        let Np : P.Sigma → Submodule ℝ E4 := normalPlane P.Sigma P.iSigma
                        let Nt := KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTotalSpace.normalTotalSpace P.Sigma P.iSigma
                        let T : Nt → E4 := fun z => P.iSigma z.val.1 + z.val.2
                        let D : Set Nt := {z | ‖z.val.2‖ < epsilonTube}
                        let U : TopologicalSpace.Opens E4 := ⟨T '' D,hU⟩
                        let Y := KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTotalSpace.unitNormalTotalSpace P.Sigma P.iSigma
                        let psiReg : C(↥(P.Kᶜ),Circle) :=
                          ⟨fun x => PsiReg (ULift.up x),PsiReg.continuous.comp continuous_uliftUp⟩
                        have hSigmaEps : sigmaProtect < epsilonTube := by
                          have hrho : rho < epsilonTube := by linarith
                          linarith
                        have hRange : Set.range P.iSigma = P.K := by
                          ext x
                          constructor
                          · rintro ⟨p,rfl⟩
                            exact p.down.property
                          · intro hx
                            exact ⟨ULift.up (⟨x,hx⟩ : ↥P.K),rfl⟩
                        have hRay : ∀ (p : P.Sigma) (r : ℝ), 0 < r → r < sigmaProtect →
                            ∀ v : E4, v ∈ Np p → ‖v‖ = 1 →
                              ∀ hx : P.iSigma p + r • v ∈ P.Kᶜ,
                                psiReg ⟨P.iSigma p + r • v,hx⟩ = 1 ↔ v = nuInward p := by
                          intro p r hr hrs v hv hvNorm hx
                          let vY : Y := ⟨(p,v),hv,hvNorm⟩
                          let rv : Set.Ioo (0 : ℝ) epsilonTube × Y :=
                            (⟨r,hr,hrs.trans hSigmaEps⟩,vY)
                          have heq : Ejoint rv = ULift.up (⟨P.iSigma p + r • v,hx⟩ : ↥(P.Kᶜ)) := by
                            apply ULift.ext
                            apply Subtype.ext
                            exact hJointFormula rv
                          change PsiReg (ULift.up (⟨P.iSigma p + r • v,hx⟩ : ↥(P.Kᶜ))) = 1 ↔ _
                          rw [← heq]
                          exact hRegRay rv hrs
                        obtain ⟨_hCollarOpen,_hKSmall,Cpage,hCpage,_hCzero,_hCKpage,_hInverseCoords⟩ :=
                          actual_positive_page_collar P.iSigma Np P.K psiReg nuInward
                            hiSmooth.continuous hNuSmooth.continuous
                            (fun p => (hNuNormal p).1) (fun p => (hNuNormal p).2)
                            hRange epsilonTube sigmaProtect hSigma hSigmaEps U H hForward hOffK hUsigma hRay
                        -- The next invocation is the actual subtype/ULift collar transport helper.
                        obtain ⟨Gamma,hGammaCont,hGammaZero,hGammaPhysical⟩ :=
                          m660_gamma_from_actual_positive_page_collar S
                            ((fun z : P.Sigma × E4 => P.iSigma z.1 + z.2) ''
                              {z : P.Sigma × E4 | z.2 ∈ Np z.1 ∧ ‖z.2‖ < sigmaProtect})
                            P.iSigma nuInward sigmaProtect hSigma Cpage hCpage
                            (fun p => (boundaryMap p).val) hBoundaryMap C0 hComponentAt
                            (fun p => (bC p).val) hDoubleVal
                        let eta : ℝ := sigmaProtect / 2
                        have hEta : 0 < eta := half_pos hSigma
                        have hPhysicalWithin (p : P.Sigma) :
                            (incl0 ∘ (fun r : ℝ => Gamma (p,r))) =ᶠ[𝓝[Set.Ici 0] 0]
                              (fun r : ℝ => P.iSigma p + r • nuInward p) := by
                          have hLt : ∀ᶠ r : ℝ in 𝓝[Set.Ici 0] 0, r < sigmaProtect / 2 :=
                            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hSigma))
                          filter_upwards [self_mem_nhdsWithin,hLt] with r hr hrl
                          exact hGammaPhysical p r hr hrl
                        have hGammaSmooth : ∀ p : P.Sigma,
                            ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡∂ 3) ∞
                              (fun r : ℝ => Gamma (p,r)) (Set.Ici 0) 0 := by
                          intro p
                          let F : ℝ → W0 := fun r => Gamma (p,r)
                          let Fval : ℝ → W := fun r => (F r).val
                          let g : ℝ → E4 := fun r => P.iSigma p + r • nuInward p
                          have hF : ContinuousWithinAt Fval (Set.Ici 0) 0 :=
                            (continuous_subtype_val.comp
                              (hGammaCont.comp (continuous_const.prodMk continuous_id))).continuousAt.continuousWithinAt
                          have hg : ContDiffAt ℝ ∞ g 0 :=
                            (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
                          have h0 : incl (Fval 0) = g 0 := by
                            change incl0 (Gamma (p,0)) = P.iSigma p + (0 : ℝ) • nuInward p
                            simp only [zero_smul,add_zero]
                            rw [hGammaZero p]
                            exact hPhysical0 p
                          have hLift : ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡∂ 3) ∞ Fval (Set.Ici 0) 0 :=
                            m660_smoothWithin_from_actual_ambient_recovery incl Fval hF g hg h0
                              (hPhysicalWithin p) (Rambient (Fval 0)) (hRAt (Fval 0)) (hRLocal (Fval 0))
                          exact m660_smoothWithin_lift_to_open
                            (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W) F hLift
                        refine ⟨eta,Gamma,hEta,hGammaCont,hGammaZero,hGammaPhysical,hGammaSmooth,?_,?_⟩
                        · intro p
                          let F : ℝ → W0 := fun r => Gamma (p,r)
                          let v := (mfderivWithin 𝓘(ℝ,ℝ) (𝓡∂ 3) F (Set.Ici 0) 0)
                            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)
                          let physicalD := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (incl0 (F 0))).toContinuousLinearMap.comp
                            (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 (F 0))
                          have hAt0 : incl0 (F 0) = P.iSigma p := by
                            change incl0 (Gamma (p,0)) = P.iSigma p
                            rw [hGammaZero p]
                            exact hPhysical0 p
                          have hVelocity : physicalD v = nuInward p :=
                            m660_physical_derivative_of_smooth_curve incl0 hSmooth0 F (hGammaSmooth p)
                              (P.iSigma p) (nuInward p) hAt0 (hPhysicalWithin p)
                          refine ⟨hVelocity,?_,?_⟩
                          · rw [map_neg,hVelocity]
                          · intro d hd hw
                            exact m660_actual_radial_coordinate_strict P.iSigma hiSmooth hiImm C hCover hMax
                              incl0 hSmooth0 (fun p => (bC p).val) hSmoothBoundary0 hPhysical0
                              (fun p => (bC p).property) nuInward hNuNormal p F (hGammaZero p)
                              (hGammaSmooth p) hVelocity d (hCw0Max hd) hw
                        · intro d hd p hp
                          have hDet := M660PositiveNormalBoundaryBridge.same_rotated_normal_boundary_det_pos
                            P.iSigma hiSmooth hiImm C e oN quarterTurn sInfinity nuInward
                            (fun p => 2 * Real.pi * angleInfinity p)
                            hActions.2.1 (fun p F hF => hActions.2.2.1 p F hF) hPointBasis
                            (fun p => rfl) p d hd hp
                          have hTail :
                              (fun j : Fin 2 => (fderiv ℝ (fun y : Plane => P.iSigma (d.symm y)) (d p))
                                ((PiLp.basisFun 2 ℝ (Fin 2)) j)) =
                              Fin.cons ((fderiv ℝ (fun y : Plane => P.iSigma (d.symm y)) (d p))
                                ((PiLp.basisFun 2 ℝ (Fin 2)) 0))
                                (fun _ : Fin 1 => (fderiv ℝ (fun y : Plane => P.iSigma (d.symm y)) (d p))
                                  ((PiLp.basisFun 2 ℝ (Fin 2)) 1)) := by
                            funext j
                            fin_cases j <;> rfl
                          rw [hTail]
                          exact hDet

end KnotHolonomy.ProofExecution20261021.Task0304ActualSameFactoryOutwardBoundary
