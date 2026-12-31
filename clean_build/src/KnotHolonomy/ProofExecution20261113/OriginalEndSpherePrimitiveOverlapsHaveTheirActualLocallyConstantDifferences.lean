import KnotHolonomy.Family.KnotExterior
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section

open Set Filter Topology Manifold Bundle
open scoped Manifold ContDiff
open KnotHolonomy.Unknotting.KnotType
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndSpherePrimitiveOverlapsHaveTheirActualLocallyConstantDifferences

def ExpectedWholeB2337 : Prop :=
  ∀ (K : Representative) (p : S3) (O : Set S3), IsOpen O → p ∈ O →
    ∃ W : Set S3, IsOpen W ∧ p ∈ W ∧ W ⊆ O ∧
      IsPathConnected (W \ range K) ∧ W ⊆ closure (W \ range K) ∧
      ∀ (f g : S3 → ℝ), ContinuousOn f O → ContinuousOn g O →
        (∀ q ∈ O \ range K,
          MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f q ∧
          MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g q ∧
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g q) →
        ∀ q ∈ W, f q - g q = f p - g p

open KnotHolonomy.Family.KnotNormalTwoFrame (E2)
open KnotHolonomy.Family.KnotTubeMap (E1 E3 Source tubeMap_zero)
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExterior (closedTubeMap_mem_knotImage_iff)

private theorem puncturedNormalBall_pathConnected {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball (0 : E2) r \ {0}) := by
  have hrank : 1 < Module.rank ℝ E2 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let scale : E2 × ℝ → E2 := fun z => z.2 • z.1
  have hscale : Continuous scale := continuous_snd.smul continuous_fst
  have hsphere := isPathConnected_sphere hrank (0 : E2) (r := 1) zero_le_one
  have hinterval : IsPathConnected (Ioo (0 : ℝ) r) :=
    (convex_Ioo (𝕜 := ℝ) 0 r).isPathConnected (nonempty_Ioo.mpr hr)
  have himage :
      scale '' (Metric.sphere (0 : E2) 1 ×ˢ Ioo (0 : ℝ) r) = Metric.ball (0 : E2) r \ {0} := by
    ext v
    constructor
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      have hnorm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      have htu : ‖scale (u, t)‖ = t := by
        simp [scale, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hnorm]
      exact ⟨by simpa [Metric.mem_ball, dist_zero_right, htu] using ht.2,
        by simpa using (norm_pos_iff.mp (by rw [htu]; exact ht.1) : scale (u, t) ≠ 0)⟩
    · intro hv
      let z : ({0}ᶜ : Set E2) := ⟨v, hv.2⟩
      let h := homeomorphUnitSphereProd E2
      have ht : ((h z).2 : ℝ) ∈ Ioo (0 : ℝ) r := by
        refine ⟨(h z).2.2, ?_⟩
        simpa [h, z, Metric.mem_ball, dist_zero_right] using hv.1
      refine ⟨((h z).1, (h z).2), ⟨(h z).1.2, ht⟩, ?_⟩
      exact congrArg Subtype.val (h.symm_apply_apply z)
  rw [← himage]
  exact (hsphere.prod hinterval).image hscale

private theorem normalBall_subset_closure_punctured (r : ℝ) :
    Metric.ball (0 : E2) r ⊆ closure (Metric.ball (0 : E2) r \ {0}) := by
  have hdense : Dense ({0}ᶜ : Set E2) :=
    dense_iff_closure_eq.mpr (closure_compl_singleton (0 : E2))
  rw [Set.sdiff_eq]
  exact hdense.open_subset_closure_inter Metric.isOpen_ball

private theorem smallRegularConnectedNeighborhood
    (K : Representative) (p : S3) (O : Set S3) (hO : IsOpen O) (hp : p ∈ O) :
    ∃ W : Set S3, IsOpen W ∧ p ∈ W ∧ W ⊆ O ∧
      IsPathConnected (W \ range K) ∧ W ⊆ closure (W \ range K) := by
  classical
  by_cases haxis : p ∈ range K
  · obtain ⟨s, rfl⟩ := haxis
    let e := tubularHomeomorph K
    have he0 : e (s, 0) = K s := tubeMap_zero K s
    have hs0 : (s, (0 : E2)) ∈ e.source := by
      change (s, (0 : E2)) ∈ radialDomain (tubeRadius K)
      change ‖(0 : E2)‖ < tubeRadius K
      simpa only [norm_zero] using tubeRadius_pos K
    have hN := (e.isOpen_inter_preimage hO).mem_nhds
      (show (s, (0 : E2)) ∈ e.source ∩ e ⁻¹' O from ⟨hs0, by change e (s, 0) ∈ O; rwa [he0]⟩)
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hN
    let : LocallyPathConnectedSpace Circle := ChartedSpace.locallyPathConnectedSpace E1 Circle
    obtain ⟨A, ⟨hAo, hsA, hAc⟩, hAU⟩ := (isOpen_isPathConnected_basis s).mem_iff.mp hU
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
    let D := A ×ˢ Metric.ball (0 : E2) r
    let R := A ×ˢ (Metric.ball (0 : E2) r \ {0})
    let W := e '' D
    have hD : D ⊆ e.source ∩ e ⁻¹' O := (Set.prod_mono hAU hrV).trans hUV
    have hR : R ⊆ D := Set.prod_mono_right sdiff_subset
    have hWreg : W \ range K = e '' R := by
      have haxis_iff (a : Source) (ha : a ∈ D) : e a ∈ range K ↔ a.2 = 0 := by
        exact closedTubeMap_mem_knotImage_iff K ⟨a, tubeDomain_subset_closed K (hD ha).1⟩
      ext q
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hq⟩
        exact ⟨a, ⟨ha.1, ha.2, by simpa using mt (haxis_iff a ha).2 hq⟩, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, hR ha, rfl⟩, mt (haxis_iff a (hR ha)).1 (by simpa using ha.2.2)⟩
    refine ⟨W, e.isOpen_image_of_subset_source (hAo.prod Metric.isOpen_ball)
      (hD.trans inter_subset_left), ⟨(s, 0), ⟨hsA, Metric.mem_ball_self hr⟩, he0⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact (hD ha).2
    · rw [hWreg]
      exact (hAc.prod (puncturedNormalBall_pathConnected hr)).image'
        (e.continuousOn.mono (hR.trans (hD.trans inter_subset_left)))
    · rw [hWreg]
      rintro _ ⟨a, ha, rfl⟩
      have hclosure : a ∈ closure R := by
        change a ∈ closure (A ×ˢ (Metric.ball (0 : E2) r \ {0}))
        rw [closure_prod_eq]
        exact ⟨subset_closure ha.1, normalBall_subset_closure_punctured r ha.2⟩
      exact mem_closure_image (e.continuousOn.continuousAt (e.open_source.mem_nhds (hD ha).1)) hclosure
  · have hreg := hO.sdiff (KnotHolonomy.Family.KnotComplement.image_isClosed K)
    let : LocallyPathConnectedSpace S3 := ChartedSpace.locallyPathConnectedSpace E3 S3
    obtain ⟨W, ⟨hWo, hpW, hWc⟩, hW⟩ :=
      (isOpen_isPathConnected_basis p).mem_iff.mp (hreg.mem_nhds ⟨hp, haxis⟩)
    have heq : W \ range K = W :=
      subset_antisymm sdiff_subset (fun _ hq => ⟨hq, (hW hq).2⟩)
    refine ⟨W, hWo, hpW, hW.trans sdiff_subset, ?_, ?_⟩
    · rwa [heq]
    · rw [heq]
      exact subset_closure


private theorem chartDifference_hasFDeriv_zero
    (p : S3) (v : E3) (f g : S3 → ℝ)
    (hv : v ∈ (extChartAt (𝓡 3) p).target)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f ((extChartAt (𝓡 3) p).symm v))
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g ((extChartAt (𝓡 3) p).symm v))
    (hEq : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f ((extChartAt (𝓡 3) p).symm v) =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g ((extChartAt (𝓡 3) p).symm v)) :
    HasFDerivAt ((f - g) ∘ (extChartAt (𝓡 3) p).symm) (0 : E3 →L[ℝ] ℝ) v := by
  let e := extChartAt (𝓡 3) p
  have hvinv : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) e.symm v :=
    (mdifferentiableOn_extChartAt_symm (I := 𝓡 3) (x := p) v hv).mdifferentiableAt
      ((isOpen_extChartAt_target (I := 𝓡 3) p).mem_nhds hv)
  let d : E3 →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (e.symm v) : E3 →L[ℝ] ℝ).comp
    (mfderiv 𝓘(ℝ, E3) (𝓡 3) e.symm v : E3 →L[ℝ] E3)
  have hF : HasFDerivAt (f ∘ e.symm) d v :=
    (hf.hasMFDerivAt.comp v hvinv.hasMFDerivAt).hasFDerivAt
  have hG : HasFDerivAt (g ∘ e.symm) d v :=
    ((hg.hasMFDerivAt.congr_mfderiv hEq.symm).comp v hvinv.hasMFDerivAt).hasFDerivAt
  have hsub := hF.sub hG
  rw [sub_self d] at hsub
  exact hsub

private theorem difference_locallyConstant_on_regular
    {U : Set S3} (hU : IsOpen U) (f g : S3 → ℝ)
    (hderiv : ∀ x ∈ U,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x ∧
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x) :
    IsLocallyConstant (fun x : U => f x - g x) := by
  apply (IsLocallyConstant.iff_exists_open _).2
  intro x
  let e := extChartAt (𝓡 3) (x : S3)
  have hx : (x : S3) ∈ e.source := mem_extChartAt_source _
  have ht : IsOpen e.target := isOpen_extChartAt_target _
  have hV : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
    (continuousOn_extChartAt_symm (x : S3)).isOpen_inter_preimage ht hU
  have hVx : e x ∈ e.target ∩ e.symm ⁻¹' U := by
    refine ⟨e.map_source hx, ?_⟩
    change e.symm (e x) ∈ U
    rw [e.left_inv hx]
    exact x.2
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hVx)
  let B : Set E3 := Metric.ball (e x) r
  let F : E3 → ℝ := (f - g) ∘ e.symm
  have hDB (v : E3) (hv : v ∈ B) : HasFDerivAt F (0 : E3 →L[ℝ] ℝ) v := by
    obtain ⟨hf, hg, hEq⟩ := hderiv (e.symm v) (hrV hv).2
    exact chartDifference_hasFDeriv_zero x v f g (hrV hv).1 hf hg hEq
  have hBo : IsOpen B := Metric.isOpen_ball
  have hBc : IsPreconnected B := (convex_ball (e x) r).isPreconnected
  have hBd : DifferentiableOn ℝ F B := fun v hv => (hDB v hv).differentiableAt.differentiableWithinAt
  have hBz : EqOn (fderiv ℝ F) 0 B := fun v hv => (hDB v hv).fderiv
  have hcenter : e x ∈ B := Metric.mem_ball_self hr
  have hopen : IsOpen (e.source ∩ e ⁻¹' B) :=
    isOpen_extChartAt_preimage' (I := 𝓡 3) (x : S3) hBo
  refine ⟨(Subtype.val : U → S3) ⁻¹' (e.source ∩ e ⁻¹' B),
    hopen.preimage continuous_subtype_val, ⟨hx, hcenter⟩, ?_⟩
  intro y hy
  have hy' : (y : S3) ∈ e.source ∩ e ⁻¹' B := hy
  have hEq := hBo.is_const_of_fderiv_eq_zero hBc hBd hBz hy'.2 hcenter
  change f (e.symm (e y)) - g (e.symm (e y)) = f (e.symm (e x)) - g (e.symm (e x)) at hEq
  rwa [e.left_inv hy'.1, e.left_inv hx] at hEq

/-- The two continuous local primitives have a constant difference on a smaller
actual neighborhood whenever their manifold derivatives agree off the actual knot. -/
theorem the_same_end_sphere_primitive_overlaps_have_locally_constant_differences :
    ExpectedWholeB2337 := by
  intro K p O hO hp
  obtain ⟨W, hWo, hpW, hWO, hWc, hWd⟩ := smallRegularConnectedNeighborhood K p O hO hp
  refine ⟨W, hWo, hpW, hWO, hWc, hWd, ?_⟩
  intro f g hf hg hderiv
  let U := W \ range K
  have hU : IsOpen U := hWo.sdiff (KnotHolonomy.Family.KnotComplement.image_isClosed K)
  have hlocal : IsLocallyConstant (fun x : U => f x - g x) :=
    difference_locallyConstant_on_regular hU f g
      (fun x hx => hderiv x ⟨hWO hx.1, hx.2⟩)
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hWc.isConnected.isPreconnected
  obtain ⟨u, hu⟩ := hWc.nonempty
  have heq : EqOn (f - g) (fun _ => f u - g u) U :=
    fun x hx => hlocal.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨u, hu⟩
  have hWal := heq.of_subset_closure ((hf.sub hg).mono hWO) continuousOn_const sdiff_subset hWd
  intro q hq
  exact (hWal hq).trans (hWal hpW).symm


end KnotHolonomy.ProofExecution20261113.OriginalEndSpherePrimitiveOverlapsHaveTheirActualLocallyConstantDifferences
