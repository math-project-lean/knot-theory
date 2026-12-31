import KnotHolonomy.ProofExecution20261021.Task0304ActualCodimensionTwoNormalChart
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
Orientation correction for the actual codimension-two chart.

The parameter e fixes the ambient coordinate identification, hence the ambient
orientation used for the displayed real determinant. It is an explicit later
orientation choice, not an extra hypothesis on the original surface packet.
Only the normal-coordinate Plane is reparameterized: the actual N and the
actual partial homeomorphism supplied by the parent theorem are composed with
the same linear coordinate change. The correction is either the identity or
reflection across the first coordinate axis of the actual Plane.

The actual block derivative is positive at the centre, and the chart is further
restricted to an open neighbourhood on which its actual derivative stays positive.
The normal space remains normal to the actual tangent only at that centre. This theorem
does not construct a global normal frame, isolate the whole original surface,
or construct mu, a global Phi, W, or a boundary/filling theorem.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Function Filter
open scoped Topology ContDiff InnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualOrientedNormalChart

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Unknotting
open KnotHolonomy.ProofExecution20261021.Task0304ActualCodimensionTwoNormalChart

private def normalCoordinateReflection : Plane ≃L[ℝ] Plane :=
  (ℝ ∙ (EuclideanSpace.basisFun (Fin 2) ℝ) 0).reflection.toContinuousLinearEquiv

private theorem normalCoordinateReflection_det :
    LinearMap.det normalCoordinateReflection.toLinearMap = -1 := by
  let v : Plane := (EuclideanSpace.basisFun (Fin 2) ℝ) 0
  let K : Submodule ℝ Plane := ℝ ∙ v
  have hv : v ≠ 0 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ne_zero 0
  have hq : Module.finrank ℝ Kᗮ = 1 := by
    apply Submodule.finrank_add_finrank_orthogonal' (K := K) (n := 1)
    simp only [K, finrank_span_singleton hv, Plane, finrank_euclideanSpace_fin]
  change LinearMap.det K.reflection.toLinearMap = -1
  rw [Submodule.det_reflection, hq]
  norm_num

private theorem positive_normal_reparameterization
    (C : (Plane × Plane) →L[ℝ] (Plane × Plane))
    (hC : LinearMap.det C.toLinearMap ≠ 0) :
    ∃ r : Plane ≃L[ℝ] Plane,
      (r = ContinuousLinearEquiv.refl ℝ Plane ∨ r = normalCoordinateReflection) ∧
      0 < LinearMap.det
        (C.comp ((ContinuousLinearEquiv.refl ℝ Plane).prodCongr r).symm.toContinuousLinearMap).toLinearMap := by
  classical
  by_cases hp : 0 < LinearMap.det C.toLinearMap
  · refine ⟨ContinuousLinearEquiv.refl ℝ Plane, Or.inl rfl, ?_⟩
    have hD :
        (ContinuousLinearEquiv.refl ℝ Plane).prodCongr
          (ContinuousLinearEquiv.refl ℝ Plane) =
            ContinuousLinearEquiv.refl ℝ (Plane × Plane) := by
      apply ContinuousLinearEquiv.ext
      rfl
    rw [hD]
    simpa using hp
  · let D : (Plane × Plane) ≃L[ℝ] (Plane × Plane) :=
      (ContinuousLinearEquiv.refl ℝ Plane).prodCongr normalCoordinateReflection
    have hD : LinearMap.det D.toLinearMap = -1 := by
      change LinearMap.det
        (LinearMap.prodMap (LinearMap.id : Plane →ₗ[ℝ] Plane)
          normalCoordinateReflection.toLinearMap) = -1
      rw [LinearMap.det_prodMap, LinearMap.det_id,
        normalCoordinateReflection_det, one_mul]
    have hDi : LinearMap.det D.symm.toLinearMap = -1 := by
      change LinearMap.det D.toLinearEquiv.symm.toLinearMap = -1
      rw [LinearEquiv.det_coe_symm D.toLinearEquiv, hD]
      norm_num
    refine ⟨normalCoordinateReflection, Or.inr rfl, ?_⟩
    change 0 < LinearMap.det (C.toLinearMap.comp D.symm.toLinearMap)
    rw [LinearMap.det_comp, hDi]
    have hn : LinearMap.det C.toLinearMap < 0 :=
      (lt_or_gt_of_ne hC).resolve_right hp
    linarith

/-- The actual local normal chart, with its normal coordinates reflected if
necessary so that the derivative of its literal inverse has positive determinant
at the centre in the explicit ambient coordinates e, and restrict the chart so
that the actual derivative is positive on its entire returned target. No orientation
of the original packet, all-patch normality, or global tubular object is assumed. -/
theorem actual_oriented_normal_chart
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (f : Plane → SphereChart.E4) (U : Set Plane)
    (hU : IsOpen U) (h0 : (0 : Plane) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U)
    (L : Plane →L[ℝ] SphereChart.E4)
    (hder : HasFDerivAt f L 0) (hinj : Injective L) :
    ∃ N : Plane →L[ℝ] SphereChart.E4,
      Injective N ∧ (∀ u v, inner ℝ (L u) (N v) = 0) ∧
      HasFDerivAt (fun z : Plane × Plane => f z.1 + N z.2)
        (L.comp (ContinuousLinearMap.fst ℝ Plane Plane) +
          N.comp (ContinuousLinearMap.snd ℝ Plane Plane)) (0,0) ∧
      0 < LinearMap.det
        (e.symm.toContinuousLinearMap.comp
          (L.comp (ContinuousLinearMap.fst ℝ Plane Plane) +
            N.comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap ∧
      ∃ E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane),
        f 0 ∈ E.source ∧ E (f 0) = (0,0) ∧
        (∀ z, E.symm z = f z.1 + N z.2) ∧
        E.target ⊆ Prod.fst ⁻¹' U ∧
        ContDiffOn ℝ ∞ E E.source ∧
        ContDiffOn ℝ ∞ E.symm E.target ∧
        (∀ z ∈ E.target,
          0 < LinearMap.det
            (e.symm.toContinuousLinearMap.comp
              (fderiv ℝ (fun w : Plane × Plane => f w.1 + N w.2) z)).toLinearMap) ∧
        _root_.Topology.IsOpenEmbedding
          (fun z : ↥E.target => f z.val.1 + N z.val.2) ∧
        (∀ y ∈ E.source,
          y ∈ f '' {u : Plane | (u,0) ∈ E.target} ↔ (E y).2 = 0) := by
  classical
  obtain ⟨N,hNinj,hNorth,E,hEsrc,hEzero,hElit,hEU,hEsmooth,hEis,
    _hEemb,_hEzeroiff⟩ :=
    actual_codimension_two_normal_chart f U hU h0 hf L hder hinj
  let B : (Plane × Plane) →L[ℝ] SphereChart.E4 :=
    L.comp (ContinuousLinearMap.fst ℝ Plane Plane) +
      N.comp (ContinuousLinearMap.snd ℝ Plane Plane)
  have hBker (z : Plane × Plane) (hz : B z = 0) : z = 0 := by
    have hs : L z.1 + N z.2 = 0 := hz
    have hi : inner ℝ (L z.1) (L z.1) = 0 := by
      have ht := congrArg (fun w => inner ℝ (L z.1) w) hs
      simpa only [inner_add_right, hNorth, inner_zero_right, add_zero] using ht
    have hLu : L z.1 = 0 := inner_self_eq_zero.mp hi
    have hu : z.1 = 0 := hinj (hLu.trans (map_zero L).symm)
    have hNv : N z.2 = 0 := by simpa only [hLu, zero_add] using hs
    have hv : z.2 = 0 := hNinj (hNv.trans (map_zero N).symm)
    exact Prod.ext hu hv
  have hBinj : Injective B := by
    intro z w hzw
    apply sub_eq_zero.mp
    apply hBker
    rw [map_sub, hzw, sub_self]
  let C : (Plane × Plane) →L[ℝ] (Plane × Plane) :=
    e.symm.toContinuousLinearMap.comp B
  have hCinj : Injective C := e.symm.injective.comp hBinj
  have hCdet : LinearMap.det C.toLinearMap ≠ 0 := by
    intro hdet
    have hlt := LinearMap.bot_lt_ker_of_det_eq_zero hdet
    have hk : C.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr hCinj
    rw [hk] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨r,_hrchoice,hrpos⟩ := positive_normal_reparameterization C hCdet
  let D : (Plane × Plane) ≃L[ℝ] (Plane × Plane) :=
    (ContinuousLinearEquiv.refl ℝ Plane).prodCongr r
  let N' : Plane →L[ℝ] SphereChart.E4 := N.comp r.symm.toContinuousLinearMap
  let E' : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane) :=
    E.transHomeomorph D.toHomeomorph
  have hN' : Injective N' := hNinj.comp r.symm.injective
  have hE'lit (z : Plane × Plane) : E'.symm z = f z.1 + N' z.2 := by
    change E.symm (D.symm z) = f z.1 + N' z.2
    rw [hElit]
    rfl
  have hE'U : E'.target ⊆ Prod.fst ⁻¹' U := by
    intro z hz
    change (D.symm z).1 ∈ U
    exact hEU (show D.symm z ∈ E.target from hz)
  have hBcomp :
      e.symm.toContinuousLinearMap.comp
        (L.comp (ContinuousLinearMap.fst ℝ Plane Plane) +
          N'.comp (ContinuousLinearMap.snd ℝ Plane Plane)) =
            C.comp D.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  let Phi : Plane × Plane → SphereChart.E4 := fun z => f z.1 + N' z.2
  have hPhiDer : HasFDerivAt Phi
      (L.comp (ContinuousLinearMap.fst ℝ Plane Plane) +
        N'.comp (ContinuousLinearMap.snd ℝ Plane Plane)) (0,0) := by
    exact (hder.comp (0,0) (hasFDerivAt_fst (p := (0,0)))).add
      (N'.hasFDerivAt.comp (0,0) (hasFDerivAt_snd (p := (0,0))))
  have hCenterPos :
      0 < LinearMap.det
        (e.symm.toContinuousLinearMap.comp
          (L.comp (ContinuousLinearMap.fst ℝ Plane Plane) +
            N'.comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap := by
    rw [hBcomp]
    exact hrpos
  have hE'center : E' (f 0) = (0,0) := by
    change D (E (f 0)) = (0,0)
    rw [hEzero]
    exact map_zero D
  have hE'smooth : ContDiffOn ℝ ∞ E' E'.source :=
    hEsmooth.continuousLinearMap_comp D.toContinuousLinearMap
  have hE'is : ContDiffOn ℝ ∞ E'.symm E'.target :=
    hEis.comp_continuousLinearMap D.symm.toContinuousLinearMap
  have hPhi0 : ContDiffAt ℝ ∞ Phi (0,0) := by
    exact (((hf 0 h0).contDiffAt (hU.mem_nhds h0)).comp (0,0) contDiffAt_fst).add
      (N'.contDiff.contDiffAt.comp (0,0) contDiffAt_snd)
  let J : (Plane × Plane) → ((Plane × Plane) →L[ℝ] (Plane × Plane)) :=
    fun z => e.symm.toContinuousLinearMap.comp (fderiv ℝ Phi z)
  have hJcont : ContinuousAt J (0,0) := by
    exact ((ContinuousLinearMap.compL ℝ (Plane × Plane) SphereChart.E4
      (Plane × Plane)) e.symm.toContinuousLinearMap).continuous.continuousAt.comp
        (hPhi0.continuousAt_fderiv (by simp))
  have hdetcont : ContinuousAt (fun z => LinearMap.det (J z).toLinearMap) (0,0) :=
    ContinuousLinearMap.continuous_det.continuousAt.comp hJcont
  have hJpos : 0 < LinearMap.det (J (0,0)).toLinearMap := by
    change 0 < LinearMap.det
      (e.symm.toContinuousLinearMap.comp (fderiv ℝ Phi (0,0))).toLinearMap
    rw [hPhiDer.fderiv]
    exact hCenterPos
  have hnear : ∀ᶠ z in 𝓝 ((0,0) : Plane × Plane),
      0 < LinearMap.det (J z).toLinearMap :=
    hdetcont.eventually (Ioi_mem_nhds hJpos)
  obtain ⟨V,hVsub,hVopen,hV0⟩ := mem_nhds_iff.mp hnear
  let F : OpenPartialHomeomorph (Plane × Plane) SphereChart.E4 :=
    E'.symm.restrOpen V hVopen
  have hF0 : ((0,0) : Plane × Plane) ∈ F.source := by
    refine ⟨?_,hV0⟩
    simpa only [OpenPartialHomeomorph.symm_source, hE'center] using E'.map_source hEsrc
  have hFlit (z : Plane × Plane) : F z = f z.1 + N' z.2 := hE'lit z
  have hFval0 : F (0,0) = f 0 := by
    rw [hFlit]
    simp only [map_zero, add_zero]
  have hFsrcU : F.source ⊆ Prod.fst ⁻¹' U := fun z hz => hE'U hz.1
  have hFtarget : F.target ⊆ E'.source := fun y hy => hy.1
  refine ⟨N',hN',?_,hPhiDer,hCenterPos,F.symm,?_,?_,hFlit,
    hFsrcU,?_,?_,?_,?_,?_⟩
  · intro u v
    exact hNorth u (r.symm v)
  · simpa only [OpenPartialHomeomorph.symm_source, hFval0] using F.map_source hF0
  · simpa only [hFval0] using F.left_inv hF0
  · exact hE'smooth.mono hFtarget
  · exact hE'is.mono (fun z hz => hz.1)
  · intro z hz
    exact hVsub hz.2
  · rw [OpenPartialHomeomorph.symm_target]
    have hEmbed : _root_.Topology.IsOpenEmbedding (fun z : ↥F.source => F z) :=
      F.isOpenEmbedding_restrict
    have hFun : (fun z : ↥F.source => F z) =
        (fun z : ↥F.source => f z.val.1 + N' z.val.2) := by
      funext z
      exact hFlit z.val
    rw [hFun] at hEmbed
    exact hEmbed
  · intro y hy
    constructor
    · rintro ⟨u,hu,huy⟩
      have hleft := F.left_inv hu
      have hval : F (u,0) = f u := by
        rw [hFlit]
        simp only [map_zero, add_zero]
      rw [hval,huy] at hleft
      exact congrArg Prod.snd hleft
    · intro hn
      have hz : F.symm y ∈ F.source := F.map_target hy
      have hp : ((F.symm y).1,(0 : Plane)) = F.symm y :=
        Prod.ext rfl hn.symm
      refine ⟨(F.symm y).1,?_,?_⟩
      · change ((F.symm y).1,(0 : Plane)) ∈ F.source
        rw [hp]
        exact hz
      · calc
          f (F.symm y).1 = F (F.symm y) := by
            simp only [hFlit, hn, map_zero, add_zero]
          _ = y := F.right_inv hy

end KnotHolonomy.ProofExecution20261021.Task0304ActualOrientedNormalChart
