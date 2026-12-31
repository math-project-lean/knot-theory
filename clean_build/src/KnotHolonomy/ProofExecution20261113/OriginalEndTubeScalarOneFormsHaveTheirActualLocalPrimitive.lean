import KnotHolonomy.Dots.Development.SphereIntegration.TubeSourceCover
import KnotHolonomy.Dots.Development.SphereIntegration.TubeLongitudeCoverFrame
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverFiniteDeck
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverMeasure
import KnotHolonomy.Dots.Development.FlatCorrespondence.LocalPoincare

noncomputable section

open Set Function Manifold Bundle
open scoped Manifold ContDiff
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SingularAnalysis SphereIntegration FlatCorrespondence
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndTubeScalarOneFormsHaveTheirActualLocalPrimitive

def ExpectedWholeB2336 : Prop :=
  ∀ (K : Representative) (n : ℕ) (s : Circle) (r : ℝ),
    0 < n → 0 < r → r ≤ tubeRadius K →
    let E := ℝ × E2
    let U : Set E := Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
    let Ureg := {x ∈ U | x.2 ≠ 0}
    let Φ := fun x : E => tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let V := Φ '' U
    let Vreg := Φ '' Ureg
    let R := fun (c : CompatibleCover.deckSubgroup n) (x : E) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    IsOpen V ∧ IsOpen Vreg ∧ ContinuousOn Φ U ∧
    (∀ x y : E, x ∈ U → y ∈ U → (Φ x = Φ y ↔
      ∃ c : CompatibleCover.deckSubgroup n, R c x = y)) ∧
    ∀ (a : E → E →L[ℝ] ℝ),
      ContDiffOn ℝ ∞ a U →
      (∀ x ∈ U, ∀ v w : E, fderiv ℝ a x v w = fderiv ℝ a x w v) →
      (∀ (c : CompatibleCover.deckSubgroup n) (x : E), x ∈ U →
        ∀ v : E, a (R c x) (R c v) = a x v) →
      let F := segmentPrimitive a (0 : E)
      F 0 = 0 ∧ ContDiffOn ℝ ∞ F U ∧
      (∀ x ∈ U, HasFDerivAt F (a x) x) ∧
      (∀ (c : CompatibleCover.deckSubgroup n) (x : E), x ∈ U → F (R c x) = F x) ∧
      ∃ g : S3 → ℝ, ContinuousOn g V ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ,ℝ) ∞ g Vreg ∧
        g (Φ 0) = 0 ∧ (∀ x ∈ U, g (Φ x) = F x) ∧
        (∀ x ∈ Ureg, ∀ v : E,
          mfderiv (𝓡 3) 𝓘(ℝ,ℝ) g (Φ x)
            (mfderiv 𝓘(ℝ,E) (𝓡 3) Φ x
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) = a x v) ∧
        (∀ g' : S3 → ℝ, (∀ x ∈ U, g' (Φ x) = F x) → EqOn g' g V)


open Filter
open scoped _root_.Topology
open KnotHolonomy.Unknotting.DiagramEquivalence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open private local_diff_of_full_charts from KnotHolonomy.Family.KnotTubeMap

private theorem longitude_local_diffeomorph (s : Circle) (x : ℝ × E2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × E2) sourceModel ∞ (tubeLongitudeCover s) x := by
  let : ChartedSpace (E1 × E2) Source :=
    inferInstanceAs (ChartedSpace (ModelProd E1 E2) Source)
  let : IsManifold 𝓘(ℝ, E1 × E2) ∞ Source := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod Circle E2
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  let y : Source := tubeLongitudeCover s x
  let c : OpenPartialHomeomorph (ℝ × E2) (ℝ × E2) := chartAt (ℝ × E2) x
  let d : OpenPartialHomeomorph Source (E1 × E2) := chartAt (E1 × E2) y
  have hc : c.target = univ := rfl
  have hd : d.target = univ := by
    change ((stereographic' (E := ℂ) 1 (-y.1)).prod (OpenPartialHomeomorph.refl E2)).target = univ
    simp
  have hSmooth := tubeLongitudeCover_contMDiff s
  obtain ⟨e, he⟩ := tubeLongitudeCover_mfderiv_isInvertible s x
  have hBij : Bijective (mfderiv 𝓘(ℝ, ℝ × E2) sourceModel (tubeLongitudeCover s) x) := by
    rw [← he, ContinuousLinearEquiv.coe_coe]
    exact e.bijective
  rw [sourceModel_eq] at hSmooth hBij ⊢
  exact local_diff_of_full_charts (tubeLongitudeCover s) hSmooth x hBij c d hc hd
    (mem_chart_source (ℝ × E2) x) (mem_chart_source (E1 × E2) y)
    contMDiffOn_chart contMDiffOn_chart_symm contMDiffOn_chart contMDiffOn_chart_symm

private theorem normal_cover_branch {n : ℕ} (hn : n ≠ 0) {z : E2} (hz : z ≠ 0) :
    ∃ e : OpenPartialHomeomorph E2 E2,
      (e : E2 → E2) = NormalCone.coverMap n ∧ z ∈ e.source ∧
      ContDiffAt ℝ ∞ e.symm (NormalCone.coverMap n z) := by
  let L : E2 ≃L[ℝ] E2 :=
    (LinearMap.linearEquivOfInjective (fderiv ℝ (NormalCone.coverMap n) z).toLinearMap
      (NormalCone.coverMap_fderiv_injective hn hz) rfl).toContinuousLinearEquiv
  have hs := NormalCone.coverMap_contDiffAt n hz
  have hd : HasFDerivAt (NormalCone.coverMap n) (L : E2 →L[ℝ] E2) z :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  let e := hs.toOpenPartialHomeomorph (NormalCone.coverMap n) hd (by simp)
  exact ⟨e, rfl, hs.mem_toOpenPartialHomeomorph_source hd (by simp),
    hs.to_localInverse hd (by simp)⟩

private theorem cover_zero (n : ℕ) : NormalCone.coverMap n 0 = 0 := by
  simp [NormalCone.coverMap]

private theorem normal_cover_isOpenMap {n : ℕ} (hn : n ≠ 0) :
    IsOpenMap (NormalCone.coverMap n) := by
  intro W hW
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z, hzW, rfl⟩
  by_cases hz : z = 0
  · subst z
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW 0 hzW
    rw [cover_zero]
    refine mem_of_superset (Metric.ball_mem_nhds 0 hε) ?_
    intro w hw
    obtain ⟨u, hu⟩ := NormalCone.coverMap_surjective hn w
    refine ⟨u, hball ?_, hu⟩
    rw [mem_ball_zero_iff, ← NormalCone.coverMap_norm n u, hu]
    exact mem_ball_zero_iff.mp hw
  · obtain ⟨e, he, hze, _⟩ := normal_cover_branch hn hz
    have hOpen := e.isOpen_image_of_subset_source (hW.inter e.open_source)
      (show W ∩ e.source ⊆ e.source from inter_subset_right)
    have hMem : NormalCone.coverMap n z ∈ e '' (W ∩ e.source) :=
      ⟨z, ⟨hzW, hze⟩, congrFun he z⟩
    refine mem_of_superset (hOpen.mem_nhds hMem) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hw.1, (congrFun he w).symm⟩

private theorem longitude_fiber {s : Circle} {x y : ℝ × E2}
    (hx : x.1 ∈ Ioo (-Real.pi) Real.pi) (hy : y.1 ∈ Ioo (-Real.pi) Real.pi)
    (h : (tubeLongitudeCover s x).1 = (tubeLongitudeCover s y).1) : x.1 = y.1 := by
  change s * Circle.exp x.1 = s * Circle.exp y.1 at h
  have hArg := congrArg (fun p : Circle => Complex.arg (p : ℂ)) (mul_left_cancel h)
  rw [Circle.arg_exp hx.1 hx.2.le, Circle.arg_exp hy.1 hy.2.le] at hArg
  exact hArg

private theorem actual_tube_fiber {K : Representative} {n : ℕ} {s : Circle}
    {x y : ℝ × E2}
    (hx : x.1 ∈ Ioo (-Real.pi) Real.pi) (hy : y.1 ∈ Ioo (-Real.pi) Real.pi)
    (hxt : tubeSourceCover n (tubeLongitudeCover s x) ∈ (tubeDomainOpen K : Set Source))
    (hyt : tubeSourceCover n (tubeLongitudeCover s y) ∈ (tubeDomainOpen K : Set Source)) :
    tubeMap K (tubeSourceCover n (tubeLongitudeCover s x)) =
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s y)) ↔
      ∃ c : CompatibleCover.deckSubgroup n,
        (x.1, CompatibleCover.normalRotation c.val x.2) = y := by
  constructor
  · intro h
    have hs := tubeMap_injOn K hxt hyt h
    have hLong := congrArg (fun p : Source => p.1) hs
    change (tubeLongitudeCover s x).1 = (tubeLongitudeCover s y).1 at hLong
    have ht := longitude_fiber hx hy hLong
    have hz : NormalCone.coverMap n y.2 = NormalCone.coverMap n x.2 := (congrArg Prod.snd hs).symm
    by_cases h0 : x.2 = 0
    · have h1 : y.2 = 0 := by
        by_contra h1
        exact NormalCone.coverMap_ne_zero n h1 (by simpa only [h0, cover_zero] using hz)
      refine ⟨1, Prod.ext ht ?_⟩
      change CompatibleCover.normalRotation (1 : Circle) x.2 = y.2
      rw [CompatibleCover.normalRotation_one, h0, h1]
    · have hRange : y.2 ∈ {w : E2 | NormalCone.coverMap n w = NormalCone.coverMap n x.2} := hz
      rw [CompatibleCover.coverMap_fiber_eq_range n h0] at hRange
      obtain ⟨c, hc⟩ := hRange
      exact ⟨c, Prod.ext ht hc⟩
  · rintro ⟨c, rfl⟩
    apply congrArg (tubeMap K)
    apply Prod.ext
    · rfl
    · exact (CompatibleCover.coverMap_deck n c.val c.property x.2).symm

private theorem actual_tube_local_inverse {K : Representative} {n : ℕ} {s : Circle}
    (hn : n ≠ 0) {x : ℝ × E2} (hx : x.2 ≠ 0)
    (hxt : tubeSourceCover n (tubeLongitudeCover s x) ∈ (tubeDomainOpen K : Set Source)) :
    let Φ := fun p : ℝ × E2 => tubeMap K (tubeSourceCover n (tubeLongitudeCover s p))
    ∃ ψ : S3 → ℝ × E2,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × E2) ∞ ψ (Φ x) ∧ ψ (Φ x) = x ∧
      (Φ ∘ ψ) =ᶠ[𝓝 (Φ x)] id := by
  intro Φ
  let A := tubeLongitudeCover s
  let C := tubeSourceCover n
  let T := tubularDiffeomorph K
  let y : S3 := Φ x
  let z : Source := C (A x)
  have hTsource : z ∈ T.source := hxt
  have hTtarget : y ∈ T.target := T.map_source hTsource
  have hTval : T.symm y = z := T.left_inv hTsource
  have hTSmooth : ContMDiffAt (𝓡 3) sourceModel ∞ T.symm y :=
    T.symm.contMDiffOn.contMDiffAt (T.open_target.mem_nhds hTtarget)
  obtain ⟨e, he, hxe, heSmooth⟩ := normal_cover_branch hn hx
  let B : Source → Source := Prod.map id (e.symm : E2 → E2)
  have hEval : e.symm z.2 = x.2 := by
    change e.symm (NormalCone.coverMap n x.2) = x.2
    rw [← congrFun he x.2]
    exact e.left_inv hxe
  have hBval : B z = A x := Prod.ext rfl hEval
  have hBSmooth : ContMDiffAt sourceModel sourceModel ∞ B z :=
    contMDiffAt_fst.prodMk (heSmooth.contMDiffAt.comp z contMDiffAt_snd)
  have hBTval : (B ∘ T.symm) y = A x := by
    exact (congrArg B hTval).trans hBval
  have hBTSmooth : ContMDiffAt (𝓡 3) sourceModel ∞ (B ∘ T.symm) y := by
    refine ContMDiffAt.comp y ?_ hTSmooth
    rwa [hTval]
  let d := longitude_local_diffeomorph s x
  let ψ : S3 → ℝ × E2 := d.localInverse ∘ (B ∘ T.symm)
  have hψval : ψ y = x := by
    change d.localInverse ((B ∘ T.symm) y) = x
    rw [hBTval]
    exact d.localInverse_left_inv d.localInverse_mem_target
  have hψSmooth : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × E2) ∞ ψ y := by
    refine ContMDiffAt.comp y ?_ hBTSmooth
    rw [hBTval]
    exact d.contMDiffAt_localInverse
  have hnTarget : z.2 ∈ e.target := by
    change NormalCone.coverMap n x.2 ∈ e.target
    rw [← congrFun he x.2]
    exact e.map_source hxe
  have hnNear : ∀ᶠ q in 𝓝 y, (T.symm q).2 ∈ e.target :=
    (continuous_snd.continuousAt.comp hTSmooth.continuousAt).preimage_mem_nhds
      (e.open_target.mem_nhds (by
        change (T.symm y).2 ∈ e.target
        rwa [hTval]))
  have haNear : ∀ᶠ q in 𝓝 y, A (d.localInverse ((B ∘ T.symm) q)) = (B ∘ T.symm) q := by
    have ht := hBTSmooth.continuousAt
    rw [ContinuousAt, hBTval] at ht
    exact ht.eventually d.localInverse_eventuallyEq_right
  refine ⟨ψ, hψSmooth, hψval, ?_⟩
  filter_upwards [T.open_target.mem_nhds hTtarget, hnNear, haNear] with q hq hqn hqa
  have hC : C (B (T.symm q)) = T.symm q := by
    apply Prod.ext
    · rfl
    · change NormalCone.coverMap n (e.symm (T.symm q).2) = (T.symm q).2
      rw [← congrFun he (e.symm (T.symm q).2)]
      exact e.right_inv hqn
  change T (C (A (d.localInverse ((B ∘ T.symm) q)))) = q
  rw [hqa]
  change T (C (B (T.symm q))) = q
  rw [hC]
  exact T.right_inv hq

/-- The literal radial primitive of the same closed end-tube scalar form descends
through the actual normal covering, with its physical off-axis differential. -/
theorem the_same_original_end_tube_scalar_one_forms_have_their_actual_local_primitive :
    ExpectedWholeB2336 := by
  classical
  intro K n s r hn hr hRadius E U Ureg Φ V Vreg R
  have hU : IsOpen U := isOpen_Ioo.prod Metric.isOpen_ball
  have hUreg : IsOpen Ureg := hU.inter (isClosed_singleton.isOpen_compl.preimage continuous_snd)
  have hConvex : Convex ℝ U := (convex_Ioo _ _).prod (convex_ball _ _)
  have hOrigin : (0 : E) ∈ U :=
    ⟨⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩, Metric.mem_ball_self hr⟩
  let P := tubeSourceCover n ∘ tubeLongitudeCover s
  have hSource (x : E) (hx : x ∈ U) : P x ∈ (tubeDomainOpen K : Set Source) := by
    change ‖NormalCone.coverMap n x.2‖ < tubeRadius K
    rw [NormalCone.coverMap_norm]
    exact (mem_ball_zero_iff.mp hx.2).trans_le hRadius
  have hLon : IsLocalDiffeomorph 𝓘(ℝ, E) sourceModel ∞ (tubeLongitudeCover s) :=
    longitude_local_diffeomorph s
  have hCov : IsOpenMap (tubeSourceCover n) :=
    IsOpenMap.id.prodMap (normal_cover_isOpenMap hn.ne')
  have hOpenP : IsOpenMap P := hCov.comp hLon.isLocalHomeomorph.isOpenMap
  have hOpenImage {W : Set E} (hW : IsOpen W) (hWU : W ⊆ U) : IsOpen (Φ '' W) := by
    have hs : P '' W ⊆ (tubularHomeomorph K).source := by
      rintro _ ⟨x, hx, rfl⟩
      exact hSource x (hWU hx)
    have ho := (tubularHomeomorph K).isOpen_image_of_subset_source (hOpenP W hW) hs
    rw [image_image] at ho
    exact ho
  have hV : IsOpen V := hOpenImage hU (Subset.rfl)
  have hVreg : IsOpen Vreg := hOpenImage hUreg (fun _ hx => hx.1)
  have hContP : Continuous P :=
    (continuous_id.prodMap (CompatibleCover.coverMap_continuous n)).comp
      (tubeLongitudeCover_contMDiff s).continuous
  have hContΦ : ContinuousOn Φ U := ((tubeMap_contMDiff K).continuous.comp hContP).continuousOn
  have hFiber (x y : E) (hx : x ∈ U) (hy : y ∈ U) :
      Φ x = Φ y ↔ ∃ c : CompatibleCover.deckSubgroup n, R c x = y :=
    actual_tube_fiber hx.1 hy.1 (hSource x hx) (hSource y hy)
  refine ⟨hV, hVreg, hContΦ, hFiber, ?_⟩
  intro a ha hClosed hEquiv F
  have hF0 : F 0 = 0 := by
    change curveIntegral a (Path.segment (0 : E) 0) = 0
    rw [Path.segment_same, curveIntegral_refl]
  have hFSmooth : ContDiffOn ℝ ∞ F U :=
    segmentPrimitive_contDiffOn hConvex hU a ha hClosed hOrigin
  have hFD (x : E) (hx : x ∈ U) : HasFDerivAt F (a x) x :=
    segmentPrimitive_hasFDerivAt hConvex hU a (ha.differentiableOn (by simp)) hClosed hOrigin hx
  have hInv (c : CompatibleCover.deckSubgroup n) (x : E) (hx : x ∈ U) : F (R c x) = F x := by
    let L : E →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).prodMap
      (CompatibleCover.normalRotation c.val).toContinuousLinearEquiv.toContinuousLinearMap
    have hLU (y : E) (hy : y ∈ U) : L y ∈ U := by
      refine ⟨hy.1, ?_⟩
      change CompatibleCover.normalRotation c.val y.2 ∈ Metric.ball 0 r
      rw [mem_ball_zero_iff, CompatibleCover.normalRotation_norm]
      exact mem_ball_zero_iff.mp hy.2
    have hd (y : E) (hy : y ∈ U) :
        HasFDerivAt (fun t : E => F (L t) - F t) (0 : E →L[ℝ] ℝ) y := by
      have hc : (a (L y)).comp L = a y := by
        apply ContinuousLinearMap.ext
        intro v
        exact hEquiv c y hy v
      have hComp := (hFD (L y) (hLU y hy)).comp y L.hasFDerivAt
      rw [hc] at hComp
      simpa only [sub_self, Pi.sub_apply] using! hComp.sub (hFD y hy)
    have hEq := hU.is_const_of_fderiv_eq_zero hConvex.isPreconnected
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hd y hy).fderiv) hx hOrigin
    change F (L x) - F x = F (L 0) - F 0 at hEq
    rw [map_zero, sub_self] at hEq
    exact sub_eq_zero.mp hEq
  let g (q : S3) : ℝ := if hq : q ∈ V then F (Classical.choose hq) else 0
  have hValue (x : E) (hx : x ∈ U) : g (Φ x) = F x := by
    have hq : Φ x ∈ V := ⟨x, hx, rfl⟩
    let y : E := Classical.choose hq
    have hy := Classical.choose_spec hq
    obtain ⟨c, hc⟩ := (hFiber x y hx hy.1).mp hy.2.symm
    change (if h : Φ x ∈ V then F (Classical.choose h) else 0) = F x
    rw [dite_eq_left hq]
    change F y = F x
    rw [← hc]
    exact hInv c x hx
  have hGCont : ContinuousOn g V := by
    apply (continuousOn_open_iff hV).mpr
    intro W hW
    have hSet : V ∩ g ⁻¹' W = Φ '' (U ∩ F ⁻¹' W) := by
      ext q
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hq⟩
        change g (Φ x) ∈ W at hq
        rw [hValue x hx] at hq
        exact ⟨x, ⟨hx, hq⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hF⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        change g (Φ x) ∈ W
        rwa [hValue x hx]
    rw [hSet]
    exact hOpenImage (hFSmooth.continuousOn.isOpen_inter_preimage hU hW) inter_subset_left
  have hGLocal (x : E) (hx : x ∈ Ureg) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ g (Φ x) := by
    obtain ⟨ψ, hψ, hψx, hRight⟩ := actual_tube_local_inverse hn.ne' hx.2 (hSource x hx.1)
    have hLift : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ F (ψ (Φ x)) := by
      rw [hψx]
      exact ((hFSmooth x hx.1).contDiffAt (hU.mem_nhds hx.1)).contMDiffAt
    have hψU : ∀ᶠ q in 𝓝 (Φ x), ψ q ∈ U :=
      hψ.continuousAt.preimage_mem_nhds (hU.mem_nhds (hψx.symm ▸ hx.1))
    have hGerm : g =ᶠ[𝓝 (Φ x)] F ∘ ψ := by
      filter_upwards [hψU, hRight] with q hq hqr
      change Φ (ψ q) = q at hqr
      exact (congrArg g hqr).symm.trans (hValue (ψ q) hq)
    exact (hLift.comp (Φ x) hψ).congr_of_eventuallyEq hGerm
  refine ⟨hF0, hFSmooth, hFD, hInv, g, hGCont, ?_, (hValue 0 hOrigin).trans hF0, hValue, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hGLocal x hx).contMDiffWithinAt
  · intro x hx v
    have hPhi : ContMDiffAt 𝓘(ℝ,E) (𝓡 3) ∞ Φ x :=
      (tubeMap_contMDiff K).contMDiffAt.comp x
        ((tubeSourceCover_contMDiffAt n hx.2).comp x (tubeLongitudeCover_contMDiff s).contMDiffAt)
    have hPull : g ∘ Φ =ᶠ[𝓝 x] F :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx.1) (fun _ hz => hValue _ hz)
    have hChain := mfderiv_comp_apply x ((hGLocal x hx).mdifferentiableAt (by simp))
      (hPhi.mdifferentiableAt (by simp)) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
    rw [mfderiv_eq_fderiv, hPull.fderiv_eq, (hFD x hx.1).fderiv] at hChain
    exact hChain.symm
  · rintro g' hg' _ ⟨x, hx, rfl⟩
    exact (hg' x hx).trans (hValue x hx).symm

end KnotHolonomy.ProofExecution20261113.OriginalEndTubeScalarOneFormsHaveTheirActualLocalPrimitive
