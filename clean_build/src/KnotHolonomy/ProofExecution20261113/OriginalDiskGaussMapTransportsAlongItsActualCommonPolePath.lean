import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Basic
import KnotHolonomy.Family.KnotComplement
import KnotHolonomy.Dots.Development.SphereIntegration.ChartSmoothInverse
import KnotHolonomy.Dots.Development.SphereIntegration.RotatedOrientation

open scoped unitInterval InnerProductSpace
open Set Function Metric
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development
open KnotHolonomy.Family.KnotComplement
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskGaussMapTransportsAlongItsActualCommonPolePath

private abbrev N : S3 := SphereChart.northPole
private abbrev O := E4 ≃ₗᵢ[ℝ] E4
private abbrev Clock := unitInterval
private abbrev T := Circle × Circle
private abbrev E3 := SphereChart.E3
private abbrev S2 := sphere (0 : E3) 1

end KnotHolonomy.ProofExecution20261113.OriginalDiskGaussMapTransportsAlongItsActualCommonPolePath

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskGaussMapTransportsAlongItsActualCommonPolePath

private def H (v : E4) : O := (ℝ ∙ v)ᗮ.reflection

private theorem norm_sphere (p : S3) : ‖(p : E4)‖ = 1 :=
  by simpa only [Metric.mem_sphere, dist_zero_right] using p.property

private theorem H_sub (s t : S3) : H ((s : E4) - (t : E4)) (s : E4) = (t : E4) :=
  Submodule.reflection_sub ((norm_sphere s).trans (norm_sphere t).symm)

private theorem H_eq (v x : E4) :
    H v x = x - (2 : ℝ) • (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v := by
  rw [H, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq, two_smul]
  abel

private theorem H_cont {X : Type} [TopologicalSpace X] {v x : X → E4}
    (hv : Continuous v) (hx : Continuous x) (hn : ∀ t, v t ≠ 0) :
    Continuous (fun t => H (v t) (x t)) := by
  simp only [H_eq]
  have hinner : Continuous (fun t => ⟪v t, x t⟫_ℝ) := hv.inner hx
  refine hx.sub ((continuous_const (y := (2 : ℝ))).smul ((hinner.div (hv.norm.pow 2) ?_).smul hv))
  exact fun t => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hn t))

private theorem twoH_det {v w : E4} (hv : v ≠ 0) (hw : w ≠ 0) :
    ((H v).trans (H w)).toLinearMap.det = 1 := by
  change ((H w).toLinearMap.comp (H v).toLinearMap).det = 1
  rw [LinearMap.det_comp, H, H, hyperplaneReflection_det _ hw, hyperplaneReflection_det _ hv]
  norm_num

private theorem H_eq_b_iff {b : S3} (hb : b ≠ N) {v : E4} (hv : v ≠ 0) :
    H v (N : E4) = b ↔ v ∈ ℝ ∙ ((N : E4) - (b : E4)) := by
  let d : E4 := (N : E4) - (b : E4)
  have hd : d ≠ 0 := sub_ne_zero.mpr (fun h => hb ((Subtype.ext h).symm))
  constructor
  · intro he
    have hm : d ∈ ℝ ∙ v := by
      have h' : d = (2 : ℝ) • (⟪v, (N : E4)⟫_ℝ / ‖v‖ ^ 2) • v := by
        rw [H_eq] at he
        dsimp [d]
        rw [← he]
        abel
      rw [h']
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    have hc0 : c ≠ 0 := by
      intro h
      apply hd
      simpa [h] using hc.symm
    apply Submodule.mem_span_singleton.mpr
    exact ⟨c⁻¹, by change c⁻¹ • d = v; rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  · intro hm
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    have hc0 : c ≠ 0 := by
      intro h
      apply hv
      simpa [h] using hc.symm
    have hs : (ℝ ∙ v) = (ℝ ∙ d) := by
      change c • d = v at hc; exact hc ▸ Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc0) d
    have heq : H v = H d := congrArg (fun L : Submodule ℝ E4 => Lᗮ.reflection) hs
    rw [heq]
    exact H_sub N b

private theorem connected_normal (b : S3) (hb : b ≠ N) :
    IsPathConnected ((ℝ ∙ ((N : E4) - (b : E4)) : Submodule ℝ E4)ᶜ : Set E4) := by
  let d : E4 := (N : E4) - (b : E4)
  let L : Submodule ℝ E4 := ℝ ∙ d
  have hn : d ≠ 0 := sub_ne_zero.mpr (fun h => hb ((Subtype.ext h).symm))
  have hdim : Module.finrank ℝ E4 = 4 := by simp [E4]
  have hL : Module.finrank ℝ L = 1 := finrank_span_singleton hn
  have hQ := L.finrank_quotient_add_finrank
  rw [hL,hdim] at hQ
  have hh : Module.finrank ℝ (E4 ⧸ L) = 3 := by omega
  apply isPathConnected_compl_of_one_lt_codim
  change 1 < Module.rank ℝ (E4 ⧸ L)
  rw [← Module.finrank_eq_rank, hh]
  norm_num


private def moved (v : E4) : S3 := (H v).unitSphereEquiv N

private def carry (a p : S3) : O :=
  (H ((N : E4) - (a : E4))).trans (H ((a : E4) - (p : E4)))

private theorem carry_N (a p : S3) : carry a p (N : E4) = (p : E4) := by
  simp only [carry, LinearIsometryEquiv.trans_apply, H_sub]

private theorem carry_at_N (a : S3) : carry a N = LinearIsometryEquiv.refl ℝ E4 := by
  have hs : (ℝ ∙ ((a : E4) - (N : E4))) = (ℝ ∙ ((N : E4) - (a : E4))) := by
    simpa only [neg_one_smul, neg_sub] using
      (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num : (-1 : ℝ) ≠ 0))
        ((N : E4) - (a : E4)))
  have heq : H ((a : E4) - (N : E4)) = H ((N : E4) - (a : E4)) :=
    congrArg (fun L : Submodule ℝ E4 => Lᗮ.reflection) hs
  rw [carry,heq]
  exact Submodule.reflection_trans_reflection _

private theorem H_symm (v : E4) : (H v).symm = H v := Submodule.reflection_symm

private theorem inverse_eval_cont {v w : Clock → E4}
    (hv : Continuous v) (hw : Continuous w) (hv0 : ∀ t, v t ≠ 0) (hw0 : ∀ t, w t ≠ 0) :
    Continuous (fun x : Clock × E4 => ((H (v x.1)).trans (H (w x.1))).symm x.2) := by
  simp only [LinearIsometryEquiv.symm_trans, H_symm, LinearIsometryEquiv.trans_apply]
  exact H_cont (hv.comp continuous_fst)
    (H_cont (hw.comp continuous_fst) continuous_snd (fun q => hw0 q.1)) (fun q => hv0 q.1)

private theorem carry_cont {a : S3} {gamma : Clock → S3}
    (hg : Continuous gamma) (ha : a ≠ N) (hne : ∀ t, a ≠ gamma t) :
    Continuous (fun x : Clock × E4 => (carry a (gamma x.1)).symm x.2) := by
  apply inverse_eval_cont continuous_const (continuous_const.sub (continuous_subtype_val.comp hg))
  · exact fun _ => sub_ne_zero.mpr (fun h => ha ((Subtype.ext h).symm))
  · exact fun t => sub_ne_zero.mpr (fun h => hne t (Subtype.ext h))

private theorem prepare_at_b (a b : S3) (ha : a ≠ N) (hab : a ≠ b) :
    ∃ (R : Clock → O),
      R 0 = poleRotation b ∧ R 1 = carry a b ∧
      (∀ t, R t (N : E4) = (b : E4) ∧ (R t).toLinearMap.det = 1) ∧
      Continuous (fun x : Clock × E4 => (R x.1).symm x.2) := by
  by_cases hb : b = N
  · subst b
    refine ⟨fun _ => poleRotation N, rfl, ?_, fun _ => ⟨poleRotation_north _,poleRotation_det _⟩,
      (poleRotation N).symm.continuous.comp continuous_snd⟩
    rw [carry_at_N, poleRotation, ite_eq_left rfl]
  let L : Submodule ℝ E4 := ℝ ∙ ((N : E4) - (b : E4))
  have hv0 : poleCorrectionNormal ∈ (Lᶜ : Set E4) := by
    intro hh
    apply hb
    apply Subtype.ext
    exact ((H_eq_b_iff hb poleCorrectionNormal_ne_zero).mpr hh).symm.trans
      poleCorrectionReflection_north
  have hv1 : (N : E4) - (a : E4) ∈ (Lᶜ : Set E4) := by
    intro hh
    have hne : (N : E4) - (a : E4) ≠ 0 :=
      sub_ne_zero.mpr (fun h => ha ((Subtype.ext h).symm))
    exact hab (Subtype.ext ((H_sub N a).symm.trans ((H_eq_b_iff hb hne).mpr hh)))
  obtain ⟨v,hv⟩ := (connected_normal b hb).joinedIn poleCorrectionNormal hv0 _ hv1
  have hvnz (t : Clock) : v t ≠ 0 := by
    intro h
    apply hv t
    rw [h]
    exact L.zero_mem
  have hw (t : Clock) : (moved (v t) : E4) - (b : E4) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hv t ((H_eq_b_iff hb (hvnz t)).mp h))
  have hm₀ : moved poleCorrectionNormal = N := Subtype.ext poleCorrectionReflection_north
  have hm₁ : moved ((N : E4) - (a : E4)) = a := Subtype.ext (H_sub N a)
  let R : Clock → O := fun t => (H (v t)).trans (H ((moved (v t) : E4) - (b : E4)))
  refine ⟨R,?_,?_,?_,?_⟩
  · simp only [R,Path.source,hm₀,poleRotation,ite_eq_right hb]
    rfl
  · simp only [R,Path.target,hm₁,carry]
  · intro t
    exact ⟨H_sub (moved (v t)) b,twoH_det (hvnz t) (hw t)⟩
  · have hc : Continuous (fun t : Clock => H (v t) (N : E4)) :=
      H_cont (v := fun t => v t) (x := fun _ => (N : E4)) v.continuous continuous_const hvnz
    have hwc : Continuous (fun t : Clock => (moved (v t) : E4) - (b : E4)) := hc.sub continuous_const
    exact inverse_eval_cont (v := fun t => v t) (w := fun t => (moved (v t) : E4) - (b : E4))
      v.continuous hwc hvnz hw

private def pull (R : O) (q : S3) : S3 := R.symm.unitSphereEquiv q

private theorem pull_ne_north {R : O} {p q : S3}
    (hR : R (N : E4) = (p : E4)) (hq : q ≠ p) : pull R q ≠ N := by
  intro h
  exact hq (Subtype.ext (calc
    (q : E4) = R (R.symm (q : E4)) := (R.apply_symm_apply _).symm
    _ = R (N : E4) := congrArg R (congrArg (fun y : S3 => (y : E4)) h)
    _ = p := hR))

private def diffAt (K : Representative) (P : C(Circle,Complement K)) (R : O) (q : T) : E3 :=
  SphereChart.euclideanCoordinates
    (orientedChartInverse (pull R (K q.1)) - orientedChartInverse (pull R (P q.2 : S3)))

private theorem gaussFamily (K : Representative) (P : C(Circle,Complement K))
    (R : Clock → O) (p : Clock → S3)
    (hp : ∀ t, R t (N : E4) = p t)
    (hK : ∀ t z, K z ≠ p t) (hP : ∀ t z, (P z : S3) ≠ p t)
    (hR : Continuous (fun x : Clock × E4 => (R x.1).symm x.2)) :
    ∃ Hmap : C(Clock × T,S2), ∀ q : Clock × T,
      (Hmap q : E3) = ‖diffAt K P (R q.1) q.2‖⁻¹ • diffAt K P (R q.1) q.2 := by
  let Uk : Clock × T → S3 := fun q => pull (R q.1) (K q.2.1)
  let Vp : Clock × T → S3 := fun q => pull (R q.1) (P q.2.2 : S3)
  have hUc : Continuous Uk := by
    apply continuous_induced_rng.mpr
    exact hR.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp ((map_continuous K).comp (continuous_fst.comp continuous_snd))))
  have hVc : Continuous Vp := by
    apply continuous_induced_rng.mpr
    exact hR.comp (continuous_fst.prodMk (continuous_subtype_val.comp
      (continuous_subtype_val.comp (P.continuous.comp (continuous_snd.comp continuous_snd)))))
  have hu (q : Clock × T) : Uk q ≠ N := pull_ne_north (hp q.1) (hK q.1 q.2.1)
  have hv (q : Clock × T) : Vp q ≠ N := pull_ne_north (hp q.1) (hP q.1 q.2.2)
  have cChart : ∀ (W : Clock × T → S3), Continuous W → (∀ q, W q ≠ N) →
      Continuous (fun q => orientedChartInverse (W q)) := by
    intro W hW hn
    rw [continuous_iff_continuousAt]
    intro q
    exact (orientedChartInverse_contMDiffAt _ (hn q)).continuousAt.comp hW.continuousAt
  let D : Clock × T → E3 := fun q => diffAt K P (R q.1) q.2
  have cD : Continuous D := SphereChart.euclideanCoordinates.continuous.comp
    ((cChart Uk hUc hu).sub (cChart Vp hVc hv))
  have dn (q : Clock × T) : ‖D q‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro h
    have he : orientedChartInverse (Uk q) = orientedChartInverse (Vp q) :=
      sub_eq_zero.mp (SphereChart.euclideanCoordinates.injective (h.trans (map_zero _).symm))
    have he' := congrArg KnotHolonomy.Geometry.OrientedSphereChart.chartMap he
    rw [orientedChart_right_inv _ (hu q), orientedChart_right_inv _ (hv q)] at he'
    exact (P q.2.2).property ⟨q.2.1,(R q.1).symm.unitSphereEquiv.injective he'⟩
  have hs (q : Clock × T) : ‖D q‖⁻¹ • D q ∈ S2 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ (dn q)]
  exact ⟨⟨fun q => ⟨_,hs q⟩, ((cD.norm.inv₀ dn).smul cD).subtype_mk _⟩, fun _ => rfl⟩

private theorem stock_diff (K : Representative) (P : C(Circle,Complement K)) (p : S3) (q : T) :
    diffAt K P (poleRotation p) q = SphereChart.euclideanCoordinates
      (rotatedChartInverse p (K q.1) - rotatedChartInverse p (P q.2 : S3)) := by
  rfl

/-- The same ordered physical loops in their two actual endpoint charts have a
genuine standard-S2 homotopy. Its moving part follows the supplied path, and
the first part only adjusts the frame at the fixed initial pole. -/
theorem the_same_original_gauss_map_moves_along_its_actual_common_pole_path :
  ∀ (K : Representative) (P : C(Circle,Complement K)) (b : S3)
    (gamma : Path b N)
    (_hK : ∀ t z, K z ≠ gamma t) (_hP : ∀ t w, (P w : S3) ≠ gamma t)
    (GammaB : C(T,S2))
    (_hB : ∀ q : T, (GammaB q : E3) =
      ‖SphereChart.euclideanCoordinates
        (rotatedChartInverse b (K q.1) - rotatedChartInverse b (P q.2 : S3))‖⁻¹ •
      SphereChart.euclideanCoordinates
        (rotatedChartInverse b (K q.1) - rotatedChartInverse b (P q.2 : S3))),
    ∃ GammaN : C(T,S2), Nonempty (GammaB.Homotopy GammaN) ∧
      (∀ q : T, (GammaN q : E3) =
        ‖SphereChart.euclideanCoordinates
          (rotatedChartInverse N (K q.1) - rotatedChartInverse N (P q.2 : S3))‖⁻¹ •
        SphereChart.euclideanCoordinates
          (rotatedChartInverse N (K q.1) - rotatedChartInverse N (P q.2 : S3))) ∧
      (∀ z, (rotatedOutwardFirstFrame b (rotatedChartInverse b (K z))).det =
        chartDensity (rotatedChartInverse b (K z))) ∧
      (∀ w, (rotatedOutwardFirstFrame b (rotatedChartInverse b (P w : S3))).det =
        chartDensity (rotatedChartInverse b (P w : S3))) ∧
      (∀ z, (rotatedOutwardFirstFrame N (rotatedChartInverse N (K z))).det =
        chartDensity (rotatedChartInverse N (K z))) ∧
      (∀ w, (rotatedOutwardFirstFrame N (rotatedChartInverse N (P w : S3))).det =
        chartDensity (rotatedChartInverse N (P w : S3))) := by
  intro K P b gamma hK hP GammaB hB
  let a := K 1
  have ha : a ≠ N := by simpa only [a,Path.target] using hK 1 1
  have hab : a ≠ b := by simpa only [a,Path.source] using hK 0 1
  have hac (t : Clock) : a ≠ gamma t := hK t 1
  have hk₀ (_ : Clock) (z : Circle) : K z ≠ b := by simpa only [Path.source] using hK 0 z
  have hp₀ (_ : Clock) (w : Circle) : (P w : S3) ≠ b := by simpa only [Path.source] using hP 0 w
  obtain ⟨R,hR₀,hR₁,hRn,hRc⟩ := prepare_at_b a b ha hab
  obtain ⟨C₀,hC₀⟩ := gaussFamily K P R (fun _ => b) (fun t => (hRn t).1) hk₀ hp₀ hRc
  obtain ⟨C₁,hC₁⟩ := gaussFamily K P (fun t => carry a (gamma t)) gamma
    (fun t => carry_N a (gamma t)) hK hP (carry_cont gamma.continuous ha hac)
  let M : C(T,S2) := C₁.comp ⟨fun q => (0,q), continuous_const.prodMk continuous_id⟩
  let GammaN : C(T,S2) := C₁.comp ⟨fun q => (1,q),continuous_const.prodMk continuous_id⟩
  have H₀ : GammaB.Homotopy M := by
    refine ⟨C₀,?_,?_⟩
    · intro q
      apply Subtype.ext
      change (C₀ (0,q) : E3) = (GammaB q : E3)
      rw [hC₀, hR₀, stock_diff]
      exact (hB q).symm
    · intro q
      apply Subtype.ext
      change (C₀ (1,q) : E3) = (C₁ (0,q) : E3)
      rw [hC₀, hC₁, hR₁, Path.source]
  have H₁ : M.Homotopy GammaN := ⟨C₁,fun _ => rfl,fun _ => rfl⟩
  refine ⟨GammaN,⟨H₀.trans H₁⟩,?_,fun _ => rotatedOutwardFirstFrame_det _ _,
    fun _ => rotatedOutwardFirstFrame_det _ _,fun _ => rotatedOutwardFirstFrame_det _ _,
    fun _ => rotatedOutwardFirstFrame_det _ _⟩
  intro q
  change (C₁ (1,q) : E3) = _
  rw [hC₁,Path.target,carry_at_N,show LinearIsometryEquiv.refl ℝ E4 = poleRotation N by
    simp [poleRotation],stock_diff]

end KnotHolonomy.ProofExecution20261113.OriginalDiskGaussMapTransportsAlongItsActualCommonPolePath