import KnotHolonomy.ProofExecution20261113.OriginalAffineExponentialGaugesAndReverseOrderedRotationsUndoOneAnother
import KnotHolonomy.ProofExecution20261113.OriginalTheSameImplicitReturnIsSmoothOnAnOpenOrbitWindow

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

noncomputable section
open Set Filter Function
open scoped Topology ContDiff
open KnotHolonomy.ProofExecution20261113.OriginalASingleInvertibleOrbitTestGivesTheUniqueSmoothLocalSlice

open private extract_affine_blocks from
  KnotHolonomy.ProofExecution20261113.OriginalThePhysicalAffineExponentialAndDoubleAngleHaveOneOrbitDerivative
open private affine_exponential_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalAffineExponentialGaugesAndReverseOrderedRotationsUndoOneAnother
open private same_return_smooth_nearby from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameImplicitReturnIsSmoothOnAnOpenOrbitWindow

set_option Elab.async false
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOneOriginReturnFactorsTheWholeAdmissibleAction

universe u v

/-- The exponential is the one selected by the actual high gauge data.
No identification with a second choice of H, d or first-row test is used. -/
private theorem the_negative_first_row_produces_the_same_smooth_return_at_the_origin :
    ∀ (W X Z : Type u) (Y : Type v)
      [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X)
      (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B ξ p.1 - p.2 • d ξ, 0)) →
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1
    ∀ (q : Y →L[ℝ] Z) (Λ : Z →L[ℝ] ℝ) (T Tcorr : X →L[ℝ] Y)
      (e : W ≃L[ℝ] Λ.ker),
    Tcorr.range = (Λ.comp q).ker →
    (∀ x, q (Tcorr x) = q (T x)) →
    (∀ p, q (T (d p)) = -(e p).val) →
    (∀ z, a 0 z = z) ∧ (∀ ξ z, a (-ξ) (a ξ z) = z) ∧
    ContDiff ℝ ∞ (fun p : W × X => a p.1 p.2) ∧
    (∀ p, HasDerivAt (fun t : ℝ => a (t • p) 0) ((-d) p) 0) ∧
    ∃ (R : X →L[ℝ] Λ.ker) (c : X → W) (O : Set X),
      (∀ x, (R x).val = q (T x)) ∧ (∀ p, e p = R ((-d) p)) ∧
      (∀ x, x ∈ R.ker ↔ q (T x) = 0) ∧
      c 0 = 0 ∧ IsOpen O ∧ 0 ∈ O ∧ ContDiffOn ℝ ∞ c O ∧
      let ret := fun z => a (c z) z
      ContDiffOn ℝ ∞ ret O ∧
      ∀ z ∈ O, q (T (ret z)) = 0 ∧ (q (T z) = 0 → c z = 0 ∧ ret z = z) := by
  intro W X Z Y _ _ _ _ _ _ _ _ _ _ _ d B H hH a q Λ T Tcorr e hrange hcol hd
  let _ : CompleteSpace ↥Λ.ker := Λ.isClosed_ker.completeSpace_coe
  have hkill (z : X) : (q.comp T) z ∈ Λ.ker := by
    have h : Tcorr z ∈ Tcorr.range := ⟨z,rfl⟩
    rw [hrange] at h
    change Λ (q (T z)) = 0
    rw [← hcol]
    exact h
  let R := (q.comp T).codRestrict Λ.ker hkill
  have he (p : W) : e p = R ((-d) p) := by
    apply Subtype.ext
    change (e p).val = q (T (-(d p)))
    rw [map_neg, map_neg, hd, neg_neg]
  have hk (z : X) : z ∈ R.ker ↔ q (T z) = 0 := by
    constructor
    · intro hz
      exact congrArg (fun y : ↥Λ.ker => y.val) (show R z = 0 from hz)
    · exact fun hz => show R z = 0 from Subtype.ext hz
  obtain ⟨E,b,hE,hb,hE0,hb0,ha,hdb⟩ := extract_affine_blocks d B H hH
  have hzero (z : X) : a 0 z = z := by
    exact (ha 0 z).trans (by simp only [hE0,hb0,ContinuousLinearMap.id_apply,add_zero])
  have hg : ContDiff ℝ ∞ (fun p : W × X => a p.1 p.2) := by
    have h : ContDiff ℝ ∞ (fun p : W × X => E p.1 p.2 + b p.1) :=
      ((hE.comp contDiff_fst).clm_apply contDiff_snd).add (hb.comp contDiff_fst)
    exact (show (fun p : W × X => E p.1 p.2 + b p.1) =
      (fun p : W × X => a p.1 p.2) from funext fun p => (ha p.1 p.2).symm) ▸ h
  have horbit (p : W) : HasDerivAt (fun t : ℝ => a (t • p) 0) ((-d) p) 0 := by
    have h : (fun t : ℝ => a (t • p) 0) = fun t => b (t • p) := by
      funext t
      exact (ha _ _).trans (by rw [map_zero,zero_add])
    rw [h]
    exact (hdb p).2
  have hinv := affine_exponential_inverse H (by intro ξ p; rw [hH])
  obtain ⟨c,hc,hcs,hs,_,hf⟩ :=
    a_single_invertible_orbit_test_gives_the_unique_smooth_local_slice W X ↥Λ.ker
      a 0 (-d) R e hzero hg horbit he
  obtain ⟨S,hS,h0,hsc,hker⟩ := same_return_smooth_nearby a 0 (-d) R e
    hzero hg horbit he c hc hcs.continuousAt hs
  obtain ⟨D,hD,hDo,hD0⟩ := mem_nhds_iff.mp hf
  let O := S ∩ D
  have hco : ContDiffOn ℝ ∞ c O := hsc.mono inter_subset_left
  refine ⟨hzero,hinv,hg,horbit,R,c,O,fun _ => rfl,he,hk,hc,hS.inter hDo,⟨h0,hD0⟩,hco,?_⟩
  intro ret
  refine ⟨hg.comp_contDiffOn (hco.prodMk contDiffOn_id),?_⟩
  intro z hz
  constructor
  · exact (hk _).mp (by simpa only [ret,sub_zero] using hker z hz.1)
  intro ht
  have hcz : c z = 0 := hD hz.2 (by simpa only [sub_zero] using (hk _).mpr ht)
  refine ⟨hcz,?_⟩
  change a (c z) z = z
  rw [hcz, hzero]

/-- The parameter is chosen before the map K. The remaining rotation is
one angle for the entire affine map, chosen before its argument b. -/
private theorem the_same_origin_return_factors_every_admissible_map_on_every_input.{v₁} :
  ∀ {X : Type u} {W : Type v} {Z : Type v₁}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace W] [Zero W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Ad : (X → X) → Prop) (a : W → X → X) (R : X →L[ℝ] Z)
    (ρ : ℂ → X →L[ℝ] X) (rot : ℝ → X →L[ℝ] X),
  (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
  (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
  (∀ ξ, Ad (a ξ)) → (∀ w : ℂ, ‖w‖ = 1 → ∃ r : ℝ, ρ w = rot r) →
  ∀ ε : ℝ, 0 < ε →
  (∀ x y, ‖x‖ + ‖y‖ ≤ ε → R x = 0 → R y = 0 →
    ∀ F, Ad F → F x = y → ∃ w : ℂ, ‖w‖ = 1 ∧ F = (ρ w : X → X)) →
  ∀ c : X → W, c 0 = 0 → ContinuousAt c 0 →
  let ret := fun z => a (c z) z
  ret 0 = 0 → ContinuousAt ret 0 → (∀ᶠ z in 𝓝 0, R (ret z) = 0) →
  (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
    ∀ K : X → X, Ad K → K 0 = v → ∃ r : ℝ, ∀ b : X, b = rot r (a ξ (K b))) ∧
  (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
    ∀ K : X → X, Ad K → K 0 = v → ∀ b : X, ∃ r : ℝ, b = rot r (a ξ (K b))) ∧
  ∀ t : ℝ, t ≤ ε/2 →
    let D := {x | x ∈ Metric.closedBall (0:X) t ∧ R x = 0}
    ∀ F, Ad F → ∀ x ∈ D, F x ∈ D → ∃ w : ℂ, ‖w‖ = 1 ∧ F = (ρ w : X → X) := by
  intro X W Z _ _ _ _ _ _ Ad a R ρ rot hcomp hinv ha hρ ε hε hs c hc hcc ret h0 hrc hr
  have fact (D : Set W) (hD : D ∈ 𝓝 (0:W)) :
      ∀ᶠ v in 𝓝 (0:X), ∃ ξ ∈ D, ∀ K : X → X, Ad K → K 0 = v →
        ∃ r : ℝ, ∀ b : X, b = rot r (a ξ (K b)) := by
    have hlim : Tendsto ret (𝓝 0) (𝓝 0) := by simpa only [h0] using hrc.tendsto
    have hnear : ∀ᶠ v in 𝓝 0, ‖ret v‖ < ε :=
      by
        have hm : ∀ᶠ v in 𝓝 0, ret v ∈ Metric.ball (0:X) ε := hlim.eventually
          (show ∀ᶠ y in 𝓝 (0:X), y ∈ Metric.ball 0 ε from Metric.ball_mem_nhds _ hε)
        simpa only [Metric.mem_ball, dist_zero_right] using hm
    have hmem : ∀ᶠ v in 𝓝 0, c v ∈ D := hcc.preimage_mem_nhds (by rwa [hc])
    filter_upwards [hr,hnear,hmem] with v hv hsmall hcv
    refine ⟨c v,hcv,?_⟩
    intro K hK hK0
    obtain ⟨H,hH,hHF,_⟩ := hinv _ (hcomp _ _ (ha (c v)) hK)
    have hH0 : H (ret v) = 0 := by
      have h := congrFun hHF 0
      change H (a (c v) (K 0)) = 0 at h
      rw [hK0] at h
      exact h
    obtain ⟨w,hw,hwH⟩ := hs (ret v) 0 (by simpa using hsmall.le) hv (map_zero R) H hH hH0
    obtain ⟨r,hrw⟩ := hρ w hw
    refine ⟨r,fun b => ?_⟩
    have h := congrFun hHF b
    rw [hwH,hrw] at h
    exact h.symm
  refine ⟨fact,?_,?_⟩
  · intro D hD
    filter_upwards [fact D hD] with v hv
    obtain ⟨ξ,hξ,h⟩ := hv
    refine ⟨ξ,hξ,fun K hK hK0 b => ?_⟩
    obtain ⟨r,hr⟩ := h K hK hK0
    exact ⟨r,hr b⟩
  intro t ht D F hF x hx hy
  have hball (z : X) (hz : z ∈ D) : ‖z‖ ≤ t := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hz.1
  exact hs x (F x) (by linarith [hball x hx,hball _ hy]) hx.2 hy.2 F hF rfl

private theorem axis_or_sign {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P J : X →L[ℝ] X) (hjp : ∀ x, J (P x) = J x) (hjj : ∀ x, J (J x) = - P x)
    (x : X) (w : ℂ) (h : x - P x + (w*w).re • P x + (w*w).im • J x = x) :
    P x = 0 ∨ w = 1 ∨ w = -1 := by
  let a := (w*w).re - 1
  let b := (w*w).im
  have hu : a • P x + b • J x = 0 := by
    calc
      _ = (x - P x + (w*w).re • P x + (w*w).im • J x) - x := by unfold a b; module
      _ = 0 := sub_eq_zero.mpr h
  have hv : a • J x + b • (-P x) = 0 := by
    have he := congrArg J hu
    rw [map_add,map_smul,map_smul,hjp,hjj,map_zero] at he
    exact he
  have hn : (a^2 + b^2) • P x = 0 := by
    calc
      _ = a • (a • P x + b • J x) - b • (a • J x + b • (-P x)) := by module
      _ = 0 := by rw [hu,hv,smul_zero,smul_zero,sub_zero]
  rcases smul_eq_zero.mp hn with hzero | hp
  · right
    have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    apply sq_eq_one_iff.mp
    rw [sq]
    exact Complex.ext (sub_eq_zero.mp ha) hb
  exact Or.inl hp

/-- Even on the transition where χ is neither zero nor one, a noncentral
stabilizer forces the correction to vanish. If the resulting ordinary
solution lies on the original base orbit, the representative is zero. -/
private theorem the_actual_small_stabilizer_test_includes_the_cutoff_transition :
    ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {G : Type v} (arr : G → X → X → Prop) (central : G → Prop)
      (δ : ℂ → G) (ρ : ℂ → X →L[ℝ] X) (P J : X →L[ℝ] X),
    (∀ u x y z, arr u x y → arr u x z → y = z) →
    (∀ w : ℂ, ‖w‖ = 1 → (central (δ w) ↔ w = 1 ∨ w = -1) ∧ ∀ x, arr (δ w) x (ρ w x)) →
    (∀ x, J (P x) = J x) → (∀ x, J (J x) = -P x) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P x + (w*w).re • P x + (w*w).im • J x) →
    ∀ D : Set X, 0 ∈ D →
      (∀ x ∈ D, ∀ y ∈ D, ∀ u, arr u x y → ∃ w : ℂ, ‖w‖ = 1 ∧ u = δ w) →
    (∀ x ∈ D, (∃ u, arr u 0 x) → x = 0) ∧
    (∀ x ∈ D, ∀ u, arr u x x → ¬ central u → P x = 0) ∧
    ∀ x ∈ D, x ≠ 0 → (P x = 0 → ∃ u, arr u 0 x) → ∀ u, arr u x x → central u := by
  intro X _ _ G arr central δ ρ P J hu hδ hjp hjj hρ D h0 hs
  have same (x : X) (hx : x ∈ D) (h : ∃ u, arr u 0 x) : x = 0 := by
    obtain ⟨u,ha⟩ := h
    obtain ⟨w,hw,rfl⟩ := hs 0 h0 x hx u ha
    exact (hu _ _ _ _ ha ((hδ w hw).2 0)).trans (map_zero _)
  have axis (x : X) (hx : x ∈ D) (u : G) (ha : arr u x x) (hn : ¬ central u) :
      P x = 0 := by
    obtain ⟨w,hw,rfl⟩ := hs x hx x hx u ha
    have hf := hu _ _ _ _ ((hδ w hw).2 x) ha
    exact (axis_or_sign P J hjp hjj x w ((hρ w hw x).symm.trans hf)).resolve_right
      (fun h => hn ((hδ w hw).1.mpr h))
  refine ⟨same,axis,?_⟩
  intro x hx hn hbase u ha
  by_contra h
  exact hn (same x hx (hbase (axis x hx u ha h)))

/-- An arrow fixing every high point is exactly a central gauge. Use one
nonzero Fourier coordinate and exhaustion at the single pair (0,0). -/
private theorem a_central_weak_stabilizer_is_exactly_freeness_of_the_full_high_action :
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : Type v} (arr : G → X → X → Prop) (central : G → Prop)
    (δ : ℂ → G) (ρ : ℂ → X →L[ℝ] X),
  (∀ u x y z, arr u x y → arr u x z → y = z) →
  (∀ w : ℂ, ‖w‖ = 1 → (central (δ w) ↔ w = 1 ∨ w = -1) ∧ ∀ x, arr (δ w) x (ρ w x)) →
  (∀ u, arr u 0 0 → ∃ w : ℂ, ‖w‖ = 1 ∧ u = δ w) →
  ∀ (κ : X →L[ℝ] ℂ) (z : X), κ z = 1 →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ x, κ (ρ w x) = w^2 * κ x) →
  ∀ U : G → (X ≃L[ℝ] X),
    (∀ u x y, arr u x y → ∀ t, arr u (x+t) (y+U u t)) →
    let Ad := fun F : X → X => ∃ u, ∀ x, arr u x (F x)
    let St := fun x => ∀ u, arr u x x → central u
    let Free := fun x => ∀ F, Ad F → F x = x → ∀ y, F y = y
    (∀ x, St x → Free x) →
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    (∀ x, St x ↔ Free x) ∧ (∀ F, Ad F → ∀ x, St x ↔ St (F x)) := by
  intro X _ _ G arr central δ ρ hu hδ hs κ z hκ hρ U hstep Ad St Free hf hcomp hinv
  have heq (x : X) : St x ↔ Free x := by
    refine ⟨hf x,?_⟩
    intro h u ha
    let F := fun y => x + U u (y-x)
    have hF (y : X) : arr u y (F y) := by
      have h' := hstep _ _ _ ha (y-x)
      rw [add_comm x (y-x),sub_add_cancel] at h'
      exact h'
    have hid := h F ⟨u,hF⟩ (by simp [F])
    have hall (y : X) : arr u y y := by
      have h' := hF y
      rw [hid y] at h'
      exact h'
    obtain ⟨w,hw,rfl⟩ := hs _ (hall 0)
    have he := hu _ _ _ _ ((hδ w hw).2 z) (hall z)
    apply (hδ w hw).1.mpr
    apply sq_eq_one_iff.mp
    have hh := hρ w hw z
    rw [he,hκ,mul_one] at hh
    exact hh.symm
  have pull (F : X → X) (hF : Ad F) (x : X) (hx : St x) : St (F x) := by
    obtain ⟨H,hH,hHF,hFH⟩ := hinv _ hF
    apply (heq _).mpr
    intro K hK hfix y
    have hFx : (H ∘ (K ∘ F)) x = x := by
      change H (K (F x)) = x
      rw [hfix]
      exact congrFun hHF x
    have h := hf _ hx _ (hcomp _ _ hH (hcomp _ _ hK hF)) hFx (H y)
    have hy : F (H y) = y := congrFun hFH y
    change H (K (F (H y))) = H y at h
    rw [hy] at h
    exact (show F (H (K y)) = K y from congrFun hFH (K y)).symm.trans
      ((congrArg F h).trans hy)
  refine ⟨heq,?_⟩
  intro F hF x
  obtain ⟨H,hH,hHF,_⟩ := hinv _ hF
  refine ⟨pull _ hF x,fun hx => ?_⟩
  have h := pull H hH (F x) hx
  rwa [show H (F x) = x from congrFun hHF x] at h

theorem the_one_origin_return_factors_the_whole_admissible_action :
    ∀ (W X Z : Type u) (Y : Type v)
      [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X)
      (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B ξ p.1 - p.2 • d ξ, 0)) →
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1
    ∀ (q : Y →L[ℝ] Z) (Λ : Z →L[ℝ] ℝ) (T Tcorr : X →L[ℝ] Y)
      (e : W ≃L[ℝ] Λ.ker),
    Tcorr.range = (Λ.comp q).ker →
    (∀ x, q (Tcorr x) = q (T x)) →
    (∀ p, q (T (d p)) = -(e p).val) →
    ∀ (Ad : (X → X) → Prop) (ρ : ℂ → X →L[ℝ] X) (rot : ℝ → X →L[ℝ] X),
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    (∀ ξ, Ad (a ξ)) → (∀ w : ℂ, ‖w‖ = 1 → ∃ r : ℝ, ρ w = rot r) →
    ∀ ε : ℝ, 0 < ε →
    (∀ x y, ‖x‖ + ‖y‖ ≤ ε → q (T x) = 0 → q (T y) = 0 →
      ∀ F, Ad F → F x = y → ∃ w : ℂ, ‖w‖ = 1 ∧ F = (ρ w : X → X)) →
    (∀ z, a 0 z = z) ∧ (∀ ξ z, a (-ξ) (a ξ z) = z) ∧
    ContDiff ℝ ∞ (fun p : W × X => a p.1 p.2) ∧
    (∀ p, HasDerivAt (fun t : ℝ => a (t • p) 0) ((-d) p) 0) ∧
    ∃ (R : X →L[ℝ] Λ.ker) (c : X → W) (O : Set X),
      (∀ x, (R x).val = q (T x)) ∧ (∀ p, e p = R ((-d) p)) ∧
      (∀ x, x ∈ R.ker ↔ q (T x) = 0) ∧
      c 0 = 0 ∧ IsOpen O ∧ 0 ∈ O ∧ ContDiffOn ℝ ∞ c O ∧
      let ret := fun z => a (c z) z
      ContDiffOn ℝ ∞ ret O ∧
      (∀ z ∈ O, q (T (ret z)) = 0 ∧ (q (T z) = 0 → c z = 0 ∧ ret z = z)) ∧
      ContinuousAt c 0 ∧ ret 0 = 0 ∧ ContinuousAt ret 0 ∧
      (∀ᶠ z in 𝓝 0, q (T (ret z)) = 0) ∧
      (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
        ∀ K : X → X, Ad K → K 0 = v → ∃ r : ℝ, ∀ b : X, b = rot r (a ξ (K b))) ∧
      (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
        ∀ K : X → X, Ad K → K 0 = v → ∀ b : X, ∃ r : ℝ, b = rot r (a ξ (K b))) ∧
      ∀ t : ℝ, t ≤ ε/2 →
        let D := {x | x ∈ Metric.closedBall (0:X) t ∧ q (T x) = 0}
        ∀ F, Ad F → ∀ x ∈ D, F x ∈ D → ∃ w : ℂ, ‖w‖ = 1 ∧ F = (ρ w : X → X) := by
  intro W X Z Y _ _ _ _ _ _ _ _ _ _ _ d B H hH a q Λ T Tcorr e hrange hcol hd
    Ad ρ rot hcomp hinv ha hρ ε hε hs
  obtain ⟨hz,hr,hg,ho,R,c,O,hR,he,hk,hc,hO,h0,hcs,hret⟩ :=
    the_negative_first_row_produces_the_same_smooth_return_at_the_origin
      W X Z Y d B H hH q Λ T Tcorr e hrange hcol hd
  let ret := fun z => a (c z) z
  have hrs : ContDiffOn ℝ ∞ ret O := hret.1
  have hfix := hret.2
  have hn := hO.mem_nhds h0
  have hcc : ContinuousAt c 0 := hcs.continuousOn.continuousAt hn
  have hrc : ContinuousAt ret 0 := hrs.continuousOn.continuousAt hn
  have hr0 : ret 0 = 0 := by
    change a (c 0) 0 = 0
    rw [hc]
    exact hz 0
  have hslice : ∀ᶠ z in 𝓝 0, q (T (ret z)) = 0 :=
    Filter.eventually_of_mem hn fun z h => (hfix z h).1
  exact ⟨hz,hr,hg,ho,R,c,O,hR,he,hk,hc,hO,h0,hcs,hrs,hfix,hcc,hr0,hrc,hslice,
    the_same_origin_return_factors_every_admissible_map_on_every_input
      Ad a (q.comp T) ρ rot hcomp hinv ha hρ ε hε hs c hc hcc hr0 hrc hslice⟩

private theorem checkedExpected :
  ∀ (W X Z : Type u) (Y : Type v)
      [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (d : W →L[ℝ] X) (B : W →L[ℝ] X →L[ℝ] X)
      (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (B ξ p.1 - p.2 • d ξ, 0)) →
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1
    ∀ (q : Y →L[ℝ] Z) (Λ : Z →L[ℝ] ℝ) (T Tcorr : X →L[ℝ] Y)
      (e : W ≃L[ℝ] Λ.ker),
    Tcorr.range = (Λ.comp q).ker →
    (∀ x, q (Tcorr x) = q (T x)) →
    (∀ p, q (T (d p)) = -(e p).val) →
    ∀ (Ad : (X → X) → Prop) (ρ : ℂ → X →L[ℝ] X) (rot : ℝ → X →L[ℝ] X),
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    (∀ ξ, Ad (a ξ)) → (∀ w : ℂ, ‖w‖ = 1 → ∃ r : ℝ, ρ w = rot r) →
    ∀ ε : ℝ, 0 < ε →
    (∀ x y, ‖x‖ + ‖y‖ ≤ ε → q (T x) = 0 → q (T y) = 0 →
      ∀ F, Ad F → F x = y → ∃ w : ℂ, ‖w‖ = 1 ∧ F = (ρ w : X → X)) →
    (∀ z, a 0 z = z) ∧ (∀ ξ z, a (-ξ) (a ξ z) = z) ∧
    ContDiff ℝ ∞ (fun p : W × X => a p.1 p.2) ∧
    (∀ p, HasDerivAt (fun t : ℝ => a (t • p) 0) ((-d) p) 0) ∧
    ∃ (R : X →L[ℝ] Λ.ker) (c : X → W) (O : Set X),
      (∀ x, (R x).val = q (T x)) ∧ (∀ p, e p = R ((-d) p)) ∧
      (∀ x, x ∈ R.ker ↔ q (T x) = 0) ∧
      c 0 = 0 ∧ IsOpen O ∧ 0 ∈ O ∧ ContDiffOn ℝ ∞ c O ∧
      let ret := fun z => a (c z) z
      ContDiffOn ℝ ∞ ret O ∧
      (∀ z ∈ O, q (T (ret z)) = 0 ∧ (q (T z) = 0 → c z = 0 ∧ ret z = z)) ∧
      ContinuousAt c 0 ∧ ret 0 = 0 ∧ ContinuousAt ret 0 ∧
      (∀ᶠ z in 𝓝 0, q (T (ret z)) = 0) ∧
      (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
        ∀ K : X → X, Ad K → K 0 = v → ∃ r : ℝ, ∀ b : X, b = rot r (a ξ (K b))) ∧
      (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
        ∀ K : X → X, Ad K → K 0 = v → ∀ b : X, ∃ r : ℝ, b = rot r (a ξ (K b))) ∧
      ∀ t : ℝ, t ≤ ε/2 →
        let D := {x | x ∈ Metric.closedBall (0:X) t ∧ q (T x) = 0}
        ∀ F, Ad F → ∀ x ∈ D, F x ∈ D → ∃ w : ℂ, ‖w‖ = 1 ∧ F = (ρ w : X → X) := the_one_origin_return_factors_the_whole_admissible_action.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalTheOneOriginReturnFactorsTheWholeAdmissibleAction
