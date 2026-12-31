import KnotHolonomy.Unknotting.DiagramEquivalence.SourceArcDiffeomorphism
import KnotHolonomy.Unknotting.DiagramEquivalence.TripleSourceArcs
import KnotHolonomy.Unknotting.DiagramEquivalence.ParametricLocalMotion
import KnotHolonomy.Unknotting.DiagramEquivalence.TangencySourceArcs
import Mathlib.Data.List.FinRange

/-!
# Global common source coordinates from actual local Circle motions

Compactly supported real diffeomorphisms are dilated, extended through actual
source arcs, and composed over disjoint targets. Both directions of the global
family are proved jointly smooth. Actual inverse spacetime chart tracks supply
the local motions used in the final straightening construction.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CommonSourceArcs
open SourceArcDiffeomorphism TripleSourceArcs

/-- Concrete finite composition, with the list order fixed explicitly. -/
def composeFamilies {ι : Type*} (F : ι → ℝ → CircleDiffeomorphism) :
    List ι → ℝ → CircleDiffeomorphism
  | [], _ => Diffeomorph.refl (𝓡 1) Circle ∞
  | i :: l, t => (composeFamilies F l t).trans (F i t)

theorem composeFamilies_contMDiff {ι : Type*} (F : ι → ℝ → CircleDiffeomorphism)
    (hF : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun p : ℝ × Circle => F i p.1 p.2)) (l : List ι) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun p : ℝ × Circle => composeFamilies F l p.1 p.2) := by
  induction l with
  | nil => exact contMDiff_snd
  | cons i l ih => exact (hF i).comp (contMDiff_fst.prodMk ih)

theorem composeFamilies_symm_contMDiff {ι : Type*} (F : ι → ℝ → CircleDiffeomorphism)
    (hF : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun p : ℝ × Circle => (F i p.1).symm p.2)) (l : List ι) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun p : ℝ × Circle => (composeFamilies F l p.1).symm p.2) := by
  induction l with
  | nil => exact contMDiff_snd
  | cons i l ih => exact ih.comp (contMDiff_fst.prodMk (hF i))

theorem composeFamilies_fixed {ι : Type*} (F : ι → ℝ → CircleDiffeomorphism)
    (l : List ι) (t : ℝ) (x : Circle) (hfix : ∀ i ∈ l, F i t x = x) :
    composeFamilies F l t x = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change F i t (composeFamilies F l t x) = x
    rw [ih (fun j hj => hfix j (List.mem_cons_of_mem i hj))]
    exact hfix i (List.mem_cons_self)

/-- Every component fixes the other targets and preserves its own target, so
one finite composition has exactly the assigned action on each disjoint arc. -/
theorem composeFamilies_action {ι : Type*} [DecidableEq ι]
    (F : ι → ℝ → CircleDiffeomorphism) (T : ι → Set Circle)
    (hother : ∀ i j, i ≠ j → ∀ t x, x ∈ T j → F i t x = x)
    (hkeep : ∀ i t x, x ∈ T i → F i t x ∈ T i)
    (l : List ι) (hl : l.Nodup) (i : ι) (hi : i ∈ l)
    (t : ℝ) (x : Circle) (hx : x ∈ T i) :
    composeFamilies F l t x = F i t x := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hl
    change F j t (composeFamilies F l t x) = F i t x
    by_cases hji : j = i
    · subst j
      rw [composeFamilies_fixed F l t x (by
        intro j hj
        exact hother j i (fun he => hnot (he ▸ hj)) t x hx)]
    · have hil : i ∈ l := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
      rw [ih hnd hil]
      exact hother j i hji t (F i t x) (hkeep i t x hx)

/-- Dilate the actual real map, rather than assuming a source-extension map. -/
def scaledRealFamily (d : ℝ) (hd : d ≠ 0) (e : ℝ → RealDiffeomorphism)
    (t : ℝ) : RealDiffeomorphism :=
  ((sourceDilation d hd).trans (e t)).trans (sourceDilation d hd).symm

@[simp] theorem scaledRealFamily_apply (d : ℝ) (hd : d ≠ 0)
    (e : ℝ → RealDiffeomorphism) (t s : ℝ) :
    scaledRealFamily d hd e t s = e t (d*s)/d := rfl

@[simp] theorem scaledRealFamily_symm_apply (d : ℝ) (hd : d ≠ 0)
    (e : ℝ → RealDiffeomorphism) (t s : ℝ) :
    (scaledRealFamily d hd e t).symm s = (e t).symm (d*s)/d := rfl

theorem scaledRealFamily_contDiff (d : ℝ) (hd : d ≠ 0)
    (e : ℝ → RealDiffeomorphism)
    (he : ContDiff ℝ ∞ (fun p : ℝ × ℝ => e p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => scaledRealFamily d hd e p.1 p.2) :=
  (he.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))).div_const d

theorem scaledRealFamily_symm_contDiff (d : ℝ) (hd : d ≠ 0)
    (e : ℝ → RealDiffeomorphism)
    (he : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (e p.1).symm p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => (scaledRealFamily d hd e p.1).symm p.2) :=
  (he.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))).div_const d

theorem scaledRealFamily_fixed (d : ℝ) (hd : 0 < d)
    (e : ℝ → RealDiffeomorphism)
    (hfix : ∀ t x, x ∉ Ioo (-d) d → e t x = x) :
    ∀ t s, 1 ≤ |s| → scaledRealFamily d hd.ne' e t s = s := by
  intro t s hs
  have hnot : d*s ∉ Ioo (-d) d := by
    intro hmem
    have habs : |d*s| < d := abs_lt.mpr hmem
    rw [abs_mul,abs_of_pos hd] at habs
    have hge : d ≤ d*|s| := by nlinarith
    exact (not_lt_of_ge hge) habs
  rw [scaledRealFamily_apply,hfix t (d*s) hnot]
  simp [hd.ne']

theorem scaledRealFamily_zero (d : ℝ) (hd : d ≠ 0)
    (e : ℝ → RealDiffeomorphism) (he0 : ∀ x, e 0 x = x) (s : ℝ) :
    scaledRealFamily d hd e 0 s = s := by
  rw [scaledRealFamily_apply,he0]
  simp [hd]

/-- The concrete finite disjoint source extension. -/
def combinedSourceFamily {n : ℕ} (arcs : Fin n → Reidemeister.SourceArc)
    (e : Fin n → ℝ → RealDiffeomorphism)
    (hfix : ∀ i t s, 1 ≤ |s| → e i t s = s) : ℝ → CircleDiffeomorphism :=
  composeFamilies (fun i => extendFamily (arcs i) (e i) (hfix i)) (List.finRange n)

/-- Joint smoothness, the inverse family, exact full-arc action, and fixed
exterior are all properties of the actually constructed finite composition. -/
theorem combinedSourceFamily_properties {n : ℕ} (arcs : Fin n → Reidemeister.SourceArc)
    (hdisj : ∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target)
    (e : Fin n → ℝ → RealDiffeomorphism)
    (hfix : ∀ i t s, 1 ≤ |s| → e i t s = s)
    (he : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => e i p.1 p.2))
    (hei : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => (e i p.1).symm p.2))
    (he0 : ∀ i s, e i 0 s = s) :
    let ρ := combinedSourceFamily arcs e hfix
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun p : ℝ × Circle => ρ p.1 p.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun p : ℝ × Circle => (ρ p.1).symm p.2) ∧
    (∀ x, ρ 0 x = x) ∧
    (∀ t x, (∀ i, x ∉ (arcs i).chart.target) → ρ t x = x) ∧
    ∀ i t s, s ∈ Ioo (-10 : ℝ) 10 → ρ t ((arcs i).chart s) = (arcs i).chart (e i t s) := by
  classical
  let F : Fin n → ℝ → CircleDiffeomorphism :=
    fun i => extendFamily (arcs i) (e i) (hfix i)
  have hF0 : ∀ i x, F i 0 x = x := by
    intro i x
    change extendFun (arcs i) (e i 0) x = x
    by_cases hx : x ∈ (arcs i).chart.target
    · simp only [extendFun,ite_eq_left hx,he0,(arcs i).chart.right_inv hx]
    · exact extendFun_fixed (arcs i) (e i 0) x hx
  have hOther : ∀ i j, i ≠ j → ∀ t x,
      x ∈ (arcs j).chart.target → F i t x = x := by
    intro i j hij t x hx
    exact extend_fixed (arcs i) (e i t) (hfix i t) x
      (fun hi => Set.disjoint_left.mp (hdisj i j hij) hi hx)
  have hKeep : ∀ i t x, x ∈ (arcs i).chart.target → F i t x ∈ (arcs i).chart.target :=
    fun i t x hx => extend_mem_target (arcs i) (e i t) (hfix i t) x hx
  refine ⟨composeFamilies_contMDiff F
      (fun i => extendFamily_contMDiff (arcs i) (e i) (hfix i) (he i)) _,
    composeFamilies_symm_contMDiff F
      (fun i => extendFamily_symm_contMDiff (arcs i) (e i) (hfix i) (hei i)) _,?_,?_,?_⟩
  · intro x
    exact composeFamilies_fixed F _ 0 x (fun i _ => hF0 i x)
  · intro t x hx
    exact composeFamilies_fixed F _ t x
      (fun i _ => extend_fixed (arcs i) (e i t) (hfix i t) x (hx i))
  · intro i t s hs
    have htarget : (arcs i).chart s ∈ (arcs i).chart.target :=
      (arcs i).chart.map_source (by simpa only [(arcs i).source_eq] using hs)
    have h := composeFamilies_action F (fun j => (arcs j).chart.target) hOther hKeep
      (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i) t _ htarget
    exact h.trans (extend_chart (arcs i) (e i t) (hfix i t) s hs)


/-- Actual inverse spacetime charts are straightened simultaneously by one
global Circle diffeomorphism family. Real flows are supported in prescribed
small angular intervals, dilated to fixed collars, and extended/composed over
disjoint actual arcs. Both global directions are jointly smooth at all times. -/
theorem exists_global_inverse_chart_straightening {n : ℕ}
    (θ : Fin n → ℝ) (hθ : Injective (fun i => Circle.exp (θ i)))
    (A : Fin n → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) (A i).source)
    (hAi : ∀ i, ContDiffOn ℝ ∞ (A i).symm (A i).target)
    (htime : ∀ i p, p ∈ (A i).source → (A i p).1 = p.1)
    (hA0source : ∀ i, (0,0) ∈ (A i).source)
    (hA0 : ∀ i, A i (0,0) = (0,0)) :
    ∃ d > 0, ∃ arcs : Fin n → Reidemeister.SourceArc,
      (∀ i s, (arcs i).chart s = Circle.exp (θ i+d*s)) ∧
      (∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target) ∧
      ∃ ε > 0, ∃ r > 0, ∃ ρ : ℝ → CircleDiffeomorphism,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
          (fun p : ℝ × Circle => ρ p.1 p.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
          (fun p : ℝ × Circle => (ρ p.1).symm p.2) ∧
        (∀ x, ρ 0 x = x) ∧
        (∀ t x, (∀ i, x ∉ (arcs i).chart.target) → ρ t x = x) ∧
        ∀ i t s, |t| < ε → |s| < 10 →
          (0,r*s) ∈ (A i).target ∧ (t,r*s) ∈ (A i).target ∧
          Circle.exp (θ i+((A i).symm (0,r*s)).2) ∈ (arcs i).chart.target ∧
          Circle.exp (θ i+((A i).symm (t,r*s)).2) ∈ (arcs i).chart.target ∧
          ρ t (Circle.exp (θ i+((A i).symm (0,r*s)).2)) =
            Circle.exp (θ i+((A i).symm (t,r*s)).2) := by
  classical
  obtain ⟨c,hc0,_,hc,hcs,hci,hdisj⟩ :=
    exists_disjoint_angular_charts (fun i => Circle.exp (θ i)) hθ
  obtain ⟨d,hd,hinside⟩ := exists_common_source_scale c hc0
  let arcs : Fin n → Reidemeister.SourceArc := fun i =>
    scaledSourceArc (c i) (hcs i) (hci i) d hd (hinside i)
  have hArc : ∀ i s, (arcs i).chart s = Circle.exp (θ i+d*s) := by
    intro i s
    change c i (d*s) = Circle.exp (θ i+d*s)
    rw [hc,Circle.exp_add]
  have hArcSubset : ∀ i, (arcs i).chart.target ⊆ (c i).target :=
    fun i => scaledSourceArc_target_subset (c i) (hcs i) (hci i) d hd (hinside i)
  have hArcDisj : ∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target :=
    fun i j hij => (hdisj i j hij).mono (hArcSubset i) (hArcSubset j)
  have htarget0 : ∀ i, (0,0) ∈ (A i).target :=
    fun i => (hA0 i) ▸ (A i).map_source (hA0source i)
  have hInv0 : ∀ i, (A i).symm (0,0) = (0,0) := by
    intro i
    simpa only [hA0 i] using (A i).left_inv (hA0source i)
  have hmotion : ∀ i, ∃ ε b : ℝ, 0 < ε ∧ 0 < b ∧
      ∃ (e : ℝ → RealDiffeomorphism) (L : Set ℝ),
        IsCompact L ∧ L ⊆ Ioo (-d) d ∧
        ContDiff ℝ ∞ (fun p : ℝ × ℝ => e p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ × ℝ => (e p.1).symm p.2) ∧
        (∀ x, e 0 x = x) ∧ (∀ t x, x ∉ L → e t x = x) ∧
        (∀ t, |t| < ε → ∀ x, |x| ≤ b →
          (t,x) ∈ (A i).target ∧ e t ((A i).symm (0,x)).2 = ((A i).symm (t,x)).2) := by
    intro i
    obtain ⟨ε,b,hε,hb,e,L,hL,hLU,hes,hei,he0,hfix,htrack,_⟩ :=
      ParametricLocalMotion.exists_uniform_parametric_local_motion (A i).symm
        (hAi i) (hA i) (fun p hp => by
          have h := congrArg Prod.fst ((A i).right_inv hp)
          rw [htime i _ ((A i).map_target hp)] at h
          exact h)
        (htarget0 i) (hInv0 i) (Ioo (-d) d) isOpen_Ioo ⟨neg_lt_zero.mpr hd,hd⟩
    exact ⟨ε,b,hε,hb,e,L,hL,hLU,hes,hei,he0,hfix,
      fun t ht x hx => htrack t ht x (by simpa only [Real.norm_eq_abs] using hx)⟩
  choose εi bi hεi hbi e L hL hLU he hei he0 hfix htrack using hmotion
  let f : Fin n → ℝ → RealDiffeomorphism := fun i => scaledRealFamily d hd.ne' (e i)
  have hfixU : ∀ i t x, x ∉ Ioo (-d) d → e i t x = x :=
    fun i t x hx => hfix i t x (fun hxl => hx (hLU i hxl))
  have hfFix : ∀ i t s, 1 ≤ |s| → f i t s = s :=
    fun i => scaledRealFamily_fixed d hd (e i) (hfixU i)
  have hf : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => f i p.1 p.2) :=
    fun i => scaledRealFamily_contDiff d hd.ne' (e i) (he i)
  have hfi : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => (f i p.1).symm p.2) :=
    fun i => scaledRealFamily_symm_contDiff d hd.ne' (e i) (hei i)
  have hf0 : ∀ i s, f i 0 s = s :=
    fun i => scaledRealFamily_zero d hd.ne' (e i) (he0 i)
  let ρ := combinedSourceFamily arcs f hfFix
  have hρ := combinedSourceFamily_properties arcs hArcDisj f hfFix hf hfi hf0
  have htNear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, |t| < εi i :=
    Filter.eventually_all.mpr (fun i =>
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hεi i))
  obtain ⟨δ,hδ,htBall⟩ := Metric.mem_nhds_iff.mp htNear
  have hxNear : ∀ᶠ x : ℝ in 𝓝 0, ∀ i,
      |x| < bi i ∧ |((A i).symm (0,x)).2| < d := by
    apply Filter.eventually_all.mpr
    intro i
    have hcInv : ContinuousAt (fun x : ℝ => ((A i).symm (0,x)).2) 0 :=
      continuous_snd.continuousAt.comp
        (((A i).continuousAt_symm (htarget0 i)).comp
          (f := fun x : ℝ => (0,x)) (x := 0)
          (continuous_const.prodMk continuous_id).continuousAt)
    have hInvNear : ∀ᶠ x : ℝ in 𝓝 0, ((A i).symm (0,x)).2 ∈ Ioo (-d) d :=
      hcInv.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by
        simpa only [hInv0 i] using (show (0 : ℝ) ∈ Ioo (-d) d from ⟨neg_lt_zero.mpr hd,hd⟩)))
    filter_upwards [hInvNear,
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hbi i)] with x hx hb
    exact ⟨hb,abs_lt.mpr hx⟩
  obtain ⟨η,hη,hxBall⟩ := Metric.mem_nhds_iff.mp hxNear
  let ε : ℝ := δ/2
  let r : ℝ := η/20
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨d,hd,arcs,hArc,hArcDisj,ε,hε,r,hr,ρ,hρ.1,hρ.2.1,hρ.2.2.1,hρ.2.2.2.1,?_⟩
  intro i t s ht hs
  have htimeSmall : |t| < εi i := htBall (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    dsimp [ε] at ht
    linarith) i
  have hcoordSmall : |r*s| < bi i ∧ |((A i).symm (0,r*s)).2| < d :=
    hxBall (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hr]
      have hh := mul_lt_mul_of_pos_left hs hr
      dsimp [r] at hh ⊢
      linarith) i
  obtain ⟨hTarget,hTrack⟩ := htrack i t htimeSmall (r*s) hcoordSmall.1.le
  have hTarget0 := (htrack i 0 (by simpa using hεi i) (r*s) hcoordSmall.1.le).1
  let z : ℝ := ((A i).symm (0,r*s)).2/d
  have hz : |z| < 1 := by
    dsimp [z]
    rw [abs_div,abs_of_pos hd]
    exact (div_lt_one hd).mpr hcoordSmall.2
  have hzArc : z ∈ Ioo (-10 : ℝ) 10 := abs_lt.mp (hz.trans (by norm_num))
  have hbase : (arcs i).chart z = Circle.exp (θ i+((A i).symm (0,r*s)).2) := by
    rw [hArc]
    dsimp [z]
    simp only [mul_div_cancel₀ _ hd.ne']
  have hnew : (arcs i).chart (f i t z) = Circle.exp (θ i+((A i).symm (t,r*s)).2) := by
    rw [hArc]
    change Circle.exp (θ i+d*(e i t (d*z)/d)) = _
    dsimp [z]
    simp only [mul_div_cancel₀ _ hd.ne',hTrack]
  have hsource : z ∈ (arcs i).chart.source := by simpa only [(arcs i).source_eq] using hzArc
  refine ⟨hTarget0,hTarget,hbase ▸ (arcs i).chart.map_source hsource,
    hnew ▸ (arcs i).chart.map_source (mapsTo_source (arcs i) (f i t) (hfFix i t) hsource),?_⟩
  have h := hρ.2.2.2.2 i t z hzArc
  simpa only [hbase,hnew] using h

/-- Construct actual spacetime inverse cores restricted to the proved RII
model germ. Every core inverse has the actual raw formula and polynomial
value, with all source and plane guards proved on its entire target. -/
theorem exists_model_source_spacetime_cores
    {γ₀ γ₁ : TangencyBranchNormalForm.Source → Plane}
    (R : TangencyBranchNormalForm.BranchNormalForm γ₀ γ₁) :
    ∃ A : Fin 2 → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (∀ i, ContDiffOn ℝ ∞ (A i) (A i).source) ∧
      (∀ i, ContDiffOn ℝ ∞ (A i).symm (A i).target) ∧
      (∀ i p, p ∈ (A i).source → (A i p).1 = p.1) ∧
      (∀ i, (0,0) ∈ (A i).source) ∧ (∀ i, A i (0,0) = (0,0)) ∧
      ∀ i q, q ∈ (A i).target →
        let u := (TangencyMoveLocalization.branchSource R i q.1).symm (R.commonSource.symm q.2)
        R.commonSource.symm q.2 ∈ (TangencyMoveLocalization.branchSource R i q.1).target ∧
        u ∈ (TangencyMoveLocalization.branchSource R i q.1).source ∧
        (A i).symm q = (q.1,u) ∧
        TangencyMoveLocalization.branchGerm γ₀ γ₁ i (q.1,u) ∈ (R.plane q.1).source ∧
        R.plane q.1 (TangencyMoveLocalization.branchGerm γ₀ γ₁ i (q.1,u)) =
          TangencySourceArcs.rawModel R.scale q.1 i q.2 := by
  obtain ⟨S,hS,hSz,hRaw,hInv,hevent⟩ := TangencySourceArcs.exists_normal_form_source_cores R
  have hcore : ∀ i : Fin 2, ∃ (g : ℝ × ℝ → ℝ)
      (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      ContDiff ℝ ∞ g ∧ g (0,0) = 0 ∧
      (∀ p, e p = (p.1,g p)) ∧ (0,0) ∈ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p ∈ e.source, p.2 ∈ (S i p.1).source ∧ g p = S i p.1 p.2) ∧
      ∀ q ∈ e.target, q.2 ∈ (S i q.1).target ∧ e.symm q = (q.1,(S i q.1).symm q.2) := by
    intro i
    apply exists_source_spacetime_core (S i) (hS i) ?_ (hSz i)
    filter_upwards [hevent] with p hp
    exact (hp i).1
  choose g e hg hg0 he he0 hes hei hRawCore hInvCore using hcore
  let W : Set (ℝ × ℝ) := interior {p | ∀ i,
    p.2 ∈ (S i p.1).source ∧ TangencyMoveLocalization.branchGerm γ₀ γ₁ i p ∈ (R.plane p.1).source ∧
      R.plane p.1 (TangencyMoveLocalization.branchGerm γ₀ γ₁ i p) =
        TangencySourceArcs.rawModel R.scale p.1 i (S i p.1 p.2)}
  have hW0 : (0,0) ∈ W := mem_interior_iff_mem_nhds.mpr hevent
  let A : Fin 2 → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
    fun i => (e i).restrOpen W isOpen_interior
  refine ⟨A,fun i => (hes i).mono inter_subset_left,
    fun i => (hei i).mono inter_subset_left,
    (fun i p _ => by change (e i p).1 = p.1; rw [he]),
    (fun i => ⟨he0 i,hW0⟩),(fun i => by change e i (0,0) = (0,0); rw [he,hg0]),?_⟩
  intro i q hq
  obtain ⟨hTarget,hPair⟩ := hInvCore i q hq.1
  obtain ⟨hRawTarget,hInverse⟩ := hInv i q.1 q.2 hTarget
  have hp := (A i).map_target hq
  have hModel := interior_subset (s := {p : ℝ × ℝ | ∀ j,
    p.2 ∈ (S j p.1).source ∧ TangencyMoveLocalization.branchGerm γ₀ γ₁ j p ∈ (R.plane p.1).source ∧
      R.plane p.1 (TangencyMoveLocalization.branchGerm γ₀ γ₁ j p) =
        TangencySourceArcs.rawModel R.scale p.1 j (S j p.1 p.2)}) hp.2 i
  have hPairA : (A i).symm q = (q.1,(S i q.1).symm q.2) := hPair
  rw [hPairA] at hModel
  rw [(S i q.1).right_inv hTarget] at hModel
  have hPairRaw : (A i).symm q =
      (q.1,(TangencyMoveLocalization.branchSource R i q.1).symm (R.commonSource.symm q.2)) := by
    rw [hPairA,hInverse]
  rw [hInverse] at hModel
  exact ⟨hRawTarget,(TangencyMoveLocalization.branchSource R i q.1).map_target hRawTarget,
    hPairRaw,hModel.2.1,hModel.2.2⟩

/-- Actual generic RII data admit one global source reparametrization family
straightening both entire inverse-coordinate arcs, preserving the proved
actual raw/plane guards and polynomial values on a uniform time interval.
Support arcs are common fixed actual angular arcs throughout the family. -/
theorem generic_rii_global_source_straightening
    {H : PlanarMovieJets.Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, PlanarMovieJets.Space) ∞ H)
    {a : PlanarMovieJets.Param} (hg : GenericPlanarMovie.GoodTests H a)
    (x : PlanarMovieJets.AngleConfig 2) (hx : x ∈ GenericPlanarMovie.domain 2)
    (hz : GenericPlanarMovie.test GenericPlanarMovie.riiTest H (a,x) = 0) :
    ∃ R : TangencyBranchNormalForm.BranchNormalForm
      (TangencyMoveLocalization.localBranch H a x 0) (TangencyMoveLocalization.localBranch H a x 1),
      ∃ d > 0, ∃ arcs : Fin 2 → Reidemeister.SourceArc,
        (∀ i s, (arcs i).chart s = Circle.exp (x.2 i+d*s)) ∧
        (∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target) ∧
        ∃ ε > 0, ∃ r > 0, ∃ ρ : ℝ → CircleDiffeomorphism,
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
            (fun p : ℝ × Circle => ρ p.1 p.2) ∧
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
            (fun p : ℝ × Circle => (ρ p.1).symm p.2) ∧
          (∀ z, ρ 0 z = z) ∧
          (∀ t z, (∀ i, z ∉ (arcs i).chart.target) → ρ t z = z) ∧
          ∀ i t s, |t| < ε → |s| < 10 →
            let u₀ := (TangencyMoveLocalization.branchSource R i 0).symm (R.commonSource.symm (r*s))
            let u := (TangencyMoveLocalization.branchSource R i t).symm (R.commonSource.symm (r*s))
            R.commonSource.symm (r*s) ∈ (TangencyMoveLocalization.branchSource R i 0).target ∧
            R.commonSource.symm (r*s) ∈ (TangencyMoveLocalization.branchSource R i t).target ∧
            u₀ ∈ (TangencyMoveLocalization.branchSource R i 0).source ∧
            u ∈ (TangencyMoveLocalization.branchSource R i t).source ∧
            Circle.exp (x.2 i+u₀) ∈ (arcs i).chart.target ∧
            Circle.exp (x.2 i+u) ∈ (arcs i).chart.target ∧
            GenericPlanarMovie.planeFamily H a (x.1+t) (Circle.exp (x.2 i+u)) -
              TangencyMoveLocalization.eventPoint H a x ∈ (R.plane t).source ∧
            R.plane t (GenericPlanarMovie.planeFamily H a (x.1+t) (Circle.exp (x.2 i+u)) -
              TangencyMoveLocalization.eventPoint H a x) = TangencySourceArcs.rawModel R.scale t i (r*s) ∧
            ρ t (Circle.exp (x.2 i+u₀)) = Circle.exp (x.2 i+u) := by
  obtain ⟨R⟩ := TangencyMoveLocalization.normalForm_of_actual_rii_zero hH hg x hx hz
  obtain ⟨A,hA,hAi,hTime,hA0source,hA0,hRaw⟩ := exists_model_source_spacetime_cores R
  obtain ⟨d,hd,arcs,hArc,hDisj,ε,hε,r,hr,ρ,hρ,hρi,hρ0,hFix,hTrack⟩ :=
    exists_global_inverse_chart_straightening x.2 hx.2 A hA hAi hTime hA0source hA0
  refine ⟨R,d,hd,arcs,hArc,hDisj,ε,hε,r,hr,ρ,hρ,hρi,hρ0,hFix,?_⟩
  intro i t s ht hs
  obtain ⟨hTarget0,hTarget,hCircle0,hCircle,hTransport⟩ := hTrack i t s ht hs
  obtain ⟨hRawTarget0,hRawSource0,hPair0,_,_⟩ := hRaw i (0,r*s) hTarget0
  obtain ⟨hRawTarget,hRawSource,hPair,hPlane,hModel⟩ := hRaw i (t,r*s) hTarget
  simp only [hPair0,hPair] at hCircle0 hCircle hTransport
  have hActual : TangencyMoveLocalization.branchGerm
      (TangencyMoveLocalization.localBranch H a x 0) (TangencyMoveLocalization.localBranch H a x 1) i
      (t,(TangencyMoveLocalization.branchSource R i t).symm (R.commonSource.symm (r*s))) =
      GenericPlanarMovie.planeFamily H a (x.1+t)
        (Circle.exp (x.2 i+(TangencyMoveLocalization.branchSource R i t).symm (R.commonSource.symm (r*s)))) -
          TangencyMoveLocalization.eventPoint H a x := by
    fin_cases i <;> rfl
  exact ⟨hRawTarget0,hRawTarget,hRawSource0,hRawSource,hCircle0,hCircle,
    hActual ▸ hPlane,hActual ▸ hModel,hTransport⟩
end KnotHolonomy.Unknotting.DiagramEquivalence.CommonSourceArcs