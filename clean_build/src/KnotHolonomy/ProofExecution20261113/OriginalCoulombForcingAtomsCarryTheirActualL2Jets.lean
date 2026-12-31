import KnotHolonomy.ProofExecution20261113.OriginalCoulombForcingHasItsActualTwoWeakDerivatives

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators Pointwise

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombForcingAtomsCarryTheirActualL2Jets

open OriginalCoulombForcingHasItsActualTwoWeakDerivatives
  (E4 C4 Op firstDuhamel secondDuhamel firstWeakJet weakFirstOrder actualFirstOrder)

abbrev Generator := ℝ → E4 → Op
abbrev Propagator := ℝ → ℝ → E4 → Op
abbrev L := Lp C4 2 (volume : Measure E4)

def basis (i : Fin 4) : E4 := S4StereographicMetric.basis i

def gen1 (A : Generator) (i : Fin 4) (t : ℝ) (x : E4) : Op :=
  fderiv ℝ (A t) x (basis i)

def gen2 (A : Generator) (i j : Fin 4) (t : ℝ) (x : E4) : Op :=
  fderiv ℝ (gen1 A i t) x (basis j)

def hol1 (U : Propagator) (i : Fin 4) (t : ℝ) (x : E4) : Op :=
  fderiv ℝ (U t 0) x (basis i)

def hol2 (U : Propagator) (i j : Fin 4) (t : ℝ) (x : E4) : Op :=
  fderiv ℝ (hol1 U i t) x (basis j)

def loopRows (A : Generator) (U : Propagator) : Prop :=
  ContDiff ℝ ∞ (fun q : ℝ × E4 => A q.1 q.2) ∧
  ContDiff ℝ ∞ (fun q : ℝ × E4 => U q.1 0 q.2) ∧
  (∀ t x, U t t x = ContinuousLinearMap.id ℂ C4) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
    HasDerivAt (fun s => U s 0 x) ((A t x).comp (U t 0 x)) t) ∧
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) t, ∀ x,
    HasDerivAt (fun r => U t r x) (-((U t s x).comp (A s x))) s

def unitaryRows (U : Propagator) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) t, ∀ x,
    ‖U t s x‖ ≤ 1 ∧ ‖U s 0 x‖ ≤ 1

def atom (χ : E4 → ℝ) (U : Propagator) (a : C4) (x : E4) : C4 :=
  χ x • U 1 0 x a

def cut1 (χ : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ χ x (basis i)

def cut2 (χ : E4 → ℝ) (i j : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ (cut1 χ i) x (basis j)

def atom1 (χ : E4 → ℝ) (U : Propagator) (a : C4) (i : Fin 4) (x : E4) : C4 :=
  cut1 χ i x • U 1 0 x a + χ x • hol1 U i 1 x a

def atom2 (χ : E4 → ℝ) (U : Propagator) (a : C4) (i j : Fin 4) (x : E4) : C4 :=
  cut2 χ i j x • U 1 0 x a + cut1 χ i x • hol1 U j 1 x a +
    cut1 χ j x • hol1 U i 1 x a + χ x • hol2 U i j 1 x a

def atomBounds (K : Set E4) (χ : E4 → ℝ) (A : Generator)
    (m₀ m₁ m₂ d h : ℝ) : Prop :=
  0 ≤ m₀ ∧ 0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 0 ≤ d ∧ 0 ≤ h ∧
  ∀ x ∈ K, |χ x| ≤ m₀ ∧ (∀ i, |cut1 χ i x| ≤ m₁) ∧
    (∀ i j, |cut2 χ i j x| ≤ m₂) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, (∀ i, ‖gen1 A i s x‖ ≤ d) ∧
      (∀ i j, ‖gen2 A i j s x‖ ≤ h)

def atomConstant (a : C4) (m₀ m₁ m₂ d h : ℝ) : ℝ :=
  ‖a‖ * (m₀ + 2 * m₁ + m₂) * (1 + 2 * d + h + 2 * d ^ 2)

def atomLpBound (K : Set E4) (a : C4) (m₀ m₁ m₂ d h : ℝ) : ℝ :=
  Real.sqrt (((volume : Measure E4) K).toReal) * atomConstant a m₀ m₁ m₂ d h

/-! Real-bilinear operator composition and mixed time-space derivatives. -/

private theorem comp_isBoundedBilinearMap :
    IsBoundedBilinearMap ℝ (fun p : Op × Op => p.1.comp p.2) :=
  { add_left := fun A₁ A₂ B => ContinuousLinearMap.add_comp A₁ A₂ B
    smul_left := fun r A B => by ext v; simp [ContinuousLinearMap.comp_apply]
    add_right := fun A B₁ B₂ => ContinuousLinearMap.comp_add A B₁ B₂
    smul_right := fun r A B => by ext v; simp [ContinuousLinearMap.comp_apply]
    bound := ⟨1, zero_lt_one, fun A B => by
      simpa only [one_mul] using ContinuousLinearMap.opNorm_comp_le A B⟩ }

private theorem comp_contDiff {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → Op} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => (f x).comp (g x)) :=
  comp_isBoundedBilinearMap.contDiff.comp (hf.prodMk hg)

private theorem comp_continuous {X : Type} [TopologicalSpace X]
    {f g : X → Op} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (f x).comp (g x)) :=
  comp_isBoundedBilinearMap.continuous.comp (hf.prodMk hg)

private theorem comp_continuousOn {X : Type} [TopologicalSpace X] {s : Set X}
    {f g : X → Op} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => (f x).comp (g x)) s :=
  comp_isBoundedBilinearMap.continuous.comp_continuousOn (hf.prodMk hg)

private theorem compRL_fderiv_apply {f g : E4 → Op} {x : E4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E4) :
    fderiv ℝ (fun y => (f y).comp (g y)) x v =
      (f x).comp (fderiv ℝ g x v) + (fderiv ℝ f x v).comp (g x) := by
  have h := (comp_isBoundedBilinearMap.hasFDerivAt (f x, g x)).comp x
    (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
  change fderiv ℝ ((fun p : Op × Op => p.1.comp p.2) ∘ fun y => (f y, g y)) x v = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    IsBoundedBilinearMap.deriv_apply]

private theorem compRL_hasDerivAt {f g : ℝ → Op} {f' g' : Op} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun r => (f r).comp (g r)) ((f s).comp g' + f'.comp (g s)) s := by
  have h := (comp_isBoundedBilinearMap.hasFDerivAt (f s, g s)).comp_hasDerivAt s
    (hf.prodMk hg)
  simpa only [Function.comp_def, IsBoundedBilinearMap.deriv_apply] using h

private theorem fderiv_apply_const {E₁ E₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E₁ → E₁ →L[ℝ] E₂} (hf : ContDiff ℝ ∞ f) (v w x : E₁) :
    fderiv ℝ (fun y => f y v) x w = fderiv ℝ f x w v := by
  let ev : (E₁ →L[ℝ] E₂) →L[ℝ] E₂ := ContinuousLinearMap.apply ℝ E₂ v
  change fderiv ℝ (ev ∘ f) x w = _
  rw [(ev.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

private theorem fderiv_time_slice {F : ℝ × E4 → Op} (hF : ContDiff ℝ ∞ F)
    (t : ℝ) (x : E4) :
    HasDerivAt (fun s : ℝ => F (s, x)) (fderiv ℝ F (t, x) (1, 0)) t := by
  have hp : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E4)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hF.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hp

private theorem fderiv_space_slice {F : ℝ × E4 → Op} (hF : ContDiff ℝ ∞ F)
    (t : ℝ) (x v : E4) :
    fderiv ℝ (fun y : E4 => F (t, y)) x v = fderiv ℝ F (t, x) (0, v) := by
  have hp : HasFDerivAt (fun y : E4 => (t, y))
      ((0 : E4 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E4)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hcomp := ((hF.differentiable (by simp) (t, x)).hasFDerivAt.comp x hp).fderiv
  have hEq := congrArg (fun L : E4 →L[ℝ] Op => L v) hcomp
  change fderiv ℝ (F ∘ fun y : E4 => (t, y)) x v = _
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply] using hEq

private theorem eval_fderiv_contDiff {F : ℝ × E4 → Op} (hF : ContDiff ℝ ∞ F) (w : ℝ × E4) :
    ContDiff ℝ ∞ (fun q : ℝ × E4 => fderiv ℝ F q w) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

private theorem mixed_time_space_hasDerivAt {F : ℝ × E4 → Op} (hF : ContDiff ℝ ∞ F)
    (t : ℝ) (x v : E4) :
    HasDerivAt (fun s : ℝ => fderiv ℝ (fun y => F (s, y)) x v)
      (fderiv ℝ (fun y : E4 => deriv (fun s : ℝ => F (s, y)) t) x v) t := by
  let G : ℝ × E4 → Op := fun q => fderiv ℝ F q (0, v)
  let H : ℝ × E4 → Op := fun q => fderiv ℝ F q (1, 0)
  have hDF : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hG : ContDiff ℝ ∞ G := eval_fderiv_contDiff hF ((0 : ℝ), v)
  have hH : ContDiff ℝ ∞ H := eval_fderiv_contDiff hF ((1 : ℝ), (0 : E4))
  have hGeq : (fun s : ℝ => fderiv ℝ (fun y => F (s, y)) x v) = fun s => G (s, x) := by
    funext s
    exact fderiv_space_slice hF s x v
  have hHeq : (fun y : E4 => deriv (fun s : ℝ => F (s, y)) t) = fun y => H (t, y) := by
    funext y
    exact (fderiv_time_slice hF t y).deriv
  rw [hGeq, hHeq, fderiv_space_slice hH t x v]
  have hSymm : fderiv ℝ G (t, x) (1, 0) = fderiv ℝ H (t, x) (0, v) := by
    rw [fderiv_apply_const hDF ((0 : ℝ), v) ((1 : ℝ), (0 : E4)) (t, x),
      fderiv_apply_const hDF ((1 : ℝ), (0 : E4)) ((0 : ℝ), v) (t, x)]
    exact ((hF.contDiffAt (x := (t, x))).isSymmSndFDerivAt (by simp)).eq _ _
  rw [← hSymm]
  exact fderiv_time_slice hG t x

private theorem joint_space_deriv_contDiff {F : ℝ × E4 → Op} (hF : ContDiff ℝ ∞ F) (v : E4) :
    ContDiff ℝ ∞ (fun q : ℝ × E4 => fderiv ℝ (fun y => F (q.1, y)) q.2 v) := by
  have hEq : (fun q : ℝ × E4 => fderiv ℝ (fun y => F (q.1, y)) q.2 v) =
      fun q => fderiv ℝ F q (0, v) := by
    funext q
    exact fderiv_space_slice hF q.1 q.2 v
  rw [hEq]
  exact eval_fderiv_contDiff hF ((0 : ℝ), v)

private theorem gen1_joint_contDiff {A : Generator} {U : Propagator}
    (hLoop : loopRows A U) (i : Fin 4) :
    ContDiff ℝ ∞ (fun q : ℝ × E4 => gen1 A i q.1 q.2) :=
  joint_space_deriv_contDiff hLoop.1 (basis i)

private theorem gen2_joint_contDiff {A : Generator} {U : Propagator}
    (hLoop : loopRows A U) (i j : Fin 4) :
    ContDiff ℝ ∞ (fun q : ℝ × E4 => gen2 A i j q.1 q.2) :=
  joint_space_deriv_contDiff (gen1_joint_contDiff hLoop i) (basis j)

private theorem hol1_joint_contDiff {A : Generator} {U : Propagator}
    (hLoop : loopRows A U) (i : Fin 4) :
    ContDiff ℝ ∞ (fun q : ℝ × E4 => hol1 U i q.1 q.2) :=
  joint_space_deriv_contDiff hLoop.2.1 (basis i)

private theorem hol2_joint_contDiff {A : Generator} {U : Propagator}
    (hLoop : loopRows A U) (i j : Fin 4) :
    ContDiff ℝ ∞ (fun q : ℝ × E4 => hol2 U i j q.1 q.2) :=
  joint_space_deriv_contDiff (hol1_joint_contDiff hLoop i) (basis j)

private theorem slice_space_contDiff {F : ℝ × E4 → Op} (hF : ContDiff ℝ ∞ F) (t : ℝ) :
    ContDiff ℝ ∞ (fun x : E4 => F (t, x)) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

private theorem slice_time_contDiff {F : ℝ × E4 → Op} (hF : ContDiff ℝ ∞ F) (x : E4) :
    ContDiff ℝ ∞ (fun s : ℝ => F (s, x)) :=
  hF.comp (contDiff_id.prodMk contDiff_const)

private theorem bwd_continuousOn {A : Generator} {U : Propagator} (hLoop : loopRows A U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : E4) :
    ContinuousOn (fun s : ℝ => U t s x) (Icc 0 t) :=
  fun s hs => (hLoop.2.2.2.2 t ht s hs x).continuousAt.continuousWithinAt

/-! First and second mixed Volterra differential equations. -/

theorem the_actual_same_propagator_has_its_first_mixed_volterra_row :
∀ (A : Generator) (U : Propagator), loopRows A U →
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i x,
      HasDerivAt (fun s => hol1 U i s x)
        ((A t x).comp (hol1 U i t x) + (gen1 A i t x).comp (U t 0 x)) t := by
  intro A U hLoop t ht i x
  have hMix := mixed_time_space_hasDerivAt hLoop.2.1 t x (basis i)
  have hDerivEq : (fun y : E4 => deriv (fun s : ℝ => U s 0 y) t) =
      fun y => (A t y).comp (U t 0 y) := by
    funext y
    exact (hLoop.2.2.2.1 t (Ioo_subset_Icc_self ht) y).deriv
  have hComp : fderiv ℝ (fun y : E4 => (A t y).comp (U t 0 y)) x (basis i) =
      (A t x).comp (hol1 U i t x) + (gen1 A i t x).comp (U t 0 x) :=
    compRL_fderiv_apply
      ((slice_space_contDiff hLoop.1 t).differentiable (by simp) x)
      ((slice_space_contDiff hLoop.2.1 t).differentiable (by simp) x)
      (basis i)
  rw [hDerivEq, hComp] at hMix
  exact hMix

theorem the_actual_same_propagator_has_its_second_mixed_volterra_row :
∀ (A : Generator) (U : Propagator), loopRows A U →
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i j x,
      HasDerivAt (fun s => hol2 U i j s x)
        ((A t x).comp (hol2 U i j t x) + (gen2 A i j t x).comp (U t 0 x) +
          (gen1 A i t x).comp (hol1 U j t x) + (gen1 A j t x).comp (hol1 U i t x)) t := by
  intro A U hLoop t ht i j x
  have hMix := mixed_time_space_hasDerivAt (hol1_joint_contDiff hLoop i) t x (basis j)
  have hDerivEq : (fun y : E4 => deriv (fun s : ℝ => hol1 U i s y) t) =
      fun y => (A t y).comp (hol1 U i t y) + (gen1 A i t y).comp (U t 0 y) := by
    funext y
    exact (the_actual_same_propagator_has_its_first_mixed_volterra_row A U hLoop t ht i y).deriv
  have hA := slice_space_contDiff hLoop.1 t
  have hU0 := slice_space_contDiff hLoop.2.1 t
  have hG1 := slice_space_contDiff (gen1_joint_contDiff hLoop i) t
  have hH1 := slice_space_contDiff (hol1_joint_contDiff hLoop i) t
  have hTerm1 : ContDiff ℝ ∞ (fun y : E4 => (A t y).comp (hol1 U i t y)) :=
    comp_contDiff hA hH1
  have hTerm2 : ContDiff ℝ ∞ (fun y : E4 => (gen1 A i t y).comp (U t 0 y)) :=
    comp_contDiff hG1 hU0
  have hSum :
      fderiv ℝ (fun y : E4 => (A t y).comp (hol1 U i t y) + (gen1 A i t y).comp (U t 0 y))
        x (basis j) =
      (A t x).comp (hol2 U i j t x) + (gen2 A i j t x).comp (U t 0 x) +
        (gen1 A i t x).comp (hol1 U j t x) + (gen1 A j t x).comp (hol1 U i t x) := by
    rw [fderiv_fun_add (hTerm1.differentiable (by simp) x) (hTerm2.differentiable (by simp) x)]
    change fderiv ℝ (fun y => (A t y).comp (hol1 U i t y)) x (basis j) +
      fderiv ℝ (fun y => (gen1 A i t y).comp (U t 0 y)) x (basis j) = _
    rw [compRL_fderiv_apply (hA.differentiable (by simp) x) (hH1.differentiable (by simp) x),
      compRL_fderiv_apply (hG1.differentiable (by simp) x) (hU0.differentiable (by simp) x)]
    change ((A t x).comp (hol2 U i j t x) + (gen1 A j t x).comp (hol1 U i t x)) +
      ((gen1 A i t x).comp (hol1 U j t x) + (gen2 A i j t x).comp (U t 0 x)) = _
    abel
  rw [hDerivEq, hSum] at hMix
  exact hMix

/-! Integrating factor and Duhamel integral identifications. -/

private theorem duhamel_integrating_factor {A : Generator} {U : Propagator}
    (hLoop : loopRows A U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : E4)
    {f F : ℝ → Op}
    (hfCont : ContinuousOn f (Icc 0 t))
    (hFCont : ContinuousOn F (Icc 0 t))
    (hf0 : f 0 = 0)
    (hfDeriv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt f ((A s x).comp (f s) + F s) s) :
    f t = ∫ s in Icc (0 : ℝ) t, (U t s x).comp (F s) := by
  let g : ℝ → Op := fun s => (U t s x).comp (f s)
  let h : ℝ → Op := fun s => (U t s x).comp (F s)
  have hUCont : ContinuousOn (fun s : ℝ => U t s x) (Icc 0 t) := bwd_continuousOn hLoop ht x
  have hgCont : ContinuousOn g (Icc 0 t) := comp_continuousOn hUCont hfCont
  have hhCont : ContinuousOn h (Icc 0 t) := comp_continuousOn hUCont hFCont
  have hgDeriv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt g (h s) s := by
    intro s hs
    have hB := hLoop.2.2.2.2 t ht s (Ioo_subset_Icc_self hs) x
    have hD := hfDeriv s hs
    have hProd := compRL_hasDerivAt hB hD
    have hCancel :
        (U t s x).comp ((A s x).comp (f s) + F s) + (-((U t s x).comp (A s x))).comp (f s) =
          (U t s x).comp (F s) := by
      rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.neg_comp,
        ContinuousLinearMap.comp_assoc]
      abel
    rwa [hCancel] at hProd
  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hgCont hgDeriv
      (hhCont.intervalIntegrable_of_Icc ht.1)
  rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc] at hFTC
  have hgt : g t = f t := by
    change (U t t x).comp (f t) = f t
    rw [hLoop.2.2.1 t x, ContinuousLinearMap.id_comp]
  have hg0 : g 0 = 0 := by
    change (U t 0 x).comp (f 0) = 0
    rw [hf0, ContinuousLinearMap.comp_zero]
  rw [hgt, hg0, sub_zero] at hFTC
  exact hFTC.symm

private theorem hol1_zero {A : Generator} {U : Propagator} (hLoop : loopRows A U)
    (i : Fin 4) (x : E4) : hol1 U i 0 x = 0 := by
  have hConst : U 0 0 = fun _ => ContinuousLinearMap.id ℂ C4 := by
    funext y
    exact hLoop.2.2.1 0 y
  change fderiv ℝ (U 0 0) x (basis i) = 0
  rw [hConst, fderiv_const_apply]
  rfl

private theorem hol2_zero {A : Generator} {U : Propagator} (hLoop : loopRows A U)
    (i j : Fin 4) (x : E4) : hol2 U i j 0 x = 0 := by
  have hConst : hol1 U i 0 = fun _ => (0 : Op) := by
    funext y
    exact hol1_zero hLoop i y
  change fderiv ℝ (hol1 U i 0) x (basis j) = 0
  rw [hConst, fderiv_const_apply]
  rfl

theorem the_same_first_spatial_jet_is_the_actual_duhamel_integral :
∀ (A : Generator) (U : Propagator), loopRows A U →
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, hol1 U i t x = firstDuhamel U (gen1 A) i t x := by
  intro A U hLoop t ht i x
  have hfCont : ContinuousOn (fun s : ℝ => hol1 U i s x) (Icc 0 t) :=
    (slice_time_contDiff (hol1_joint_contDiff hLoop i) x).continuous.continuousOn
  have hFCont : ContinuousOn (fun s : ℝ => (gen1 A i s x).comp (U s 0 x)) (Icc 0 t) :=
    (comp_continuous (slice_time_contDiff (gen1_joint_contDiff hLoop i) x).continuous
      (slice_time_contDiff hLoop.2.1 x).continuous).continuousOn
  exact duhamel_integrating_factor hLoop ht x hfCont hFCont (hol1_zero hLoop i x) fun s hs =>
    the_actual_same_propagator_has_its_first_mixed_volterra_row A U hLoop s
      ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩ i x

theorem the_same_second_spatial_jet_is_the_actual_duhamel_integral :
∀ (A : Generator) (U : Propagator), loopRows A U →
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j x,
      hol2 U i j t x = secondDuhamel U (gen1 A) (gen2 A) i j t x := by
  intro A U hLoop t ht i j x
  let F : ℝ → Op := fun s =>
    (gen2 A i j s x).comp (U s 0 x) +
      (gen1 A i s x).comp (hol1 U j s x) +
      (gen1 A j s x).comp (hol1 U i s x)
  have hfCont : ContinuousOn (fun s : ℝ => hol2 U i j s x) (Icc 0 t) :=
    (slice_time_contDiff (hol2_joint_contDiff hLoop i j) x).continuous.continuousOn
  have hFCont : ContinuousOn F (Icc 0 t) := by
    have h1 : Continuous (fun s : ℝ => (gen2 A i j s x).comp (U s 0 x)) :=
      comp_continuous (slice_time_contDiff (gen2_joint_contDiff hLoop i j) x).continuous
        (slice_time_contDiff hLoop.2.1 x).continuous
    have h2 : Continuous (fun s : ℝ => (gen1 A i s x).comp (hol1 U j s x)) :=
      comp_continuous (slice_time_contDiff (gen1_joint_contDiff hLoop i) x).continuous
        (slice_time_contDiff (hol1_joint_contDiff hLoop j) x).continuous
    have h3 : Continuous (fun s : ℝ => (gen1 A j s x).comp (hol1 U i s x)) :=
      comp_continuous (slice_time_contDiff (gen1_joint_contDiff hLoop j) x).continuous
        (slice_time_contDiff (hol1_joint_contDiff hLoop i) x).continuous
    exact ((h1.add h2).add h3).continuousOn
  have hEq := duhamel_integrating_factor hLoop ht x hfCont hFCont (hol2_zero hLoop i j x)
    (fun s hs => by
      have hRow := the_actual_same_propagator_has_its_second_mixed_volterra_row A U hLoop s
        ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩ i j x
      convert hRow using 1
      simp only [F]
      abel)
  rw [hEq]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
  simp only [F,
    the_same_first_spatial_jet_is_the_actual_duhamel_integral A U hLoop s hs1 j x,
    the_same_first_spatial_jet_is_the_actual_duhamel_integral A U hLoop s hs1 i x]

/-! Uniform unit-interval bounds via AGY133's unitary insertion estimates. -/

private theorem const_integral_Icc {t c : ℝ} (ht : 0 ≤ t) :
    (∫ _ in Icc (0 : ℝ) t, c) = t * c := by
  rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal ht, smul_eq_mul]

theorem the_two_actual_spatial_jets_have_uniform_unit_interval_bounds :
∀ (A : Generator) (U : Propagator) (x : E4) (d h : ℝ),
    loopRows A U → unitaryRows U → 0 ≤ d → 0 ≤ h →
    (∀ s ∈ Icc (0 : ℝ) 1, (∀ i, ‖gen1 A i s x‖ ≤ d) ∧
      (∀ i j, ‖gen2 A i j s x‖ ≤ h)) →
    ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ i, ‖hol1 U i t x‖ ≤ t * d) ∧
      ∀ i j, ‖hol2 U i j t x‖ ≤ t * (h + 2 * d ^ 2) := by
  intro A U x d h hLoop hUni hd hh hGen
  have hFirst : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ‖hol1 U i t x‖ ≤ t * d := by
    intro t ht i
    have hUCont := bwd_continuousOn hLoop ht x
    have hInt1 : IntegrableOn
        (fun s => (U t s x).comp ((gen1 A i s x).comp (U s 0 x))) (Icc 0 t) :=
      (comp_continuousOn hUCont
        (comp_continuous (slice_time_contDiff (gen1_joint_contDiff hLoop i) x).continuous
          (slice_time_contDiff hLoop.2.1 x).continuous).continuousOn).integrableOn_Icc
    have hInt1B : IntegrableOn (fun s => ‖gen1 A i s x‖) (Icc 0 t) :=
      (slice_time_contDiff (gen1_joint_contDiff hLoop i) x).continuous.norm.continuousOn.integrableOn_Icc
    have hInt2Dummy : IntegrableOn
        (fun s => (U t s x).comp
          ((gen2 A i i s x).comp (U s 0 x) +
            (gen1 A i s x).comp (firstDuhamel U (gen1 A) i s x) +
            (gen1 A i s x).comp (firstDuhamel U (gen1 A) i s x))) (Icc 0 t) := by
      have hCont : ContinuousOn
          (fun s => (U t s x).comp
            ((gen2 A i i s x).comp (U s 0 x) +
              (gen1 A i s x).comp (hol1 U i s x) +
              (gen1 A i s x).comp (hol1 U i s x))) (Icc 0 t) :=
        comp_continuousOn hUCont
          (((comp_continuous (slice_time_contDiff (gen2_joint_contDiff hLoop i i) x).continuous
              (slice_time_contDiff hLoop.2.1 x).continuous).add
            (comp_continuous (slice_time_contDiff (gen1_joint_contDiff hLoop i) x).continuous
              (slice_time_contDiff (hol1_joint_contDiff hLoop i) x).continuous)).add
            (comp_continuous (slice_time_contDiff (gen1_joint_contDiff hLoop i) x).continuous
              (slice_time_contDiff (hol1_joint_contDiff hLoop i) x).continuous)).continuousOn
      refine hCont.integrableOn_Icc.congr_fun (fun s hs => ?_) measurableSet_Icc
      dsimp only
      have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      rw [the_same_first_spatial_jet_is_the_actual_duhamel_integral A U hLoop s hs1 i x]
    have hInt2BDummy : IntegrableOn
        (fun s => ‖gen2 A i i s x‖ + ‖gen1 A i s x‖ * ‖firstDuhamel U (gen1 A) i s x‖ +
          ‖gen1 A i s x‖ * ‖firstDuhamel U (gen1 A) i s x‖) (Icc 0 t) := by
      have hCont : ContinuousOn
          (fun s => ‖gen2 A i i s x‖ + ‖gen1 A i s x‖ * ‖hol1 U i s x‖ +
            ‖gen1 A i s x‖ * ‖hol1 U i s x‖) (Icc 0 t) :=
        ((((slice_time_contDiff (gen2_joint_contDiff hLoop i i) x).continuous.norm).add
          ((slice_time_contDiff (gen1_joint_contDiff hLoop i) x).continuous.norm.mul
            (slice_time_contDiff (hol1_joint_contDiff hLoop i) x).continuous.norm)).add
          ((slice_time_contDiff (gen1_joint_contDiff hLoop i) x).continuous.norm.mul
            (slice_time_contDiff (hol1_joint_contDiff hLoop i) x).continuous.norm)).continuousOn
      refine hCont.integrableOn_Icc.congr_fun (fun s hs => ?_) measurableSet_Icc
      dsimp only
      have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      rw [the_same_first_spatial_jet_is_the_actual_duhamel_integral A U hLoop s hs1 i x]
    have hBound :=
      (OriginalCoulombForcingHasItsActualTwoWeakDerivatives.the_same_unitary_insertions_have_their_first_and_second_norm_bounds
        U (gen1 A) (gen2 A) t x i i (fun s hs => hUni t ht s hs x)
        hInt1 hInt1B hInt2Dummy hInt2BDummy).1
    rw [the_same_first_spatial_jet_is_the_actual_duhamel_integral A U hLoop t ht i x]
    calc
      ‖firstDuhamel U (gen1 A) i t x‖
          ≤ ∫ s in Icc (0 : ℝ) t, ‖gen1 A i s x‖ := hBound
      _ ≤ ∫ _ in Icc (0 : ℝ) t, d :=
            setIntegral_mono_on hInt1B (continuousOn_const.integrableOn_Icc) measurableSet_Icc
              fun s hs => (hGen s ⟨hs.1, hs.2.trans ht.2⟩).1 i
      _ = t * d := const_integral_Icc ht.1
  intro t ht
  refine ⟨hFirst t ht, fun i j => ?_⟩
  have hUCont := bwd_continuousOn hLoop ht x
  have hInt1 : IntegrableOn
      (fun s => (U t s x).comp ((gen1 A i s x).comp (U s 0 x))) (Icc 0 t) :=
    (comp_continuousOn hUCont
      (comp_continuous (slice_time_contDiff (gen1_joint_contDiff hLoop i) x).continuous
        (slice_time_contDiff hLoop.2.1 x).continuous).continuousOn).integrableOn_Icc
  have hInt1B : IntegrableOn (fun s => ‖gen1 A i s x‖) (Icc 0 t) :=
    (slice_time_contDiff (gen1_joint_contDiff hLoop i) x).continuous.norm.continuousOn.integrableOn_Icc
  have hInt2 : IntegrableOn
      (fun s => (U t s x).comp
        ((gen2 A i j s x).comp (U s 0 x) +
          (gen1 A i s x).comp (firstDuhamel U (gen1 A) j s x) +
          (gen1 A j s x).comp (firstDuhamel U (gen1 A) i s x))) (Icc 0 t) := by
    have hCont : ContinuousOn
        (fun s => (U t s x).comp
          ((gen2 A i j s x).comp (U s 0 x) +
            (gen1 A i s x).comp (hol1 U j s x) +
            (gen1 A j s x).comp (hol1 U i s x))) (Icc 0 t) :=
      comp_continuousOn hUCont
        (((comp_continuous (slice_time_contDiff (gen2_joint_contDiff hLoop i j) x).continuous
            (slice_time_contDiff hLoop.2.1 x).continuous).add
          (comp_continuous (slice_time_contDiff (gen1_joint_contDiff hLoop i) x).continuous
            (slice_time_contDiff (hol1_joint_contDiff hLoop j) x).continuous)).add
          (comp_continuous (slice_time_contDiff (gen1_joint_contDiff hLoop j) x).continuous
            (slice_time_contDiff (hol1_joint_contDiff hLoop i) x).continuous)).continuousOn
    refine hCont.integrableOn_Icc.congr_fun (fun s hs => ?_) measurableSet_Icc
    dsimp only
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    rw [the_same_first_spatial_jet_is_the_actual_duhamel_integral A U hLoop s hs1 j x,
      the_same_first_spatial_jet_is_the_actual_duhamel_integral A U hLoop s hs1 i x]
  have hInt2B : IntegrableOn
      (fun s => ‖gen2 A i j s x‖ + ‖gen1 A i s x‖ * ‖firstDuhamel U (gen1 A) j s x‖ +
        ‖gen1 A j s x‖ * ‖firstDuhamel U (gen1 A) i s x‖) (Icc 0 t) := by
    have hCont : ContinuousOn
        (fun s => ‖gen2 A i j s x‖ + ‖gen1 A i s x‖ * ‖hol1 U j s x‖ +
          ‖gen1 A j s x‖ * ‖hol1 U i s x‖) (Icc 0 t) :=
      ((((slice_time_contDiff (gen2_joint_contDiff hLoop i j) x).continuous.norm).add
        ((slice_time_contDiff (gen1_joint_contDiff hLoop i) x).continuous.norm.mul
          (slice_time_contDiff (hol1_joint_contDiff hLoop j) x).continuous.norm)).add
        ((slice_time_contDiff (gen1_joint_contDiff hLoop j) x).continuous.norm.mul
          (slice_time_contDiff (hol1_joint_contDiff hLoop i) x).continuous.norm)).continuousOn
    refine hCont.integrableOn_Icc.congr_fun (fun s hs => ?_) measurableSet_Icc
    dsimp only
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    rw [the_same_first_spatial_jet_is_the_actual_duhamel_integral A U hLoop s hs1 j x,
      the_same_first_spatial_jet_is_the_actual_duhamel_integral A U hLoop s hs1 i x]
  have hBound :=
    (OriginalCoulombForcingHasItsActualTwoWeakDerivatives.the_same_unitary_insertions_have_their_first_and_second_norm_bounds
      U (gen1 A) (gen2 A) t x i j (fun s hs => hUni t ht s hs x)
      hInt1 hInt1B hInt2 hInt2B).2
  rw [the_same_second_spatial_jet_is_the_actual_duhamel_integral A U hLoop t ht i j x]
  calc
    ‖secondDuhamel U (gen1 A) (gen2 A) i j t x‖
        ≤ ∫ s in Icc (0 : ℝ) t,
            ‖gen2 A i j s x‖ + ‖gen1 A i s x‖ * ‖firstDuhamel U (gen1 A) j s x‖ +
              ‖gen1 A j s x‖ * ‖firstDuhamel U (gen1 A) i s x‖ := hBound
    _ ≤ ∫ _ in Icc (0 : ℝ) t, (h + 2 * d ^ 2) := by
          refine setIntegral_mono_on hInt2B (continuousOn_const.integrableOn_Icc) measurableSet_Icc
            fun s hs => ?_
          have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
          have hG2 := (hGen s hs1).2 i j
          have hGi := (hGen s hs1).1 i
          have hGj := (hGen s hs1).1 j
          have hFi : ‖firstDuhamel U (gen1 A) i s x‖ ≤ d := by
            rw [← the_same_first_spatial_jet_is_the_actual_duhamel_integral A U hLoop s hs1 i x]
            exact (hFirst s hs1 i).trans (by nlinarith [hs1.2])
          have hFj : ‖firstDuhamel U (gen1 A) j s x‖ ≤ d := by
            rw [← the_same_first_spatial_jet_is_the_actual_duhamel_integral A U hLoop s hs1 j x]
            exact (hFirst s hs1 j).trans (by nlinarith [hs1.2])
          nlinarith [norm_nonneg (gen1 A i s x), norm_nonneg (gen1 A j s x),
            norm_nonneg (firstDuhamel U (gen1 A) i s x),
            norm_nonneg (firstDuhamel U (gen1 A) j s x)]
    _ = t * (h + 2 * d ^ 2) := const_integral_Icc ht.1

/-! Ordered Leibniz derivatives, supports, uniform bounds, and compact L² weak jets. -/

private def evalRL (a : C4) : Op →L[ℝ] C4 :=
  (ContinuousLinearMap.apply ℂ C4 a).restrictScalars ℝ

private theorem evalRL_fderiv_apply (a : C4) {f : E4 → Op} (hf : ContDiff ℝ ∞ f)
    (i : Fin 4) (x : E4) :
    fderiv ℝ (fun y => f y a) x (basis i) = fderiv ℝ f x (basis i) a := by
  change fderiv ℝ (evalRL a ∘ f) x (basis i) = _
  rw [((evalRL a).hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

private theorem smul_fderiv_apply {φ : E4 → ℝ} {g : E4 → C4} {x : E4}
    (hφ : DifferentiableAt ℝ φ x) (hg : DifferentiableAt ℝ g x) (v : E4) :
    fderiv ℝ (fun y => φ y • g y) x v =
      fderiv ℝ φ x v • g x + φ x • fderiv ℝ g x v := by
  have h := hφ.hasFDerivAt.smul hg.hasFDerivAt
  change fderiv ℝ (φ • g) x v = _
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  abel

private theorem cut1_contDiff {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (i : Fin 4) :
    ContDiff ℝ ∞ (cut1 χ i) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis i)).contDiff.comp (hχ.fderiv_right (by simp))

private theorem cut2_contDiff {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (i j : Fin 4) :
    ContDiff ℝ ∞ (cut2 χ i j) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis j)).contDiff.comp ((cut1_contDiff hχ i).fderiv_right (by simp))

theorem the_same_cut_holonomy_atom_has_its_actual_ordered_derivatives :
∀ (A : Generator) (U : Propagator) (χ : E4 → ℝ) (a : C4),
    loopRows A U → ContDiff ℝ ∞ χ →
    ContDiff ℝ ∞ (atom χ U a) ∧
    (∀ i, ContDiff ℝ ∞ (atom1 χ U a i) ∧
      ∀ x, fderiv ℝ (atom χ U a) x (basis i) = atom1 χ U a i x) ∧
    ∀ i j, ContDiff ℝ ∞ (atom2 χ U a i j) ∧
      ∀ x, fderiv ℝ (atom1 χ U a i) x (basis j) = atom2 χ U a i j x := by
  intro A U χ a hLoop hχ
  have hU1Op : ContDiff ℝ ∞ (fun x : E4 => U 1 0 x) := slice_space_contDiff hLoop.2.1 1
  have hH1Op : ∀ i, ContDiff ℝ ∞ (fun x : E4 => hol1 U i 1 x) := fun i =>
    slice_space_contDiff (hol1_joint_contDiff hLoop i) 1
  have hH2Op : ∀ i j, ContDiff ℝ ∞ (fun x : E4 => hol2 U i j 1 x) := fun i j =>
    slice_space_contDiff (hol2_joint_contDiff hLoop i j) 1
  have hU1Vec : ContDiff ℝ ∞ (fun x : E4 => U 1 0 x a) := (evalRL a).contDiff.comp hU1Op
  have hH1Vec : ∀ i, ContDiff ℝ ∞ (fun x : E4 => hol1 U i 1 x a) := fun i =>
    (evalRL a).contDiff.comp (hH1Op i)
  have hH2Vec : ∀ i j, ContDiff ℝ ∞ (fun x : E4 => hol2 U i j 1 x a) := fun i j =>
    (evalRL a).contDiff.comp (hH2Op i j)
  have hAtom : ContDiff ℝ ∞ (atom χ U a) := hχ.smul hU1Vec
  have hAtom1 : ∀ i, ContDiff ℝ ∞ (atom1 χ U a i) := fun i =>
    ((cut1_contDiff hχ i).smul hU1Vec).add (hχ.smul (hH1Vec i))
  have hAtom2 : ∀ i j, ContDiff ℝ ∞ (atom2 χ U a i j) := fun i j =>
    ((((cut2_contDiff hχ i j).smul hU1Vec).add ((cut1_contDiff hχ i).smul (hH1Vec j))).add
      ((cut1_contDiff hχ j).smul (hH1Vec i))).add (hχ.smul (hH2Vec i j))
  refine ⟨hAtom, fun i => ⟨hAtom1 i, fun x => ?_⟩, fun i j => ⟨hAtom2 i j, fun x => ?_⟩⟩
  · change fderiv ℝ (fun y => χ y • U 1 0 y a) x (basis i) = _
    rw [smul_fderiv_apply (hχ.differentiable (by simp) x) (hU1Vec.differentiable (by simp) x),
      evalRL_fderiv_apply a hU1Op i x]
    rfl
  · have hT1 : ContDiff ℝ ∞ (fun y => cut1 χ i y • U 1 0 y a) := (cut1_contDiff hχ i).smul hU1Vec
    have hT2 : ContDiff ℝ ∞ (fun y => χ y • hol1 U i 1 y a) := hχ.smul (hH1Vec i)
    change fderiv ℝ (fun y => cut1 χ i y • U 1 0 y a + χ y • hol1 U i 1 y a) x (basis j) = _
    rw [fderiv_fun_add (hT1.differentiable (by simp) x) (hT2.differentiable (by simp) x)]
    change fderiv ℝ (fun y => cut1 χ i y • U 1 0 y a) x (basis j) +
      fderiv ℝ (fun y => χ y • hol1 U i 1 y a) x (basis j) = _
    rw [smul_fderiv_apply ((cut1_contDiff hχ i).differentiable (by simp) x)
        (hU1Vec.differentiable (by simp) x),
      smul_fderiv_apply (hχ.differentiable (by simp) x)
        ((hH1Vec i).differentiable (by simp) x),
      evalRL_fderiv_apply a hU1Op j x,
      evalRL_fderiv_apply a (hH1Op i) j x]
    change (cut2 χ i j x • U 1 0 x a + cut1 χ i x • hol1 U j 1 x a) +
      (cut1 χ j x • hol1 U i 1 x a + χ x • hol2 U i j 1 x a) =
      cut2 χ i j x • U 1 0 x a + cut1 χ i x • hol1 U j 1 x a +
        cut1 χ j x • hol1 U i 1 x a + χ x • hol2 U i j 1 x a
    abel

theorem the_cut_atom_and_both_jets_have_the_same_support_and_bound :
∀ (K : Set E4) (A : Generator) (U : Propagator) (χ : E4 → ℝ) (a : C4)
    (m₀ m₁ m₂ d h : ℝ),
    loopRows A U → unitaryRows U → ContDiff ℝ ∞ χ → IsCompact K →
    tsupport χ ⊆ K → atomBounds K χ A m₀ m₁ m₂ d h →
    let C := atomConstant a m₀ m₁ m₂ d h
    0 ≤ C ∧ tsupport (atom χ U a) ⊆ K ∧
    (∀ i, tsupport (atom1 χ U a i) ⊆ K) ∧
    (∀ i j, tsupport (atom2 χ U a i j) ⊆ K) ∧
    ∀ x, ‖atom χ U a x‖ ≤ C ∧ (∀ i, ‖atom1 χ U a i x‖ ≤ C) ∧
      ∀ i j, ‖atom2 χ U a i j x‖ ≤ C := by
  intro K A U χ a m₀ m₁ m₂ d h hLoop hUni _ hK hSuppK hBnds C
  rcases hBnds with ⟨hm₀, hm₁, hm₂, hd, hh, hOnK⟩
  have hC0 : 0 ≤ C := by
    change 0 ≤ ‖a‖ * (m₀ + 2 * m₁ + m₂) * (1 + 2 * d + h + 2 * d ^ 2)
    positivity
  have hχ0 : ∀ {x : E4}, x ∉ K → χ x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun hmem => hx (hSuppK hmem))
  have hCut1_0 : ∀ i {x : E4}, x ∉ K → cut1 χ i x = 0 := by
    intro i x hx
    exact image_eq_zero_of_notMem_tsupport
      (fun hmem => hx (hSuppK (tsupport_fderiv_apply_subset ℝ (basis i) hmem)))
  have hCut2_0 : ∀ i j {x : E4}, x ∉ K → cut2 χ i j x = 0 := by
    intro i j x hx
    exact image_eq_zero_of_notMem_tsupport (fun hmem =>
      hx (hSuppK ((tsupport_fderiv_apply_subset ℝ (basis i))
        (tsupport_fderiv_apply_subset ℝ (basis j) hmem))))
  have hAtom0 : ∀ {x : E4}, x ∉ K → atom χ U a x = 0 := by
    intro x hx; simp [atom, hχ0 hx]
  have hAtom1_0 : ∀ i {x : E4}, x ∉ K → atom1 χ U a i x = 0 := by
    intro i x hx; simp [atom1, hχ0 hx, hCut1_0 i hx]
  have hAtom2_0 : ∀ i j {x : E4}, x ∉ K → atom2 χ U a i j x = 0 := by
    intro i j x hx; simp [atom2, hχ0 hx, hCut1_0 i hx, hCut1_0 j hx, hCut2_0 i j hx]
  have hSuppAtom : tsupport (atom χ U a) ⊆ K :=
    closure_minimal (fun x hx => by by_contra hn; exact hx (hAtom0 hn)) hK.isClosed
  have hSuppAtom1 : ∀ i, tsupport (atom1 χ U a i) ⊆ K := fun i =>
    closure_minimal (fun x hx => by by_contra hn; exact hx (hAtom1_0 i hn)) hK.isClosed
  have hSuppAtom2 : ∀ i j, tsupport (atom2 χ U a i j) ⊆ K := fun i j =>
    closure_minimal (fun x hx => by by_contra hn; exact hx (hAtom2_0 i j hn)) hK.isClosed
  refine ⟨hC0, hSuppAtom, hSuppAtom1, hSuppAtom2, fun x => ?_⟩
  by_cases hx : x ∈ K
  · rcases hOnK x hx with ⟨hχB, hC1B, hC2B, hGenB⟩
    have h1Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hU1B : ‖U 1 0 x‖ ≤ 1 := (hUni 1 h1Icc 1 h1Icc x).2
    have hJets :=
      the_two_actual_spatial_jets_have_uniform_unit_interval_bounds
        A U x d h hLoop hUni hd hh hGenB 1 h1Icc
    have hH1B : ∀ i, ‖hol1 U i 1 x‖ ≤ d := fun i => by
      simpa only [one_mul] using hJets.1 i
    have hH2B : ∀ i j, ‖hol2 U i j 1 x‖ ≤ h + 2 * d ^ 2 := fun i j => by
      simpa only [one_mul] using hJets.2 i j
    have hU1a : ‖U 1 0 x a‖ ≤ ‖a‖ :=
      ((U 1 0 x).le_opNorm a).trans (by nlinarith [norm_nonneg a])
    have hH1a : ∀ i, ‖hol1 U i 1 x a‖ ≤ d * ‖a‖ := fun i =>
      ((hol1 U i 1 x).le_opNorm a).trans
        (mul_le_mul_of_nonneg_right (hH1B i) (norm_nonneg a))
    have hH2a : ∀ i j, ‖hol2 U i j 1 x a‖ ≤ (h + 2 * d ^ 2) * ‖a‖ := fun i j =>
      ((hol2 U i j 1 x).le_opNorm a).trans
        (mul_le_mul_of_nonneg_right (hH2B i j) (norm_nonneg a))
    have hM0 : m₀ ≤ (m₀ + 2 * m₁ + m₂) * (1 + 2 * d + h + 2 * d ^ 2) := by
      nlinarith [sq_nonneg d]
    have hM1 : m₁ + m₀ * d ≤ (m₀ + 2 * m₁ + m₂) * (1 + 2 * d + h + 2 * d ^ 2) := by
      nlinarith [sq_nonneg d]
    have hM2 : m₂ + 2 * m₁ * d + m₀ * (h + 2 * d ^ 2) ≤
        (m₀ + 2 * m₁ + m₂) * (1 + 2 * d + h + 2 * d ^ 2) := by
      nlinarith [sq_nonneg d]
    refine ⟨?_, fun i => ?_, fun i j => ?_⟩
    · calc
        ‖atom χ U a x‖ = |χ x| * ‖U 1 0 x a‖ := by
          rw [atom, norm_smul, Real.norm_eq_abs]
        _ ≤ m₀ * ‖a‖ := mul_le_mul hχB hU1a (norm_nonneg _) hm₀
        _ = ‖a‖ * m₀ := mul_comm _ _
        _ ≤ ‖a‖ * ((m₀ + 2 * m₁ + m₂) * (1 + 2 * d + h + 2 * d ^ 2)) :=
          mul_le_mul_of_nonneg_left hM0 (norm_nonneg a)
        _ = C := by simp only [C, atomConstant]; ring
    · calc
        ‖atom1 χ U a i x‖
            ≤ ‖cut1 χ i x • U 1 0 x a‖ + ‖χ x • hol1 U i 1 x a‖ := norm_add_le _ _
        _ = |cut1 χ i x| * ‖U 1 0 x a‖ + |χ x| * ‖hol1 U i 1 x a‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ m₁ * ‖a‖ + m₀ * (d * ‖a‖) :=
          add_le_add (mul_le_mul (hC1B i) hU1a (norm_nonneg _) hm₁)
            (mul_le_mul hχB (hH1a i) (norm_nonneg _) hm₀)
        _ = ‖a‖ * (m₁ + m₀ * d) := by ring
        _ ≤ ‖a‖ * ((m₀ + 2 * m₁ + m₂) * (1 + 2 * d + h + 2 * d ^ 2)) :=
          mul_le_mul_of_nonneg_left hM1 (norm_nonneg a)
        _ = C := by simp only [C, atomConstant]; ring
    · calc
        ‖atom2 χ U a i j x‖
            ≤ ‖cut2 χ i j x • U 1 0 x a + cut1 χ i x • hol1 U j 1 x a +
                cut1 χ j x • hol1 U i 1 x a‖ + ‖χ x • hol2 U i j 1 x a‖ := norm_add_le _ _
        _ ≤ (‖cut2 χ i j x • U 1 0 x a + cut1 χ i x • hol1 U j 1 x a‖ +
              ‖cut1 χ j x • hol1 U i 1 x a‖) + ‖χ x • hol2 U i j 1 x a‖ :=
          add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ((‖cut2 χ i j x • U 1 0 x a‖ + ‖cut1 χ i x • hol1 U j 1 x a‖) +
              ‖cut1 χ j x • hol1 U i 1 x a‖) + ‖χ x • hol2 U i j 1 x a‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
        _ = ((|cut2 χ i j x| * ‖U 1 0 x a‖ + |cut1 χ i x| * ‖hol1 U j 1 x a‖) +
              |cut1 χ j x| * ‖hol1 U i 1 x a‖) + |χ x| * ‖hol2 U i j 1 x a‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ ((m₂ * ‖a‖ + m₁ * (d * ‖a‖)) + m₁ * (d * ‖a‖)) + m₀ * ((h + 2 * d ^ 2) * ‖a‖) :=
          add_le_add
            (add_le_add
              (add_le_add (mul_le_mul (hC2B i j) hU1a (norm_nonneg _) hm₂)
                (mul_le_mul (hC1B i) (hH1a j) (norm_nonneg _) hm₁))
              (mul_le_mul (hC1B j) (hH1a i) (norm_nonneg _) hm₁))
            (mul_le_mul hχB (hH2a i j) (norm_nonneg _) hm₀)
        _ = ‖a‖ * (m₂ + 2 * m₁ * d + m₀ * (h + 2 * d ^ 2)) := by ring
        _ ≤ ‖a‖ * ((m₀ + 2 * m₁ + m₂) * (1 + 2 * d + h + 2 * d ^ 2)) :=
          mul_le_mul_of_nonneg_left hM2 (norm_nonneg a)
        _ = C := by simp only [C, atomConstant]; ring
  · refine ⟨by rw [hAtom0 hx, norm_zero]; exact hC0,
      fun i => by rw [hAtom1_0 i hx, norm_zero]; exact hC0,
      fun i j => by rw [hAtom2_0 i j hx, norm_zero]; exact hC0⟩

private def innerRealBilinear : C4 →L[ℝ] C4 →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (inner ℂ)
      (fun _ _ _ => inner_add_left _ _ _)
      (fun _ _ _ => inner_smul_real_left _ _ _)
      (fun _ _ _ => inner_add_right _ _ _)
      (fun _ _ _ => inner_smul_real_right _ _ _))
    1 (fun u v => by
      change ‖inner ℂ u v‖ ≤ 1 * ‖u‖ * ‖v‖
      simpa only [one_mul] using norm_inner_le_norm u v)

private theorem integrable_pair_c4 {f g : E4 → C4}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x : E4 => inner ℂ (f x) (g x)) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

private theorem smooth_firstWeakJet {m : E4 → C4} (hm : ContDiff ℝ ∞ m)
    (hc : HasCompactSupport m) (i : Fin 4) :
    firstWeakJet m (fun x => fderiv ℝ m x (basis i)) i := by
  intro φ hφ hφc
  have hp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hdφS : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hdmS : ContDiff ℝ ∞ (fderiv ℝ m) := hm.fderiv_right (by simp)
  have hdp : MemLp (fun x => fderiv ℝ φ x (S4StereographicMetric.basis i)) 2 volume :=
    ((ContinuousLinearMap.apply ℝ C4 (S4StereographicMetric.basis i)).contDiff.comp hdφS).continuous.memLp_of_hasCompactSupport
      (hφc.fderiv_apply ℝ (S4StereographicMetric.basis i))
  have hu : MemLp m 2 volume := hm.continuous.memLp_of_hasCompactSupport hc
  have hdu : MemLp (fun x => fderiv ℝ m x (S4StereographicMetric.basis i)) 2 volume :=
    ((ContinuousLinearMap.apply ℝ C4 (S4StereographicMetric.basis i)).contDiff.comp hdmS).continuous.memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (S4StereographicMetric.basis i))
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerRealBilinear) (v := S4StereographicMetric.basis i)
    (integrable_pair_c4 hdp hu) (integrable_pair_c4 hp hdu) (integrable_pair_c4 hp hu)
    (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hm.differentiable (by simp) x)

private theorem firstWeakJet_congr {v v' j j' : E4 → C4} {i : Fin 4}
    (h : firstWeakJet v j i) (hv : v =ᵐ[volume] v') (hj : j =ᵐ[volume] j') :
    firstWeakJet v' j' i := by
  intro φ hφ hc
  rw [← integral_congr_ae (hj.mono fun x hx => congrArg (inner ℂ (φ x)) hx),
    ← integral_congr_ae (hv.mono fun x hx => congrArg (inner ℂ (fderiv ℝ φ x (S4StereographicMetric.basis i))) hx)]
  exact h φ hφ hc

private theorem lp_norm_bound_on_compact {K : Set E4} (hK : IsCompact K)
    {f : E4 → C4} (hf : MemLp f 2 volume) (hSupp : tsupport f ⊆ K)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ x, ‖f x‖ ≤ C) :
    ‖hf.toLp f‖ ≤ Real.sqrt (((volume : Measure E4) K).toReal) * C := by
  have hFunSupp : Function.support f ⊆ K := subset_closure.trans hSupp
  have hFin : (volume.restrict K Set.univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal C ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top.ne))
      ENNReal.ofReal_ne_top
  calc
    ‖hf.toLp f‖ = (eLpNorm f 2 volume).toReal := Lp.norm_toLp f hf
    _ = (eLpNorm f 2 (volume.restrict K)).toReal := by
          rw [eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable hFunSupp]
    _ ≤ ((volume.restrict K Set.univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal C).toReal :=
          ENNReal.toReal_mono hFin
            (eLpNorm_le_of_ae_bound hf.aestronglyMeasurable.restrict (Eventually.of_forall hBound))
    _ = Real.sqrt (((volume : Measure E4) K).toReal) * C := by
          rw [Measure.restrict_apply_univ, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
            ENNReal.toReal_ofReal hC, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
          norm_num

theorem the_actual_cut_atom_has_its_compact_l2_weak_jets :
∀ (K : Set E4) (A : Generator) (U : Propagator) (χ : E4 → ℝ) (a : C4)
    (m₀ m₁ m₂ d h : ℝ),
    loopRows A U → unitaryRows U → ContDiff ℝ ∞ χ → IsCompact K →
    tsupport χ ⊆ K → atomBounds K χ A m₀ m₁ m₂ d h →
    let b := atomLpBound K a m₀ m₁ m₂ d h
    ∃ (v : L) (G : Fin 4 → L) (H : Fin 4 → Fin 4 → L),
      (fun x : E4 => v x) =ᵐ[volume] atom χ U a ∧ ‖v‖ ≤ b ∧
      (∀ i, (fun x : E4 => G i x) =ᵐ[volume] atom1 χ U a i ∧
        ‖G i‖ ≤ b ∧ firstWeakJet v (G i) i) ∧
      ∀ i j, (fun x : E4 => H i j x) =ᵐ[volume] atom2 χ U a i j ∧
        ‖H i j‖ ≤ b ∧ firstWeakJet (G i) (H i j) j := by
  intro K A U χ a m₀ m₁ m₂ d h hLoop hUni hχ hK hSuppK hBnds b
  obtain ⟨hAtomS, hAtom1S, hAtom2S⟩ :=
    the_same_cut_holonomy_atom_has_its_actual_ordered_derivatives A U χ a hLoop hχ
  obtain ⟨hC0, hSupp0, hSupp1, hSupp2, hUnif⟩ :=
    the_cut_atom_and_both_jets_have_the_same_support_and_bound
      K A U χ a m₀ m₁ m₂ d h hLoop hUni hχ hK hSuppK hBnds
  have hCpt0 : HasCompactSupport (atom χ U a) :=
    hK.of_isClosed_subset (isClosed_tsupport _) hSupp0
  have hCpt1 : ∀ i, HasCompactSupport (atom1 χ U a i) := fun i =>
    hK.of_isClosed_subset (isClosed_tsupport _) (hSupp1 i)
  have hCpt2 : ∀ i j, HasCompactSupport (atom2 χ U a i j) := fun i j =>
    hK.of_isClosed_subset (isClosed_tsupport _) (hSupp2 i j)
  have hMem0 : MemLp (atom χ U a) 2 volume :=
    hAtomS.continuous.memLp_of_hasCompactSupport hCpt0
  have hMem1 : ∀ i, MemLp (atom1 χ U a i) 2 volume := fun i =>
    (hAtom1S i).1.continuous.memLp_of_hasCompactSupport (hCpt1 i)
  have hMem2 : ∀ i j, MemLp (atom2 χ U a i j) 2 volume := fun i j =>
    (hAtom2S i j).1.continuous.memLp_of_hasCompactSupport (hCpt2 i j)
  let v : L := hMem0.toLp (atom χ U a)
  let G : Fin 4 → L := fun i => (hMem1 i).toLp (atom1 χ U a i)
  let H : Fin 4 → Fin 4 → L := fun i j => (hMem2 i j).toLp (atom2 χ U a i j)
  refine ⟨v, G, H, hMem0.coeFn_toLp,
    lp_norm_bound_on_compact hK hMem0 hSupp0 hC0 (fun x => (hUnif x).1),
    fun i => ⟨(hMem1 i).coeFn_toLp,
      lp_norm_bound_on_compact hK (hMem1 i) (hSupp1 i) hC0 (fun x => (hUnif x).2.1 i), ?_⟩,
    fun i j => ⟨(hMem2 i j).coeFn_toLp,
      lp_norm_bound_on_compact hK (hMem2 i j) (hSupp2 i j) hC0 (fun x => (hUnif x).2.2 i j), ?_⟩⟩
  · have hJet : firstWeakJet (atom χ U a) (atom1 χ U a i) i := by
      have hEq : (fun x => fderiv ℝ (atom χ U a) x (basis i)) = atom1 χ U a i :=
        funext (hAtom1S i).2
      simpa only [hEq] using smooth_firstWeakJet hAtomS hCpt0 i
    exact firstWeakJet_congr hJet hMem0.coeFn_toLp.symm (hMem1 i).coeFn_toLp.symm
  · have hJet : firstWeakJet (atom1 χ U a i) (atom2 χ U a i j) j := by
      have hEq : (fun x => fderiv ℝ (atom1 χ U a i) x (basis j)) = atom2 χ U a i j :=
        funext (hAtom2S i j).2
      simpa only [hEq] using smooth_firstWeakJet (hAtom1S i).1 (hCpt1 i) j
    exact firstWeakJet_congr hJet (hMem1 i).coeFn_toLp.symm (hMem2 i j).coeFn_toLp.symm

/-! Countable assembly feeding AGY133's higher Coulomb graph directly. -/

theorem the_same_actual_cut_atom_sum_supplies_the_higher_coulomb_graph :
∀ (K : Set E4) (Aₙ : ℕ → Generator) (Uₙ : ℕ → Propagator)
    (χ : ℕ → E4 → ℝ) (a : ℕ → C4) (c m₀ m₁ m₂ d h : ℕ → ℝ)
    (A : Fin 4 → E4 → Op) (B : E4 → Op) (field g : E4 → C4) (C ε₀ : ℝ),
    IsCompact K →
    (∀ n, loopRows (Aₙ n) (Uₙ n) ∧ unitaryRows (Uₙ n) ∧ ContDiff ℝ ∞ (χ n) ∧
      tsupport (χ n) ⊆ K ∧ atomBounds K (χ n) (Aₙ n) (m₀ n) (m₁ n) (m₂ n) (d n) (h n)) →
    Summable (fun n => |c n| * atomLpBound K (a n) (m₀ n) (m₁ n) (m₂ n) (d n) (h n)) →
    (∀ᵐ x ∂(volume : Measure E4), HasSum (fun n => c n • atom (χ n) (Uₙ n) (a n) x) (g x)) →
    (∀ i, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) →
    ContDiff ℝ ∞ B → HasCompactSupport B →
    Function.support field ⊆ K → Function.support g ⊆ K →
    MemLp field 2 volume → weakFirstOrder A B field g →
    0 ≤ C → 0 < ε₀ →
    (∀ (f : E4 → C4), ContDiff ℝ ∞ f → tsupport f ⊆ K + Metric.closedBall (0 : E4) ε₀ →
      ∀ (i : Fin 4)
        (hD : MemLp (fun x => fderiv ℝ f x (basis i)) 2 volume)
        (hg : MemLp (actualFirstOrder A B f) 2 volume),
        ‖hD.toLp _‖ ≤ C * ‖hg.toLp _‖) →
    ∃ (J : Fin 4 → L) (D : Fin 4 → Fin 4 → L) (Q : Fin 4 → Fin 4 → Fin 4 → L),
      (∀ i, firstWeakJet field (J i) i) ∧
      (∀ i j, firstWeakJet (J i) (D i j) j) ∧
      (∀ i j k, firstWeakJet (D i j) (Q i j k) k) ∧
      (∀ i, ∀ᵐ x ∂volume, x ∉ K → J i x = 0) ∧
      (∀ i j, ∀ᵐ x ∂volume, x ∉ K → D i j x = 0) ∧
      (∀ i j k, ∀ᵐ x ∂volume, x ∉ K → Q i j k x = 0) := by
  intro K Aₙ Uₙ χ a c m₀ m₁ m₂ d h A B field g C ε₀
    hK hFam hSum hPoint hA hB hBc hfieldK hgK hfieldMem hweak hC hε₀ hEst
  let b : ℕ → ℝ := fun n => atomLpBound K (a n) (m₀ n) (m₁ n) (m₂ n) (d n) (h n)
  have hEx : ∀ n, ∃ (v : L) (G : Fin 4 → L) (H : Fin 4 → Fin 4 → L),
      (fun x : E4 => v x) =ᵐ[volume] atom (χ n) (Uₙ n) (a n) ∧ ‖v‖ ≤ b n ∧
      (∀ i, (fun x : E4 => G i x) =ᵐ[volume] atom1 (χ n) (Uₙ n) (a n) i ∧
        ‖G i‖ ≤ b n ∧ firstWeakJet v (G i) i) ∧
      ∀ i j, (fun x : E4 => H i j x) =ᵐ[volume] atom2 (χ n) (Uₙ n) (a n) i j ∧
        ‖H i j‖ ≤ b n ∧ firstWeakJet (G i) (H i j) j := fun n =>
    the_actual_cut_atom_has_its_compact_l2_weak_jets K (Aₙ n) (Uₙ n) (χ n) (a n)
      (m₀ n) (m₁ n) (m₂ n) (d n) (h n)
      (hFam n).1 (hFam n).2.1 (hFam n).2.2.1 hK (hFam n).2.2.2.1 (hFam n).2.2.2.2
  let v : ℕ → L := fun n => Classical.choose (hEx n)
  have hvSpec : ∀ n, ∃ (G : Fin 4 → L) (H : Fin 4 → Fin 4 → L),
      (fun x : E4 => v n x) =ᵐ[volume] atom (χ n) (Uₙ n) (a n) ∧ ‖v n‖ ≤ b n ∧
      (∀ i, (fun x : E4 => G i x) =ᵐ[volume] atom1 (χ n) (Uₙ n) (a n) i ∧
        ‖G i‖ ≤ b n ∧ firstWeakJet (v n) (G i) i) ∧
      ∀ i j, (fun x : E4 => H i j x) =ᵐ[volume] atom2 (χ n) (Uₙ n) (a n) i j ∧
        ‖H i j‖ ≤ b n ∧ firstWeakJet (G i) (H i j) j := fun n =>
    Classical.choose_spec (hEx n)
  let G : ℕ → Fin 4 → L := fun n => Classical.choose (hvSpec n)
  have hGSpec : ∀ n, ∃ (H : Fin 4 → Fin 4 → L),
      (fun x : E4 => v n x) =ᵐ[volume] atom (χ n) (Uₙ n) (a n) ∧ ‖v n‖ ≤ b n ∧
      (∀ i, (fun x : E4 => G n i x) =ᵐ[volume] atom1 (χ n) (Uₙ n) (a n) i ∧
        ‖G n i‖ ≤ b n ∧ firstWeakJet (v n) (G n i) i) ∧
      ∀ i j, (fun x : E4 => H i j x) =ᵐ[volume] atom2 (χ n) (Uₙ n) (a n) i j ∧
        ‖H i j‖ ≤ b n ∧ firstWeakJet (G n i) (H i j) j := fun n =>
    Classical.choose_spec (hvSpec n)
  let H : ℕ → Fin 4 → Fin 4 → L := fun n => Classical.choose (hGSpec n)
  have hHSpec : ∀ n,
      (fun x : E4 => v n x) =ᵐ[volume] atom (χ n) (Uₙ n) (a n) ∧ ‖v n‖ ≤ b n ∧
      (∀ i, (fun x : E4 => G n i x) =ᵐ[volume] atom1 (χ n) (Uₙ n) (a n) i ∧
        ‖G n i‖ ≤ b n ∧ firstWeakJet (v n) (G n i) i) ∧
      ∀ i j, (fun x : E4 => H n i j x) =ᵐ[volume] atom2 (χ n) (Uₙ n) (a n) i j ∧
        ‖H n i j‖ ≤ b n ∧ firstWeakJet (G n i) (H n i j) j := fun n =>
    Classical.choose_spec (hGSpec n)
  have hbNonneg : ∀ n, 0 ≤ b n := fun n => by
    have hSupp := the_cut_atom_and_both_jets_have_the_same_support_and_bound
      K (Aₙ n) (Uₙ n) (χ n) (a n) (m₀ n) (m₁ n) (m₂ n) (d n) (h n)
      (hFam n).1 (hFam n).2.1 (hFam n).2.2.1 hK (hFam n).2.2.2.1 (hFam n).2.2.2.2
    exact mul_nonneg (Real.sqrt_nonneg _) hSupp.1
  have hPointV : ∀ᵐ x ∂(volume : Measure E4), HasSum (fun n => c n • v n x) (g x) := by
    have hAll : ∀ᵐ x ∂(volume : Measure E4), ∀ n, v n x = atom (χ n) (Uₙ n) (a n) x :=
      ae_all_iff.2 fun n => (hHSpec n).1
    filter_upwards [hPoint, hAll] with x hxSum hxEq
    simpa only [hxEq] using hxSum
  have hGSupp : ∀ n i, ∀ᵐ x ∂(volume : Measure E4), x ∉ K → G n i x = 0 := by
    intro n i
    have hSub := (the_cut_atom_and_both_jets_have_the_same_support_and_bound
      K (Aₙ n) (Uₙ n) (χ n) (a n) (m₀ n) (m₁ n) (m₂ n) (d n) (h n)
      (hFam n).1 (hFam n).2.1 (hFam n).2.2.1 hK (hFam n).2.2.2.1 (hFam n).2.2.2.2).2.2.1 i
    filter_upwards [((hHSpec n).2.2.1 i).1] with x hxEq hxNot
    rw [hxEq]
    exact image_eq_zero_of_notMem_tsupport (fun hmem => hxNot (hSub hmem))
  have hHSupp : ∀ n i j, ∀ᵐ x ∂(volume : Measure E4), x ∉ K → H n i j x = 0 := by
    intro n i j
    have hSub := (the_cut_atom_and_both_jets_have_the_same_support_and_bound
      K (Aₙ n) (Uₙ n) (χ n) (a n) (m₀ n) (m₁ n) (m₂ n) (d n) (h n)
      (hFam n).1 (hFam n).2.1 (hFam n).2.2.1 hK (hFam n).2.2.2.1 (hFam n).2.2.2.2).2.2.2.1 i j
    filter_upwards [((hHSpec n).2.2.2 i j).1] with x hxEq hxNot
    rw [hxEq]
    exact image_eq_zero_of_notMem_tsupport (fun hmem => hxNot (hSub hmem))
  exact OriginalCoulombForcingHasItsActualTwoWeakDerivatives.the_actual_two_forcing_derivatives_supply_the_same_higher_coulomb_graph
    c b v G H A B K field g C ε₀
    hbNonneg hSum
    (fun n => ⟨(hHSpec n).2.1,
      fun i => ⟨((hHSpec n).2.2.1 i).2.1, ((hHSpec n).2.2.1 i).2.2⟩,
      fun i j => ⟨((hHSpec n).2.2.2 i j).2.1, ((hHSpec n).2.2.2 i j).2.2⟩⟩)
    hPointV hGSupp hHSupp hA hB hBc hK hfieldK hgK hfieldMem hweak hC hε₀ hEst

end KnotHolonomy.ProofExecution20261113.OriginalCoulombForcingAtomsCarryTheirActualL2Jets
