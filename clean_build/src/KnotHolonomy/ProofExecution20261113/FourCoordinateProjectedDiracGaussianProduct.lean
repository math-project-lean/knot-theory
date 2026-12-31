import KnotHolonomy.ProofExecution20261113.FourCoordinateProjectedSpectralChartTransport
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
open Set Filter
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option debug.skipKernelTC false

private def b641Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B641:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1d29a814e90d_B641_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B641" then
    IO.FS.withFile "B641_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b641Boundary "BEGIN"

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateProjectedDiracGaussianProduct
universe u

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Spin := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Pair := WithLp 2 (Spin × Spin)
private abbrev dir (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

private abbrev pd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E4 → V) (i : Fin 4) (x : E4) : V :=
  fderiv ℝ f x (dir i)

section RealCalculus

variable {V S T : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℂ S] [IsScalarTower ℝ ℂ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T] [IsScalarTower ℝ ℂ T]

private def evalB :
    (V →L[ℂ] S) →L[ℝ] V →L[ℝ] S :=
  ((ContinuousLinearMap.apply ℂ S (E := V)).flip).bilinearRestrictScalars ℝ

private theorem smooth_apply {U : Set E4} {A : E4 → V →L[ℂ] S} {f : E4 → V}
    (hA : ContDiffOn ℝ ∞ A U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun x => A x (f x)) U :=
  (evalB (V := V) (S := S)).isBoundedBilinearMap.contDiff.comp_contDiffOn (hA.prodMk hf)

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem smooth_comp {U : Set E4} {A : E4 → S →L[ℂ] T} {B : E4 → V →L[ℂ] S}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (fun x => (A x).comp (B x)) U :=
  ((ContinuousLinearMap.compL ℂ V S T).bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff
    |>.comp_contDiffOn (hA.prodMk hB)

private theorem pd_apply {A : E4 → V →L[ℂ] S} {f : E4 → V} {x : E4}
    (hA : DifferentiableAt ℝ A x) (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    pd (fun y => A y (f y)) i x = A x (pd f i x) + (pd A i x) (f x) := by
  let B : (V →L[ℂ] S) →L[ℝ] V →L[ℝ] S := evalB
  have h := (B.isBoundedBilinearMap.hasFDerivAt (A x, f x)).comp x
    (hA.hasFDerivAt.prodMk hf.hasFDerivAt)
  exact congrArg (fun D : E4 →L[ℝ] S => D (dir i)) h.fderiv

private theorem pd_clm (L : V →L[ℂ] S) {f : E4 → V} {x : E4}
    (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    pd (fun y => L (f y)) i x = L (pd f i x) :=
  congrArg (fun D : E4 →L[ℝ] S => D (dir i))
    ((L.restrictScalars ℝ).hasFDerivAt.comp x hf.hasFDerivAt).fderiv

end RealCalculus

section OpenCalculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set E4} {x : E4} {f : E4 → V}

private theorem smooth_differentiable (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)

private theorem smooth_pd (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (pd f i) U :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hf).2.clm_apply contDiffOn_const

private theorem pd_eq_on (hU : IsOpen U) {g : E4 → V} (heq : EqOn f g U) (hx : x ∈ U)
    (i : Fin 4) : pd f i x = pd g i x := by
  have h : f =ᶠ[𝓝 x] g := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact heq hy
  exact congrArg (fun D : E4 →L[ℝ] V => D (dir i)) h.fderiv_eq

end OpenCalculus

run_cmd b641Boundary "REAL_DERIVATIVE_OF_COMPLEX_LINEAR_EVALUATION"

private abbrev CM := Spin →L[ℂ] Spin
private abbrev symbolF {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  Fin 4 → E4 → F →L[ℂ] F

private def pairFst : Pair →L[ℂ] Spin := WithLp.fstL 2 ℂ Spin Spin
private def pairSnd : Pair →L[ℂ] Spin := WithLp.sndL 2 ℂ Spin Spin

private def pairInl : Spin →L[ℂ] Pair :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ Spin Spin).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ Spin Spin)

private def pairInr : Spin →L[ℂ] Pair :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ Spin Spin).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ Spin Spin)

private def pairCombine (a b : CM) : Pair →L[ℂ] Pair :=
  pairInl.comp (a.comp pairSnd) + pairInr.comp (b.comp pairFst)

private theorem pairCombine_fst (a b : CM) (z : Pair) :
    pairFst (pairCombine a b z) = a (pairSnd z) := by
  change a (pairSnd z) + 0 = a (pairSnd z)
  exact add_zero _

private theorem pairCombine_snd (a b : CM) (z : Pair) :
    pairSnd (pairCombine a b z) = b (pairFst z) := by
  change 0 + b (pairFst z) = b (pairFst z)
  exact zero_add _

private theorem pairCombine_smooth {a b : E4 → CM} {U : Set E4}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun x => pairCombine (a x) (b x)) U :=
  (smooth_comp contDiffOn_const (smooth_comp ha contDiffOn_const)).add
    (smooth_comp contDiffOn_const (smooth_comp hb contDiffOn_const))

private abbrev linearAction {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    (P : @symbolF F _ _) (L : E4 → F →L[ℂ] F) (f : E4 → F) (x : E4) : F :=
  (∑ i : Fin 4, P i x (pd f i x)) + L x (f x)

private abbrev literalD (A : Bool → Fin 4 → E4 → CM) (B : Bool → E4 → CM)
    (f : E4 → Pair) (x : E4) : Pair :=
  WithLp.toLp 2
    (linearAction (A true) (B true) (fun y => (WithLp.ofLp (f y)).2) x,
     linearAction (A false) (B false) (fun y => (WithLp.ofLp (f y)).1) x)

private theorem pair_action_eq (A : Bool → Fin 4 → E4 → CM) (B : Bool → E4 → CM)
    {f : E4 → Pair} {x : E4} (hf : DifferentiableAt ℝ f x) :
    literalD A B f x =
      linearAction (fun i y => pairCombine (A true i y) (A false i y))
        (fun y => pairCombine (B true y) (B false y)) f x := by
  have hp (i : Fin 4) :
      pd (fun y => (WithLp.ofLp (f y)).1) i x = pairFst (pd f i x) :=
    pd_clm pairFst hf i
  have hm (i : Fin 4) :
      pd (fun y => (WithLp.ofLp (f y)).2) i x = pairSnd (pd f i x) :=
    pd_clm pairSnd hf i
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ Spin Spin).injective
  apply Prod.ext
  · change linearAction (A true) (B true) (fun y => (WithLp.ofLp (f y)).2) x =
      pairFst ((∑ i : Fin 4, pairCombine (A true i x) (A false i x) (pd f i x)) +
        pairCombine (B true x) (B false x) (f x))
    simp only [linearAction, hm, map_add, map_sum, pairCombine_fst]
    rfl
  · change linearAction (A false) (B false) (fun y => (WithLp.ofLp (f y)).1) x =
      pairSnd ((∑ i : Fin 4, pairCombine (A true i x) (A false i x) (pd f i x)) +
        pairCombine (B true x) (B false x) (f x))
    simp only [linearAction, hp, map_add, map_sum, pairCombine_snd]
    rfl

section Normalized

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

private abbrev literalDp (A : Bool → Fin 4 → E4 → CM) (B : Bool → E4 → CM)
    (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair) (f : E4 → F) (x : E4) : F :=
  G x (literalD A B (fun y => H y (f y)) x)

private def projectedPrincipal (A : Bool → Fin 4 → E4 → CM)
    (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair) (i : Fin 4) (x : E4) : F →L[ℂ] F :=
  (G x).comp ((pairCombine (A true i x) (A false i x)).comp (H x))

private def projectedLower (A : Bool → Fin 4 → E4 → CM) (B : Bool → E4 → CM)
    (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair) (x : E4) : F →L[ℂ] F :=
  (G x).comp ((pairCombine (B true x) (B false x)).comp (H x)) +
    ∑ i : Fin 4, (G x).comp ((pairCombine (A true i x) (A false i x)).comp (pd H i x))

private theorem projected_normal
    (A : Bool → Fin 4 → E4 → CM) (B : Bool → E4 → CM)
    {G : E4 → Pair →L[ℂ] F} {H : E4 → F →L[ℂ] Pair}
    {U : Set E4} (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U) {f : E4 → F}
    (hf : ContDiffOn ℝ ∞ f U) :
    EqOn (literalDp A B G H f)
      (linearAction (projectedPrincipal A G H) (projectedLower A B G H) f) U := by
  intro x hx
  have hdH := smooth_differentiable hU hH hx
  have hdf := smooth_differentiable hU hf hx
  change G x (literalD A B (fun y => H y (f y)) x) = _
  rw [pair_action_eq A B (smooth_differentiable hU (smooth_apply hH hf) hx)]
  simp only [linearAction, projectedPrincipal, projectedLower, pd_apply hdH hdf,
    map_add, map_sum, ContinuousLinearMap.comp_apply, add_apply,
    sum_apply]
  rw [Finset.sum_add_distrib]
  abel

private theorem projected_coefficients_smooth
    {A : Bool → Fin 4 → E4 → CM} {B : Bool → E4 → CM}
    {G : E4 → Pair →L[ℂ] F} {H : E4 → F →L[ℂ] Pair}
    {U : Set E4} (hU : IsOpen U) (hA : ∀ s i, ContDiffOn ℝ ∞ (A s i) U)
    (hB : ∀ s, ContDiffOn ℝ ∞ (B s) U)
    (hG : ContDiffOn ℝ ∞ G U) (hH : ContDiffOn ℝ ∞ H U) :
    (∀ i, ContDiffOn ℝ ∞ (projectedPrincipal A G H i) U) ∧
      ContDiffOn ℝ ∞ (projectedLower A B G H) U := by
  have hs (i : Fin 4) :=
    pairCombine_smooth (hA true i) (hA false i)
  exact ⟨fun i => smooth_comp hG (smooth_comp (hs i) hH),
    (smooth_comp hG (smooth_comp (pairCombine_smooth (hB true) (hB false)) hH)).add
      (ContDiffOn.sum fun i _ => smooth_comp hG (smooth_comp (hs i) (smooth_pd hU hH i)))⟩

private theorem linearAction_smooth {P : @symbolF F _ _} {L : E4 → F →L[ℂ] F}
    {U : Set E4} (hU : IsOpen U) (hP : ∀ i, ContDiffOn ℝ ∞ (P i) U)
    (hL : ContDiffOn ℝ ∞ L U) {f : E4 → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (linearAction P L f) U :=
  (ContDiffOn.sum fun i _ => smooth_apply (hP i) (smooth_pd hU hf i)).add (smooth_apply hL hf)

omit [IsScalarTower ℝ ℂ F] in
private theorem linearAction_eq_on {P : @symbolF F _ _} {L : E4 → F →L[ℂ] F}
    {U : Set E4} (hU : IsOpen U) {f g : E4 → F} (h : EqOn f g U) :
    EqOn (linearAction P L f) (linearAction P L g) U := by
  intro x hx
  simp only [linearAction, pd_eq_on hU h hx, h hx]

end Normalized

run_cmd b641Boundary "ORIGINAL_PROJECTED_OPERATOR_HAS_H_DERIVATIVE_LOWER_TERM"


section FirstOrderProduct

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]
  {P : @symbolF F _ _} {L : E4 → F →L[ℂ] F} {V : Set E4} {x : E4}

private def matrixSymbol (P : @symbolF F _ _) (a : E4 → ℝ) (x : E4) : F →L[ℂ] F :=
  ∑ i : Fin 4, pd a i x • P i x

private theorem matrixSymbol_smooth (hV : IsOpen V)
    (hP : ∀ i, ContDiffOn ℝ ∞ (P i) V) {a : E4 → ℝ} (ha : ContDiffOn ℝ ∞ a V) :
    ContDiffOn ℝ ∞ (matrixSymbol P a) V := by
  exact ContDiffOn.sum fun i _ => (smooth_pd hV ha i).smul (hP i)

private theorem literal_matrixSymbol
    (A : Bool → Fin 4 → E4 → CM)
    (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair) (a : E4 → ℝ) (x : E4) (z : F) :
    matrixSymbol (projectedPrincipal A G H) a x z =
      G x (WithLp.toLp 2
        (∑ i : Fin 4, pd a i x • A true i x (WithLp.ofLp (H x z)).2,
         ∑ i : Fin 4, pd a i x • A false i x (WithLp.ofLp (H x z)).1)) := by
  have hPair :
      (∑ i : Fin 4, pd a i x • pairCombine (A true i x) (A false i x) (H x z)) =
        (WithLp.toLp 2
          (∑ i : Fin 4, pd a i x • A true i x (WithLp.ofLp (H x z)).2,
           ∑ i : Fin 4, pd a i x • A false i x (WithLp.ofLp (H x z)).1) : Pair) := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ Spin Spin).injective
    apply Prod.ext
    · change pairFst (∑ i : Fin 4, pd a i x • pairCombine (A true i x) (A false i x) (H x z)) =
        ∑ i : Fin 4, pd a i x • A true i x (WithLp.ofLp (H x z)).2
      simp only [map_sum, ContinuousLinearMap.map_smul_of_tower, pairCombine_fst]
      rfl
    · change pairSnd (∑ i : Fin 4, pd a i x • pairCombine (A true i x) (A false i x) (H x z)) =
        ∑ i : Fin 4, pd a i x • A false i x (WithLp.ofLp (H x z)).1
      simp only [map_sum, ContinuousLinearMap.map_smul_of_tower, pairCombine_snd]
      rfl
  rw [← hPair]
  simp only [matrixSymbol, projectedPrincipal, sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    map_sum, ContinuousLinearMap.map_smul_of_tower]

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
private theorem pd_product {a : E4 → ℝ} {f : E4 → F}
    (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    pd (fun y => a y • f y) i x = a x • pd f i x + pd a i x • f x := by
  exact congrArg (fun d : E4 →L[ℝ] F => d (dir i))
    (ha.hasFDerivAt.smul hf.hasFDerivAt).fderiv

private theorem linearAction_product {a : E4 → ℝ} {f : E4 → F}
    (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) :
    linearAction P L (fun y => a y • f y) x =
      a x • linearAction P L f x + matrixSymbol P a x (f x) := by
  simp only [linearAction, matrixSymbol, pd_product ha hf, map_add,
    ContinuousLinearMap.map_smul_of_tower, sum_apply,
    smul_apply, Finset.sum_add_distrib, smul_add, Finset.smul_sum]
  abel

omit [IsScalarTower ℝ ℂ F] in
private theorem linearAction_sub {f g : E4 → F}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    linearAction P L (fun y => f y - g y) x = linearAction P L f x - linearAction P L g x := by
  have h (i : Fin 4) : pd (fun y => f y - g y) i x = pd f i x - pd g i x :=
    congrArg (fun d : E4 →L[ℝ] F => d (dir i))
      (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  simp only [linearAction, h, map_sub, Finset.sum_sub_distrib]
  abel

private theorem linearAction_const_smul {f : E4 → F}
    (hf : DifferentiableAt ℝ f x) (a : ℝ) :
    linearAction P L (fun y => a • f y) x = a • linearAction P L f x := by
  have h := linearAction_product (P := P) (L := L) (a := fun _ => a) (differentiableAt_const a) hf
  simpa [matrixSymbol, pd] using h

end FirstOrderProduct

run_cmd b641Boundary "LITERAL_PROJECTED_SYMBOL_AND_REAL_LEIBNIZ"

private def gaussianWeight (t a : ℝ) : ℝ :=
  ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-a / t)

private theorem gaussian_time (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ => gaussianWeight τ a)
      (gaussianWeight t a * ((-2) / t + a / t ^ 2)) t := by
  let c : ℝ := 4 * Real.pi
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hct : (c * t) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero hc ht.ne')
  have hpow : HasDerivAt (fun τ : ℝ => (c * τ) ^ 2) (2 * (c * t) * c) t := by
    convert ((hasDerivAt_id' t).const_mul c).pow 2 using 1
    ring
  have hExp := ((hasDerivAt_inv ht.ne').const_mul (-a)).exp
  convert (hpow.inv hct).mul hExp using 1
  · funext τ
    simp only [gaussianWeight, c, div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply]
  · simp only [gaussianWeight, c, Pi.inv_apply]
    rw [div_eq_mul_inv (-a) t]
    field_simp [Real.pi_ne_zero, ht.ne']

private theorem gaussian_space_smooth {V : Set E4} {φ : E4 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ V) (t : ℝ) :
    ContDiffOn ℝ ∞ (fun x => gaussianWeight t (φ x)) V :=
  contDiffOn_const.mul ((hφ.neg.div_const t).exp)

private theorem gaussian_space_direction {φ : E4 → ℝ} {x : E4}
    (hφ : DifferentiableAt ℝ φ x) (t : ℝ) (i : Fin 4) :
    pd (fun y => gaussianWeight t (φ y)) i x =
      -(gaussianWeight t (φ x) * t⁻¹) * pd φ i x := by
  have h : HasFDerivAt (fun y => -φ y / t) (t⁻¹ • (-fderiv ℝ φ x)) x := by
    simpa only [div_eq_mul_inv, mul_comm, Pi.neg_apply] using hφ.hasFDerivAt.neg.const_mul t⁻¹
  have hG := h.exp.const_mul (((4 * Real.pi * t) ^ 2)⁻¹)
  change fderiv ℝ (fun y => ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-φ y / t)) x (dir i) = _
  rw [hG.fderiv]
  simp only [smul_apply, neg_apply, smul_eq_mul,
    gaussianWeight]
  ring

run_cmd b641Boundary "EXACT_GAUSSIAN_TIME_AND_DIRECTIONAL_DERIVATIVES"

section FiniteAmplitude

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def amplitude (N : ℕ) (Uj : ℕ → E4 → F) (t : ℝ) (x : E4) : F :=
  ∑ j ∈ Finset.range (N + 1), (t ^ j) • Uj j x

private def amplitudeTime (N : ℕ) (Uj : ℕ → E4 → F) (t : ℝ) (x : E4) : F :=
  ∑ j ∈ Finset.range (N + 1), ((j : ℝ) * t ^ (j - 1)) • Uj j x

private theorem amplitude_smooth {V : Set E4} {N : ℕ} {Uj : ℕ → E4 → F}
    (hUj : ∀ j ≤ N, ContDiffOn ℝ ∞ (Uj j) V) (t : ℝ) :
    ContDiffOn ℝ ∞ (amplitude N Uj t) V := by
  exact ContDiffOn.sum fun j hj => (hUj j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_smul _

private theorem amplitude_time (N : ℕ) (Uj : ℕ → E4 → F) (t : ℝ) (x : E4) :
    HasDerivAt (fun τ => amplitude N Uj τ x) (amplitudeTime N Uj t x) t :=
  HasDerivAt.fun_sum (fun j _ => (hasDerivAt_pow j t).smul_const (Uj j x))

end FiniteAmplitude

section GaussianResidual

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]
  {P : @symbolF F _ _} {L : E4 → F →L[ℂ] F} {V : Set E4}

private theorem gaussian_matrixSymbol {φ : E4 → ℝ} {x : E4}
    (hφ : DifferentiableAt ℝ φ x) (t : ℝ) (z : F) :
    matrixSymbol P (fun y => gaussianWeight t (φ y)) x z =
      -(gaussianWeight t (φ x) * t⁻¹) • matrixSymbol P φ x z := by
  simp only [matrixSymbol, sum_apply, smul_apply,
    gaussian_space_direction hφ, Finset.smul_sum, smul_smul]

private theorem firstOrder_gaussian_square (hV : IsOpen V)
    (hP : ∀ i, ContDiffOn ℝ ∞ (P i) V) (hL : ContDiffOn ℝ ∞ L V)
    {φ : E4 → ℝ} (hφ : ContDiffOn ℝ ∞ φ V)
    {s : E4 → F} (hs : ContDiffOn ℝ ∞ s V) (t : ℝ) :
    let K := fun x => gaussianWeight t (φ x)
    let M := matrixSymbol P φ
    let op := linearAction P L
    ∀ x ∈ V, op (op (fun y => K y • s y)) x =
      K x • (op (op s) x -
        t⁻¹ • (M x (op s x) + op (fun y => M y (s y)) x) +
        (t ^ 2)⁻¹ • M x (M x (s x))) := by
  intro K M op
  let b := fun y => M y (s y)
  let w := fun y => op s y - t⁻¹ • b y
  have hK : ContDiffOn ℝ ∞ K V := gaussian_space_smooth hφ t
  have hM : ContDiffOn ℝ ∞ M V := matrixSymbol_smooth hV hP hφ
  have hb : ContDiffOn ℝ ∞ b V := smooth_apply hM hs
  have hop : ContDiffOn ℝ ∞ (op s) V := linearAction_smooth hV hP hL hs
  have hw : ContDiffOn ℝ ∞ w V := hop.sub (hb.const_smul _)
  have hsym (y : E4) (hy : y ∈ V) (z : F) :
      matrixSymbol P K y z = -(K y * t⁻¹) • M y z :=
    gaussian_matrixSymbol (smooth_differentiable hV hφ hy) t z
  have hfirst : EqOn (op (fun y => K y • s y)) (fun y => K y • w y) V := by
    intro y hy
    have hp := linearAction_product (P := P) (L := L)
      (smooth_differentiable hV hK hy) (smooth_differentiable hV hs hy)
    change linearAction P L (fun q => K q • s q) y = K y • w y
    rw [hp, hsym y hy]
    simp only [w, b, op, smul_sub, smul_smul, neg_smul]
    rw [sub_eq_add_neg]
  intro x hx
  have hrewrite := linearAction_eq_on (P := P) (L := L) hV hfirst hx
  have hsecond := linearAction_product (P := P) (L := L)
    (smooth_differentiable hV hK hx) (smooth_differentiable hV hw hx)
  have hsub : linearAction P L w x = op (op s) x - t⁻¹ • op b x := by
    dsimp only [w]
    rw [linearAction_sub (smooth_differentiable hV hop hx)
      (smooth_differentiable hV (hb.const_smul _) hx)]
    rw [linearAction_const_smul (smooth_differentiable hV hb hx)]
  change linearAction P L (op (fun y => K y • s y)) x = _
  rw [hrewrite, hsecond, hsym x hx, hsub]
  simp only [w, b, map_sub, ContinuousLinearMap.map_smul_of_tower, ← inv_pow]
  first | module

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
private theorem gaussian_residual_algebra (t a k : ℝ) (s st p cross m : F) :
    k • (((-2) / t + a / t ^ 2) • s + st) +
      k • (p - t⁻¹ • cross + (t ^ 2)⁻¹ • m) =
    k • (st + p - t⁻¹ • ((2 : ℝ) • s + cross) +
      (t ^ 2)⁻¹ • (a • s + m)) := by
  simp only [div_eq_mul_inv]
  first | module

end GaussianResidual

run_cmd b641Boundary "EXACT_TWO_PROJECTED_DIRAC_PRODUCTS_AND_RESIDUAL_ALGEBRA"

private def gaussianProductClaim : Prop :=
  let E4 := EuclideanSpace ℝ (Fin 4);
  let basis := fun (i : Fin 4) => EuclideanSpace.single i (1 : ℝ);
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let CM := C →L[ℂ] C;
  let Pair := WithLp 2 (C × C);
  ∀ (I : Type u) (ev : I → ℝ) (n : ℕ),
    let F := EuclideanSpace ℂ (Fin n);
    let W := fun (word : List (Fin 4)) (f : E4 → C) =>
      word.foldr (fun i g x => fderiv ℝ g x (basis i)) f;
    let WF := fun (word : List (Fin 4)) (f : E4 → F) =>
      word.foldr (fun i g x => fderiv ℝ g x (basis i)) f;
    ∀ (c : E4) (R : ℝ), 0 < R →
      let U := Metric.ball c R;
      ∀ (A : Bool → Fin 4 → E4 → CM) (B : Bool → E4 → CM),
        (∀ s i, ContDiffOn ℝ ∞ (A s i) U) → (∀ s, ContDiffOn ℝ ∞ (B s) U) →
        let Act := fun (s : Bool) (ψ : E4 → C) (x : E4) =>
          (∑ i : Fin 4, A s i x (fderiv ℝ ψ x (basis i))) + B s x (ψ x);
        let D := fun (ψ : E4 → Pair) (x : E4) =>
          (WithLp.toLp 2
            (Act true (fun y => (WithLp.ofLp (ψ y)).2) x,
             Act false (fun y => (WithLp.ofLp (ψ y)).1) x) : Pair);
        ∀ (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair),
          ContDiffOn ℝ ∞ G U → ContDiffOn ℝ ∞ H U →
          (∀ x ∈ U, ∀ z : Pair, H x (G x z) = z) →
          let Dp := fun (f : E4 → F) (x : E4) => G x (D (fun y => H y (f y)) x);
          let symbol := fun (f : E4 → ℝ) (x : E4) (z : F) =>
            let w := WithLp.ofLp (H x z)
            G x (WithLp.toLp 2
              (∑ i : Fin 4, fderiv ℝ f x (basis i) • A true i x w.2,
               ∑ i : Fin 4, fderiv ℝ f x (basis i) • A false i x w.1))
          ∃ r : ℝ, 0 < r ∧ r < R ∧
            let V := Metric.ball c r;
            (∀ (v : I → Bool → E4 → C),
              (∀ j s, ContDiffOn ℝ ∞ (v j s) U) →
              (∀ j s x, x ∈ U → Act s (v j s) x = (ev j : ℂ) • v j (Bool.not s) x) →
              (∀ k : ℕ, ∃ (K : ℝ) (m : ℕ), 0 ≤ K ∧
                ∀ (word : List (Fin 4)), word.length ≤ k → ∀ j s x, x ∈ U →
                  ‖W word (v j s) x‖ ≤ K * (1 + |ev j|) ^ m) →
              let e := fun (j : I) (x : E4) =>
                G x (WithLp.toLp 2 (v j false x, v j true x));
              (∀ j, ContDiffOn ℝ ∞ (e j) V) ∧
              (∀ j x, x ∈ V → G x (H x (e j x)) = e j x) ∧
              (∀ j x, x ∈ V → Dp (e j) x = (ev j : ℂ) • e j x ∧
                Dp (Dp (e j)) x = (((ev j) ^ 2 : ℝ) : ℂ) • e j x) ∧
              ∀ k : ℕ, ∃ (K : ℝ) (m : ℕ), 0 ≤ K ∧
                ∀ (word : List (Fin 4)), word.length ≤ k → ∀ j x, x ∈ V →
                  ‖WF word (e j) x‖ ≤ K * (1 + |ev j|) ^ m) ∧
            (∀ (v : E4 → F), ContDiffOn ℝ ∞ v V → ContDiffOn ℝ ∞ (Dp v) V) ∧
            (∀ (f : E4 → ℝ) (v : E4 → F), ContDiffOn ℝ ∞ f V →
              ContDiffOn ℝ ∞ v V → ∀ x ∈ V,
              Dp (fun z => f z • v z) x = f x • Dp v x + symbol f x (v x)) ∧
            ∀ (φ : E4 → ℝ), ContDiffOn ℝ ∞ φ V →
              ∀ (N : ℕ) (Uj : ℕ → E4 → F),
                (∀ j ≤ N, ContDiffOn ℝ ∞ (Uj j) V) →
                let K := fun (t : ℝ) (x : E4) =>
                  ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(φ x) / t)
                let S := fun (t : ℝ) (x : E4) =>
                  ∑ j ∈ Finset.range (N + 1), (t ^ j) • Uj j x
                let St := fun (t : ℝ) (x : E4) =>
                  ∑ j ∈ Finset.range (N + 1), ((j : ℝ) * t ^ (j - 1)) • Uj j x
                let HN := fun (t : ℝ) (x : E4) => K t x • S t x
                ∀ (t : ℝ), 0 < t → ∀ x ∈ V,
                  let T := K t x •
                    (((-2) / t + φ x / t ^ 2) • S t x + St t x)
                  let M := fun x => symbol φ x
                  let cross := M x (Dp (S t) x) + Dp (fun y => M y (S t y)) x
                  HasDerivAt (fun τ => HN τ x) T t ∧
                  T + Dp (Dp (HN t)) x =
                    K t x •
                      (St t x + Dp (Dp (S t)) x -
                        t⁻¹ • ((2 : ℝ) • S t x + cross) +
                        (t ^ 2)⁻¹ • (φ x • S t x + M x (M x (S t x))))

set_option linter.unusedTactic false in
theorem same_projected_native_dirac_has_exact_gaussian_product_and_heat_residual : gaussianProductClaim.{u} := by
  unfold gaussianProductClaim
  dsimp only
  intro I ev n c R hR A B hA hB G H hG hH hHG
  let F := EuclideanSpace ℂ (Fin n)
  let U : Set E4 := Metric.ball c R
  let Dp : (E4 → F) → E4 → F := literalDp A B G H
  let symbol (f : E4 → ℝ) (x : E4) (z : F) : F :=
    G x (WithLp.toLp 2
      (∑ i : Fin 4, pd f i x • A true i x (WithLp.ofLp (H x z)).2,
       ∑ i : Fin 4, pd f i x • A false i x (WithLp.ofLp (H x z)).1))
  have hOriginal :=
    FourCoordinateProjectedSpectralChartTransport.original_chiral_chart_operator_and_spatial_bounds_pass_to_the_same_projected_eigenfields
      I ev n c R hR A B hA hB G H hG hH hHG
  let r : ℝ := Classical.choose hOriginal
  have hr : 0 < r := (Classical.choose_spec hOriginal).1
  have hrR : r < R := (Classical.choose_spec hOriginal).2.1
  have hEigen := (Classical.choose_spec hOriginal).2.2
  apply Exists.intro r
  apply And.intro hr
  apply And.intro hrR
  let V : Set E4 := Metric.ball c r
  refine And.intro hEigen ?_
  run_tac do liftM (b641Boundary "ACTUAL_B626_SAME_BALL_AND_ALL_EIGENWORD_VALUES")
  have hV : IsOpen V := Metric.isOpen_ball
  have hVU : V ⊆ U := Metric.ball_subset_ball hrR.le
  let P := projectedPrincipal A G H
  let L := projectedLower A B G H
  let op := linearAction P L
  obtain ⟨hP, hL⟩ := projected_coefficients_smooth hV
    (fun s i => (hA s i).mono hVU) (fun s => (hB s).mono hVU) (hG.mono hVU) (hH.mono hVU)
  have hDp (v : E4 → F) (hv : ContDiffOn ℝ ∞ v V) : EqOn (Dp v) (op v) V :=
    projected_normal A B hV (hH.mono hVU) hv
  have hSmooth (v : E4 → F) (hv : ContDiffOn ℝ ∞ v V) : ContDiffOn ℝ ∞ (Dp v) V :=
    (linearAction_smooth hV hP hL hv).congr (hDp v hv)
  have hSymbol (f : E4 → ℝ) (x : E4) (z : F) : symbol f x z = matrixSymbol P f x z :=
    (literal_matrixSymbol A G H f x z).symm
  have hSquare (v : E4 → F) (hv : ContDiffOn ℝ ∞ v V) : EqOn (Dp (Dp v)) (op (op v)) V :=
    (hDp (Dp v) (hSmooth v hv)).trans (linearAction_eq_on (P := P) (L := L) hV (hDp v hv))
  refine ⟨hSmooth, ?_, ?_⟩
  · intro f v hf hv x hx
    change Dp (fun z => f z • v z) x = f x • Dp v x + symbol f x (v x)
    have hfv : ContDiffOn ℝ ∞ (fun y => f y • v y) V := hf.smul hv
    rw [hDp (fun y => f y • v y) hfv hx, hDp v hv hx, hSymbol]
    exact linearAction_product (smooth_differentiable hV hf hx) (smooth_differentiable hV hv hx)
  intro φ hφ N Uj hUj t ht x hx
  let K (t : ℝ) (y : E4) := gaussianWeight t (φ y)
  let S := amplitude N Uj
  let St := amplitudeTime N Uj
  let HN (τ : ℝ) (y : E4) := K τ y • S τ y
  let T := K t x • (((-2) / t + φ x / t ^ 2) • S t x + St t x)
  let M := fun y => symbol φ y
  let cross := M x (Dp (S t) x) + Dp (fun y => M y (S t y)) x
  change HasDerivAt (fun τ => HN τ x) T t ∧
    T + Dp (Dp (HN t)) x = K t x •
      (St t x + Dp (Dp (S t)) x - t⁻¹ • ((2 : ℝ) • S t x + cross) +
        (t ^ 2)⁻¹ • (φ x • S t x + M x (M x (S t x))))
  have hK : ContDiffOn ℝ ∞ (K t) V := gaussian_space_smooth hφ t
  have hS : ContDiffOn ℝ ∞ (S t) V := amplitude_smooth hUj t
  have hHN : ContDiffOn ℝ ∞ (HN t) V := hK.smul hS
  have hM : M = fun y z => matrixSymbol P φ y z := by
    funext y z
    exact hSymbol φ y z
  have hMS : ContDiffOn ℝ ∞ (fun y => matrixSymbol P φ y (S t y)) V :=
    smooth_apply (matrixSymbol_smooth hV hP hφ) hS
  have hCross : cross =
      matrixSymbol P φ x (op (S t) x) + op (fun y => matrixSymbol P φ y (S t y)) x := by
    dsimp only [cross]
    rw [hM, hDp (S t) hS hx, hDp _ hMS hx]
  run_tac do liftM (b641Boundary "SAME_NATIVE_PROJECTED_PRODUCT_AND_SQUARE_LOCALITY")
  constructor
  · have hTime : HasDerivAt (fun τ => HN τ x)
        (K t x • St t x + (K t x * ((-2) / t + φ x / t ^ 2)) • S t x) t :=
      (gaussian_time (φ x) ht).fun_smul (amplitude_time N Uj t x)
    apply hTime.congr_deriv
    dsimp only [T]
    rw [smul_add, smul_smul]
    abel
  · rw [hSquare (HN t) hHN hx, hSquare (S t) hS hx, hCross, hM]
    change T + linearAction P L (linearAction P L (fun y => gaussianWeight t (φ y) • S t y)) x = _
    have hP2 := firstOrder_gaussian_square (P := P) (L := L) hV hP hL hφ (s := S t) hS t x hx
    dsimp only at hP2
    rw [hP2]
    exact gaussian_residual_algebra t (φ x) (K t x) (S t x) (St t x)
      (op (op (S t)) x) _ _

run_cmd b641Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateProjectedDiracGaussianProduct
