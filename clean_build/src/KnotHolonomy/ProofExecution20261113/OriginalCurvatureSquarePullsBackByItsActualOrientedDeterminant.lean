import KnotHolonomy.ProofExecution20261113.OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression

noncomputable section
open Set Filter Function
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant

private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev KMat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev OneForm := Fin 4 → X → KMat
private abbrev b (i : Fin 4) : X := EuclideanSpace.single i (1 : ℝ)
private abbrev coord (i : Fin 4) : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B845:{label}:NOT_PASS {← IO.monoMsNow}"
  let err ← IO.getStderr
  err.putStrLn message
  err.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_cb8d7ed2ebef_B845_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"
private theorem smoothAtOn {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} (ho : IsOpen O) {f : X → Y} (hf : ContDiffOn ℝ ∞ f O)
    {x : X} (hx : x ∈ O) : ContDiffAt ℝ ∞ f x :=
  (hf x hx).contDiffAt (ho.mem_nhds hx)

private theorem diffAtOn {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} (ho : IsOpen O) {f : X → Y} (hf : ContDiffOn ℝ ∞ f O)
    {x : X} (hx : x ∈ O) : DifferentiableAt ℝ f x :=
  (smoothAtOn ho hf hx).differentiableAt (by simp)

private theorem directionalCommute {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} (ho : IsOpen O) {f : X → Y} (hf : ContDiffOn ℝ ∞ f O)
    {x : X} (hx : x ∈ O) (v w : X) :
    fderiv ℝ (fun t => fderiv ℝ f t w) x v =
      fderiv ℝ (fun t => fderiv ℝ f t v) x w := by
  have h (z : X) :
      fderiv ℝ (fun t => fderiv ℝ f t z) x =
        (ContinuousLinearMap.apply ℝ Y z).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ Y z).hasFDerivAt.comp x
      (diffAtOn ho (hf.fderiv_of_isOpen ho (by simp)) hx).hasFDerivAt).fderiv
  rw [h w, h v]
  exact (smoothAtOn ho hf hx).isSymmSndFDerivAt (by simp) v w

private theorem smoothDirectional {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} (ho : IsOpen O) {f : X → Y} (hf : ContDiffOn ℝ ∞ f O)
    (v : X) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y v) O :=
  (hf.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const

private abbrev dir {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Fin 4) (a : X → Y) (x : X) : Y := fderiv ℝ a x (b i)

private abbrev curv (A : OneForm) (i j : Fin 4) (x : X) : KMat :=
  dir i (A j) x - dir j (A i) x + A i x * A j x - A j x * A i x

private abbrev wedgeDensity (A : OneForm) (x : X) : ℂ := 2 * Matrix.trace
  (curv A 0 1 x * curv A 2 3 x - curv A 0 2 x * curv A 1 3 x +
    curv A 0 3 x * curv A 1 2 x)

private abbrev jacEntry (q : X → X) (k j : Fin 4) (x : X) : ℝ := coord k (dir j q x)

private abbrev pullback (q : X → X) (A : OneForm) (j : Fin 4) (x : X) : KMat :=
  ∑ k : Fin 4, jacEntry q k j x • A k (q x)

private abbrev gauge (g h : X → KMat) (B : OneForm) (i : Fin 4) (x : X) : KMat :=
  g x * B i x * h x - dir i g x * h x

private theorem basis_expansion (v : X) : (∑ i : Fin 4, v i • b i) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, b]
    using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem smooth_entry {O : Set X} {q : X → X} (hO : IsOpen O)
    (hq : ContDiffOn ℝ ∞ q O) (k j : Fin 4) : ContDiffOn ℝ ∞ (jacEntry q k j) O :=
  (coord k).contDiff.comp_contDiffOn (smoothDirectional hO hq (b j))

private theorem smooth_pullback {O V : Set X} {q : X → X} {A : OneForm} (hO : IsOpen O)
    (hmap : MapsTo q O V) (hq : ContDiffOn ℝ ∞ q O)
    (hA : ∀ k, ContDiffOn ℝ ∞ (A k) V) (j : Fin 4) :
    ContDiffOn ℝ ∞ (pullback q A j) O :=
  ContDiffOn.sum (fun k _ => (smooth_entry hO hq k j).smul ((hA k).comp hq hmap))

private theorem entry_mixed {O : Set X} {q : X → X} (hO : IsOpen O)
    (hq : ContDiffOn ℝ ∞ q O) {x : X} (hx : x ∈ O) (k i j : Fin 4) :
    dir i (jacEntry q k j) x = dir j (jacEntry q k i) x := by
  have he (r s : Fin 4) :
      dir r (jacEntry q k s) x = coord k (dir r (fun y => dir s q y) x) :=
    congrArg (fun L : X →L[ℝ] ℝ => L (b r))
      ((coord k).hasFDerivAt.comp x (diffAtOn hO (smoothDirectional hO hq (b s)) hx).hasFDerivAt).fderiv
  rw [he i j, he j i]
  exact congrArg (coord k) (directionalCommute hO hq hx (b i) (b j))

private theorem dir_composition {O V : Set X} {q : X → X} (hO : IsOpen O) (hV : IsOpen V)
    (hmap : MapsTo q O V) (hq : ContDiffOn ℝ ∞ q O) {a : X → KMat}
    (ha : ContDiffOn ℝ ∞ a V) {x : X} (hx : x ∈ O) (i : Fin 4) :
    dir i (fun y => a (q y)) x =
      ∑ l : Fin 4, jacEntry q l i x • dir l a (q x) := by
  have hcomp : HasFDerivAt (fun y => a (q y))
      ((fderiv ℝ a (q x)).comp (fderiv ℝ q x)) x :=
    (diffAtOn hV ha (hmap hx)).hasFDerivAt.comp x (diffAtOn hO hq hx).hasFDerivAt
  calc
    _ = fderiv ℝ a (q x) (dir i q x) :=
      congrArg (fun L : X →L[ℝ] KMat => L (b i)) hcomp.fderiv
    _ = fderiv ℝ a (q x) (∑ l : Fin 4, (dir i q x) l • b l) :=
      congrArg (fun v : X => fderiv ℝ a (q x) v) (basis_expansion (dir i q x)).symm
    _ = _ := by simp only [map_sum, map_smul]; rfl

private theorem dir_pullback {O V : Set X} {q : X → X} {A : OneForm}
    (hO : IsOpen O) (hV : IsOpen V) (hmap : MapsTo q O V)
    (hq : ContDiffOn ℝ ∞ q O) (hA : ∀ k, ContDiffOn ℝ ∞ (A k) V)
    {x : X} (hx : x ∈ O) (i j : Fin 4) :
    dir i (pullback q A j) x =
      ∑ k : Fin 4, (jacEntry q k j x • (∑ l : Fin 4, jacEntry q l i x • dir l (A k) (q x)) +
        dir i (jacEntry q k j) x • A k (q x)) := by
  have hJ (k : Fin 4) := diffAtOn hO (smooth_entry hO hq k j) hx
  have hComp (k : Fin 4) := diffAtOn hO ((hA k).comp hq hmap) hx
  have hsum :
      fderiv ℝ (pullback q A j) x =
      ∑ k : Fin 4, fderiv ℝ (fun y => jacEntry q k j y • A k (q y)) x :=
    fderiv_fun_sum fun k _ => (hJ k).smul (hComp k)
  change fderiv ℝ (pullback q A j) x (b i) = _
  rw [hsum, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    _ = jacEntry q k j x • dir i (fun y => A k (q y)) x +
        dir i (jacEntry q k j) x • A k (q x) :=
      congrArg (fun L : X →L[ℝ] KMat => L (b i)) (fderiv_fun_smul (hJ k) (hComp k))
    _ = _ := by rw [dir_composition hO hV hmap hq (hA k) hx i]

private theorem pullback_product (q : X → X) (A : OneForm) (x : X) (i j : Fin 4) :
    pullback q A i x * pullback q A j x =
      ∑ k : Fin 4, ∑ l : Fin 4, (jacEntry q k i x * jacEntry q l j x) • (A k (q x) * A l (q x)) := by
  simp only [pullback, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [mul_comm (jacEntry q l j x) (jacEntry q k i x)]

private theorem pulled_curvature {O V : Set X} {q : X → X} {A : OneForm}
    (hO : IsOpen O) (hV : IsOpen V) (hmap : MapsTo q O V) (hq : ContDiffOn ℝ ∞ q O)
    (hA : ∀ k, ContDiffOn ℝ ∞ (A k) V) {x : X} (hx : x ∈ O) (i j : Fin 4) :
    curv (pullback q A) i j x =
      ∑ k : Fin 4, ∑ l : Fin 4, (jacEntry q k i x * jacEntry q l j x) • curv A k l (q x) := by
  let u := fun k : Fin 4 => jacEntry q k i x
  let v := fun k : Fin 4 => jacEntry q k j x
  have hrev (w : Fin 4 → Fin 4 → KMat) :
      (∑ k : Fin 4, ∑ l : Fin 4, (v k * u l) • w k l) =
        ∑ k : Fin 4, ∑ l : Fin 4, (u k * v l) • w l k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ =>
      Finset.sum_congr rfl (fun l _ => congrArg (fun c : ℝ => c • w l k) (mul_comm _ _)))
  have hd :
      dir i (pullback q A j) x - dir j (pullback q A i) x =
        (∑ k : Fin 4, ∑ l : Fin 4, (u k * v l) • dir k (A l) (q x)) -
        ∑ k : Fin 4, ∑ l : Fin 4, (u k * v l) • dir l (A k) (q x) := by
    rw [dir_pullback hO hV hmap hq hA hx i j, dir_pullback hO hV hmap hq hA hx j i]
    simp only [Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    have hMix :
        (∑ k : Fin 4, dir i (jacEntry q k j) x • A k (q x)) =
          ∑ k : Fin 4, dir j (jacEntry q k i) x • A k (q x) :=
      Finset.sum_congr rfl fun k _ =>
        congrArg (fun c : ℝ => c • A k (q x)) (entry_mixed hO hq hx k i j)
    rw [hMix, add_sub_add_right_eq_sub]
    exact congrArg (fun P : KMat =>
      P - ∑ k : Fin 4, ∑ l : Fin 4, (u k * v l) • dir l (A k) (q x))
      (hrev (fun k l => dir l (A k) (q x)))
  have hP := pullback_product q A x i j
  have hR := (pullback_product q A x j i).trans (hrev (fun k l => A k (q x) * A l (q x)))
  change dir i (pullback q A j) x - dir j (pullback q A i) x +
    pullback q A i x * pullback q A j x - pullback q A j x * pullback q A i x = _
  rw [hd, hP, hR]
  simp only [curv, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rfl

run_cmd recordBoundary "LITERAL_PULLBACK_CURVATURE_WITH_CANCELLING_MIXED_TERMS"

private theorem curv_skew (A : OneForm) (x : X) (i j : Fin 4) :
    curv A i j x = -curv A j i x := by
  unfold curv
  abel

private def bilinearValue (P : Fin 4 → Fin 4 → KMat) : X →ₗ[ℝ] X →ₗ[ℝ] KMat :=
  ∑ i : Fin 4, (coord i).toLinearMap.smulRight
    (∑ j : Fin 4, (coord j).toLinearMap.smulRight (P i j))

private theorem bilinear_value (P : Fin 4 → Fin 4 → KMat) (v w : X) :
    bilinearValue P v w = ∑ i : Fin 4, ∑ j : Fin 4, (v i * w j) • P i j := by
  simp only [bilinearValue, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rfl

private theorem bilinear_basis (P : Fin 4 → Fin 4 → KMat) (i j : Fin 4) :
    bilinearValue P (b i) (b j) = P i j := by
  have hb (k l : Fin 4) : (b k) l = if l = k then 1 else 0 := by
    simp [b, PiLp.single_apply]
  have hterm (k l : Fin 4) : ((b i) k * (b j) l) • P k l =
      if k = i then (if l = j then P k l else 0) else 0 := by
    rw [hb, hb]
    by_cases hk : k = i <;> by_cases hl : l = j <;> simp [*]
  rw [bilinear_value]
  simp_rw [hterm]
  calc
    _ = ∑ k : Fin 4, if k = i then P k j else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = i <;> simp [hk]
    _ = _ := by simp

private theorem bilinear_skew (P : Fin 4 → Fin 4 → KMat) (hP : ∀ i j, P i j = -P j i)
    (v w : X) : bilinearValue P v w = -bilinearValue P w v := by
  simp only [bilinear_value]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hP i j, smul_neg, mul_comm (v i) (w j)]

private abbrev pairWedge (P : X →ₗ[ℝ] X →ₗ[ℝ] KMat) (v : Fin 4 → X) : ℂ :=
  2 * Matrix.trace
    (P (v 0) (v 1) * P (v 2) (v 3) - P (v 0) (v 2) * P (v 1) (v 3) + P (v 0) (v 3) * P (v 1) (v 2))

private def wedgeMultilinear (P : X →ₗ[ℝ] X →ₗ[ℝ] KMat) :
    MultilinearMap ℝ (fun _ : Fin 4 => X) ℂ := by
  refine MultilinearMap.mk' (pairWedge P) ?_ ?_
  · intro v i u w
    fin_cases i <;>
      simp [pairWedge, Function.update, LinearMap.add_apply, add_mul, mul_add,
        Matrix.trace_add, Matrix.trace_sub] <;> ring
  · intro v i c u
    fin_cases i <;>
      simp [pairWedge, Function.update, LinearMap.smul_apply, Matrix.trace_smul, Complex.real_smul] <;> ring
private theorem wedge_repeated (P : X →ₗ[ℝ] X →ₗ[ℝ] KMat)
    (hP : ∀ v w, P v w = -P w v) (v : Fin 4 → X) (i j : Fin 4)
    (he : v i = v j) (hne : i ≠ j) : pairWedge P v = 0 := by
  have diag (a : X) : P a a = 0 := by
    ext k l
    have h := congrArg (fun M : KMat => M k l) (hP a a)
    change P a a k l = -(P a a k l) at h
    change P a a k l = 0
    linear_combination (1 / 2 : ℂ) * h
  wlog hlt : i < j generalizing i j
  · exact this j i he.symm hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  have hcases : ∀ i j : Fin 4, i < j →
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by decide
  rcases hcases i j hlt with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change v 0 = v 1 at he
    simp [pairWedge, ← he, diag, Matrix.trace_add,
      Matrix.trace_mul_comm (P (v 0) (v 3)) (P (v 0) (v 2))]
  · change v 0 = v 2 at he
    simp [pairWedge, ← he, diag, hP (v 1) (v 0), Matrix.trace_add,
      Matrix.trace_mul_comm (P (v 0) (v 3)) (P (v 0) (v 1))]
  · change v 0 = v 3 at he
    simp [pairWedge, ← he, diag, hP (v 1) (v 0), hP (v 2) (v 0), Matrix.trace_add,
      Matrix.trace_mul_comm (P (v 0) (v 2)) (P (v 0) (v 1))]
  · change v 1 = v 2 at he
    simp [pairWedge, ← he, diag]
  · change v 1 = v 3 at he
    simp [pairWedge, ← he, diag, hP (v 2) (v 1)]
  · change v 2 = v 3 at he
    simp [pairWedge, ← he, diag]

private def wedgeAlternating (P : X →ₗ[ℝ] X →ₗ[ℝ] KMat)
    (hP : ∀ v w, P v w = -P w v) : X [⋀^Fin 4]→ₗ[ℝ] ℂ where
  toMultilinearMap := wedgeMultilinear P
  map_eq_zero_of_eq' := wedge_repeated P hP

private theorem wedge_on_basis_det (F : X [⋀^Fin 4]→ₗ[ℝ] ℂ) (L : X →ₗ[ℝ] X) :
    F (fun i => L (b i)) = (LinearMap.det L : ℝ) • F b := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have he : (e : Fin 4 → X) = b := by
    funext i
    exact EuclideanSpace.basisFun_apply (Fin 4) ℝ i
  let G := e.det.smulRight (F e)
  have hBasis : F e = G e := by
    change F e = e.det e • F e
    rw [Module.Basis.det_self, one_smul]
  have hEq : F = G := by
    apply e.ext_alternating
    intro p hp
    let π := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp)
    change F (e ∘ π) = G (e ∘ π)
    rw [F.map_perm, G.map_perm, hBasis]
  rw [← he]
  calc
    F (fun i => L (e i)) = G (fun i => L (e i)) := congrArg (fun f => f (fun i => L (e i))) hEq
    _ = _ := by
      change e.det (L ∘ e) • F e = _
      rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]

run_cmd recordBoundary "SIX_PAIR_TRACE_IS_AN_ACTUAL_TOP_ALTERNATING_FORM"

private theorem trace_product_conjugate (g h P Q : KMat) (hhg : h * g = 1) :
    Matrix.trace ((g * P * h) * (g * Q * h)) = Matrix.trace (P * Q) := by
  have hn : (g * P * h) * (g * Q * h) = g * (P * Q) * h := by
    calc
      _ = g * P * ((h * g) * Q) * h := by simp only [mul_assoc]
      _ = _ := by rw [hhg, one_mul, mul_assoc g P Q]
  rw [hn, Matrix.trace_mul_comm (g * (P * Q)), ← mul_assoc, hhg, one_mul]

private theorem determinant_wedge {q : X → X} {A B C : OneForm} {g h : X → KMat}
    (x : X) (hhg : h x * g x = 1)
    (hB : ∀ i j : Fin 4, curv B i j x =
      ∑ k : Fin 4, ∑ l : Fin 4, (jacEntry q k i x * jacEntry q l j x) • curv A k l (q x))
    (hC : ∀ i j : Fin 4, curv C i j x = g x * curv B i j x * h x) :
    wedgeDensity C x = ((LinearMap.det (fderiv ℝ q x).toLinearMap : ℝ) : ℂ) * wedgeDensity A (q x) := by
  let P := bilinearValue (fun i j => curv A i j (q x))
  let Ω := wedgeAlternating P (bilinear_skew _ (curv_skew A (q x)))
  let L := (fderiv ℝ q x).toLinearMap
  have hPair (i j : Fin 4) : P (L (b i)) (L (b j)) = curv B i j x :=
    (bilinear_value _ _ _).trans (hB i j).symm
  calc
    _ = wedgeDensity B x := by
      simp only [wedgeDensity, hC, Matrix.trace_add, Matrix.trace_sub, trace_product_conjugate _ _ _ _ hhg]
    _ = Ω (fun i => L (b i)) := by
      change wedgeDensity B x = pairWedge P (fun i => L (b i))
      simp only [wedgeDensity, pairWedge, hPair]
    _ = (LinearMap.det L : ℝ) • Ω b := wedge_on_basis_det Ω L
    _ = _ := by
      change (LinearMap.det L : ℝ) • pairWedge P b = _
      simp only [pairWedge, P, bilinear_basis, wedgeDensity, Complex.real_smul]
      rfl

run_cmd recordBoundary "SIGNED_REAL_DETERMINANT_FOR_THE_SAME_WEDGE"



run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem the_original_curvature_square_pulls_back_by_its_actual_oriented_determinant :
let E4 := EuclideanSpace ℝ (Fin 4);
let K := Matrix (Fin 2) (Fin 2) ℂ;
let OneForm := Fin 4 → E4 → K;
let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
let F := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
  d i (A j) x - d j (A i) x + A i x * A j x - A j x * A i x;
let wedge := fun (A : OneForm) (x : E4) => (2 : ℂ) * Matrix.trace
  (F A 0 1 x * F A 2 3 x - F A 0 2 x * F A 1 3 x + F A 0 3 x * F A 1 2 x);
∀ (O V : Set E4) (q : E4 → E4) (A : OneForm) (g h : E4 → K),
  IsOpen O → IsOpen V → MapsTo q O V → ContDiffOn ℝ ∞ q O →
  (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) V) →
  ContDiffOn ℝ ∞ g O → ContDiffOn ℝ ∞ h O →
  (∀ x ∈ O, g x * h x = 1 ∧ h x * g x = 1) →
  let D := fun (i j : Fin 4) (x : E4) => (fderiv ℝ q x (b j)) i;
  let B : OneForm := fun j x => ∑ i : Fin 4, D i j x • A i (q x);
  let C : OneForm := fun i x => g x * B i x * h x - d i g x * h x;
  (∀ i : Fin 4, ContDiffOn ℝ ∞ (B i) O ∧ ContDiffOn ℝ ∞ (C i) O) ∧
  (∀ x ∈ O, ∀ i j : Fin 4, F B i j x =
    ∑ k : Fin 4, ∑ l : Fin 4, (D k i x * D l j x) • F A k l (q x)) ∧
  (∀ x ∈ O, ∀ i j : Fin 4, F C i j x = g x * F B i j x * h x) ∧
  ∀ x ∈ O, wedge C x =
    ((LinearMap.det (fderiv ℝ q x).toLinearMap : ℝ) : ℂ) * wedge A (q x)
:= by
  intro E4 K Form basis d F wedge O V q A g h hO hV hMap hq hA hg hh hInv D B C
  have hB (i : Fin 4) : ContDiffOn ℝ ∞ (B i) O := smooth_pullback hO hMap hq hA i
  have hGauge :=
    OriginalChernSimonsGaugeTransitionTransgression.the_original_chern_simons_transition_is_maurer_cartan_cubic_plus_exact
      O B g h hO hB hg hh hInv
  have hPull (x : X) (hx : x ∈ O) (i j : Fin 4) :
      curv B i j x = ∑ k : Fin 4, ∑ l : Fin 4, (D k i x * D l j x) • curv A k l (q x) :=
    pulled_curvature hO hV hMap hq hA hx i j
  have hCurv (x : X) (hx : x ∈ O) (i j : Fin 4) :
      curv C i j x = g x * curv B i j x * h x := (hGauge.2.2.1 x hx i j).2
  refine ⟨fun i => ⟨hB i, hGauge.1 i⟩, hPull, hCurv, ?_⟩
  intro x hx
  exact determinant_wedge x (hInv x hx).2 (hPull x hx) (hCurv x hx)

run_cmd recordBoundary "ORIGINAL_CURVATURE_PULLBACK_GAUGE_AND_SIGNED_DETERMINANT_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalCurvatureSquarePullsBackByItsActualOrientedDeterminant
