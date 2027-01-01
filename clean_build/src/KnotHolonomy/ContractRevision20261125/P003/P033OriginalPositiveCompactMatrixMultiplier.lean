import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06OrderedReadback
import KnotHolonomy.ContractRevision20261125.P003.P033OriginalWeakJetCompactSchwartz
import KnotHolonomy.ContractRevision20261125.P003.P033OriginalRealCoordinateFourierForward
import KnotHolonomy.ContractRevision20261125.P003.P033OriginalRealCoordinateFourierReverse

/-! Exact E12 ordered finite weak chart multiplier, on the original real coordinate E10 space. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 45000
open Function Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators ContDiff InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeCompactTestStages NativeMollifiers
open KnotHolonomy.ContractRevision20261125.P003.P033OriginalWeakJetCompactSchwartz
open KnotHolonomy.ContractRevision20261125.P003.P033OriginalRealCoordinateFourierForward
open KnotHolonomy.ContractRevision20261125.P003.P033OriginalRealCoordinateFourierReverse

namespace KnotHolonomy.ContractRevision20261125.P003.P033OriginalPositiveCompactMatrixMultiplier

private abbrev E := NativeE

#check "E12_ORIGINAL_MATRIX_M00_IMPORTS"

abbrev orderedMatrixWord {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : E d → Y) {n : ℕ} (a : Fin n → Fin d) (x : E d) : Y :=
  iteratedFDeriv ℝ n f x (reverseBasisTuple d n a)

section Calculus
variable {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem ord_zero (f : E d → Y) (a : Fin 0 → Fin d) :
    orderedMatrixWord f a = f := by
  funext x
  exact iteratedFDeriv_zero_apply _

private theorem ord_diff {q : ℕ} (f : E d → Y) (hf : ContDiff ℝ (q : ℕ∞) f)
    {n : ℕ} (hn : n < q) (a : Fin n → Fin d) (x : E d) :
    DifferentiableAt ℝ (orderedMatrixWord f a) x :=
  (NativeFiniteJets.orderedEvaluation (V := Y) (reverseBasisTuple d n a)).differentiableAt.comp x
    ((hf.differentiable_iteratedFDeriv (m := n) (by exact_mod_cast hn)) x)

private theorem ord_cont {q : ℕ} (f : E d → Y) (hf : ContDiff ℝ (q : ℕ∞) f)
    {n : ℕ} (hn : n ≤ q) (a : Fin n → Fin d) : Continuous (orderedMatrixWord f a) :=
  (NativeFiniteJets.orderedEvaluation (V := Y) (reverseBasisTuple d n a)).continuous.comp
    (hf.continuous_iteratedFDeriv (m := n) (by exact_mod_cast hn))

private abbrev eb {d : ℕ} (j : Fin d) : E d := EuclideanSpace.basisFun (Fin d) ℝ j

private theorem ord_snoc {q : ℕ} (f : E d → Y) (hf : ContDiff ℝ (q : ℕ∞) f)
    {n : ℕ} (hn : n < q) (a : Fin n → Fin d) (j : Fin d) (x : E d) :
    fderiv ℝ (orderedMatrixWord f a) x (eb j) = orderedMatrixWord f (Fin.snoc a j) x := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
    (hf.differentiable_iteratedFDeriv (m := n) (by exact_mod_cast hn)) x
  unfold orderedMatrixWord
  rw [NativeFiniteJets.fderiv_orderedEvaluation _ x _ hd, reverseBasisTuple_snoc,
    iteratedFDeriv_succ_apply_left] <;> rfl

private theorem ord_germ_eq {q : ℕ} (f g : E d → Y)
    (hf : ContDiff ℝ (q : ℕ∞) f) (hg : ContDiff ℝ (q : ℕ∞) g)
    {U : Set (E d)} (ho : IsOpen U) (hfU : Set.EqOn f g U)
    {n : ℕ} (hn : n ≤ q) (a : Fin n → Fin d) :
    Set.EqOn (orderedMatrixWord f a) (orderedMatrixWord g a) U := by
  induction n with
  | zero => simpa only [ord_zero] using hfU
  | succ n ih =>
    have hnq : n < q := Nat.lt_of_succ_le hn
    let b := Fin.init a
    let j := a (Fin.last n)
    have ha : Fin.snoc b j = a := Fin.snoc_init_self a
    rw [← ha]
    intro x hx
    have he : orderedMatrixWord f b =ᶠ[𝓝 x] orderedMatrixWord g b :=
      Filter.mem_of_superset (ho.mem_nhds hx) (fun y hy => ih hnq.le b hy)
    rw [← ord_snoc f hf hnq b j, ← ord_snoc g hg hnq b j, he.fderiv_eq]

private theorem ord_support_in {q : ℕ} (f : E d → Y) (hf : ContDiff ℝ (q : ℕ∞) f)
    (P : Set (E d)) (hP : IsClosed P) (hPf : tsupport f ⊆ P)
    {n : ℕ} (hnq : n ≤ q) (a : Fin n → Fin d) : tsupport (orderedMatrixWord f a) ⊆ P := by
  apply closure_minimal _ hP
  intro x hx
  by_contra hn
  have he : Set.EqOn f (fun _ => (0 : Y)) Pᶜ := by
    intro z hz
    by_contra hne
    exact hz (hPf (subset_tsupport f hne))
  have hz := ord_germ_eq f (fun _ => (0 : Y)) hf contDiff_const hP.isOpen_compl he hnq a hn
  have hD0 : orderedMatrixWord (fun _ : E d => (0 : Y)) a x = 0 := by
    change iteratedFDeriv ℝ n (fun _ : E d => (0 : Y)) x _ = 0
    rw [iteratedFDeriv_fun_zero]
    rfl
  exact hx (hz.trans hD0)

end Calculus

/-- Ordered subwords of the same input word; the generated list retains all subset
multiplicities even for repeated coordinate directions. -/
structure OrderedMatrixSplit (d n : ℕ) where
  l : ℕ
  r : ℕ
  total : l + r = n
  left : Fin l → Fin d
  right : Fin r → Fin d

private def forkA {d n : ℕ} (s : OrderedMatrixSplit d n) (j : Fin d) :
    OrderedMatrixSplit d (n+1) :=
  ⟨s.l+1, s.r, by have hs := s.total; omega, Fin.snoc s.left j, s.right⟩

private def forkJ {d n : ℕ} (s : OrderedMatrixSplit d n) (j : Fin d) :
    OrderedMatrixSplit d (n+1) :=
  ⟨s.l, s.r+1, by have hs := s.total; omega, s.left, Fin.snoc s.right j⟩

def originalOrderedMatrixSplits {d : ℕ} : (n : ℕ) → (Fin n → Fin d) →
    List (OrderedMatrixSplit d n)
  | 0, a => [⟨0, 0, rfl, a, a⟩]
  | n+1, a =>
    let j := a (Fin.last n)
    (originalOrderedMatrixSplits n (Fin.init a)).flatMap (fun s => [forkA s j, forkJ s j])

def originalMatrixLeftSlot {d m : ℕ} (a : JetIndex d m) (s : OrderedMatrixSplit d a.1.val) :
    JetIndex d m :=
  ⟨⟨s.l, by have hs := s.total; have ha := a.1.isLt; omega⟩, s.left⟩

def originalMatrixRightSlot {d m : ℕ} (a : JetIndex d m) (s : OrderedMatrixSplit d a.1.val) :
    JetIndex d m :=
  ⟨⟨s.r, by have hs := s.total; have ha := a.1.isLt; omega⟩, s.right⟩

def originalMatrixSplitCount (d m : ℕ) : ℕ :=
  ∑ a : JetIndex d m, (originalOrderedMatrixSplits a.1.val a.2).length

def originalMatrixWeakProductRow {d r t m : ℕ}
    (A : E d → (E r →L[ℝ] E t)) (J : WeakJetData d r m) (a : JetIndex d m)
    (x : E d) : E t :=
  ((originalOrderedMatrixSplits a.1.val a.2).map (fun s =>
    (orderedMatrixWord A s.left x) (J.slot (originalMatrixRightSlot a s) x))).sum

section SmoothProduct
variable {d r t : ℕ}

private def smoothTerm (A : E d → (E r →L[ℝ] E t)) (f : E d → E r)
    {n : ℕ} (s : OrderedMatrixSplit d n) (x : E d) : E t :=
  orderedMatrixWord A s.left x (orderedMatrixWord f s.right x)

private theorem smoothTerm_diff {q : ℕ} (A : E d → (E r →L[ℝ] E t)) (f : E d → E r)
    (hA : ContDiff ℝ (q : ℕ∞) A) (hf : ContDiff ℝ (q : ℕ∞) f)
    {n : ℕ} (hnq : n < q) (s : OrderedMatrixSplit d n)
    (x : E d) : DifferentiableAt ℝ (smoothTerm A f s) x := by
  have hL : s.l < q := by have h := s.total; omega
  have hR : s.r < q := by have h := s.total; omega
  exact ((ord_diff A hA hL s.left x).hasFDerivAt.clm_apply
    (ord_diff f hf hR s.right x).hasFDerivAt).differentiableAt

private theorem smoothTerm_step {q : ℕ} (A : E d → (E r →L[ℝ] E t)) (f : E d → E r)
    (hA : ContDiff ℝ (q : ℕ∞) A) (hf : ContDiff ℝ (q : ℕ∞) f)
    {n : ℕ} (hnq : n < q) (s : OrderedMatrixSplit d n) (x : E d) (j : Fin d) :
    fderiv ℝ (smoothTerm A f s) x (eb j) =
      smoothTerm A f (forkA s j) x + smoothTerm A f (forkJ s j) x := by
  have hL : s.l < q := by have h := s.total; omega
  have hR : s.r < q := by have h := s.total; omega
  unfold smoothTerm
  rw [((ord_diff A hA hL s.left x).hasFDerivAt.clm_apply
    (ord_diff f hf hR s.right x).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ord_snoc A hA hL, ord_snoc f hf hR, forkA, forkJ]
  abel

private theorem smoothSum_deriv {q : ℕ} (A : E d → (E r →L[ℝ] E t)) (f : E d → E r)
    (hA : ContDiff ℝ (q : ℕ∞) A) (hf : ContDiff ℝ (q : ℕ∞) f)
    {n : ℕ} (hnq : n < q) (l : List (OrderedMatrixSplit d n)) (x : E d) :
    HasFDerivAt (fun y => (l.map (fun s => smoothTerm A f s y)).sum)
      ((l.map (fun s => fderiv ℝ (smoothTerm A f s) x)).sum) x := by
  induction l with
  | nil => simpa using (hasFDerivAt_const (𝕜 := ℝ) (x := x) (c := (0 : E t)))
  | cons s l ih => exact (smoothTerm_diff A f hA hf hnq s x).hasFDerivAt.add ih

private theorem smoothSum_step {q : ℕ} (A : E d → (E r →L[ℝ] E t)) (f : E d → E r)
    (hA : ContDiff ℝ (q : ℕ∞) A) (hf : ContDiff ℝ (q : ℕ∞) f)
    {n : ℕ} (hnq : n < q) (l : List (OrderedMatrixSplit d n)) (x : E d) (j : Fin d) :
    fderiv ℝ (fun y => (l.map (fun s => smoothTerm A f s y)).sum) x (eb j) =
      ((l.flatMap (fun s => [forkA s j, forkJ s j])).map
        (fun s => smoothTerm A f s x)).sum := by
  rw [(smoothSum_deriv A f hA hf hnq l x).fderiv]
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_nil, List.sum_nil, add_zero, ContinuousLinearMap.add_apply]
    rw [smoothTerm_step A f hA hf hnq s x j, ih]

private theorem smooth_ordered_leibniz {q : ℕ} (A : E d → (E r →L[ℝ] E t)) (f : E d → E r)
    (hA : ContDiff ℝ (q : ℕ∞) A) (hf : ContDiff ℝ (q : ℕ∞) f)
    {n : ℕ} (hn : n ≤ q) (a : Fin n → Fin d) :
    orderedMatrixWord (fun x => A x (f x)) a =
      fun x => ((originalOrderedMatrixSplits n a).map (fun s => smoothTerm A f s x)).sum := by
  induction n with
  | zero =>
    funext x
    simp only [originalOrderedMatrixSplits, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, smoothTerm]
    rw [ord_zero (fun y : E d => A y (f y)) a, ord_zero A a, ord_zero f a]
  | succ n ih =>
    have hnq : n < q := Nat.lt_of_succ_le hn
    let b := Fin.init a
    let j := a (Fin.last n)
    have hb : Fin.snoc b j = a := Fin.snoc_init_self a
    funext x
    calc
      orderedMatrixWord (fun y => A y (f y)) a x =
          orderedMatrixWord (fun y => A y (f y)) (Fin.snoc b j) x :=
        congrArg (fun w => orderedMatrixWord (fun y => A y (f y)) w x) hb.symm
      _ = fderiv ℝ (orderedMatrixWord (fun y => A y (f y)) b) x (eb j) :=
        (ord_snoc _ (hA.clm_apply hf) hnq b j x).symm
      _ = ((originalOrderedMatrixSplits (n+1) a).map (fun s => smoothTerm A f s x)).sum := by
        rw [ih hnq.le b, smoothSum_step A f hA hf hnq]
        rfl

end SmoothProduct

#check "E12_ORIGINAL_MATRIX_M01_ORDERED_OPERATOR_PRODUCT"

section LpMatrix
variable {d r t : ℕ}

private theorem matrix_memLp (B : E d → (E r →L[ℝ] E t)) (hB : Continuous B)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖B x‖ ≤ C) (u : ChartL2 d r) :
    MemLp (fun x => B x (u x)) 2 (volume : Measure (E d)) := by
  have hu := Lp.memLp u
  have hp : AEStronglyMeasurable (fun x : E d => (B x,u x)) (volume : Measure (E d)) := by
    first
    | exact hB.aestronglyMeasurable.prodMk hu.aestronglyMeasurable
    | exact hB.aestronglyMeasurable.prod_mk hu.aestronglyMeasurable
  have hEval : Continuous (fun v : (E r →L[ℝ] E t) × E r => v.1 v.2) :=
    continuous_fst.clm_apply continuous_snd
  have hme : AEStronglyMeasurable (fun x => B x (u x)) (volume : Measure (E d)) :=
    hEval.comp_aestronglyMeasurable hp
  have hmaj : MemLp (fun x : E d => C * ‖u x‖) 2 (volume : Measure (E d)) :=
    hu.norm.const_smul C
  refine hmaj.of_le hme (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hC (norm_nonneg _))]
  exact ((B x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _))

private def matrixRawLp (B : E d → (E r →L[ℝ] E t)) (hB : Continuous B)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, ‖B x‖ ≤ C) (u : ChartL2 d r) : ChartL2 d t :=
  (matrix_memLp B hB C hC hb u).toLp (fun x => B x (u x))

private theorem matrixRawLp_eval (B : E d → (E r →L[ℝ] E t)) (hB : Continuous B)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, ‖B x‖ ≤ C) (u : ChartL2 d r) :
    (fun x : E d => matrixRawLp B hB C hC hb u x) =ᵐ[volume]
      (fun x => B x (u x)) :=
  (matrix_memLp B hB C hC hb u).coeFn_toLp

private def matrixLinear (B : E d → (E r →L[ℝ] E t)) (hB : Continuous B)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, ‖B x‖ ≤ C) : ChartL2 d r →ₗ[ℝ] ChartL2 d t where
  toFun := matrixRawLp B hB C hC hb
  map_add' u v := by
    let F := matrixRawLp B hB C hC hb
    change F (u+v) = F u + F v
    apply Lp.ext
    filter_upwards [matrixRawLp_eval B hB C hC hb (u+v), matrixRawLp_eval B hB C hC hb u,
      matrixRawLp_eval B hB C hC hb v, Lp.coeFn_add u v, Lp.coeFn_add (F u) (F v)]
      with x huv hu hv hi ho
    change F (u+v) x = (F u + F v) x
    rw [huv,ho]
    change B x ((u+v) x) = F u x + F v x
    change (u+v) x = u x + v x at hi
    rw [hi,map_add,hu,hv]
  map_smul' c u := by
    let F := matrixRawLp B hB C hC hb
    change F (c • u) = c • F u
    apply Lp.ext
    filter_upwards [matrixRawLp_eval B hB C hC hb (c • u), matrixRawLp_eval B hB C hC hb u,
      Lp.coeFn_smul c u, Lp.coeFn_smul c (F u)] with x hcu hu hi ho
    change F (c • u) x = (c • F u) x
    rw [hcu,ho]
    change B x ((c • u) x) = c • F u x
    change (c • u) x = c • u x at hi
    rw [hi,map_smul,hu]

private theorem matrixLp_le (B : E d → (E r →L[ℝ] E t)) (hB : Continuous B)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, ‖B x‖ ≤ C) (u : ChartL2 d r) :
    ‖matrixRawLp B hB C hC hb u‖ ≤ C * ‖u‖ := by
  have hh : ∀ᵐ x ∂(volume : Measure (E d)),
      ‖matrixRawLp B hB C hC hb u x‖ ≤ C * ‖u x‖ := by
    filter_upwards [matrixRawLp_eval B hB C hC hb u] with x hx
    change matrixRawLp B hB C hC hb u x = B x (u x) at hx
    rw [hx]
    exact ((B x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
  first
  | exact Lp.norm_le_mul_norm_of_ae_le_mul hh
  | exact Lp.norm_le_mul_norm_of_ae_le_mul hC hh

private def matrixLp (B : E d → (E r →L[ℝ] E t)) (hB : Continuous B)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, ‖B x‖ ≤ C) : ChartL2 d r →L[ℝ] ChartL2 d t :=
  (matrixLinear B hB C hC hb).mkContinuous C (matrixLp_le B hB C hC hb)

private theorem matrixLp_eval (B : E d → (E r →L[ℝ] E t)) (hB : Continuous B)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, ‖B x‖ ≤ C) (u : ChartL2 d r) :
    (fun x : E d => matrixLp B hB C hC hb u x) =ᵐ[volume]
      (fun x => B x (u x)) :=
  matrixRawLp_eval B hB C hC hb u

private theorem sumLp_eval {I : Type*} (l : List I)
    (f : I → ChartL2 d t) (g : I → E d → E t)
    (hf : ∀ b, (fun x : E d => f b x) =ᵐ[volume] g b) :
    (fun x : E d => (l.map f).sum x) =ᵐ[volume]
      (fun x => (l.map (fun b => g b x)).sum) := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    filter_upwards [Lp.coeFn_zero (E t) 2 (volume : Measure (E d))] with x hx
    change (0 : ChartL2 d t) x = (0 : E t) at hx
    exact hx
  | cons b l ih =>
    simp only [List.map_cons,List.sum_cons]
    filter_upwards [Lp.coeFn_add (f b) (l.map f).sum,hf b,ih] with x hsum hb hl
    exact hsum.trans (congrArg₂ (· + ·) hb hl)

private theorem sumLp_tendsto {I : Type*} (l : List I)
    (f : ℕ → I → ChartL2 d t) (g : I → ChartL2 d t)
    (hf : ∀ b, Tendsto (fun N => f N b) atTop (𝓝 (g b))) :
    Tendsto (fun N => (l.map (f N)).sum) atTop (𝓝 (l.map g).sum) := by
  induction l with
  | nil => simpa only [List.map_nil,List.sum_nil] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ChartL2 d t)) atTop (𝓝 0))
  | cons b l ih =>
    simpa only [List.map_cons,List.sum_cons] using (hf b).add ih

private theorem sumLp_le {I : Type*} (l : List I) (f : I → ChartL2 d t)
    (C : ℝ) (hc : ∀ b, ‖f b‖ ≤ C) : ‖(l.map f).sum‖ ≤ (l.length : ℝ) * C := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons,List.sum_cons]
    calc
      ‖f b + (l.map f).sum‖ ≤ ‖f b‖ + ‖(l.map f).sum‖ := norm_add_le _ _
      _ ≤ C + (l.length : ℝ) * C := add_le_add (hc b) ih
      _ = ((b :: l).length : ℝ) * C := by simp only [List.length_cons,Nat.cast_succ]; ring

end LpMatrix

#check "E12_ORIGINAL_MATRIX_M02_SAME_REAL_L2_BOUNDED_MULTIPLIERS"

private theorem exists_finite_coefficient_bound {d r t m : ℕ}
    (A : E d → (E r →L[ℝ] E t)) (hA : ContDiff ℝ (m : ℕ∞) A)
    (P : Set (E d)) (hP : IsCompact P) (hAsupp : tsupport A ⊆ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : JetIndex d m) (x : E d), ‖orderedMatrixWord A a.2 x‖ ≤ C := by
  classical
  have hb (a : JetIndex d m) : ∃ c : ℝ, 0 ≤ c ∧
      ∀ x, ‖orderedMatrixWord A a.2 x‖ ≤ c := by
    have ha : a.1.val ≤ m := Nat.le_of_lt_succ a.1.isLt
    obtain ⟨b,hb⟩ := hP.exists_bound_of_continuousOn (ord_cont A hA ha a.2).continuousOn
    refine ⟨max b 0,le_max_right _ _,?_⟩
    intro x
    by_cases hx : x ∈ P
    · exact (hb x hx).trans (le_max_left _ _)
    · have hzero : orderedMatrixWord A a.2 x = 0 := by
        by_contra hn
        exact hx (ord_support_in A hA P hP.isClosed hAsupp ha a.2
          (subset_tsupport (orderedMatrixWord A a.2) hn))
      rw [hzero,norm_zero]
      exact le_max_right _ _
  choose C hC using hb
  refine ⟨∑ a, C a, Finset.sum_nonneg (fun a _ => (hC a).1),?_⟩
  intro a x
  exact ((hC a).2 x).trans
    (Finset.single_le_sum (fun b _ => (hC b).1) (Finset.mem_univ a))

private theorem pair_readback_of_ae {d r : ℕ} (v : ChartL2 d r) (f : E d → E r)
    (h : (fun x : E d => v x) =ᵐ[volume] f) (φ : compactTests d r) :
    weakTestPair d r v φ = ∫ x : E d, inner ℝ (f x) (φ.val x) := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  change inner ℝ (v x) (φ.val x) = inner ℝ (f x) (φ.val x)
  rw [hx]

private theorem finite_ordered_compact_ibp {d t m : ℕ}
    (f : E d → E t) (hf : ContDiff ℝ (m : ℕ∞) f) (n : Fin m)
    (a : Fin n.val → Fin d) (j : Fin d) (φ : compactTests d t) :
    (∫ x : E d, inner ℝ (orderedMatrixWord f (Fin.snoc a j) x) (φ.val x)) =
      -(∫ x : E d, inner ℝ (orderedMatrixWord f a x)
        ((directionalCompactTest d t (eb j) φ).val x)) := by
  let v : E d := eb j
  let g := orderedMatrixWord f a
  have hg : Continuous g := ord_cont f hf n.isLt.le a
  have hstep : (fun x : E d => fderiv ℝ g x v) = orderedMatrixWord f (Fin.snoc a j) :=
    funext (ord_snoc f hf n.isLt a j)
  have hd : Continuous (fun x => fderiv ℝ g x v) := by
    rw [hstep]
    exact ord_cont f hf (Nat.succ_le_of_lt n.isLt) (Fin.snoc a j)
  have hi1 := continuous_compact_inner_integrable d t _ hd φ
  have hi2 := continuous_compact_inner_integrable d t g hg (directionalCompactTest d t v φ)
  have hi0 := continuous_compact_inner_integrable d t g hg φ
  have hb := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (f := g) (g := φ.val) (v := v) hi1 hi2 hi0
    (fun x _ => ord_diff f hf n.isLt a x)
    (fun x _ => φ.property.1.differentiable (by simp) x)
  change (∫ x : E d, inner ℝ (g x) (fderiv ℝ φ.val x v)) =
    -(∫ x : E d, inner ℝ (fderiv ℝ g x v) (φ.val x)) at hb
  change (∫ x : E d, inner ℝ (orderedMatrixWord f (Fin.snoc a j) x) (φ.val x)) =
    -(∫ x : E d, inner ℝ (g x) (fderiv ℝ φ.val x v))
  rw [← hstep]
  linarith

private theorem assemble_weak_of_strong_ordered_smooth {d t m : ℕ}
    (f : ℕ → E d → E t) (hf : ∀ N, ContDiff ℝ (m : ℕ∞) (f N))
    (U : ℕ → JetIndex d m → ChartL2 d t) (V : JetIndex d m → ChartL2 d t)
    (he : ∀ N (a : JetIndex d m), (fun x : E d => U N a x) =ᵐ[volume] orderedMatrixWord (f N) a.2)
    (hstrong : ∀ a, Tendsto (fun N => U N a) atTop (𝓝 (V a))) :
    ∃ K : WeakJetData d t m, K.slot = V := by
  refine ⟨{slot := V, weak_step := ?_},rfl⟩
  intro n a j φ
  let b : JetIndex d m := ⟨⟨n.val,n.isLt.trans (Nat.lt_succ_self m)⟩,a⟩
  let c : JetIndex d m := ⟨⟨n.val+1,Nat.succ_lt_succ n.isLt⟩,Fin.snoc a j⟩
  let ψ := directionalCompactTest d t (eb j) φ
  change weakTestPair d t (V c) φ = -weakTestPair d t (V b) ψ
  have hpair (η : compactTests d t) : Continuous (fun v : ChartL2 d t => weakTestPair d t v η) := by
    simp only [weakTestPair_eq_inner]
    exact continuous_id.inner continuous_const
  have hU (N : ℕ) : weakTestPair d t (U N c) φ = -weakTestPair d t (U N b) ψ := by
    rw [pair_readback_of_ae (U N c) _ (he N c), pair_readback_of_ae (U N b) _ (he N b)]
    change (∫ x : E d, inner ℝ (orderedMatrixWord (f N) (Fin.snoc a j) x) (φ.val x)) =
      -(∫ x : E d, inner ℝ (orderedMatrixWord (f N) a x) (ψ.val x))
    exact finite_ordered_compact_ibp (f N) (hf N) n a j φ
  have hL : Tendsto (fun N => weakTestPair d t (U N c) φ) atTop
      (𝓝 (weakTestPair d t (V c) φ)) :=
    (hpair φ).continuousAt.tendsto.comp (hstrong c)
  have hR : Tendsto (fun N => -weakTestPair d t (U N b) ψ) atTop
      (𝓝 (-weakTestPair d t (V b) ψ)) :=
    ((hpair ψ).continuousAt.tendsto.comp (hstrong b)).neg
  exact tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall fun N => (hU N).symm))

private theorem energy_of_common_rows {d r t m : ℕ}
    (J : WeakJetData d r m) (V : JetIndex d m → ChartL2 d t)
    (M : ℝ) (hM : 0 ≤ M)
    (hrow : ∀ a, ‖V a‖ ≤ ((originalOrderedMatrixSplits a.1.val a.2).length : ℝ) *
      (M * Real.sqrt (∑ b : JetIndex d m, ‖J.slot b‖ ^ 2))) :
    (∑ a : JetIndex d m, ‖V a‖^2) ≤
      ((Fintype.card (JetIndex d m) : ℝ) * (((originalMatrixSplitCount d m : ℕ) : ℝ) * M)^2) *
        (∑ a : JetIndex d m, ‖J.slot a‖^2) := by
  classical
  let S : ℝ := ∑ b : JetIndex d m, ‖J.slot b‖ ^ 2
  let C : ℝ := ((originalMatrixSplitCount d m : ℕ) : ℝ) * M
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) hM
  have ha (a : JetIndex d m) : ‖V a‖ ≤ C * Real.sqrt S := by
    let len (b : JetIndex d m) : ℕ := (originalOrderedMatrixSplits b.1.val b.2).length
    have hlen : len a ≤ originalMatrixSplitCount d m := by
      change len a ≤ ∑ b : JetIndex d m, len b
      exact Finset.single_le_sum (fun b _ => Nat.zero_le (len b)) (Finset.mem_univ a)
    have hl : ((originalOrderedMatrixSplits a.1.val a.2).length : ℝ) ≤
        ((originalMatrixSplitCount d m : ℕ) : ℝ) := by exact_mod_cast hlen
    calc
      ‖V a‖ ≤ _ := hrow a
      _ ≤ ((originalMatrixSplitCount d m : ℕ) : ℝ) * (M * Real.sqrt S) :=
        mul_le_mul_of_nonneg_right hl (mul_nonneg hM (Real.sqrt_nonneg S))
      _ = _ := (mul_assoc _ _ _).symm
  have ha2 (a : JetIndex d m) : ‖V a‖^2 ≤ (C * Real.sqrt S)^2 := by
    rw [pow_two,pow_two]
    exact mul_le_mul (ha a) (ha a) (norm_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg S))
  change (∑ a : JetIndex d m, ‖V a‖^2) ≤ _ * C^2 * S
  calc
    _ ≤ ∑ _a : JetIndex d m, (C * Real.sqrt S)^2 :=
      Finset.sum_le_sum (fun a _ => ha2 a)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, Real.sq_sqrt hS]
      ring

#check "E12_ORIGINAL_MATRIX_M03_EXACT_SIGNED_JET_LIMIT_AND_FINITE_ENERGY"

theorem originalCompactMatrixMultiplier_orderedWeakJet
    (d r t m : ℕ) (P : Set (NativeE d)) (hP : IsCompact P)
    (A : NativeE d → (NativeE r →L[ℝ] NativeE t)) (hA : ContDiff ℝ (m : ℕ∞) A)
    (hAsupp : tsupport A ⊆ P) (J : WeakJetData d r m) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ (a : JetIndex d m) (x : NativeE d), ‖orderedMatrixWord A a.2 x‖ ≤ M) ∧
      ∃ K : WeakJetData d t m,
        (∀ a : JetIndex d m, (fun x : NativeE d => K.slot a x) =ᵐ[volume]
          originalMatrixWeakProductRow A J a) ∧
        (fun x : NativeE d => K.slot (zeroJetIndex d m) x) =ᵐ[volume]
          (fun x => A x (J.slot (zeroJetIndex d m) x)) ∧
        (∑ a : JetIndex d m, ‖K.slot a‖^2) ≤
          ((Fintype.card (JetIndex d m) : ℝ) * (((originalMatrixSplitCount d m : ℕ) : ℝ) * M)^2) *
            (∑ a : JetIndex d m, ‖J.slot a‖^2) ∧
        (∀ K' : WeakJetData d t m, K'.slot (zeroJetIndex d m) = K.slot (zeroJetIndex d m) → K' = K) := by
  classical
  obtain ⟨M,hM,hBound⟩ := exists_finite_coefficient_bound (m := m) A hA P hP hAsupp
  let B (a : JetIndex d m) : E d → (E r →L[ℝ] E t) := orderedMatrixWord A a.2
  have hBc (a : JetIndex d m) : Continuous (B a) :=
    ord_cont A hA (Nat.le_of_lt_succ a.1.isLt) a.2
  let L (a : JetIndex d m) : ChartL2 d r →L[ℝ] ChartL2 d t :=
    matrixLp (B a) (hBc a) M hM (hBound a)
  let I (a : JetIndex d m) := originalOrderedMatrixSplits a.1.val a.2
  let W (T : JetIndex d m → ChartL2 d r) (a : JetIndex d m) : ChartL2 d t :=
    ((I a).map (fun s => L (originalMatrixLeftSlot a s) (T (originalMatrixRightSlot a s)))).sum
  let V := W J.slot
  have hEval (u : ChartL2 d r) (a : JetIndex d m) :
      (fun x : E d => L a u x) =ᵐ[volume] fun x => B a x (u x) :=
    matrixLp_eval (B a) (hBc a) M hM (hBound a) u
  have hV (a : JetIndex d m) :
      (fun x : E d => V a x) =ᵐ[volume] originalMatrixWeakProductRow A J a := by
    change (fun x : E d => W J.slot a x) =ᵐ[volume] _
    exact sumLp_eval (I a) _ _ (fun s => hEval (J.slot (originalMatrixRightSlot a s)) (originalMatrixLeftSlot a s))
  obtain ⟨g,hgLp,_hgComp,hgStrong,_hgSum⟩ :=
    originalWeakJetData_exists_compactSchwartz_approx d r m J
  let G (N : ℕ) (a : JetIndex d m) : ChartL2 d r :=
    (hgLp N a).toLp (orderedMatrixWord (fun x : E d => g N x) a.2)
  have hGae (N : ℕ) (a : JetIndex d m) :
      (fun x : E d => G N a x) =ᵐ[volume] orderedMatrixWord (fun x : E d => g N x) a.2 :=
    (hgLp N a).coeFn_toLp
  have hG (a : JetIndex d m) : Tendsto (fun N => G N a) atTop (𝓝 (J.slot a)) := hgStrong a
  let f (N : ℕ) (x : E d) : E t := A x (g N x)
  have hg (N : ℕ) : ContDiff ℝ (m : ℕ∞) (fun x : E d => g N x) :=
    (g N).smooth (m : ℕ∞)
  have hf (N : ℕ) : ContDiff ℝ (m : ℕ∞) (f N) := hA.clm_apply (hg N)
  let U (N : ℕ) (a : JetIndex d m) : ChartL2 d t := W (G N) a
  have hU (N : ℕ) (a : JetIndex d m) :
      (fun x : E d => U N a x) =ᵐ[volume] orderedMatrixWord (f N) a.2 := by
    rw [show f N = (fun x : E d => A x (g N x)) from rfl,
      smooth_ordered_leibniz A _ hA (hg N) (Nat.le_of_lt_succ a.1.isLt) a.2]
    change (fun x : E d => W (G N) a x) =ᵐ[volume] _
    apply sumLp_eval (I a)
    intro s
    have h := hEval (G N (originalMatrixRightSlot a s)) (originalMatrixLeftSlot a s)
    filter_upwards [h,hGae N (originalMatrixRightSlot a s)] with x hx hy
    change L (originalMatrixLeftSlot a s) (G N (originalMatrixRightSlot a s)) x =
      B (originalMatrixLeftSlot a s) x (G N (originalMatrixRightSlot a s) x) at hx
    change G N (originalMatrixRightSlot a s) x = orderedMatrixWord (fun y : E d => g N y) s.right x at hy
    rw [hx,hy] <;> rfl
  have hUlim (a : JetIndex d m) : Tendsto (fun N => U N a) atTop (𝓝 (V a)) := by
    apply sumLp_tendsto (I a)
    intro s
    exact ((L (originalMatrixLeftSlot a s)).continuous.continuousAt.tendsto).comp
      (hG (originalMatrixRightSlot a s))
  obtain ⟨K,hK⟩ := assemble_weak_of_strong_ordered_smooth f hf U V hU hUlim
  have hread (a : JetIndex d m) :
      (fun x : E d => K.slot a x) =ᵐ[volume] originalMatrixWeakProductRow A J a := by
    rw [hK]
    exact hV a
  have hzero : (fun x : E d => K.slot (zeroJetIndex d m) x) =ᵐ[volume]
      (fun x => A x (J.slot (zeroJetIndex d m) x)) := by
    refine (hread (zeroJetIndex d m)).trans (Eventually.of_forall fun x => ?_)
    simp only [originalMatrixWeakProductRow, zeroJetIndex, originalOrderedMatrixSplits, List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,add_zero, originalMatrixRightSlot]
    rw [ord_zero A (Fin.elim0 : Fin 0 → Fin d)]
  let S : ℝ := ∑ b : JetIndex d m, ‖J.slot b‖ ^ 2
  have hslot (b : JetIndex d m) : ‖J.slot b‖ ≤ Real.sqrt S := by
    have hterm : ‖J.slot b‖ ^ 2 ≤ S := by
      change ‖J.slot b‖ ^ 2 ≤ ∑ a : JetIndex d m, ‖J.slot a‖ ^ 2
      exact Finset.single_le_sum (fun (a : JetIndex d m) _ => sq_nonneg ‖J.slot a‖) (Finset.mem_univ b)
    calc
      ‖J.slot b‖ = Real.sqrt (‖J.slot b‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hterm
  have hRow (a : JetIndex d m) : ‖V a‖ ≤ ((I a).length : ℝ) * (M * Real.sqrt S) := by
    apply sumLp_le (I a)
    intro s
    have hterm := matrixLp_le (B (originalMatrixLeftSlot a s))
      (hBc (originalMatrixLeftSlot a s)) M hM (hBound (originalMatrixLeftSlot a s))
      (J.slot (originalMatrixRightSlot a s))
    exact hterm.trans (mul_le_mul_of_nonneg_left (hslot (originalMatrixRightSlot a s)) hM)
  have hEnergy := energy_of_common_rows J V M hM hRow
  have hForward := originalWeakJetData_realCoordinateFourier_forward d t m K
  obtain ⟨hW,_⟩ := hForward
  have hReverse :=
    originalWeakJetData_realCoordinateFourier_reverse d t m (K.slot (zeroJetIndex d m))
  obtain ⟨_hP,Krev,_hK0,_hcoord,hUniq,_hFourier⟩ := hReverse hW
  have hKK : K = Krev := hUniq K rfl
  refine ⟨M,hM,hBound,K,hread,hzero,?_,?_⟩
  · rw [hK]
    exact hEnergy
  · exact fun K' hK' => (hUniq K' hK').trans hKK.symm

#check "E12_ORIGINAL_MATRIX_M04_ACTUAL_MATRIX_WEAK_FOURIER_ENDPOINT"
set_option pp.universes true in
#check originalCompactMatrixMultiplier_orderedWeakJet
#print axioms originalCompactMatrixMultiplier_orderedWeakJet

end KnotHolonomy.ContractRevision20261125.P003.P033OriginalPositiveCompactMatrixMultiplier
