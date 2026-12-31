import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl
import KnotHolonomy.ProofExecution20261113.OriginalCompactFourDimensionalJetsControlTheirActualProducts

noncomputable section
open MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactFourDimensionalLeibnizJetsHaveTheirActualNorm

universe u v w

open OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl (E4 Ball)

private def orderedDerivative {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (word : List (Fin 4)) (f : E4 → V) : E4 → V :=
  word.foldr (fun i h x => fderiv ℝ h x (S4StereographicMetric.basis i)) f

private def orderedSplits (word : List (Fin 4)) :
    List (List (Fin 4) × List (Fin 4)) :=
  word.foldr (fun i pairs =>
    (pairs.map (fun p => (i :: p.1, p.2))) ++ (pairs.map (fun p => (p.1, i :: p.2)))) [([], [])]

private def orderedNorm {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : ℕ) (f : E4 → V) : ℝ :=
  ∑ k : Fin (m + 1), ∑ a : Fin k.val → Fin 4,
    (eLpNorm (orderedDerivative (List.ofFn a) f) 2 volume).toReal

def ExpectedActualCompactFourDimensionalLeibnizJetsHaveTheirSameNorm : Prop :=
  ∀ (E : Type u) (F : Type v) (G : Type w)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [FiniteDimensional ℝ G],
    ∀ m : ℕ, 3 ≤ m →
      ∃ C : ℝ, 0 < C ∧
        ∀ (B : E →L[ℝ] F →L[ℝ] G) (f : E4 → E) (g : E4 → F),
          ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ball →
          ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ball →
          ∀ word : List (Fin 4), word.length ≤ m →
            let h := fun x => B (f x) (g x)
            orderedDerivative word h = (fun x =>
              ((orderedSplits word).map (fun p =>
                B (orderedDerivative p.1 f x) (orderedDerivative p.2 g x))).sum) ∧
            (eLpNorm (orderedDerivative word h) 2 volume).toReal ≤
              C * ‖B‖ * orderedNorm m f * orderedNorm m g

set_option maxHeartbeats 16000000
open scoped NNReal

open OriginalCompactFourDimensionalJetsControlTheirActualProducts
  (ExpectedActualCompactFourDimensionalJetsControlTheirL4AndUniformValues)

private abbrev delta {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E4 → V) (i : Fin 4) (x : E4) : V :=
  fderiv ℝ f x (S4StereographicMetric.basis i)

private abbrev normP {V : Type u} [NormedAddCommGroup V] (p : ℝ≥0∞) (f : E4 → V) : ℝ :=
  (eLpNorm f p volume).toReal

private theorem order_smooth {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E4 → V} (hf : ContDiff ℝ ∞ f) (word : List (Fin 4)) :
    ContDiff ℝ ∞ (orderedDerivative word f) := by
  induction word with
  | nil => exact hf
  | cons i tail ih =>
    exact (ih.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem order_support {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E4 → V) (word : List (Fin 4)) :
    tsupport (orderedDerivative word f) ⊆ tsupport f := by
  induction word with
  | nil => exact Set.Subset.rfl
  | cons i tail ih =>
    exact (tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i)).trans ih

private theorem split_size (word : List (Fin 4)) :
    (orderedSplits word).length = 2 ^ word.length := by
  induction word with
  | nil => rfl
  | cons i tail ih =>
    change ((orderedSplits tail).map (fun p => (i :: p.1, p.2)) ++
      (orderedSplits tail).map (fun p => (p.1, i :: p.2))).length = _
    rw [List.length_append, List.length_map, List.length_map, ih, List.length_cons, pow_succ]
    omega

private theorem split_lengths {word : List (Fin 4)} {p : List (Fin 4) × List (Fin 4)}
    (hp : p ∈ orderedSplits word) : p.1.length + p.2.length = word.length := by
  induction word generalizing p with
  | nil =>
    have h : p = ([], []) := by simpa [orderedSplits] using hp
    simp [h]
  | cons i tail ih =>
    change p ∈ (orderedSplits tail).map (fun q => (i :: q.1, q.2)) ++
      (orderedSplits tail).map (fun q => (q.1, i :: q.2)) at hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      have hh := ih hq
      simp only [List.length_cons]
      omega
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      have hh := ih hq
      simp only [List.length_cons]
      omega

private theorem smooth_list_sum {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} (f : ι → E4 → V) (hf : ∀ a, ContDiff ℝ ∞ (f a)) (xs : List ι) :
    ContDiff ℝ ∞ (fun x => (xs.map (fun a => f a x)).sum) := by
  induction xs with
  | nil => exact contDiff_const
  | cons a tail ih => simpa only [List.map_cons, List.sum_cons] using (hf a).add ih

private theorem delta_list_sum {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} (f : ι → E4 → V) (hf : ∀ a, ContDiff ℝ ∞ (f a)) (xs : List ι)
    (i : Fin 4) (x : E4) :
    delta (fun y => (xs.map (fun a => f a y)).sum) i x =
      (xs.map (fun a => delta (f a) i x)).sum := by
  induction xs with
  | nil => simp [delta]
  | cons a tail ih =>
    let g : E4 → V := fun y => (tail.map (fun b => f b y)).sum
    have hg : ContDiff ℝ ∞ g := smooth_list_sum f hf tail
    change delta (f a + g) i x = _
    have hD : delta (f a + g) i x = delta (f a) i x + delta g i x := by
      change fderiv ℝ (f a + g) x (S4StereographicMetric.basis i) = _
      rw [fderiv_add ((hf a).differentiable (by simp) x) (hg.differentiable (by simp) x)]
      rfl
    rw [hD]
    simpa only [g, List.map_cons, List.sum_cons] using congrArg (delta (f a) i x + ·) ih

section Product
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem delta_bilinear (B : E →L[ℝ] F →L[ℝ] G) {f : E4 → E} {g : E4 → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 4) (x : E4) :
    delta (fun y => B (f y) (g y)) i x =
      B (delta f i x) (g x) + B (f x) (delta g i x) := by
  have hfc := (hf.differentiable (by simp) x).hasFDerivAt
  have hgc := hg.differentiable (by simp) x
  have hB := B.hasFDerivAt.comp x hfc
  change HasFDerivAt (fun y => B (f y)) (B.comp (fderiv ℝ f x)) x at hB
  change fderiv ℝ (fun y => B (f y) (g y)) x (S4StereographicMetric.basis i) = _
  rw [fderiv_clm_apply hB.differentiableAt hgc, hB.fderiv]
  exact add_comm _ _

private theorem exact_ordered_leibniz (B : E →L[ℝ] F →L[ℝ] G) {f : E4 → E} {g : E4 → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (word : List (Fin 4)) :
    orderedDerivative word (fun y => B (f y) (g y)) =
      fun x => ((orderedSplits word).map (fun p =>
        B (orderedDerivative p.1 f x) (orderedDerivative p.2 g x))).sum := by
  induction word with
  | nil => simp [orderedDerivative, orderedSplits]
  | cons i tail ih =>
    let term := fun (p : List (Fin 4) × List (Fin 4)) x =>
      B (orderedDerivative p.1 f x) (orderedDerivative p.2 g x)
    have hterm (p : List (Fin 4) × List (Fin 4)) : ContDiff ℝ ∞ (term p) :=
      (B.contDiff.comp (order_smooth hf p.1)).clm_apply (order_smooth hg p.2)
    funext x
    change delta (orderedDerivative tail (fun y => B (f y) (g y))) i x = _
    rw [ih, delta_list_sum term hterm]
    simp only [orderedSplits, List.foldr_cons, List.map_append, List.sum_append, List.map_map]
    change ((orderedSplits tail).map (fun p => delta (term p) i x)).sum =
      (((orderedSplits tail).map (fun p => B (delta (orderedDerivative p.1 f) i x)
        (orderedDerivative p.2 g x))).sum +
      ((orderedSplits tail).map (fun p => B (orderedDerivative p.1 f x)
        (delta (orderedDerivative p.2 g) i x))).sum)
    rw [← List.sum_map_add]
    congr 1
    exact List.map_congr_left (fun p _ => delta_bilinear B (order_smooth hf p.1)
      (order_smooth hg p.2) i x)

private theorem bilin_memLp (B : E →L[ℝ] F →L[ℝ] G) {f : E4 → E} {g : E4 → F}
    (hf : Continuous f) (hg : Continuous g) (hc : HasCompactSupport f) :
    MemLp (fun x => B (f x) (g x)) 2 volume := by
  refine ((B.continuous.comp hf).clm_apply hg).memLp_of_hasCompactSupport ?_
  exact hc.mono (fun x hx hf0 => hx (by simp [hf0]))

private theorem pointwise_to_norm₂ {V : Type u} {W : Type v}
    [NormedAddCommGroup V] [NormedAddCommGroup W] {f : E4 → V} {g : E4 → W}
    (hf : AEStronglyMeasurable f volume) (hg : MemLp g 2 volume)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C * ‖g x‖) :
    normP 2 f ≤ C * normP 2 g := by
  have hNorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf (Filter.Eventually.of_forall h) 2
  have hFinite : ENNReal.ofReal C * eLpNorm g 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using
    ENNReal.toReal_mono hFinite hNorm

private theorem bilin_l4 (B : E →L[ℝ] F →L[ℝ] G) {f : E4 → E} {g : E4 → F}
    (hf : MemLp f 4 volume) (hg : MemLp g 4 volume) :
    normP 2 (fun x => B (f x) (g x)) ≤ ‖B‖ * normP 4 f * normP 4 g := by
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨by
    change (((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹) = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
    norm_cast
    norm_num⟩
  have hCont : Continuous (Function.uncurry (fun x y => B x y)) :=
    (B.continuous.comp continuous_fst).clm_apply continuous_snd
  have hNorm := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
    (p := 4) (q := 4) (r := 2) (fun x y => B x y) ‖B‖₊
    hCont hf.aestronglyMeasurable hg.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => B.le_opNorm₂ (f x) (g x)))
  have hFin : (‖B‖₊ : ℝ≥0∞) * eLpNorm f 4 volume * eLpNorm g 4 volume ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hf.eLpNorm_ne_top) hg.eLpNorm_ne_top
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm] using ENNReal.toReal_mono hFin hNorm

end Product

private theorem norm₂_add {V : Type u} [NormedAddCommGroup V]
    {f g : E4 → V} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    normP 2 (f + g) ≤ normP 2 f + normP 2 g := by
  have hFin : eLpNorm f 2 volume + eLpNorm g 2 volume ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩
  simpa only [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] using
    ENNReal.toReal_mono hFin (eLpNorm_add_le (μ := (volume : Measure E4))
      (f := f) (g := g) (by norm_num : (1 : ℝ≥0∞) ≤ 2))

private theorem norm₂_list_bound {V : Type u} [NormedAddCommGroup V] {ι : Type*}
    (f : ι → E4 → V) (xs : List ι) (C : ℝ)
    (hf : ∀ a ∈ xs, MemLp (f a) 2 volume) (hc : ∀ a ∈ xs, normP 2 (f a) ≤ C) :
    MemLp (fun x => (xs.map (fun a => f a x)).sum) 2 volume ∧
      normP 2 (fun x => (xs.map (fun a => f a x)).sum) ≤ (xs.length : ℝ) * C := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul]
    change MemLp (0 : E4 → V) 2 volume ∧ normP 2 (0 : E4 → V) ≤ 0
    simp [normP]
  | cons a tail ih =>
    have ha := hf a (by simp)
    have hac := hc a (by simp)
    obtain ⟨ht, htc⟩ := ih (fun b hb => hf b (by simp [hb])) (fun b hb => hc b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨ha.add ht, (norm₂_add ha ht).trans ?_⟩
    calc normP 2 (f a) + normP 2 (fun x => (tail.map (fun b => f b x)).sum) ≤
        C + (tail.length : ℝ) * C := add_le_add hac htc
      _ = ((tail.length + 1 : ℕ) : ℝ) * C := by push_cast; ring

private theorem order_le_norm {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : ℕ) (f : E4 → V) (word : List (Fin 4)) (hm : word.length ≤ m) :
    normP 2 (orderedDerivative word f) ≤ orderedNorm m f := by
  classical
  let k : Fin (m + 1) := ⟨word.length, Nat.lt_succ_of_le hm⟩
  let a : Fin k.val → Fin 4 := word.get
  have hword : List.ofFn a = word := List.ofFn_get word
  have hInner :
      normP 2 (orderedDerivative (List.ofFn a) f) ≤
        ∑ b : Fin k.val → Fin 4, normP 2 (orderedDerivative (List.ofFn b) f) :=
    Finset.single_le_sum (f := fun b => normP 2 (orderedDerivative (List.ofFn b) f))
      (fun b _ => ENNReal.toReal_nonneg) (Finset.mem_univ a)
  have hOuter :
      (∑ b : Fin k.val → Fin 4, normP 2 (orderedDerivative (List.ofFn b) f)) ≤ orderedNorm m f :=
    Finset.single_le_sum (f := fun n : Fin (m + 1) =>
      ∑ b : Fin n.val → Fin 4, normP 2 (orderedDerivative (List.ofFn b) f))
      (fun n _ => Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg))
      (Finset.mem_univ k)
  rw [← hword]
  exact hInner.trans hOuter

private theorem word_embeddings {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : ℝ) (hC : 0 ≤ C)
    (bound : ∀ (f : E4 → V), ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ball →
      normP 4 f ≤ C * (∑ i : Fin 4, normP 2 (delta f i)) ∧
      ∀ x, ‖f x‖ ≤ C *
        ( (∑ i : Fin 4, ∑ j : Fin 4, normP 2 (delta (delta f i) j)) +
          (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, normP 2 (delta (delta (delta f i) j) k)))) 
    {f : E4 → V} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ball)
    (m : ℕ) (word : List (Fin 4)) :
    (word.length + 1 ≤ m → normP 4 (orderedDerivative word f) ≤ 4 * C * orderedNorm m f) ∧
    (word.length + 3 ≤ m → ∀ x, ‖orderedDerivative word f x‖ ≤ 80 * C * orderedNorm m f) := by
  classical
  let d := orderedDerivative word f
  let N := orderedNorm m f
  have hds := order_support f word
  have hdc : HasCompactSupport d := hc.of_isClosed_subset (isClosed_tsupport d) hds
  have h := bound d (order_smooth hf word) hdc (hds.trans hs)
  constructor
  · intro hm
    have hSum : (∑ i : Fin 4, normP 2 (delta d i)) ≤ 4 * N := by
      calc
        _ ≤ ∑ _i : Fin 4, N := Finset.sum_le_sum fun i _ => order_le_norm m f (i :: word) (by
          simp only [List.length_cons]; omega)
        _ = _ := by simp [nsmul_eq_mul]
    exact h.1.trans ((mul_le_mul_of_nonneg_left hSum hC).trans_eq (by ring))
  · intro hm x
    have hSum₂ : (∑ i : Fin 4, ∑ j : Fin 4, normP 2 (delta (delta d i) j)) ≤ 16 * N := by
      calc
        _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, N := Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => order_le_norm m f (j :: i :: word) (by
            simp only [List.length_cons]; omega)
        _ = _ := by simp [nsmul_eq_mul]; ring
    have hSum₃ : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        normP 2 (delta (delta (delta d i) j) k)) ≤ 64 * N := by
      calc
        _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, ∑ _k : Fin 4, N := Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
            order_le_norm m f (k :: j :: i :: word) (by simp only [List.length_cons]; omega)
        _ = _ := by simp [nsmul_eq_mul]; ring
    exact (h.2 x).trans ((mul_le_mul_of_nonneg_left (add_le_add hSum₂ hSum₃) hC).trans_eq
      (by ring))

private theorem compact_leibniz_norm
    (embedE : ExpectedActualCompactFourDimensionalJetsControlTheirL4AndUniformValues.{u})
    (embedF : ExpectedActualCompactFourDimensionalJetsControlTheirL4AndUniformValues.{v}) :
    ExpectedActualCompactFourDimensionalLeibnizJetsHaveTheirSameNorm.{u,v,w} := by
  classical
  intro E F G _ _ _ _ _ _ _ _ _ _ _ _ m hm
  obtain ⟨CE, hCE, eBound⟩ := embedE E
  obtain ⟨CF, hCF, fBound⟩ := embedF F
  let M : ℝ := 80 * CE + 80 * CF + (4 * CE) * (4 * CF)
  have hM : 0 < M := by dsimp [M]; positivity
  have hME : 80 * CE ≤ M := by dsimp [M]; nlinarith
  have hMF : 80 * CF ≤ M := by dsimp [M]; nlinarith
  have hM₄ : (4 * CE) * (4 * CF) ≤ M := by dsimp [M]; linarith
  refine ⟨(2 : ℝ) ^ m * M, by positivity, ?_⟩
  intro B f g hf hfc hfs hg hgc hgs word hw
  let nf : ℝ := orderedNorm m f
  let ng : ℝ := orderedNorm m g
  have hnf : 0 ≤ nf := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hng : 0 ≤ ng := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hBn : 0 ≤ ‖B‖ := B.opNorm_nonneg
  let term := fun (p : List (Fin 4) × List (Fin 4)) x =>
    B (orderedDerivative p.1 f x) (orderedDerivative p.2 g x)
  have hfc' (s : List (Fin 4)) : HasCompactSupport (orderedDerivative s f) :=
    hfc.of_isClosed_subset (isClosed_tsupport _) (order_support f s)
  have hgc' (s : List (Fin 4)) : HasCompactSupport (orderedDerivative s g) :=
    hgc.of_isClosed_subset (isClosed_tsupport _) (order_support g s)
  have hMem (p : List (Fin 4) × List (Fin 4)) : MemLp (term p) 2 volume :=
    bilin_memLp B (order_smooth hf p.1).continuous (order_smooth hg p.2).continuous (hfc' p.1)
  let Cterm : ℝ := M * ‖B‖ * nf * ng
  have hCterm : 0 ≤ Cterm := by dsimp [Cterm]; positivity
  have hTerm (p : List (Fin 4) × List (Fin 4)) (hp : p ∈ orderedSplits word) :
      normP 2 (term p) ≤ Cterm := by
    have hlen := split_lengths hp
    have hL : p.1.length ≤ m := by omega
    have hR : p.2.length ≤ m := by omega
    let Fp := orderedDerivative p.1 f
    let Gp := orderedDerivative p.2 g
    have hFE := word_embeddings CE hCE.le eBound hf hfc hfs m p.1
    have hGE := word_embeddings CF hCF.le fBound hg hgc hgs m p.2
    have hSizeF : normP 2 Fp ≤ nf := order_le_norm m f p.1 hL
    have hSizeG : normP 2 Gp ≤ ng := order_le_norm m g p.2 hR
    by_cases hleft : p.1.length + 3 ≤ m
    · have hA : 0 ≤ 80 * CE * nf := by positivity
      have hEst : normP 2 (term p) ≤ (‖B‖ * (80 * CE * nf)) * normP 2 Gp :=
        pointwise_to_norm₂ (hMem p).aestronglyMeasurable
          ((order_smooth hg p.2).continuous.memLp_of_hasCompactSupport (hgc' p.2))
          (mul_nonneg hBn hA) (fun x =>
            (B.le_opNorm₂ (Fp x) (Gp x)).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hFE.2 hleft x) hBn) (norm_nonneg _)))
      calc
        _ ≤ (‖B‖ * (80 * CE * nf)) * ng :=
          hEst.trans (mul_le_mul_of_nonneg_left hSizeG (mul_nonneg hBn hA))
        _ = (80 * CE) * ‖B‖ * nf * ng := by ring
        _ ≤ Cterm := by dsimp [Cterm]; gcongr
    by_cases hright : p.2.length + 3 ≤ m
    · have hA : 0 ≤ 80 * CF * ng := by positivity
      have hEst : normP 2 (term p) ≤ (‖B‖ * (80 * CF * ng)) * normP 2 Fp :=
        pointwise_to_norm₂ (hMem p).aestronglyMeasurable
          ((order_smooth hf p.1).continuous.memLp_of_hasCompactSupport (hfc' p.1))
          (mul_nonneg hBn hA) (fun x => by
            calc ‖term p x‖ ≤ ‖B‖ * ‖Fp x‖ * ‖Gp x‖ := B.le_opNorm₂ _ _
              _ = (‖B‖ * ‖Gp x‖) * ‖Fp x‖ := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hGE.2 hright x) hBn) (norm_nonneg _))
      calc
        _ ≤ (‖B‖ * (80 * CF * ng)) * nf :=
          hEst.trans (mul_le_mul_of_nonneg_left hSizeF (mul_nonneg hBn hA))
        _ = (80 * CF) * ‖B‖ * nf * ng := by ring
        _ ≤ Cterm := by dsimp [Cterm]; gcongr
    have hF₄ : normP 4 Fp ≤ 4 * CE * nf := hFE.1 (by omega)
    have hG₄ : normP 4 Gp ≤ 4 * CF * ng := hGE.1 (by omega)
    calc
      _ ≤ ‖B‖ * normP 4 Fp * normP 4 Gp :=
        bilin_l4 B ((order_smooth hf p.1).continuous.memLp_of_hasCompactSupport (hfc' p.1))
          ((order_smooth hg p.2).continuous.memLp_of_hasCompactSupport (hgc' p.2))
      _ ≤ ‖B‖ * (4 * CE * nf) * (4 * CF * ng) := by gcongr
      _ = ((4 * CE) * (4 * CF)) * ‖B‖ * nf * ng := by ring
      _ ≤ Cterm := by dsimp [Cterm]; gcongr
  have hExact := exact_ordered_leibniz B hf hg word
  refine ⟨hExact, ?_⟩
  rw [hExact]
  have hCount : ((orderedSplits word).length : ℝ) ≤ (2 : ℝ) ^ m := by
    rw [split_size, Nat.cast_pow]
    exact pow_le_pow_right₀ (by norm_num) hw
  calc
    _ ≤ ((orderedSplits word).length : ℝ) * Cterm :=
      (norm₂_list_bound term (orderedSplits word) Cterm (fun p _ => hMem p) hTerm).2
    _ ≤ (2 : ℝ) ^ m * Cterm := mul_le_mul_of_nonneg_right hCount hCterm
    _ = ((2 : ℝ) ^ m * M) * ‖B‖ * orderedNorm m f * orderedNorm m g := by
      dsimp [Cterm, nf, ng]
      ring
theorem the_actual_compact_four_dimensional_leibniz_jets_have_their_same_norm :
    ExpectedActualCompactFourDimensionalLeibnizJetsHaveTheirSameNorm.{u,v,w} :=
  compact_leibniz_norm KnotHolonomy.ProofExecution20261113.OriginalCompactFourDimensionalJetsControlTheirActualProducts.the_actual_compact_four_dimensional_jets_control_their_l4_and_uniform_values.{u}
    KnotHolonomy.ProofExecution20261113.OriginalCompactFourDimensionalJetsControlTheirActualProducts.the_actual_compact_four_dimensional_jets_control_their_l4_and_uniform_values.{v}

end KnotHolonomy.ProofExecution20261113.OriginalCompactFourDimensionalLeibnizJetsHaveTheirActualNorm
