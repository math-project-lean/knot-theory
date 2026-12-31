import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicBodyCutoffHasItsActualRightCompactGraphDefect
import KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicFiniteFourierCoresApproximateEveryActualOrderedJet

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualPeriodicBodyHighGraphHasBothCompactCutoffCommutators

elab "body% " key:str : term => do
  let root := Lean.Name.num `_private.KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str "OriginalASDBodyChartParametrix"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

elab "higher% " key:str : term => do
  let root := Lean.Name.num `_private.KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str "OriginalASDPhysicalAdjointAndHigherBodyGraph"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

elab "right% " key:str : term => do
  let root := Lean.Name.num `_private.KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicBodyCutoffHasItsActualRightCompactGraphDefect 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str "OriginalASDPeriodicBodyCutoffHasItsActualRightCompactGraphDefect"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)


elab "fourier% " key:str : term => do
  let root := Lean.Name.num `_private.KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicFiniteFourierCoresApproximateEveryActualOrderedJet 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDPeriodicFiniteFourierCoresApproximateEveryActualOrderedJet"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)


local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev FibreIndex := Fin 3 × Fin 4
private abbrev C := EuclideanSpace ℝ FibreIndex
private abbrev M := C →L[ℝ] C
private abbrev T := UnitAddTorus (Fin 4)
private abbrev ν := (volume : Measure T)
private abbrev H := Lp C 2 ν
private abbrev W (r : ℕ) := Σ k : Fin (r + 1), Fin k.val → Fin 4
private abbrev G (r : ℕ) := PiLp 2 (fun _ : W r => H)
private abbrev S (r : ℕ) : Submodule ℝ (G r) := (higher% "wordGraph") r
private abbrev S1 := (body% "graph1")
private abbrev read (r : ℕ) : S r →L[ℝ] H := (higher% "wordRead") r
private abbrev first := (higher% "wordFirst")
private abbrev readFirst := (body% "read0")
private abbrev firstD := (body% "graphDerivative")
private abbrev down := (higher% "wordDown")
private abbrev wordD := (higher% "wordDerivative")
private abbrev empty := (higher% "emptyWord")
private abbrev prepend := (higher% "prependWord")
private abbrev box : Set E := (body% "openBox")
private abbrev xread : T → E := (body% "physicalRead")
private abbrev Periodic {F : Type*} (a : E → F) :=
  ∀ (n : Fin 4 → ℤ) x, a (x + (body% "lattice") n) = a x
private abbrev dir (j : Fin 4) : E := EuclideanSpace.single j 1
private abbrev diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (j : Fin 4) : E → F :=
  fun x => fderiv ℝ f x (dir j)
private abbrev mul0 (a : E → M) (ha : Continuous a) : H →L[ℝ] H :=
  (body% "coefficientMultiplier") a ha
private abbrev mulFirst (a : E → M) (ha : ContDiff ℝ ∞ a) (hp : Periodic a) :
    S1 →L[ℝ] S1 := (body% "graphMultiplier") a ha hp

private instance completeS (r : ℕ) : CompleteSpace (S r) :=
  (higher% "wordGraph_complete") r

private theorem liftMultiplier (r : ℕ) (a : E → M) (ha : ContDiff ℝ ∞ a)
    (hp : Periodic a) :
    ∃ L : S r →L[ℝ] S r, (read r).comp L = (mul0 a ha.continuous).comp (read r) :=
  (higher% "continuous_unique_lift") (read r) ((higher% "wordRead_injective") r)
    ((mul0 a ha.continuous).comp (read r)) ((higher% "word_multiplier_lift") r a ha hp)

private def mulGraph (r : ℕ) (a : E → M) (ha : ContDiff ℝ ∞ a) (hp : Periodic a) :
    S r →L[ℝ] S r := Classical.choose (liftMultiplier r a ha hp)

private theorem mul_read (r : ℕ) (a : E → M) (ha : ContDiff ℝ ∞ a)
    (hp : Periodic a) (u : S r) :
    read r (mulGraph r a ha hp u) = mul0 a ha.continuous (read r u) :=
  DFunLike.congr_fun (Classical.choose_spec (liftMultiplier r a ha hp)) u

private theorem first_mul (r : ℕ) (a : E → M) (ha : ContDiff ℝ ∞ a)
    (hp : Periodic a) (u : S (r + 1)) :
    first r (mulGraph (r + 1) a ha hp u) = mulFirst a ha hp (first r u) := by
  apply (body% "read0_injective")
  change read (r + 1) (mulGraph (r + 1) a ha hp u) =
    readFirst (mulFirst a ha hp (first r u))
  rw [mul_read]
  exact ((body% "graphMultiplier_values") a ha hp (first r u)).1.symm

private theorem wordD_mul (r : ℕ) (a : E → M) (ha : ContDiff ℝ ∞ a)
    (hp : Periodic a) (u : S (r + 1)) (j : Fin 4) :
    wordD r j (mulGraph (r + 1) a ha hp u) =
      mulGraph r a ha hp (wordD r j u) +
        mulGraph r (diff a j) ((body% "derivative_smooth") a ha j)
          ((body% "derivative_periodic") a ha hp j) (down r u) := by
  apply (higher% "wordRead_injective") r
  rw [map_add, mul_read, mul_read]
  change firstD j (first r (mulGraph (r + 1) a ha hp u)) = _
  rw [first_mul]
  exact ((body% "graphMultiplier_values") a ha hp (first r u)).2 j

private theorem empty_of_length_zero {r : ℕ} (a : W r) (ha : a.1.val = 0) :
    a = empty r := by
  rcases a with ⟨⟨n, hn⟩, f⟩
  change n = 0 at ha
  subst n
  congr 1
  funext i
  exact Fin.elim0 i

private theorem prepend_tail {r : ℕ} (a : W (r + 1)) (ha : a.1.val ≠ 0) :
    prepend r ((higher% "headWord") r a ha) ((higher% "tailWord") r a ha) = a := by
  rcases a with ⟨⟨n, hn⟩, f⟩
  cases n with
  | zero => exact (ha rfl).elim
  | succ n =>
    change (⟨⟨n + 1, _⟩, Fin.cases (f 0) (fun j : Fin n => f j.succ)⟩ : W (r + 1)) =
      ⟨⟨n + 1, hn⟩, f⟩
    congr 1
    funext j
    exact Fin.cases (by rfl) (fun _ => by rfl) j

private theorem multiplier_support (K : Set E) :
    ∀ (r : ℕ) (a : E → M) (ha : ContDiff ℝ ∞ a) (hp : Periodic a)
      (_hz : ∀ z : T, xread z ∉ K → a (xread z) = 0)
      (_hder : ∀ (w : List (Fin 4)) (z : T), xread z ∉ K →
        w.foldr (fun i f => diff f i) a (xread z) = 0)
      (u : S r) (w : W r), ∀ᵐ z : T ∂ν, xread z ∉ K →
        WithLp.ofLp (mulGraph r a ha hp u : G r) w z = 0 := by
  intro r
  induction r with
  | zero =>
    intro a ha hp hz _ u w
    have hw : w = empty 0 := empty_of_length_zero w (by omega)
    rw [hw]
    change ∀ᵐ z : T ∂ν, xread z ∉ K → read 0 (mulGraph 0 a ha hp u) z = 0
    rw [mul_read]
    filter_upwards [(body% "coefficientMultiplier_value") a ha.continuous (read 0 u)]
      with z h hzK
    rw [h, hz z hzK, zero_apply]
  | succ r ih =>
    intro a ha hp hz hd u w
    by_cases hw : w.1.val = 0
    · rw [empty_of_length_zero w hw]
      change ∀ᵐ z : T ∂ν, xread z ∉ K → read (r + 1) (mulGraph (r + 1) a ha hp u) z = 0
      rw [mul_read]
      filter_upwards [(body% "coefficientMultiplier_value") a ha.continuous (read (r + 1) u)]
        with z h hzK
      rw [h, hz z hzK, zero_apply]
    · let j := (higher% "headWord") r w hw
      let q := (higher% "tailWord") r w hw
      rw [← prepend_tail w hw]
      change ∀ᵐ z : T ∂ν, xread z ∉ K →
        WithLp.ofLp (wordD r j (mulGraph (r + 1) a ha hp u) : G r) q z = 0
      rw [wordD_mul]
      let v := mulGraph r a ha hp (wordD r j u)
      let b := diff a j
      let hb : ContDiff ℝ ∞ b := (body% "derivative_smooth") a ha j
      let hpb : Periodic b := (body% "derivative_periodic") a ha hp j
      let v' := mulGraph r b hb hpb (down r u)
      have hdb (l : List (Fin 4)) (z : T) (hzK : xread z ∉ K) :
          l.foldr (fun i f => diff f i) b (xread z) = 0 := by
        simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil] using hd (l ++ [j]) z hzK
      change ∀ᵐ z : T ∂ν, xread z ∉ K →
        (WithLp.ofLp (v : G r) q + WithLp.ofLp (v' : G r) q) z = 0
      filter_upwards [ih a ha hp hz hd (wordD r j u) q,
        ih b hb hpb (hdb []) hdb (down r u) q,
        Lp.coeFn_add (WithLp.ofLp (v : G r) q) (WithLp.ofLp (v' : G r) q)]
        with z h₁ h₂ hadd hzK
      rw [hadd]
      change WithLp.ofLp (v : G r) q z + WithLp.ofLp (v' : G r) q z = 0
      exact (congrArg₂ (· + ·) (h₁ hzK) (h₂ hzK)).trans (add_zero _)

private theorem iter_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : List (Fin 4)) (f : E → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (w.foldr (fun j g => diff g j) f) := by
  induction w with
  | nil => exact hf
  | cons j w ih => exact (body% "derivative_smooth") _ ih j

private theorem iter_support {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : List (Fin 4)) (f : E → F) :
    tsupport (w.foldr (fun j g => diff g j) f) ⊆ tsupport f := by
  induction w with
  | nil => exact Subset.rfl
  | cons j w ih => exact (tsupport_fderiv_apply_subset ℝ (dir j)).trans ih

private theorem iter_periodize {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : List (Fin 4)) (f : E → F) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    w.foldr (fun j g => diff g j) ((body% "periodize") f) =
      (body% "periodize") (w.foldr (fun j g => diff g j) f) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    simp only [List.foldr_cons, ih]
    funext x
    exact (body% "periodize_derivative") _ (iter_smooth w f hf)
      (hc.of_isClosed_subset (isClosed_tsupport _) (iter_support w f)) x j

private abbrev physLp (f : E → C) (hf : Continuous f) : H :=
  (body% "physicalLp") f hf

private theorem smooth_word_coeff (f : E → C) (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    (i : FibreIndex) (k : Fin 4 → ℤ) :
    ∀ (n : ℕ) (a : Fin n → Fin 4),
      let g := (List.ofFn a).foldr (fun j g => diff g j) f
      (higher% "bodyFc") i k (physLp g (iter_smooth (List.ofFn a) f hf).continuous) =
        (∏ j : Fin n, Complex.I * (k (a j) : ℂ)) *
          (higher% "bodyFc") i k (physLp f hf.continuous) := by
  intro n
  induction n with
  | zero =>
    intro a
    simp only [List.ofFn_zero, List.foldr_nil, Fin.prod_univ_zero, one_mul]
  | succ n ih =>
    intro a
    let b : Fin n → Fin 4 := fun j => a j.succ
    let g := (List.ofFn b).foldr (fun j g => diff g j) f
    have hg : ContDiff ℝ ∞ g := iter_smooth (List.ofFn b) f hf
    have hgp : Periodic g := by
      have h : ∀ w : List (Fin 4), Periodic (w.foldr (fun j g => diff g j) f) := by
        intro w
        induction w with
        | nil => exact hp
        | cons j w ih =>
          exact (body% "derivative_periodic") _ (iter_smooth w f hf) ih j
      exact h (List.ofFn b)
    dsimp only
    simp only [List.ofFn_succ, List.foldr_cons, Fin.prod_univ_succ]
    change (higher% "bodyFc") i k (physLp (diff g (a 0)) _) =
      (Complex.I * (k (a 0) : ℂ) * ∏ j : Fin n, Complex.I * (k (b j) : ℂ)) *
        (higher% "bodyFc") i k (physLp f hf.continuous)
    have hd := (body% "physical_vector_jet1") g hg hgp i (a 0) k
    change (higher% "bodyFc") i k (physLp (diff g (a 0)) _) =
      (Complex.I * (k (a 0) : ℂ)) * (higher% "bodyFc") i k (physLp g hg.continuous) at hd
    rw [hd, ih b]
    simp only [mul_assoc]

private def smoothGraph (r : ℕ) (f : E → C) (hf : ContDiff ℝ ∞ f) (hp : Periodic f) :
    S r := by
  let slots : G r := WithLp.toLp 2 (fun a : W r =>
    physLp ((List.ofFn a.2).foldr (fun j g => diff g j) f)
      (iter_smooth (List.ofFn a.2) f hf).continuous)
  refine ⟨slots, ((higher% "wordGraph_mem") r slots).mpr ?_⟩
  intro a i k
  have hzero : WithLp.ofLp slots (empty r) = physLp f hf.continuous := rfl
  rw [hzero]
  exact smooth_word_coeff f hf hp i k a.1.val a.2

private theorem compactCore (r : ℕ) (f : E → C) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ box) :
    ∃ u : S r, ∀ a : W r,
      (fun z : T => WithLp.ofLp (u : G r) a z) =ᵐ[ν]
        fun z => (List.ofFn a.2).foldr (fun j g => diff g j) f (xread z) := by
  let fp := (body% "periodize") f
  have hfp : ContDiff ℝ ∞ fp := (body% "periodize_contDiff") hf hc
  let u := smoothGraph r fp hfp ((body% "periodize_periodic") f)
  refine ⟨u, ?_⟩
  intro a
  let l := List.ofFn a.2
  let g := l.foldr (fun j g => diff g j) f
  have hv := (body% "physicalLp_value") (l.foldr (fun j g => diff g j) fp)
    (iter_smooth l fp hfp).continuous
  filter_upwards [hv] with z hz
  change physLp (l.foldr (fun j g => diff g j) fp) (iter_smooth l fp hfp).continuous z = g (xread z)
  refine hz.trans ?_
  change l.foldr (fun j g => diff g j) ((body% "periodize") f) (xread z) = _
  rw [iter_periodize l f hf hc]
  exact (body% "periodize_closedBox") ((subset_tsupport g).trans ((iter_support l f).trans hs))
    ((body% "physicalRead_in_closed") z)

private theorem cutoff_data (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hs : tsupport χ ⊆ box) :
    ∃ (a : E → M) (_ha : ContDiff ℝ ∞ a) (_hp : Periodic a),
      (∀ z : T, a (xread z) = (right% "scalarEnd") (χ (xread z))) ∧
      (∀ z : T, ∀ j : Fin 4, diff a j (xread z) = (right% "scalarEnd") (diff χ j (xread z))) ∧
      ∀ (l : List (Fin 4)) (z : T), xread z ∉ tsupport χ →
        l.foldr (fun j g => diff g j) a (xread z) = 0 := by
  let b := (right% "scalarEnd") ∘ χ
  have hb : ContDiff ℝ ∞ b := (right% "scalarEnd").contDiff.comp hχ
  have hbs : tsupport b ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    apply subset_tsupport χ
    intro h
    apply hx
    change (right% "scalarEnd") (χ x) = 0
    rw [h, map_zero]
  have hbc : HasCompactSupport b := hcχ.of_isClosed_subset (isClosed_tsupport _) hbs
  let a := (body% "periodize") b
  have ha : ContDiff ℝ ∞ a := (body% "periodize_contDiff") hb hbc
  have hp : Periodic a := (body% "periodize_periodic") b
  have heq (l : List (Fin 4)) (z : T) :
      l.foldr (fun j g => diff g j) a (xread z) =
        l.foldr (fun j g => diff g j) b (xread z) := by
    rw [show a = (body% "periodize") b by rfl, iter_periodize l b hb hbc]
    exact (body% "periodize_closedBox")
      ((subset_tsupport _).trans ((iter_support l b).trans (hbs.trans hs)))
      ((body% "physicalRead_in_closed") z)
  refine ⟨a, ha, hp, heq [], ?_, ?_⟩
  · intro z j
    have hh := heq [j] z
    change diff a j (xread z) = diff b j (xread z) at hh
    rw [hh]
    change fderiv ℝ ((right% "scalarEnd") ∘ χ) (xread z) (dir j) = _
    rw [((right% "scalarEnd").hasFDerivAt.comp (xread z)
      (hχ.differentiable (by simp) (xread z)).hasFDerivAt).fderiv]
    rfl
  · intro l z hz
    rw [heq]
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hz (hbs (iter_support l b h))

private theorem cutoff_value (a : E → M) (ha : ContDiff ℝ ∞ a) (χ : E → ℝ)
    (hv : ∀ z : T, a (xread z) = (right% "scalarEnd") (χ (xread z))) (u : H) :
    (fun z => mul0 a ha.continuous u z) =ᵐ[ν] fun z => χ (xread z) • u z := by
  filter_upwards [(body% "coefficientMultiplier_value") a ha.continuous u] with z hz
  rw [hz, hv, (right% "scalarEnd_apply")]

private theorem cutoff_first (a : E → M) (ha : ContDiff ℝ ∞ a) (hp : Periodic a)
    (χ : E → ℝ) (hv : ∀ z : T, a (xread z) = (right% "scalarEnd") (χ (xread z)))
    (hd : ∀ z : T, ∀ j : Fin 4, diff a j (xread z) = (right% "scalarEnd") (diff χ j (xread z)))
    (u : S1) (j : Fin 4) :
    (fun z => firstD j (mulFirst a ha hp u) z) =ᵐ[ν]
      fun z => χ (xread z) • firstD j u z + diff χ j (xread z) • readFirst u z := by
  let b := diff a j
  let hb : Continuous b := ((body% "derivative_smooth") a ha j).continuous
  have he := ((body% "graphMultiplier_values") a ha hp u).2 j
  change firstD j (mulFirst a ha hp u) =
    mul0 a ha.continuous (firstD j u) + mul0 b hb (readFirst u) at he
  rw [he]
  filter_upwards [Lp.coeFn_add (mul0 a ha.continuous (firstD j u)) (mul0 b hb (readFirst u)),
    cutoff_value a ha χ hv (firstD j u), (body% "coefficientMultiplier_value") b hb (readFirst u)]
    with z hadd h₁ h₂
  rw [hadd]
  change mul0 a ha.continuous (firstD j u) z + mul0 b hb (readFirst u) z = _
  rw [h₁, h₂]
  change _ + diff a j (xread z) (readFirst u z) = _
  rw [hd, (right% "scalarEnd_apply")]


-- Every jet is recovered from the same sequence of finite Fourier windows.
private theorem equal_by_finite_modes (u v : H)
    (h : ∀ i k, (higher% "bodyFc") i k u = (higher% "bodyFc") i k v) : u = v := by
  have hcoord (i : FibreIndex) :
      ((body% "coord") i).compLpL 2 ν u = ((body% "coord") i).compLpL 2 ν v := by
    let a := ((body% "coord") i).compLpL 2 ν u
    let b := ((body% "coord") i).compLpL 2 ν v
    have hab (n : ℕ) : (fourier% "scalarCap") n a = (fourier% "scalarCap") n b := by
      apply UnitAddTorus.mFourierBasis.repr.injective
      ext k
      rw [(fourier% "scalarCap_coeff"), (fourier% "scalarCap_coeff")]
      have hk : UnitAddTorus.mFourierBasis.repr a k = UnitAddTorus.mFourierBasis.repr b k := by
        rw [UnitAddTorus.mFourierBasis.repr_apply_apply, UnitAddTorus.mFourierBasis.repr_apply_apply]
        exact h i k
      rw [hk]
    have ha := (fourier% "scalarCap_tendsto") a
    have hb := (fourier% "scalarCap_tendsto") b
    exact tendsto_nhds_unique ha ((funext hab).symm ▸ hb)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hnorm := (body% "norm_sq_coordinates") (u - v)
  have hz (i : FibreIndex) : ((body% "coord") i).compLpL 2 ν (u - v) = 0 := by
    rw [map_sub, hcoord, sub_self]
  have hs : ‖u - v‖ ^ 2 = 0 := by
    rw [hnorm]
    simp [hz]
  have hmul : ‖u - v‖ * ‖u - v‖ = 0 := by simpa only [pow_two] using hs
  exact (mul_eq_zero.mp hmul).elim id id

private theorem equal_graph_by_finite_modes (r : ℕ) (u v : S r) (h : read r u = read r v) :
    u = v := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext w
  apply equal_by_finite_modes
  intro i k
  have hu := ((higher% "wordGraph_mem") r u.val).mp u.property w i k
  have hv := ((higher% "wordGraph_mem") r v.val).mp v.property w i k
  change (higher% "bodyFc") i k (WithLp.ofLp u.val w) =
    (higher% "bodyFc") i k (WithLp.ofLp v.val w)
  rw [hu, hv]
  exact congrArg (fun x : H => (higher% "wordFrequency") r w k * (higher% "bodyFc") i k x) h


private theorem cutoff_core_exact (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ box)
    (a : E → M) (ha : ContDiff ℝ ∞ a) (hp : Periodic a)
    (hv : ∀ z : T, a (xread z) = (right% "scalarEnd") (χ (xread z)))
    (r : ℕ) (f : E → C) (u : S r) (hf : ContDiff ℝ ∞ f)
    (hcore : ∀ w : W r, (fun z => WithLp.ofLp (u : G r) w z) =ᵐ[ν]
      fun z => (List.ofFn w.2).foldr (fun j g => diff g j) f (xread z)) :
    ∀ w : W r, (fun z => WithLp.ofLp (mulGraph r a ha hp u : G r) w z) =ᵐ[ν]
      fun z => (List.ofFn w.2).foldr (fun j g => diff g j) (fun x => χ x • f x) (xread z) := by
  let g : E → C := fun x => χ x • f x
  have hgs : tsupport g ⊆ tsupport χ := tsupport_smul_subset_left χ f
  have hgc : HasCompactSupport g := hcχ.of_isClosed_subset (isClosed_tsupport _) hgs
  obtain ⟨v, hvcore⟩ := compactCore r g (hχ.smul hf) hgc (hgs.trans hsχ)
  have he : mulGraph r a ha hp u = v := by
    apply equal_graph_by_finite_modes r
    rw [mul_read]
    apply Lp.ext
    have hu0 : (fun z => read r u z) =ᵐ[ν] fun z => f (xread z) := hcore (empty r)
    have hv0 : (fun z => read r v z) =ᵐ[ν] fun z => g (xread z) := hvcore (empty r)
    filter_upwards [cutoff_value a ha χ hv (read r u), hu0, hv0] with z h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  rw [he]
  exact hvcore



private abbrev slotProj (r : ℕ) (a : W r) : G r →L[ℝ] H :=
  (higher% "wordProj") r a

private def shiftedFirst (r : ℕ) (a : W r) : S (r + 1) →L[ℝ] S1 := by
  let s : Option (Fin 4) → W (r + 1) := fun j => j.elim ((higher% "liftWord") r a)
    (fun i => prepend r i a)
  let L : S (r + 1) →L[ℝ] (body% "W1") :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin 4) => H)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j => (slotProj (r + 1) (s j)).comp (S (r + 1)).subtypeL)
  refine L.codRestrict S1 ?_
  intro u
  apply ((body% "graph1_mem") _).mpr
  intro i j k
  have hu := ((higher% "wordGraph_mem") (r + 1) u.val).mp u.property
  change (higher% "bodyFc") i k (WithLp.ofLp u.val (prepend r j a)) =
    (Complex.I * (k j : ℂ)) *
      (higher% "bodyFc") i k (WithLp.ofLp u.val ((higher% "liftWord") r a))
  rw [hu (prepend r j a), hu ((higher% "liftWord") r a), (higher% "prependWord_frequency")]
  change _ = (Complex.I * (k j : ℂ)) *
    ((higher% "wordFrequency") r a k * (higher% "bodyFc") i k
      (WithLp.ofLp u.val (empty (r + 1))))
  rw [mul_assoc]

private theorem down_compact (r : ℕ) : IsCompactOperator (down r : S (r + 1) → S r) := by
  let F (a : W r) : S (r + 1) →L[ℝ] H := readFirst.comp (shiftedFirst r a)
  have hF (a : W r) : IsCompactOperator (F a : S (r + 1) → H) :=
    ((body% "actual_graph_compact_inclusions").1).comp_clm (shiftedFirst r a)
  have hK (a : W r) :=
    (isCompactOperator_iff_image_closedBall_subset_compact (F a).toLinearMap zero_lt_one).mp (hF a)
  choose K hKcompact hKimage using hK
  let L : S (r + 1) →L[ℝ] G r := (S r).subtypeL.comp (down r)
  have hL : IsCompactOperator (L : S (r + 1) → G r) := by
    apply (isCompactOperator_iff_image_closedBall_subset_compact L.toLinearMap zero_lt_one).mpr
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : W r => H)
    refine ⟨e.symm '' Set.pi Set.univ K, (isCompact_univ_pi hKcompact).image e.symm.continuous, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨e (L u), ?_, e.symm_apply_apply _⟩
    intro a _
    exact hKimage a ⟨u, hu, rfl⟩
  exact hL.codRestrict (fun u => (down r u).property) ((higher% "wordGraph_closed") r)

private abbrev op (A : Fin 4 → E → M) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (B : E → M) (hB : ContDiff ℝ ∞ B) : S1 →L[ℝ] H :=
  (body% "periodicDifferential") A (fun j => (hA j).continuous) B hB.continuous

private theorem liftOperator (A : Fin 4 → E → M) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hpA : ∀ j, Periodic (A j)) (B : E → M) (hB : ContDiff ℝ ∞ B)
    (hpB : Periodic B) (r : ℕ) :
    ∃ L : S (r + 1) →L[ℝ] S r, (read r).comp L = (op A hA B hB).comp (first r) :=
  (higher% "continuous_unique_lift") (read r) ((higher% "wordRead_injective") r)
    ((op A hA B hB).comp (first r))
    ((higher% "word_differential_lift") r A hA hpA B hB hpB)

private def highOp (A : Fin 4 → E → M) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hpA : ∀ j, Periodic (A j)) (B : E → M) (hB : ContDiff ℝ ∞ B)
    (hpB : Periodic B) (r : ℕ) : S (r + 1) →L[ℝ] S r :=
  Classical.choose (liftOperator A hA hpA B hB hpB r)

private theorem highOp_read (A : Fin 4 → E → M) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hpA : ∀ j, Periodic (A j)) (B : E → M) (hB : ContDiff ℝ ∞ B)
    (hpB : Periodic B) (r : ℕ) (u : S (r + 1)) :
    read r (highOp A hA hpA B hB hpB r u) = op A hA B hB (first r u) :=
  DFunLike.congr_fun (Classical.choose_spec (liftOperator A hA hpA B hB hpB r)) u

private theorem high_defect (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (a : E → M) (ha : ContDiff ℝ ∞ a) (hp : Periodic a)
    (hv : ∀ z : T, a (xread z) = (right% "scalarEnd") (χ (xread z)))
    (hd : ∀ z : T, ∀ j : Fin 4, diff a j (xread z) = (right% "scalarEnd") (diff χ j (xread z)))
    (A : Fin 4 → E → M) (hA : ∀ j, ContDiff ℝ ∞ (A j)) (hpA : ∀ j, Periodic (A j))
    (B : E → M) (hB : ContDiff ℝ ∞ B) (hpB : Periodic B) (r : ℕ) :
    let P := highOp A hA hpA B hB hpB r
    let D := P.comp (mulGraph (r + 1) a ha hp) - (mulGraph r a ha hp).comp P
    IsCompactOperator (D : S (r + 1) → S r) ∧
      ∀ u : S (r + 1), (fun z : T => read r (D u) z) =ᵐ[ν]
        fun z => ∑ j, diff χ j (xread z) • A j (xread z) (read (r + 1) u z) := by
  let P := highOp A hA hpA B hB hpB r
  let D := P.comp (mulGraph (r + 1) a ha hp) - (mulGraph r a ha hp).comp P
  have hval (u : S1) := (body% "periodicDifferential_value") A
    (fun j => (hA j).continuous) B hB.continuous u
  obtain ⟨K, hK, hcomm⟩ := (right% "buildCutoffDefect") hχ A A B
    (fun j => (hA j).continuous) (fun _ _ _ => rfl) (op A hA B hB) hval
    (mulFirst a ha hp) (mul0 a ha.continuous) (cutoff_value a ha χ hv)
    (fun u => ((body% "graphMultiplier_values") a ha hp u).1) (cutoff_first a ha hp χ hv hd)
  have he (u : S (r + 1)) : read r (D u) = K (read (r + 1) u) := by
    change read r (P (mulGraph (r + 1) a ha hp u) - mulGraph r a ha hp (P u)) = _
    rw [map_sub, highOp_read, mul_read, highOp_read, first_mul]
    exact DFunLike.congr_fun hcomm (first r u)
  -- The derivative of the periodized cutoff agrees in the physical box.
  let symbolPer (x : E) : M := ∑ j : Fin 4,
    (diff a j x).comp (A j x)
  have hsymbolPer : ContDiff ℝ ∞ symbolPer := by
    apply ContDiff.sum
    intro j _
    exact ((body% "derivative_smooth") a ha j).clm_comp (hA j)
  have hpSymbolPer : Periodic symbolPer := by
    intro n x
    unfold symbolPer
    apply Finset.sum_congr rfl
    intro j _
    rw [show diff a j (x + (body% "lattice") n) = diff a j x from
      (body% "derivative_periodic") a ha hp j n x, hpA j n x]
  have hsym (u : H) :
      (fun z => mul0 symbolPer hsymbolPer.continuous u z) =ᵐ[ν]
        fun z => ∑ j, diff χ j (xread z) • A j (xread z) (u z) := by
    filter_upwards [(body% "coefficientMultiplier_value") symbolPer hsymbolPer.continuous u]
      with z hz
    rw [hz]
    simp only [symbolPer, _root_.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    change diff a j (xread z) (A j (xread z) (u z)) = _
    rw [hd, (right% "scalarEnd_apply")]
  have hfactor : D = (mulGraph r symbolPer hsymbolPer hpSymbolPer).comp (down r) := by
    apply ContinuousLinearMap.ext
    intro u
    apply (higher% "wordRead_injective") r
    change read r (D u) = read r (mulGraph r symbolPer hsymbolPer hpSymbolPer (down r u))
    rw [he, mul_read]
    apply Lp.ext
    exact (hK (read (r + 1) u)).trans (hsym (read (r + 1) u)).symm
  constructor
  · change IsCompactOperator (D : S (r + 1) → S r)
    rw [hfactor]
    exact (down_compact r).clm_comp (mulGraph r symbolPer hsymbolPer hpSymbolPer)
  · intro u
    change (fun z => read r (D u) z) =ᵐ[ν] _
    rw [he]
    exact hK (read (r + 1) u)


theorem the_same_actual_periodic_body_cutoff_has_all_order_primal_and_dual_compact_defects :
let E := EuclideanSpace ℝ (Fin 4)
    let I := Fin 3 × Fin 4
    let C := EuclideanSpace ℝ I
    let M := C →L[ℝ] C
    let G4 := Matrix (Fin 4) (Fin 4) ℝ
    let d := fun (j : Fin 4) => EuclideanSpace.single j (1 : ℝ)
    let w := 2 * Real.pi
    let box := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioo (-Real.pi) Real.pi}
    let closedBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Icc (-Real.pi) Real.pi}
    let haarBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi}
    let Hodge := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
    let b := fun r : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) r : Fin 6)
    let raw := fun (g : G4) (r j i : Fin 4) =>
      Fin.cases (-(g⁻¹ j i)) (fun q : Fin 3 =>
        ∑ k : Fin 6, ((if k = b q then 1 else 0) + Hodge g (b q) k) *
          ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
           (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) r
    let a := fun (g : G4) (j : Fin 4) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
        (fun (r s : I) => if r.1 = s.1 then
          Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 * raw g r.2 j s.2 else 0)
    let a0 := a (1 : G4)
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
    let T := UnitAddTorus (Fin 4)
    let ν : Measure T := volume
    let readBox := fun (z : T) =>
      (WithLp.toLp 2 (w • (UnitAddTorus.measurableEquivPiIoc
        (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : E)
    let toT := fun (x : E) (j : Fin 4) => ((WithLp.ofLp x j / w : ℝ) : UnitAddCircle)
    let H := Lp C 2 ν
    let W1 := PiLp 2 (fun _ : Option (Fin 4) => H)
    let W2 := PiLp 2 (fun _ : Option (Fin 4 × Option (Fin 4)) => H)
    let fc := fun (f : H) (r : I) (k : Fin 4 → ℤ) =>
      UnitAddTorus.mFourierCoeff (fun z : T => (WithLp.ofLp (f z) r : ℂ)) k
    let mult := fun (j : Fin 4) (k : Fin 4 → ℤ) => Complex.I * (k j : ℂ)
    let jet1 := fun (u : W1) => ∀ (r : I) (j : Fin 4) (k : Fin 4 → ℤ),
      fc (WithLp.ofLp u (some j)) r k = mult j k * fc (WithLp.ofLp u none) r k
    let jet2 := fun (u : W2) =>
      (∀ (r : I) (i : Fin 4) (k : Fin 4 → ℤ),
        fc (WithLp.ofLp u (some (i, none))) r k = mult i k * fc (WithLp.ofLp u none) r k) ∧
      (∀ (r : I) (i j : Fin 4) (k : Fin 4 → ℤ),
        fc (WithLp.ofLp u (some (i, some j))) r k =
          mult j k * fc (WithLp.ofLp u (some (i, none))) r k)
    ∀ (κ : Fin 3 → Fin 3 → Fin 3 → ℝ),
    ∃ δ > 0, ∀ (U K : Set E) (g : E → G4)
      (Γ : E → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (Aref : E → Fin 3 → Fin 4 → ℝ) (φ : E → ℝ),
    IsOpen U → IsCompact K → K ⊆ U → U ⊆ box →
    ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ Γ U →
    ContDiffOn ℝ ∞ Aref U → ContDiffOn ℝ ∞ φ U →
    (∀ x ∈ U, (g x).PosDef ∧ ‖g x - 1‖ < δ ∧ 0 < φ x) →
    let Aphys := fun (j : Fin 4) (x : E) => a (g x) j
    let cov := fun (j : Fin 4) (x : E) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (fun (r s : I) =>
        (if r.2 = s.2 then ∑ c : Fin 3, κ r.1 c s.1 * Aref x c j else 0) -
        (if r.1 = s.1 then Γ x j r.2 s.2 else 0))
    let lower := fun x => ∑ j : Fin 4, (Aphys j x).comp
      (cov j x + (fderiv ℝ φ x (d j) / φ x) • ContinuousLinearMap.id ℝ C)
    ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ K ⊆ interior {x : E | θ x = 1} ∧
    ∃ (Aper : Fin 4 → E → M) (Bper : E → M),
      (∀ j, ContDiff ℝ ∞ (Aper j)) ∧ ContDiff ℝ ∞ Bper ∧
      (∀ (n : Fin 4 → ℤ) x,
        let t : E := WithLp.toLp 2 (fun i => w * (n i : ℝ))
        (∀ j, Aper j (x + t) = Aper j x) ∧ Bper (x + t) = Bper x) ∧
      (∀ x ∈ closedBox, (∀ j, Aper j x = a0 j + θ x • (Aphys j x - a0 j)) ∧
        Bper x = θ x • lower x) ∧
      (∀ j x, ‖Aper j x - a0 j‖ ≤ (1 / 16 : ℝ)) ∧
      MeasurePreserving readBox ν (ENNReal.ofReal ((w ^ 4)⁻¹) • (volume : Measure E).restrict haarBox) ∧
      (∀ x ∈ haarBox, readBox (toT x) = x) ∧
    ∃ (S1 : Submodule ℝ W1) (S2 : Submodule ℝ W2),
      IsClosed (S1 : Set W1) ∧ IsClosed (S2 : Set W2) ∧
      (∀ u : W1, u ∈ S1 ↔ jet1 u) ∧ (∀ u : W2, u ∈ S2 ↔ jet2 u) ∧
    ∃ (J : S1 →L[ℝ] H) (I21 : S2 →L[ℝ] S1) (P Pstar : S1 →L[ℝ] H),
      Function.Injective J ∧
      (∀ u : S1, J u = WithLp.ofLp (u : W1) none) ∧
      (∀ z : S2, J (I21 z) = WithLp.ofLp (z : W2) none ∧ ∀ j : Fin 4,
        WithLp.ofLp (I21 z : W1) (some j) = WithLp.ofLp (z : W2) (some (j, none))) ∧
      (∀ u : S1, (fun z => P u z) =ᵐ[ν] fun z =>
        (∑ j : Fin 4, Aper j (readBox z) (WithLp.ofLp (u : W1) (some j) z)) +
          Bper (readBox z) (J u z)) ∧
      (∀ v : S1, (fun z => Pstar v z) =ᵐ[ν] fun z =>
        -(∑ j : Fin 4, (Aper j (readBox z)).adjoint (WithLp.ofLp (v : W1) (some j) z)) +
          ((Bper (readBox z)).adjoint -
            ∑ j : Fin 4, (fderiv ℝ (Aper j) (readBox z) (d j)).adjoint) (J v z)) ∧
      (∀ u v : S1, inner ℝ (P u) (J v) = inner ℝ (J u) (Pstar v)) ∧
      (∀ f : E → C, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ interior {x : E | θ x = 1} ∩ U →
        ∃ u : S1, (fun z => J u z) =ᵐ[ν] f ∘ readBox ∧
        (∀ j : Fin 4, (fun z => WithLp.ofLp (u : W1) (some j) z) =ᵐ[ν]
          fun z => fderiv ℝ f (readBox z) (d j)) ∧
        (fun z => P u z) =ᵐ[ν] fun z =>
          (∑ j : Fin 4, Aphys j (readBox z) (fderiv ℝ f (readBox z) (d j))) +
            lower (readBox z) (f (readBox z))) ∧
      (∃ c > 0, ∀ u : S1, ‖u‖ ≤ c * (‖P u‖ + ‖J u‖) ∧
        ‖u‖ ≤ c * (‖Pstar u‖ + ‖J u‖)) ∧
      (∀ u f : H,
        ((∀ v : S1, inner ℝ u (Pstar v) = inner ℝ f (J v)) ↔
          ∃ x : S1, J x = u ∧ P x = f) ∧
        ((∀ v : S1, inner ℝ u (P v) = inner ℝ f (J v)) ↔
          ∃ x : S1, J x = u ∧ Pstar x = f)) ∧
      let Words := fun r : ℕ => Σ k : Fin (r + 1), Fin k.val → Fin 4
      let G := fun (r : ℕ) => PiLp 2 (fun _ : Words r => H)
      let zword := fun r : ℕ => (⟨⟨0, Nat.succ_pos r⟩, fun i : Fin 0 => Fin.elim0 i⟩ : Words r)
      let mword := fun (r : ℕ) (a : Words r) (k : Fin 4 → ℤ) =>
        ∏ i : Fin a.1.val, mult (a.2 i) k
      let jeth := fun (r : ℕ) (z : G r) =>
        ∀ (a : Words r) (i : I) (k : Fin 4 → ℤ),
          fc (WithLp.ofLp z a) i k = mword r a k * fc (WithLp.ofLp z (zword r)) i k
      ∃ (S : ∀ r : ℕ, Submodule ℝ (G r)),
        (∀ r, IsClosed (S r : Set (G r))) ∧
        (∀ r z, z ∈ S r ↔ jeth r z) ∧
        ∃ (Jr : ∀ r : ℕ, S r →L[ℝ] H),
          (∀ r, Function.Injective (Jr r)) ∧
          (∀ r (z : S r), Jr r z = WithLp.ofLp (z : G r) (zword r)) ∧
          (∀ r, ∃ Idown : S (r + 1) →L[ℝ] S r,
            Function.Injective Idown ∧ (Jr r).comp Idown = Jr (r + 1) ∧
            ∀ (z : S (r + 1)) (a : Words r),
              WithLp.ofLp (Idown z : G r) a =
                WithLp.ofLp (z : G (r + 1)) ⟨Fin.castLE (Nat.le_succ (r + 1)) a.1, a.2⟩) ∧

          ∀ (χ : E → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
            tsupport χ ⊆ interior {x : E | θ x = 1} ∩ U →
          let iter := fun (a : List (Fin 4)) (f : E → C) =>
            a.foldr (fun j h x => fderiv ℝ h x (d j)) f;
          let slot := fun (r : ℕ) (j : Fin 4) => (⟨⟨1, by omega⟩, fun _ => j⟩ : Words (r + 1));
          let Core := fun (r : ℕ) (f : E → C) (v : S r) =>
            ∀ a : Words r, (fun z : T => WithLp.ofLp (v : G r) a z) =ᵐ[ν]
              fun z => iter (List.ofFn a.2) f (readBox z);
          ∃ (Cut : ∀ r : ℕ, S r →L[ℝ] S r)
            (Ph Psh : ∀ r : ℕ, S (r + 1) →L[ℝ] S r),
            (∀ r (u : S r), (fun z : T => Jr r (Cut r u) z) =ᵐ[ν]
              fun z => χ (readBox z) • Jr r u z) ∧
            (∀ r (u : S r) (a : Words r), ∀ᵐ z : T ∂ν, readBox z ∉ tsupport χ →
              WithLp.ofLp (Cut r u : G r) a z = 0) ∧
            (∀ r (f : E → C) (u : S r), ContDiff ℝ ∞ f →
              HasCompactSupport f → tsupport f ⊆ box → Core r f u →
              Core r (fun x => χ x • f x) (Cut r u)) ∧
            (∀ r (u : S (r + 1)),
              ∃ u1 : S1, J u1 = Jr (r + 1) u ∧
                (∀ j : Fin 4, WithLp.ofLp (u1 : W1) (some j) = WithLp.ofLp (u : G (r + 1)) (slot r j)) ∧
                Jr r (Ph r u) = P u1 ∧ Jr r (Psh r u) = Pstar u1) ∧
            (∀ r, ∃ (D Ds : S (r + 1) →L[ℝ] S r),
              D = (Ph r).comp (Cut (r + 1)) - (Cut r).comp (Ph r) ∧
              Ds = (Psh r).comp (Cut (r + 1)) - (Cut r).comp (Psh r) ∧
              IsCompactOperator (D : S (r + 1) → S r) ∧ IsCompactOperator (Ds : S (r + 1) → S r) ∧
              (∀ u : S (r + 1), (fun z : T => Jr r (D u) z) =ᵐ[ν]
                fun z => ∑ j : Fin 4, fderiv ℝ χ (readBox z) (d j) •
                  Aper j (readBox z) (Jr (r + 1) u z)) ∧
              (∀ u : S (r + 1), (fun z : T => Jr r (Ds u) z) =ᵐ[ν]
                fun z => -(∑ j : Fin 4, fderiv ℝ χ (readBox z) (d j) •
                  (Aper j (readBox z)).adjoint (Jr (r + 1) u z)))) ∧
            ∀ r : ℕ, ∃ c > 0, ∀ (u : H) (f : S r),
              ((∀ v : S1, inner ℝ u (Pstar v) = inner ℝ (Jr r f) (J v)) →
                ∃ z : S (r + 1), Jr (r + 1) z = u ∧ ‖z‖ ≤ c * (‖f‖ + ‖u‖)) ∧
              ((∀ v : S1, inner ℝ u (P v) = inner ℝ (Jr r f) (J v)) →
                ∃ z : S (r + 1), Jr (r + 1) z = u ∧ ‖z‖ ≤ c * (‖f‖ + ‖u‖))
 := by
  intro E I C M G4 d w box closedBox haarBox Hodge b raw a a0 T ν readBox toT H W1 W2 fc mult jet1 jet2 κ
  obtain ⟨δ,hδ,hstage⟩ := (body% "coefficient_stage") κ
  refine ⟨δ,hδ,?_⟩
  intro U K g Γ Aref φ hU hK hKU hUbox hg hΓ hAref hφ hdata Aphys cov lower
  obtain ⟨θ,hθ,hθc,hθs,hθ01,hθ1,A,B,hA,hB,hper,hmatch,hsmall⟩ :=
    hstage U K g Γ Aref φ hU hK hKU hUbox hg hΓ hAref hφ hdata
  refine ⟨θ,hθ,hθc,hθs,hθ01,hθ1,A,B,hA,hB,?_,hmatch,hsmall,?_,?_,?_⟩
  · intro n x
    exact hper n x
  · exact FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.1
  · exact FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.2.2.1
  · refine ⟨(body% "graph1"),(body% "graph2"),(body% "graph1_closed"),(body% "graph2_closed"),?_,?_,?_⟩
    · intro u
      simpa only [jet1,fc,mult,(body% "fcRead_apply"),show ∀ j k, (body% "frequency") j k = Complex.I * (k j : ℂ) from fun _ _ => rfl] using (body% "graph1_mem") u
    · intro u
      simpa only [jet2,fc,mult,(body% "fcRead_apply"),show ∀ j k, (body% "frequency") j k = Complex.I * (k j : ℂ) from fun _ _ => rfl] using (body% "graph2_mem") u
    · let P := op A hA B hB
      let Q := (body% "periodicFormalAdjoint") A hA B hB.continuous
      have hAp : ∀ j n x, A j (x+(body% "lattice") n) = A j x := fun j n x => (hper n x).1 j
      have hBp : ∀ n x, B (x+(body% "lattice") n) = B x := fun n x => (hper n x).2
      have hpq : ∀ u v : S1, inner ℝ (P u) (readFirst v) = inner ℝ (readFirst u) (Q v) :=
        (body% "periodicDifferential_integration_by_parts") A hA hAp B hB.continuous
      obtain ⟨_,_,_,_,c,hc,hcoer⟩ := (body% "actual_first_order_estimates") A hA hsmall B hB.continuous
      have hmax := (body% "actual_maximal_domains") A hA hAp hsmall B hB.continuous
      refine ⟨readFirst,(body% "lower21"),P,Q,(body% "read0_injective"),(fun _ => rfl),
        (body% "lower21_values"),?_,?_,hpq,?_,⟨c,hc,hcoer⟩,hmax,?_⟩
      · exact (body% "periodicDifferential_value") A (fun j => (hA j).continuous) B hB.continuous
      · exact (body% "periodicFormalAdjoint_value") A hA B hB.continuous
      · intro f hf hfc hfs
        exact (body% "physical_operator_core") U hUbox θ ((body% "principalCoefficient") 1)
          (fun j x => (body% "principalCoefficient") (g x) j)
          ((body% "lowerCoefficient") κ g Γ Aref φ)
          A (fun j => (hA j).continuous) B hB.continuous hmatch f hf hfc hfs
      · refine ⟨S,(higher% "wordGraph_closed"),?_,read,(higher% "wordRead_injective"),(higher% "wordRead_value"),?_,?_⟩
        · intro r z
          have hfreq (a : W r) (k : Fin 4 → ℤ) :
              (higher% "wordFrequency") r a k = ∏ i : Fin a.1.val, mult (a.2 i) k := rfl
          have hfc (i : FibreIndex) (k : Fin 4 → ℤ) (v : H) :
              (higher% "bodyFc") i k v = fc v i k := (higher% "bodyFc_apply") i k v
          have hmem := (higher% "wordGraph_mem") r z
          simp only [hfc, hfreq] at hmem
          exact hmem
        · intro r
          exact ⟨down r,(higher% "wordDown_injective") r,(higher% "wordDown_read") r,(higher% "wordDown_values") r⟩
        · intro χ hχ hcχ hχs iter slot Core
          have hχbox : tsupport χ ⊆ box := fun _ hx => hUbox (hχs hx).2
          obtain ⟨cutCoeff, hcut, hcutPer, hcutVal, hcutDer, hcutOff⟩ :=
            cutoff_data χ hχ hcχ hχbox
          let Cut (r : ℕ) := mulGraph r cutCoeff hcut hcutPer
          let Astar (j : Fin 4) (x : E) := -(A j x).adjoint
          have hAstar (j : Fin 4) : ContDiff ℝ ∞ (Astar j) :=
            (((body% "adjointReal").contDiff).comp (hA j)).neg
          have hAstarPer (j : Fin 4) : Periodic (Astar j) := by
            intro n x
            change -(A j (x + (body% "lattice") n)).adjoint = -(A j x).adjoint
            rw [hAp]
          let Bstar := (body% "adjointLower") A B
          have hBstar : ContDiff ℝ ∞ Bstar := (body% "adjointLower_smooth") A hA B hB
          have hBstarPer : Periodic Bstar := (body% "adjointLower_periodic") A hA hAp B hBp
          let Ph := highOp A hA hAp B hB hBp
          let Psh := highOp Astar hAstar hAstarPer Bstar hBstar hBstarPer
          refine ⟨Cut, Ph, Psh, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro r u
            change (fun z => read r (mulGraph r cutCoeff hcut hcutPer u) z) =ᵐ[ν] _
            rw [mul_read]
            exact cutoff_value cutCoeff hcut χ hcutVal (read r u)
          · intro r u w
            exact multiplier_support (tsupport χ) r cutCoeff hcut hcutPer (hcutOff []) hcutOff u w
          · intro r f u hf _ _ hcore
            exact cutoff_core_exact χ hχ hcχ hχbox cutCoeff hcut hcutPer hcutVal r f u hf hcore
          · intro r u
            refine ⟨first r u, rfl, ?_, ?_, ?_⟩
            · intro j
              change WithLp.ofLp (u : G (r + 1)) (prepend r j (empty r)) =
                WithLp.ofLp (u : G (r + 1)) (slot r j)
              have he : prepend r j (empty r) = slot r j := by
                change (⟨⟨1, by omega⟩, Fin.cases j (fun i : Fin 0 => Fin.elim0 i)⟩ : W (r + 1)) =
                  ⟨⟨1, by omega⟩, fun _ => j⟩
                congr 1
                funext i
                have hi : i = (0 : Fin 1) := by
                  apply Fin.ext
                  have hil := i.isLt
                  change i.val < 1 at hil
                  change i.val = 0
                  omega
                subst i
                rfl
              rw [he]
            · exact highOp_read A hA hAp B hB hBp r u
            · exact highOp_read Astar hAstar hAstarPer Bstar hBstar hBstarPer r u
          · intro r
            have hP := high_defect χ hχ cutCoeff hcut hcutPer hcutVal hcutDer A hA hAp B hB hBp r
            have hQ := high_defect χ hχ cutCoeff hcut hcutPer hcutVal hcutDer
              Astar hAstar hAstarPer Bstar hBstar hBstarPer r
            refine ⟨Ph r ∘SL Cut (r + 1) - Cut r ∘SL Ph r,
              Psh r ∘SL Cut (r + 1) - Cut r ∘SL Psh r, rfl, rfl, hP.1, hQ.1, hP.2, ?_⟩
            intro u
            filter_upwards [hQ.2 u] with z hz
            refine hz.trans ?_
            change (∑ j, diff χ j (xread z) • Astar j (xread z) (read (r + 1) u z)) =
              -(∑ j, diff χ j (xread z) • (A j (xread z)).adjoint (read (r + 1) u z))
            simp only [Astar, neg_apply, smul_neg, Finset.sum_neg_distrib]
          · exact (higher% "actual_all_finite_weak_bounds") A hA hAp hsmall B hB hBp

end KnotHolonomy.ProofExecution20261113.OriginalASDActualPeriodicBodyHighGraphHasBothCompactCutoffCommutators
