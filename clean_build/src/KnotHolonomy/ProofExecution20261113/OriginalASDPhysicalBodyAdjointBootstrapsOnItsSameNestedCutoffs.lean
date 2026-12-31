import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyWeakAdjointRaisesTheSameJets
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyHasItsExactClosedWeakAdjoint
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAdjointBootstrapsOnItsSameNestedCutoffs

open private weakJets direction pairing pairing_toLp ordered_multiplication
  pointwise_inverse_of_left_inverse sum_sq_le_sq_sum le_of_sq_le_sq word_in_range
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyWeakAdjointRaisesTheSameJets
open private compact_plateau from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalPrimalBodyAndPeriodicGraphAreTheSame
open private IsTest test_memLp ac_smooth flat_isFiniteMeasure from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyHasItsExactClosedWeakAdjoint
open private test_derivative from
  KnotHolonomy.ProofExecution20261113.OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets

private abbrev Body := EuclideanSpace ℝ (Fin 4)
private abbrev Coeff := EuclideanSpace ℝ (Fin 3 × Fin 4)
private abbrev End := Coeff →L[ℝ] Coeff
private abbrev Field (O : Set Body) := Lp Coeff 2 ((volume : Measure Body).restrict O)
private abbrev Slots (O : Set Body) := List (Fin 4) → Field O
private abbrev Words (r : ℕ) := Σ k : Fin (r + 1), Fin k.val → Fin 4
private abbrev flat (O : Set Body) := (volume : Measure Body).restrict O
private abbrev dirs (i : Fin 4) : Body := EuclideanSpace.single i (1 : ℝ)
private abbrev Weak (O : Set Body) (r : ℕ) (jets : Slots O) :=
  weakJets dirs (flat O) O r jets
private abbrev On {O : Set Body} (K : Set Body) (u v : Field O) :=
  (fun x : Body => u x) =ᵐ[(flat O).restrict K] fun x => v x
private abbrev Supported {O : Set Body} (K : Set Body) (u : Field O) :=
  ∀ᵐ x : Body ∂(flat O), x ∉ K → u x = 0
private abbrev jetSize {O : Set Body} (r : ℕ) (u : Slots O) : ℝ :=
  ∑ a : Words r, ‖u (List.ofFn a.2)‖

private theorem jetSize_nonneg {O : Set Body} (r : ℕ) (u : Slots O) :
    0 ≤ jetSize r u := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

private theorem norm_le_jetSize {O : Set Body} {r : ℕ} (u : Slots O)
    (word : List (Fin 4)) (hword : word.length ≤ r) :
    ‖u word‖ ≤ jetSize r u := by
  obtain ⟨a, ha⟩ := word_in_range word hword
  rw [← ha]
  exact Finset.single_le_sum (f := fun b : Words r => ‖u (List.ofFn b.2)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ a)

private theorem jetSize_mono_cost {O : Set Body} {r s : ℕ} (hrs : r ≤ s) (u : Slots O) :
    jetSize r u ≤ (Fintype.card (Words r) : ℝ) * jetSize s u := by
  calc
    _ ≤ ∑ _ : Words r, jetSize s u := by
      refine Finset.sum_le_sum fun a _ => norm_le_jetSize u _ ?_
      rw [List.length_ofFn]
      exact (Nat.le_of_lt_succ a.1.isLt).trans hrs
    _ = _ := by simp

private theorem weak_sub {O : Set Body} (hOc : IsCompact (closure O)) (r : ℕ) {u v : Slots O}
    (hu : Weak O r u) (hv : Weak O r v) :
    Weak O r (fun w => u w - v w) := by
  intro word i hword f hf hfc hfs
  have htest : IsTest O f := ⟨hf,hfc,hfs⟩
  have hF := test_memLp (F := Coeff) (volume : Measure Body) hOc htest
  have htestD : IsTest O (direction dirs i f) := test_derivative htest i
  have hD := test_memLp (F := Coeff) (volume : Measure Body) hOc htestD
  have sub_pair (a b : Field O) (q : Body → Coeff) (hq : MemLp q 2 (flat O)) :
      pairing (flat O) (a-b) q = pairing (flat O) a q - pairing (flat O) b q := by
    simp only [pairing_toLp _ hq, inner_sub_left]
  change pairing (flat O) (u (i::word)-v (i::word)) f =
    -pairing (flat O) (u word-v word) (direction dirs i f)
  rw [sub_pair _ _ _ hF, sub_pair _ _ _ hD,
    hu word i hword f hf hfc hfs, hv word i hword f hf hfc hfs]
  ring

/-- An ordered derivative of a section supported on a closed body subset is
supported on that same subset. The test identity is applied on its open complement. -/
private theorem weak_support {O K : Set Body} (hO : IsOpen O)
    (hOc : IsCompact (closure O)) (hK : IsClosed K) {r : ℕ} {jets : Slots O}
    (hj : Weak O r jets) (h0 : Supported K (jets [])) :
    ∀ word, word.length ≤ r → Supported K (jets word) := by
  have : IsFiniteMeasure (flat O) := flat_isFiniteMeasure (volume : Measure Body) hOc
  let V := O \ K
  have hV : IsOpen V := hO.sdiff hK
  intro word
  induction word with
  | nil => exact fun _ => h0
  | cons i word ih =>
    intro hw
    have hw' : word.length < r := by simpa only [List.length_cons, Nat.succ_le_iff] using hw
    have hs := ih (Nat.le_of_lt hw')
    let f := jets (i::word)
    have hf : Integrable f (flat O) := (Lp.memLp f).integrable (by norm_num)
    have hloc : LocallyIntegrableOn f V (flat O) := fun x hx =>
      ⟨V, nhdsWithin_le_nhds (hV.mem_nhds hx), hf.integrableOn⟩
    have haz : ∀ᵐ x ∂(flat O), x ∈ V → f x = 0 := by
      apply hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      intro φ hφ hφc hφs
      have hProd : Integrable (fun x => φ x • f x) (flat O) :=
        Integrable.smul_of_top_right hf (hφ.continuous.memLp_top_of_hasCompactSupport hφc (flat O))
      apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hProd
      intro e
      let v (x : Body) := φ x • e
      have hvs : tsupport v ⊆ V := (tsupport_smul_subset_left φ (fun _ => e)).trans hφs
      have hPair := hj word i hw' v (hφ.smul_const e) hφc.smul_right
        (hvs.trans sdiff_subset)
      have hRight : pairing (flat O) (jets word) (direction dirs i v) = 0 := by
        unfold pairing
        apply integral_eq_zero_of_ae
        filter_upwards [hs] with x hx
        change inner ℝ (jets word x) (direction dirs i v x) = (0 : ℝ)
        by_cases hxK : x ∈ K
        · have hv : x ∉ tsupport v := fun h => (hvs h).2 hxK
          have hd : direction dirs i v x = 0 := by
            change fderiv ℝ v x (dirs i) = 0
            rw [fderiv_of_notMem_tsupport ℝ hv, zero_apply]
          rw [hd, inner_zero_right]
        · rw [hx hxK, inner_zero_left]
      have hLeft : (∫ x : Body, inner ℝ e (φ x • f x) ∂(flat O)) =
          pairing (flat O) f v := by
        unfold pairing
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change inner ℝ e (φ x • f x) = inner ℝ (f x) (φ x • e)
        rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
      rw [hLeft]
      change pairing (flat O) (jets (i::word)) v = 0
      rw [hPair,hRight,neg_zero]
    filter_upwards [haz, ae_restrict_mem (μ := (volume : Measure Body)) hO.measurableSet]
      with x hx hxO hxK
    exact hx ⟨hxO,hxK⟩

private theorem product_norm {O U : Set Body}
    (hU : IsOpen U) (hO : IsOpen O) (hOc : IsCompact (closure O)) (hOU : closure O ⊆ U)
    {a : Body → End} (ha : ContDiffOn ℝ ∞ a U)
    {L : Field O →L[ℝ] Field O}
    (hL : ∀ y : Field O, (fun x : Body => L y x) =ᵐ[flat O] fun x => a x (y x))
    (r : ℕ) :
    ∃ D > (0 : ℝ), ∀ jets : Slots O, Weak O r jets →
      ∃ out : Slots O, Weak O r out ∧ out [] = L (jets []) ∧
        ∀ word, word.length ≤ r → ‖out word‖ ≤ D * jetSize r jets := by
  obtain ⟨D,hD,hProduct⟩ :=
    ordered_multiplication dirs (volume : Measure Body) hU hO hOc hOU ha hL r
  refine ⟨Real.sqrt D, Real.sqrt_pos.2 hD, ?_⟩
  intro jets hj
  obtain ⟨out,hw,h0,hNorm,_⟩ := hProduct jets hj
  refine ⟨out,hw,h0,?_⟩
  intro w hwlen
  apply le_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (jetSize_nonneg r jets))
  calc
    _ ≤ D * ∑ a : Words r, ‖jets (List.ofFn a.2)‖ ^ 2 := hNorm w hwlen
    _ ≤ D * (jetSize r jets) ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum _ (fun _ => norm_nonneg _)) hD.le
    _ = (Real.sqrt D * jetSize r jets) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hD.le]

private theorem eq_on_restrict_iff {O : Set Body} {K : Set Body}
    (hK : MeasurableSet K) (u v : Field O) :
    On K u v ↔ ∀ᵐ x ∂(flat O), x ∈ K → u x = v x :=
  ae_restrict_iff' hK

private abbrev AdjointPred (O : Set Body) := Field O → Field O → Prop
private abbrev PeriodicResult (O : Set Body) := ℕ → Field O → Field O → Prop

private abbrev LocalJets {O : Set Body} (Adj : AdjointPred O)
    (r : ℕ) (L : Set Body) (c : ℝ) :=
  ∀ (y : Field O) (rhs : Slots O), Weak O r rhs → Adj y (rhs []) →
    ∃ jets : Slots O, Weak O r jets ∧ On L (jets []) y ∧
      jetSize r jets ≤ c * (‖y‖ + jetSize r rhs)

private abbrev LocalGain {O : Set Body} (K L : Set Body)
    (Adj : AdjointPred O) (Same : PeriodicResult O) (r : ℕ)
    (cut comm Ns : Field O →L[ℝ] Field O) (D : ℝ) :=
  ∀ (y : Field O) (rhs : Slots O), Weak O r rhs → Adj y (rhs []) →
    ∃ (yjets zjets : Slots O),
      Weak O (r+1) yjets ∧ Weak O r zjets ∧
      yjets [] = cut y ∧ zjets [] = cut (rhs []) - Ns (comm y) ∧
      Adj (yjets []) (zjets []) ∧ Same r (cut y) (cut (rhs []) - Ns (comm y)) ∧
      On L (yjets []) y ∧
      (∀ word, word.length ≤ r+1 → Supported K (yjets word)) ∧
      (∀ word, word.length ≤ r → Supported K (zjets word)) ∧
      ∀ word, word.length ≤ r+1 → ‖yjets word‖ ≤ D * (‖y‖ + jetSize r rhs)

private theorem cutoff_gain {O U K L : Set Body}
    (hU : IsOpen U) (hO : IsOpen O) (hOc : IsCompact (closure O)) (hOU : closure O ⊆ U)
    (hK : IsClosed K) (hL : IsCompact L)
    (Adj : AdjointPred O) (Same : PeriodicResult O)
    (Ns : Field O →L[ℝ] Field O) {invGs : Body → End} (hinv : ContDiffOn ℝ ∞ invGs U)
    (hNs : ∀ t : Field O, (fun x : Body => Ns t x) =ᵐ[flat O] fun x => invGs x (t x))
    (a : Fin 4 → Body → End) (Gt : Body → End)
    (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U) (hGt : ContDiffOn ℝ ∞ Gt U)
    (r : ℕ) (β : Body → ℝ) (hβ : ContDiff ℝ ∞ β) (hβK : tsupport β ⊆ K)
    (hβL : L ⊆ interior {x | β x = 1})
    (cut comm : Field O →L[ℝ] Field O)
    (hcut : ∀ y : Field O, (fun x : Body => cut y x) =ᵐ[flat O] fun x => β x • y x)
    (hcomm : ∀ y : Field O, (fun x : Body => comm y x) =ᵐ[flat O] fun x =>
      ∑ j : Fin 4, (fderiv ℝ β x (dirs j)) • (((a j x).adjoint.comp (Gt x)) (y x)))
    (hAdj : ∀ y z, Adj y z → Adj (cut y) (cut z-Ns (comm y)))
    (gain : ∃ D > (0 : ℝ), ∀ (y : Field O) (rhs : Slots O),
      Supported K y → Weak O r rhs → (∀ word, word.length ≤ r → Supported K (rhs word)) →
      Adj y (rhs []) → ∃ jets : Slots O,
        Weak O (r+1) jets ∧ jets [] = y ∧ Same r y (rhs []) ∧
        ∀ word, word.length ≤ r+1 → ‖jets word‖ ≤ D * (‖y‖ + jetSize r rhs))
    (hLocal : ∃ D > (0 : ℝ), LocalJets Adj r (tsupport β) D) :
    ∃ D > (0 : ℝ), LocalGain K L Adj Same r cut comm Ns D := by
  classical
  let coeffCut (x : Body) : End := β x • ContinuousLinearMap.id ℝ Coeff
  let coeffComm (x : Body) : End :=
    ∑ j : Fin 4, (fderiv ℝ β x (dirs j)) • ((a j x).adjoint.comp (Gt x))
  let coeffFix (x : Body) := (invGs x).comp (coeffComm x)
  have hSmoothCut : ContDiffOn ℝ ∞ coeffCut U :=
    hβ.contDiffOn.smul contDiffOn_const
  have hSmoothComm : ContDiffOn ℝ ∞ coeffComm U := by
    refine ContDiffOn.sum fun j _ => ?_
    exact ((hβ.contDiffOn.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const).smul
      (ac_smooth (ha j) hGt)
  have hSmoothFix : ContDiffOn ℝ ∞ coeffFix U := hinv.clm_comp hSmoothComm
  have hMulCut (y : Field O) : (fun x : Body => cut y x) =ᵐ[flat O]
      fun x => coeffCut x (y x) := by
    simpa [coeffCut] using hcut y
  have hMulFix (y : Field O) : (fun x : Body => (Ns.comp comm) y x) =ᵐ[flat O]
      fun x => coeffFix x (y x) := by
    change (fun x : Body => Ns (comm y) x) =ᵐ[flat O] _
    filter_upwards [hNs (comm y),hcomm y] with x hx hy
    rw [hx,hy]
    simp only [coeffFix, coeffComm, ContinuousLinearMap.comp_apply, sum_apply, smul_apply]
  obtain ⟨Dcut,hDcut,hProductCut⟩ := product_norm hU hO hOc hOU hSmoothCut hMulCut r
  obtain ⟨Dfix,hDfix,hProductFix⟩ := product_norm hU hO hOc hOU hSmoothFix hMulFix r
  obtain ⟨Dlocal,hDlocal,hLocal⟩ := hLocal
  obtain ⟨Dgain,hDgain,hGain⟩ := gain
  let number : ℝ := Fintype.card (Words r)
  let price := Dcut + Dfix * Dlocal
  let cost := 1 + ‖cut‖ + number * price
  have hc : 0 ≤ number := Nat.cast_nonneg _
  have hp : 0 ≤ price := add_nonneg hDcut.le (mul_nonneg hDfix.le hDlocal.le)
  have hcost : 0 < cost := by
    dsimp only [cost]
    linarith [norm_nonneg cut, mul_nonneg hc hp]
  refine ⟨Dgain * cost, mul_pos hDgain hcost, ?_⟩
  intro y rhs hRhs hY
  let budget := ‖y‖ + jetSize r rhs
  have hBudget : 0 ≤ budget := add_nonneg (norm_nonneg _) (jetSize_nonneg _ _)
  obtain ⟨jy,hJy,hSame,hJyNorm⟩ := hLocal y rhs hRhs hY
  obtain ⟨pr,hPr,hPr0,hPrNorm⟩ := hProductCut rhs hRhs
  obtain ⟨er,hEr,hEr0,hErNorm⟩ := hProductFix jy hJy
  have hAgree : comm (jy []) = comm y := by
    apply Lp.ext
    have hSame' := (eq_on_restrict_iff (isClosed_tsupport β).measurableSet (jy []) y).1 hSame
    filter_upwards [hcomm (jy []), hcomm y, hSame'] with x hx hy h
    by_cases hs : x ∈ tsupport β
    · rw [hx,hy,h hs]
    · simp only [hx,hy,fderiv_of_notMem_tsupport ℝ hs,zero_apply,zero_smul,Finset.sum_const_zero]
  let zjets : Slots O := fun w => pr w - er w
  have hZ : Weak O r zjets := weak_sub hOc r hPr hEr
  have hZ0 : zjets [] = cut (rhs []) - Ns (comm y) := by
    change pr [] - er [] = _
    rw [hPr0,hEr0,ContinuousLinearMap.comp_apply,hAgree]
  have hCutSupport (t : Field O) : Supported K (cut t) := by
    filter_upwards [hcut t] with x hx hxK
    have hb : β x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hxK (hβK hs))
    rw [hx,hb,zero_smul]
  have hFixSupport : Supported K (Ns (comm y)) := by
    filter_upwards [hNs (comm y),hcomm y] with x hx hy hxK
    have hs : x ∉ tsupport β := fun h => hxK (hβK h)
    rw [hx,hy]
    simp only [fderiv_of_notMem_tsupport ℝ hs,zero_apply,zero_smul,Finset.sum_const_zero,map_zero]
  have hZSupp0 : Supported K (zjets []) := by
    rw [hZ0]
    filter_upwards [hCutSupport (rhs []), hFixSupport, Lp.coeFn_sub (cut (rhs [])) (Ns (comm y))]
      with x hx hy hxy hxK
    exact hxy.trans (by change cut (rhs []) x - Ns (comm y) x = 0; rw [hx hxK,hy hxK,sub_zero])
  have hZSupp := weak_support hO hOc hK hZ hZSupp0
  have hAdjZ : Adj (cut y) (zjets []) := hZ0.symm ▸ hAdj y (rhs []) hY
  obtain ⟨yjets,hYJets,hY0,hPsh,hYNorm⟩ :=
    hGain (cut y) zjets (hCutSupport y) hZ hZSupp hAdjZ
  have hYSupp := weak_support hO hOc hK hYJets (hY0.symm ▸ hCutSupport y)
  have hOn : On L (yjets []) y := by
    rw [hY0]
    apply (eq_on_restrict_iff hL.isClosed.measurableSet (cut y) y).2
    filter_upwards [hcut y] with x hx hxL
    have hb : β x = 1 :=
      show x ∈ {t : Body | β t = 1} from interior_subset (hβL hxL)
    rw [hx,hb,one_smul]
  refine ⟨yjets,zjets,hYJets,hZ,hY0,hZ0,?_,?_,hOn,hYSupp,hZSupp,?_⟩
  · rw [hY0]
    exact hAdjZ
  · rw [← hZ0]
    exact hPsh
  · intro word hw
    have hTerm (w : List (Fin 4)) (hlen : w.length ≤ r) : ‖zjets w‖ ≤ price * budget := by
      calc
        _ ≤ ‖pr w‖ + ‖er w‖ := norm_sub_le _ _
        _ ≤ Dcut * jetSize r rhs + Dfix * jetSize r jy :=
          add_le_add (hPrNorm w hlen) (hErNorm w hlen)
        _ ≤ Dcut * budget + Dfix * (Dlocal * budget) := add_le_add
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg y)) hDcut.le)
          (mul_le_mul_of_nonneg_left hJyNorm hDfix.le)
        _ = _ := by dsimp only [price]; ring
    have hSize : jetSize r zjets ≤ number * (price * budget) := by
      calc
        _ ≤ ∑ _ : Words r, price * budget := by
          refine Finset.sum_le_sum fun a _ => hTerm _ ?_
          rw [List.length_ofFn]
          exact Nat.le_of_lt_succ a.1.isLt
        _ = _ := by simp [number]
    have hYcut : ‖cut y‖ ≤ ‖cut‖ * budget :=
      (cut.le_opNorm y).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (jetSize_nonneg r rhs)) (norm_nonneg _))
    calc
      _ ≤ Dgain * (‖cut y‖ + jetSize r zjets) := hYNorm word hw
      _ ≤ Dgain * (‖cut‖ * budget + number * (price * budget)) :=
        mul_le_mul_of_nonneg_left (add_le_add hYcut hSize) hDgain.le
      _ ≤ (Dgain * cost) * budget := by
        dsimp only [cost]
        nlinarith [mul_nonneg hDgain.le hBudget]

/-- At order r, we use the order r cut result on a compact set only after
obtaining order r jets on the entire support of that cut. -/
private theorem nested_cutoff_gain {O U K : Set Body}
    (hU : IsOpen U) (hO : IsOpen O) (hOc : IsCompact (closure O)) (hOU : closure O ⊆ U)
    (hK : IsCompact K) (hKO : K ⊆ O)
    (Adj : AdjointPred O) (Same : PeriodicResult O)
    (Ns : Field O →L[ℝ] Field O) {invGs : Body → End} (hinv : ContDiffOn ℝ ∞ invGs U)
    (hNs : ∀ t : Field O, (fun x : Body => Ns t x) =ᵐ[flat O] fun x => invGs x (t x))
    (a : Fin 4 → Body → End) (Gt : Body → End)
    (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U) (hGt : ContDiffOn ℝ ∞ Gt U)
    (newCut : ∀ β : Body → ℝ, ContDiff ℝ ∞ β → HasCompactSupport β → tsupport β ⊆ O →
      ∃ (cut comm : Field O →L[ℝ] Field O),
        (∀ y : Field O, (fun x : Body => cut y x) =ᵐ[flat O] fun x => β x • y x) ∧
        (∀ y : Field O, (fun x : Body => comm y x) =ᵐ[flat O] fun x =>
          ∑ j : Fin 4, (fderiv ℝ β x (dirs j)) • (((a j x).adjoint.comp (Gt x)) (y x))) ∧
        ∀ y z, Adj y z → Adj (cut y) (cut z-Ns (comm y)))
    (gain : ∀ r : ℕ, ∃ D > (0 : ℝ), ∀ (y : Field O) (rhs : Slots O),
      Supported K y → Weak O r rhs → (∀ word, word.length ≤ r → Supported K (rhs word)) →
      Adj y (rhs []) → ∃ jets : Slots O,
        Weak O (r+1) jets ∧ jets [] = y ∧ Same r y (rhs []) ∧
        ∀ word, word.length ≤ r+1 → ‖jets word‖ ≤ D * (‖y‖ + jetSize r rhs)) :
    ∀ (K₀ : Set Body), IsCompact K₀ → K₀ ⊆ interior K →
      ∀ r : ℕ, ∃ D > (0 : ℝ),
        ∃ (β : Body → ℝ) (cut comm : Field O →L[ℝ] Field O),
          ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ interior K ∧
          K₀ ⊆ interior {x | β x = 1} ∧
          (∀ y : Field O, (fun x : Body => cut y x) =ᵐ[flat O] fun x => β x • y x) ∧
          (∀ y : Field O, (fun x : Body => comm y x) =ᵐ[flat O] fun x =>
            ∑ j : Fin 4, (fderiv ℝ β x (dirs j)) • (((a j x).adjoint.comp (Gt x)) (y x))) ∧
          LocalGain K K₀ Adj Same r cut comm Ns D := by
  let Regular (r : ℕ) := ∀ L : Set Body, IsCompact L → L ⊆ interior K →
    ∃ D > (0 : ℝ), LocalJets Adj r L D
  have localized (r : ℕ) (hr : Regular r) (L : Set Body) (hL : IsCompact L)
      (hLK : L ⊆ interior K) :
      ∃ D > (0 : ℝ),
        ∃ (β : Body → ℝ) (cut comm : Field O →L[ℝ] Field O),
          ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ interior K ∧
          L ⊆ interior {x | β x = 1} ∧
          (∀ y : Field O, (fun x : Body => cut y x) =ᵐ[flat O] fun x => β x • y x) ∧
          (∀ y : Field O, (fun x : Body => comm y x) =ᵐ[flat O] fun x =>
            ∑ j : Fin 4, (fderiv ℝ β x (dirs j)) • (((a j x).adjoint.comp (Gt x)) (y x))) ∧
          LocalGain K L Adj Same r cut comm Ns D := by
    obtain ⟨β,hβ,hβc,hβs,hβL⟩ := compact_plateau isOpen_interior hL hLK
    have hβK := hβs.trans interior_subset
    obtain ⟨cut,comm,hcut,hcomm,hAdj⟩ := newCut β hβ hβc (hβK.trans hKO)
    obtain ⟨D,hD,hResult⟩ := cutoff_gain hU hO hOc hOU hK.isClosed hL
      Adj Same Ns hinv hNs a Gt ha hGt r β hβ hβK hβL cut comm hcut hcomm hAdj
      (gain r) (hr (tsupport β) hβc hβs)
    exact ⟨D,hD,β,cut,comm,hβ,hβc,hβs,hβL,hcut,hcomm,hResult⟩
  have allLocal (r : ℕ) : Regular r := by
    induction r with
    | zero =>
      intro L _ _
      let count : ℝ := Fintype.card (Words 0)
      have hcount : 0 ≤ count := Nat.cast_nonneg _
      refine ⟨1+count, by positivity, ?_⟩
      intro y rhs _ _
      let jets : Slots O := fun _ => y
      have hWeak : Weak O 0 jets := by
        intro word i hword
        exact (Nat.not_lt_zero _ hword).elim
      refine ⟨jets,hWeak,Filter.EventuallyEq.rfl,?_⟩
      calc
        jetSize 0 jets = count * ‖y‖ := by simp [jets,count]
        _ ≤ (1+count) * (‖y‖ + jetSize 0 rhs) := by
          have hb : 0 ≤ jetSize 0 rhs := jetSize_nonneg _ _
          nlinarith [norm_nonneg y, mul_nonneg hcount hb]
    | succ r ih =>
      intro L hL hLK
      obtain ⟨D,hD,β,cut,comm,hβ,hβc,hβs,hβL,hcut,hcomm,hLocal⟩ := localized r ih L hL hLK
      let m : ℝ := Fintype.card (Words r)
      let n : ℝ := Fintype.card (Words (r+1))
      have hm : 0 ≤ m := Nat.cast_nonneg _
      have hn : 0 ≤ n := Nat.cast_nonneg _
      have hM : 0 < 1+m := by linarith
      have hN : 0 < 1+n := by linarith
      refine ⟨(1+n) * D * (1+m), mul_pos (mul_pos hN hD) hM, ?_⟩
      intro y rhs hRhs hAdj
      have hWeakR : Weak O r rhs :=
        fun word i hw => hRhs word i (Nat.lt_trans hw (Nat.lt_succ_self r))
      obtain ⟨jets,zjets,hW,_hz,h0,_hz0,_ha,_hEq,hSame,_hy,_hs,hBound⟩ :=
        hLocal y rhs hWeakR hAdj
      refine ⟨jets,hW,hSame,?_⟩
      have hMeasure : jetSize r rhs ≤ m * jetSize (r+1) rhs :=
        jetSize_mono_cost (Nat.le_succ r) rhs
      have hRhsBudget : ‖y‖ + jetSize r rhs ≤ (1+m) * (‖y‖ + jetSize (r+1) rhs) := by
        have hNonneg := jetSize_nonneg (r+1) rhs
        nlinarith [norm_nonneg y, mul_nonneg hm (norm_nonneg y)]
      have hPos : 0 ≤ ‖y‖ + jetSize (r+1) rhs := add_nonneg (norm_nonneg _) (jetSize_nonneg _ _)
      have hSize : jetSize (r+1) jets ≤ n * (D * (‖y‖ + jetSize r rhs)) := by
        calc
          _ ≤ ∑ _ : Words (r+1), D * (‖y‖ + jetSize r rhs) := by
            refine Finset.sum_le_sum fun a _ => hBound _ ?_
            rw [List.length_ofFn]
            exact Nat.le_of_lt_succ a.1.isLt
          _ = _ := by simp [n]
      calc
        _ ≤ n * (D * (‖y‖ + jetSize r rhs)) := hSize
        _ ≤ n * (D * ((1+m) * (‖y‖ + jetSize (r+1) rhs))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRhsBudget hD.le) hn
        _ ≤ _ := by
          nlinarith [mul_nonneg (mul_nonneg hD.le hM.le) hPos]
  intro L hL hLK r
  exact localized r (allLocal r) L hL hLK

theorem the_same_original_physical_weak_adjoint_bootstraps_between_nested_body_cutoffs :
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
    ∃ δ > 0, ∀ (U O : Set E) (g : E → G4)
      (Γ : E → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (Aref : E → Fin 3 → Fin 4 → ℝ) (φ ρ : E → ℝ),
    IsOpen U → IsOpen O → IsCompact (closure O) → closure O ⊆ U → U ⊆ box →
    ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ Γ U →
    ContDiffOn ℝ ∞ Aref U → ContDiffOn ℝ ∞ φ U → ContDiffOn ℝ ∞ ρ U →
    (∀ x ∈ U, (g x).PosDef ∧ ‖g x - 1‖ < δ ∧ 0 < φ x ∧ 0 < ρ x) →
    let ψ := fun x : E => Real.sqrt (ρ x)
    let weight := fun x : E => φ x / ψ x
    let Aphys := fun (j : Fin 4) (x : E) => a (g x) j
    let cov := fun (j : Fin 4) (x : E) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (fun (r s : I) =>
        (if r.2 = s.2 then ∑ c : Fin 3, κ r.1 c s.1 * Aref x c j else 0) -
        (if r.1 = s.1 then Γ x j r.2 s.2 else 0))
    let lower := fun x => ∑ j : Fin 4, (Aphys j x).comp
      (cov j x + (fderiv ℝ weight x (d j) / weight x) • ContinuousLinearMap.id ℝ C)
    ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ closure O ⊆ interior {x : E | θ x = 1} ∧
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

          let flat := (volume : Measure E).restrict O
          let F := Lp C 2 flat
          let deltaLocal := fun (j : Fin 4) (v : E → C) x => fderiv ℝ v x (d j)
          let Weak := fun (r : ℕ) (jets : List (Fin 4) → F) =>
            ∀ (word : List (Fin 4)) (i : Fin 4), word.length < r →
              ∀ v : E → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
                (∫ x : E, inner ℝ (jets (i::word) x) (v x) ∂flat) =
                  -(∫ x : E, inner ℝ (jets word x) (deltaLocal i v x) ∂flat);
          let slot := fun (r : ℕ) (j : Fin 4) =>
            (⟨⟨1, by omega⟩, fun _ => j⟩ : Words (r + 1))
          ∃ (periodize : F →L[ℝ] H) (restrictBody : H →L[ℝ] F),
            (∀ u : F, (fun z : T => periodize u z) =ᵐ[ν]
              fun z => O.indicator (fun x : E => u x) (readBox z)) ∧
            (∀ u : H, (fun x : E => restrictBody u x) =ᵐ[flat] fun x => u (toT x)) ∧
            restrictBody.comp periodize = ContinuousLinearMap.id ℝ F ∧
            (∀ u : F, ‖periodize u‖^2 = ((w^4)⁻¹) * ‖u‖^2) ∧
            ∀ (K : Set E), IsCompact K → K ⊆ O →
              ∃ (χ : E → ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
                K ⊆ interior {x : E | χ x = 1} ∧
              ∃ (Cut : ∀ r : ℕ, S r →L[ℝ] S r)
                (Ph Psh : ∀ r : ℕ, S (r + 1) →L[ℝ] S r),
                (∀ r (u : S r), (fun z : T => Jr r (Cut r u) z) =ᵐ[ν]
                  fun z => χ (readBox z) • Jr r u z) ∧
                (∀ r (u : S r) (a : Words r), ∀ᵐ z : T ∂ν, readBox z ∉ tsupport χ →
                  WithLp.ofLp (Cut r u : G r) a z = 0) ∧
                (∀ r (u : S (r + 1)),
                  ∃ u1 : S1, J u1 = Jr (r + 1) u ∧
                    (∀ j : Fin 4, WithLp.ofLp (u1 : W1) (some j) = WithLp.ofLp (u : G (r + 1)) (slot r j)) ∧
                    Jr r (Ph r u) = P u1 ∧ Jr r (Psh r u) = Pstar u1) ∧
                ∀ (A : Fin 4 → F →L[ℝ] F) (B : F →L[ℝ] F),
                  (∀ j (u : F), (fun x : E => A j u x) =ᵐ[flat] fun x => Aphys j x (u x)) →
                  (∀ u : F, (fun x : E => B u x) =ᵐ[flat] fun x => lower x (u x)) →
                  let Q := fun (jets : List (Fin 4) → F) =>
                    (∑ j : Fin 4, A j (jets [j])) + B (jets []);
                  (∀ r : ℕ,
                    (∀ (jets : List (Fin 4) → F), Weak (r+1) jets →
                      (∀ word, word.length ≤ r+1 → ∀ᵐ x : E ∂flat, x ∉ K → jets word x = 0) →
                      ∃ u : S (r+1),
                        (∀ a : Words (r+1),
                          WithLp.ofLp (u : G (r+1)) a = periodize (jets (List.ofFn a.2))) ∧
                        ‖u‖^2 = ((w^4)⁻¹) * ∑ a : Words (r+1), ‖jets (List.ofFn a.2)‖^2 ∧
                        Jr r (Ph r u) = periodize (Q jets) ∧
                        ∃ out : List (Fin 4) → F,
                          Weak r out ∧ out [] = Q jets ∧
                          (∀ a : Words r, periodize (out (List.ofFn a.2)) =
                            WithLp.ofLp (Ph r u : G r) a) ∧
                          (∀ word, word.length ≤ r → ∀ᵐ x : E ∂flat, x ∉ tsupport χ → out word x = 0)) ∧
                    (∀ u : S (r+1),
                      (∀ a : Words (r+1), ∀ᵐ z : T ∂ν, readBox z ∉ K →
                        WithLp.ofLp (u : G (r+1)) a z = 0) →
                      ∃ jets : List (Fin 4) → F,
                        Weak (r+1) jets ∧
                        (∀ a : Words (r+1), jets (List.ofFn a.2) =
                          restrictBody (WithLp.ofLp (u : G (r+1)) a)) ∧
                        (∀ word, word.length ≤ r+1 → ∀ᵐ x : E ∂flat, x ∉ K → jets word x = 0) ∧
                        restrictBody (Jr r (Ph r u)) = Q jets)) ∧
                  ∀ (Gs Gt : E → M),
                    ContDiffOn ℝ ∞ Gs U → ContDiffOn ℝ ∞ Gt U →
                    (∀ x ∈ U, (Gs x).adjoint = Gs x ∧ (Gt x).adjoint = Gt x) →
                    (∀ x ∈ U, ∀ z : C, z ≠ 0 →
                      0 < inner ℝ (Gs x z) z ∧ 0 < inner ℝ (Gt x z) z) →
                    ∀ (Ms Ns Mt Nt : F →L[ℝ] F),
                    (∀ f : F, (fun x : E => Ms f x) =ᵐ[flat] fun x => Gs x (f x)) →
                    (∀ f : F, (fun x : E => Mt f x) =ᵐ[flat] fun x => Gt x (f x)) →
                    Ms.comp Ns = ContinuousLinearMap.id ℝ F →
                    Ns.comp Ms = ContinuousLinearMap.id ℝ F →
                    Mt.comp Nt = ContinuousLinearMap.id ℝ F →
                    Nt.comp Mt = ContinuousLinearMap.id ℝ F →
                    let Test := fun (v : E → C) =>
                      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
                    let Pair := F × (Fin 4 → F);
                    let Core := {u : Pair | ∃ v : E → C, Test v ∧
                      ((fun x : E => u.1 x) =ᵐ[flat] v) ∧
                      ∀ j, (fun x : E => u.2 j x) =ᵐ[flat] deltaLocal j v};
                    let Q1 := fun (u : Pair) => (∑ j : Fin 4, A j (u.2 j)) + B u.1;
                    let Adj := fun (y z : F) =>
                      ∀ u ∈ closure Core, inner ℝ (Q1 u) (Mt y) = inner ℝ u.1 (Ms z);
                    let supported := fun (f : F) => ∀ᵐ x : E ∂flat, x ∉ K → f x = 0;
                    (∀ y z : F, supported y → supported z →
                      (Adj y z ↔ ∃ v : S1, J v = periodize (Mt y) ∧ Pstar v = periodize (Ms z))) ∧
                    (∀ r : ℕ, ∃ Cr > (0 : ℝ), ∀ (jets : List (Fin 4) → F),
                      Weak (r+1) jets → (∀ word, word.length ≤ r+1 → supported (jets word)) →
                      ∃ (v : S (r+1)) (out : List (Fin 4) → F),
                        Jr (r+1) v = periodize (Mt (jets [])) ∧
                        Jr r (Psh r v) = periodize (Ms (out [])) ∧
                        Weak r out ∧ Adj (jets []) (out []) ∧
                        (∀ word, word.length ≤ r → ∀ᵐ x : E ∂flat, x ∉ tsupport χ → out word x = 0) ∧
                        ∀ word, word.length ≤ r →
                          ‖out word‖ ≤ Cr * ∑ a : Words (r+1), ‖jets (List.ofFn a.2)‖) ∧
                    (∀ r : ℕ, ∃ Cr > (0 : ℝ), ∀ (y : F) (rhs : List (Fin 4) → F),
                      supported y → Weak r rhs →
                      (∀ word, word.length ≤ r → supported (rhs word)) → Adj y (rhs []) →
                      ∃ (v : S (r+1)) (yjets : List (Fin 4) → F),
                        Weak (r+1) yjets ∧ yjets [] = y ∧
                        Jr (r+1) v = periodize (Mt y) ∧
                        Jr r (Psh r v) = periodize (Ms (rhs [])) ∧
                        (∀ word, word.length ≤ r+1 →
                          ∀ᵐ x : E ∂flat, x ∉ tsupport χ → yjets word x = 0) ∧
                        ∀ word, word.length ≤ r+1 →
                          ‖yjets word‖ ≤ Cr * (‖y‖ + ∑ a : Words r, ‖rhs (List.ofFn a.2)‖)) ∧
                     ∀ (K₀ : Set E), IsCompact K₀ → K₀ ⊆ interior K →
                       ∀ r : ℕ, ∃ Cr > (0 : ℝ),
                         ∃ (β : E → ℝ) (cut comm : F →L[ℝ] F),
                           ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ interior K ∧
                           K₀ ⊆ interior {x : E | β x = 1} ∧
                           (∀ y : F, (fun x : E => cut y x) =ᵐ[flat] fun x => β x • y x) ∧
                           (∀ y : F, (fun x : E => comm y x) =ᵐ[flat] fun x =>
                             ∑ j : Fin 4, (fderiv ℝ β x (d j)) •
                               (((Aphys j x).adjoint.comp (Gt x)) (y x))) ∧
                           ∀ (y : F) (rhs : List (Fin 4) → F), Weak r rhs → Adj y (rhs []) →
                             ∃ (v : S (r+1)) (yjets zjets : List (Fin 4) → F),
                               Weak (r+1) yjets ∧ Weak r zjets ∧
                               yjets [] = cut y ∧ zjets [] = cut (rhs []) - Ns (comm y) ∧
                               Adj (yjets []) (zjets []) ∧
                               Jr (r+1) v = periodize (Mt (cut y)) ∧
                               Jr r (Psh r v) = periodize (Ms (cut (rhs []) - Ns (comm y))) ∧
                               ((fun x : E => yjets [] x) =ᵐ[flat.restrict K₀] fun x => y x) ∧
                               (∀ word, word.length ≤ r+1 → supported (yjets word)) ∧
                               (∀ word, word.length ≤ r → supported (zjets word)) ∧
                               ∀ word, word.length ≤ r+1 →
                                 ‖yjets word‖ ≤ Cr * (‖y‖ + ∑ a : Words r, ‖rhs (List.ofFn a.2)‖) := by
  intro E _I _C _M _G4 d _w box closedBox _haarBox _Hodge _b _raw _a a0 _T _ν _readBox _toT
    _H _W1 _W2 _fc _mult _jet1 _jet2 κ
  obtain ⟨δ,hδ,hBody⟩ :=
    OriginalASDPhysicalBodyWeakAdjointRaisesTheSameJets.the_same_original_physical_weak_body_adjoint_gains_one_jet_order κ
  refine ⟨δ,hδ,?_⟩
  intro U O g Γ Aref φ ρ hU hO hCompact hClosure hUbox hg hΓ hAref hφ hρ hData
     _ψ _weight Aphys _cov lower
  obtain ⟨θ,hθ,hθCompact,hθSupport,hθBounds,hθOne,h1⟩ :=
    hBody U O g Γ Aref φ ρ hU hO hCompact hClosure hUbox hg hΓ hAref hφ hρ hData
  obtain ⟨Aper,Bper,hAper,hBper,hPeriodic,hCoeff,hSmall,hRead,hReadInverse,h2⟩ := h1
  obtain ⟨S1,S2,hS1Closed,hS2Closed,hS1,hS2,h3⟩ := h2
  obtain ⟨J,I21,P,Pstar,hJInj,hJ,hI21,hP,hPstar,hPair,hCore,hEstimate,hGraph,h4⟩ := h3
  obtain ⟨S,hSClosed,hS,h5⟩ := h4
  obtain ⟨Jr,hJrInj,hJr,hDown,h6⟩ := h5
  obtain ⟨periodize,restrictBody,hPeriodize,hRestrict,hLeft,hNorm,hCompactBody⟩ := h6
  refine ⟨θ,hθ,hθCompact,hθSupport,hθBounds,hθOne,Aper,Bper,hAper,hBper,
    hPeriodic,hCoeff,hSmall,hRead,hReadInverse,?_⟩
  refine ⟨S1,S2,hS1Closed,hS2Closed,hS1,hS2,J,I21,P,Pstar,
    hJInj,hJ,hI21,hP,hPstar,hPair,hCore,hEstimate,hGraph,?_⟩
  intro _Words _G _zword _mword _jeth
  refine ⟨S,hSClosed,hS,Jr,hJrInj,hJr,hDown,?_⟩
  intro _flat _F _deltaLocal _Weak _slot
  refine ⟨periodize,restrictBody,hPeriodize,hRestrict,hLeft,hNorm,?_⟩
  intro K hK hKO
  obtain ⟨χ,hχ,hχCompact,hχSupport,hχOne,Cut,Ph,Psh,hCutValue,hCutSupport,hHighRows,hOps⟩ :=
    hCompactBody K hK hKO
  refine ⟨χ,hχ,hχCompact,hχSupport,hχOne,Cut,Ph,Psh,hCutValue,hCutSupport,hHighRows,?_⟩
  intro A B hA hB _Q
  obtain ⟨hPrimal,hGram⟩ := hOps A B hA hB
  refine ⟨hPrimal,?_⟩
  intro Gs Gt hGs hGt hGramSym hGramPos Ms Ns Mt Nt hMs hMt hMsNs hNsMs hMtNt hNtMt
    _Test _Pair _Core _Q1 Adj _supported
  obtain ⟨hAdjChar,hAdjForward,hAdjGain⟩ :=
    hGram Gs Gt hGs hGt hGramSym hGramPos Ms Ns Mt Nt hMs hMt hMsNs hNsMs hMtNt hNtMt
  refine ⟨hAdjChar,hAdjForward,hAdjGain,?_⟩
  let V := U ∩ interior {x : E | θ x = 1}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hOV : closure O ⊆ V := fun x hx => ⟨hClosure hx,hθOne hx⟩
  have hMatch (x : E) (hx : x ∈ V) : (∀ j, Aper j x = Aphys j x) ∧ Bper x = lower x := by
    have hone : θ x = 1 :=
      show x ∈ {t : E | θ t = 1} from interior_subset hx.2
    have hbox : x ∈ closedBox := fun j => Ioo_subset_Icc_self (hUbox hx.1 j)
    obtain ⟨h0,h1⟩ := hCoeff x hbox
    constructor
    · intro j
      rw [h0 j,hone,one_smul,add_comm (a0 j),sub_add_cancel]
    · rw [h1,hone,one_smul]
  have hAphys (j : Fin 4) : ContDiffOn ℝ ∞ (Aphys j) V :=
    (hAper j).contDiffOn.congr (fun x hx => ((hMatch x hx).1 j).symm)
  have hLower : ContDiffOn ℝ ∞ lower V :=
    hBper.contDiffOn.congr (fun x hx => (hMatch x hx).2.symm)
  have hGsV := hGs.mono (show V ⊆ U from inter_subset_left)
  have hGtV := hGt.mono (show V ⊆ U from inter_subset_left)
  have symV := fun x (hx : x ∈ V) => hGramSym x hx.1
  have posV := fun x (hx : x ∈ V) => hGramPos x hx.1
  obtain ⟨invGs,hinvGs,hInvVal⟩ :=
    pointwise_inverse_of_left_inverse (volume : Measure Body) hV hO hCompact hOV hGsV
      (fun x hx c hc => (posV x hx c hc).1) hMs hNsMs
  obtain ⟨_,_,_,_,hAdjRows⟩ :=
    OriginalASDPhysicalBodyHasItsExactClosedWeakAdjoint.the_same_original_body_coefficients_have_their_exact_closed_weak_adjoint_and_cutoff
      V O hV hO hCompact hOV Aphys lower Gs Gt hAphys hLower hGsV hGtV symV posV
      A B Ms Ns Mt hA hB hMs hMt hMsNs hNsMs
  obtain ⟨_,_,_,_,_,_,_,hCut⟩ := hAdjRows
  let Same : PeriodicResult O := fun r y rhs =>
    ∃ v : S (r+1), Jr (r+1) v = periodize (Mt y) ∧
      Jr r (Psh r v) = periodize (Ms rhs)
  have gain (r : ℕ) : ∃ D > (0 : ℝ), ∀ (y : Field O) (rhs : Slots O),
      Supported K y → Weak O r rhs → (∀ word, word.length ≤ r → Supported K (rhs word)) →
      Adj y (rhs []) → ∃ jets : Slots O,
        Weak O (r+1) jets ∧ jets [] = y ∧ Same r y (rhs []) ∧
        ∀ word, word.length ≤ r+1 → ‖jets word‖ ≤ D * (‖y‖ + jetSize r rhs) := by
    obtain ⟨D,hD,hG⟩ := hAdjGain r
    refine ⟨D,hD,?_⟩
    intro y rhs hy hr hs ha
    obtain ⟨v,jets,hW,h0,hyr,hzr,_hsupp,hNorm⟩ := hG y rhs hy hr hs ha
    exact ⟨jets,hW,h0,⟨v,hyr,hzr⟩,hNorm⟩
  have localized := nested_cutoff_gain hV hO hCompact hOV hK hKO Adj Same Ns
    hinvGs hInvVal Aphys Gt hAphys hGtV hCut gain
  intro K₀ hK₀ hK₀K r
  obtain ⟨D,hD,β,cut,comm,hβ,hβc,hβs,hβK₀,hcut,hcomm,hLocal⟩ :=
    localized K₀ hK₀ hK₀K r
  refine ⟨D,hD,β,cut,comm,hβ,hβc,hβs,hβK₀,hcut,hcomm,?_⟩
  intro y rhs hr hAdj
  obtain ⟨yjets,zjets,hy,hz,hy0,hz0,hCorrected,hPeriod,hLocalY,hySupp,hzSupp,hBound⟩ :=
    hLocal y rhs hr hAdj
  obtain ⟨v,hYr,hZr⟩ := hPeriod
  exact ⟨v,yjets,zjets,hy,hz,hy0,hz0,hCorrected,hYr,hZr,hLocalY,hySupp,hzSupp,hBound⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAdjointBootstrapsOnItsSameNestedCutoffs
