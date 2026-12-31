import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalPrimalBodyAndPeriodicGraphAreTheSame
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAdjointBootstrapsOnItsSameNestedCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDActualPeriodicBodyHighGraphHasBothCompactCutoffCommutators
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs

open private Body Coeff End Slots Words flat dirs Weak On Supported jetSize
  jetSize_nonneg norm_le_jetSize jetSize_mono_cost weak_sub weak_support product_norm eq_on_restrict_iff
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAdjointBootstrapsOnItsSameNestedCutoffs
open private compact_plateau lp_sum_ae local_row_ae periodized_primal_row periodized_support
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalPrimalBodyAndPeriodicGraphAreTheSame
open private direction pairing pairing_toLp weak_leibniz_step
  sum_sq_le_sq_sum le_of_sq_le_sq word_in_range
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyWeakAdjointRaisesTheSameJets
open private bounded_mul_on_window flat_isFiniteMeasure
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyHasItsExactClosedWeakAdjoint
open private orderedDerivative_smooth test_memLp test_derivative
  from KnotHolonomy.ProofExecution20261113.OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets

private abbrev BodyLp (O : Set Body) := Lp Coeff 2 (flat O)
private abbrev Word := List (Fin 4)
private abbrev Row (O : Set Body) := Slots O → BodyLp O

private theorem weak_add {O : Set Body} (hOc : IsCompact (closure O)) (r : ℕ)
    {a b : Slots O} (ha : Weak O r a) (hb : Weak O r b) :
    Weak O r (fun w => a w + b w) := by
  let _ : IsFiniteMeasure (flat O) := flat_isFiniteMeasure (volume : Measure Body) hOc
  intro w i hw v hv hvc hvs
  have htest : ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O := ⟨hv,hvc,hvs⟩
  have hDiff := test_derivative htest i
  have hMem : MemLp v 2 (flat O) := test_memLp htest
  have hMemD : MemLp (direction dirs i v) 2 (flat O) := test_memLp hDiff
  have hadd (x y : BodyLp O) (v : Body → Coeff) (hv : MemLp v 2 (flat O)) :
      pairing (flat O) (x + y) v = pairing (flat O) x v + pairing (flat O) y v := by
    simp only [pairing_toLp _ hv, inner_add_left]
  change pairing (flat O) (a (i::w) + b (i::w)) v =
    -pairing (flat O) (a w + b w) (direction dirs i v)
  rw [hadd _ _ _ hMem, hadd _ _ _ hMemD, ha w i hw v hv hvc hvs, hb w i hw v hv hvc hvs]
  ring

private theorem weak_eq_of_zero_eq {O : Set Body} (hO : IsOpen O)
    (hOc : IsCompact (closure O)) {r : ℕ} {x y : Slots O}
    (hx : Weak O r x) (hy : Weak O r y) (h0 : x [] = y []) :
    ∀ w, w.length ≤ r → x w = y w := by
  let z : Slots O := fun w => x w - y w
  have hz : Weak O r z := weak_sub hOc r hx hy
  have hzero : Supported (∅ : Set Body) (z []) := by
    have he : z [] = 0 := sub_eq_zero.mpr h0
    rw [he]
    exact (Lp.coeFn_zero Coeff 2 (flat O)).mono (fun _ h _ => h)
  intro w hw
  have h := weak_support hO hOc isClosed_empty hz hzero w hw
  have he : z w = 0 := by
    apply Lp.ext
    filter_upwards [h,Lp.coeFn_zero Coeff 2 (flat O)] with p hp he
    exact (hp (Set.notMem_empty p)).trans he.symm
  exact sub_eq_zero.mp he

private theorem first_cut_leibniz {O : Set Body} (hO : IsOpen O)
    (hOc : IsCompact (closure O)) (β : Body → ℝ) (hβ : ContDiff ℝ ∞ β)
    (cut : BodyLp O →L[ℝ] BodyLp O)
    (hcut : ∀ y : BodyLp O, (fun x : Body => cut y x) =ᵐ[flat O] fun x => β x • y x) :
    ∀ x₁ : Slots O, Weak O 1 x₁ →
      ∃ y : Slots O, Weak O 1 y ∧ y [] = cut (x₁ []) ∧
        ∀ j : Fin 4, (fun x : Body => y [j] x) =ᵐ[flat O]
          fun x => β x • x₁ [j] x + (direction dirs j β x) • x₁ [] x := by
  classical
  let _ : IsFiniteMeasure (flat O) := flat_isFiniteMeasure (volume : Measure Body) hOc
  let a (x : Body) : End := β x • ContinuousLinearMap.id ℝ Coeff
  have ha : ContDiff ℝ ∞ a := hβ.smul contDiff_const
  have haD (j : Fin 4) : ContDiff ℝ ∞ (direction dirs j a) :=
    (ha.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply contDiff_const
  have hDeriv (j : Fin 4) (x : Body) (y : Coeff) :
      direction dirs j a x y = (direction dirs j β x) • y := by
    have hβx := hβ.differentiable (by simp) x
    change fderiv ℝ (fun x => β x • ContinuousLinearMap.id ℝ Coeff) x (dirs j) y = _
    rw [fderiv_smul_const hβx (ContinuousLinearMap.id ℝ Coeff)]
    simp only [smulRight_apply, smul_apply, id_apply, direction]
  choose D hD using fun j => bounded_mul_on_window (volume : Measure Body) hO hOc
    (subset_univ (closure O)) (haD j).continuous.continuousOn
  intro x₁ hx
  let y (w : Word) : BodyLp O := match w with
    | [] => cut (x₁ [])
    | j :: _ => cut (x₁ [j]) + D j (x₁ [])
  have hPoint (j : Fin 4) : (fun x : Body => y [j] x) =ᵐ[flat O]
      fun x => β x • x₁ [j] x + (direction dirs j β x) • x₁ [] x := by
    filter_upwards [Lp.coeFn_add (cut (x₁ [j])) (D j (x₁ [])), hcut (x₁ [j]), hD j (x₁ [])]
      with x ht h₁ h₂
    exact ht.trans (by rw [Pi.add_apply, h₁, h₂, hDeriv])
  refine ⟨y, ?_, rfl, hPoint⟩
  intro w j hw v hv hvc hvs
  have hw₀ : w = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst w
  have htest : ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O := ⟨hv,hvc,hvs⟩
  have hvLp : MemLp v 2 (flat O) := test_memLp htest
  have h0 : ∀ u : BodyLp O, (fun x : Body => cut u x) =ᵐ[flat O] fun x => a x (u x) :=
    fun u => by simpa only [a, smul_apply, id_apply] using hcut u
  have hPair := weak_leibniz_step dirs j (volume : Measure Body) isOpen_univ hO
    (subset_univ O) ha.contDiffOn (h0 (x₁ [])) (h0 (x₁ [j])) (hD j (x₁ []))
    (hx [] j (by simp)) hv hvc hvs
  change pairing (flat O) (cut (x₁ [j]) + D j (x₁ [])) v =
    -pairing (flat O) (cut (x₁ [])) (direction dirs j v)
  simpa only [pairing_toLp _ hvLp, inner_add_left] using hPair

private theorem compact_cut_data {O : Set Body} (hO : IsOpen O)
    (hOc : IsCompact (closure O))
    (a aper : Fin 4 → Body → End) (b : Body → End)
    (hAper : ∀ j, ContDiff ℝ ∞ (aper j))
    (hCoeff : ∀ x ∈ O, ∀ j, aper j x = a j x)
    (A : Fin 4 → BodyLp O →L[ℝ] BodyLp O) (B : BodyLp O →L[ℝ] BodyLp O)
    (hA : ∀ j (y : BodyLp O), (fun x : Body => A j y x) =ᵐ[flat O] fun x => a j x (y x))
    (hB : ∀ y : BodyLp O, (fun x : Body => B y x) =ᵐ[flat O] fun x => b x (y x))
    (β : Body → ℝ) (hβ : ContDiff ℝ ∞ β) :
    let Q : Row O := fun x₁ => (∑ j : Fin 4, A j (x₁ [j])) + B (x₁ []);
    let ac (x : Body) : End := β x • ContinuousLinearMap.id ℝ Coeff;
    let ad (x : Body) : End := ∑ j : Fin 4, (direction dirs j β x) • aper j x;
    ∃ cut comm : BodyLp O →L[ℝ] BodyLp O,
      ContDiff ℝ ∞ ac ∧ ContDiff ℝ ∞ ad ∧
      (∀ y : BodyLp O, (fun x : Body => cut y x) =ᵐ[flat O] fun x => ac x (y x)) ∧
      (∀ y : BodyLp O, (fun x : Body => comm y x) =ᵐ[flat O] fun x => ad x (y x)) ∧
      (∀ y : BodyLp O, (fun x : Body => cut y x) =ᵐ[flat O] fun x => β x • y x) ∧
      (∀ y : BodyLp O, (fun x : Body => comm y x) =ᵐ[flat O] fun x =>
        ∑ j : Fin 4, (direction dirs j β x) • (a j x (y x))) ∧
      ∀ x₁ : Slots O, Weak O 1 x₁ →
        ∃ y : Slots O, Weak O 1 y ∧ y [] = cut (x₁ []) ∧ Q y = cut (Q x₁) + comm (x₁ []) := by
  intro Q ac ad
  have hac : ContDiff ℝ ∞ ac := hβ.smul contDiff_const
  have had : ContDiff ℝ ∞ ad := by
    refine ContDiff.sum fun j _ => ?_
    have hj : ContDiff ℝ ∞ (direction dirs j β) :=
      orderedDerivative_smooth hβ [j]
    exact hj.smul (hAper j)
  obtain ⟨cut,hCut⟩ := bounded_mul_on_window (volume : Measure Body) hO hOc
    (subset_univ (closure O)) hac.continuous.continuousOn
  obtain ⟨comm,hComm⟩ := bounded_mul_on_window (volume : Measure Body) hO hOc
    (subset_univ (closure O)) had.continuous.continuousOn
  have hcut (u : BodyLp O) : (fun x : Body => cut u x) =ᵐ[flat O] fun x => β x • u x := by
    simpa only [ac, smul_apply, id_apply] using hCut u
  have hcomm (u : BodyLp O) : (fun x : Body => comm u x) =ᵐ[flat O] fun x =>
      ∑ j : Fin 4, (direction dirs j β x) • a j x (u x) := by
    filter_upwards [hComm u, ae_restrict_mem (μ := (volume : Measure Body)) hO.measurableSet]
      with x hx hxO
    simpa only [ad, sum_apply, smul_apply, hCoeff x hxO] using hx
  refine ⟨cut,comm,hac,had,hCut,hComm,hcut,hcomm,?_⟩
  intro x₁ hx
  obtain ⟨y, hy, hy₀, hShift⟩ := first_cut_leibniz hO hOc β hβ cut hcut x₁ hx
  refine ⟨y,hy,hy₀,?_⟩
  have hq (v : Slots O) : (fun x : Body => Q v x) =ᵐ[flat O]
      fun x => (∑ j : Fin 4, a j x (v [j] x)) + b x (v [] x) :=
    local_row_ae A B a b hA hB (fun j => v [j]) (v [])
  have hAll := eventually_all.2 hShift
  apply Lp.ext
  filter_upwards [hq y,hq x₁,hAll,hcut (x₁ []),hcut (Q x₁),hcomm (x₁ []),
    Lp.coeFn_add (cut (Q x₁)) (comm (x₁ []))] with x hY hX hD hZ hCutQ hCommX hAdd
  rw [hY, hAdd, Pi.add_apply, hCutQ, hCommX, hX, hy₀, hZ]
  simp only [hD,map_add,map_smul,Finset.sum_add_distrib,Finset.smul_sum,smul_add]
  abel

local instance bodyHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
private abbrev Torus := UnitAddTorus (Fin 4)
private abbrev μT := (volume : Measure Torus)
private abbrev HaarLp := Lp Coeff 2 μT
private abbrev G (r : ℕ) := PiLp 2 (fun _ : Words r => HaarLp)
private abbrev Graph := ∀ r : ℕ, Submodule ℝ (G r)
private abbrev zeroWord (r : ℕ) : Words r := ⟨⟨0,Nat.succ_pos r⟩, fun i => Fin.elim0 i⟩
private abbrev firstWord (r : ℕ) (j : Fin 4) : Words (r+1) := ⟨⟨1,by omega⟩, fun _ => j⟩

private abbrev lowSlots {O : Set Body} (r : ℕ) (z : G r) (p : BodyLp O →L[ℝ] HaarLp) (f : Slots O) :=
  ∀ a : Words r, WithLp.ofLp z a = p (f (List.ofFn a.2))

private abbrev torusSupport (readBox : Torus → Body) (K : Set Body) (r : ℕ) (z : G r) :=
  ∀ a : Words r, ∀ᵐ t ∂μT, readBox t ∉ K → WithLp.ofLp z a t = 0

private abbrev weakSupport {O : Set Body} (r : ℕ) (K : Set Body) (f : Slots O) :=
  ∀ w, w.length ≤ r → Supported K (f w)

private abbrev ExactTransport {O : Set Body} (S : Graph) (readBox : Torus → Body)
    (p : BodyLp O →L[ℝ] HaarLp) (back : HaarLp →L[ℝ] BodyLp O) (scale : ℝ) :=
  ∀ (r : ℕ) (L : Set Body), IsCompact L → L ⊆ O →
    (∀ jets : Slots O, Weak O r jets → weakSupport r L jets →
      ∃ z : S r, lowSlots r z p jets ∧
        ‖z‖ ^ 2 = scale * ∑ a : Words r, ‖jets (List.ofFn a.2)‖ ^ 2) ∧
    ∀ z : S r, torusSupport readBox L r z →
      ∃ jets : Slots O, Weak O r jets ∧
        (∀ a : Words r, jets (List.ofFn a.2) = back (WithLp.ofLp (z : G r) a)) ∧
        weakSupport r L jets ∧
        ∀ a : Words r, p (jets (List.ofFn a.2)) = WithLp.ofLp (z : G r) a

private abbrev SamePeriodic {O : Set Body} :=
  ℕ → Slots O → Slots O → Prop

private abbrev CompactGain {O : Set Body} (K : Set Body) (Q : Row O) (same : @SamePeriodic O) :=
  ∀ r : ℕ, ∃ c > (0 : ℝ),
    ∀ (x₁ rhs : Slots O), Weak O 1 x₁ → Supported K (x₁ []) →
      Weak O r rhs → weakSupport r K rhs → Q x₁ = rhs [] →
      ∃ x : Slots O, Weak O (r+1) x ∧ x [] = x₁ [] ∧ Q x = rhs [] ∧
        weakSupport (r+1) K x ∧ same r x rhs ∧
        ∀ w, w.length ≤ r+1 → ‖x w‖ ≤ c * (‖x₁ []‖ + jetSize r rhs)

private theorem sqrt_norm_periodize {O : Set Body} {scale : ℝ} (hscale : 0 ≤ scale)
    (p : BodyLp O →L[ℝ] HaarLp) (hp : ∀ f : BodyLp O, ‖p f‖ ^ 2 = scale * ‖f‖ ^ 2)
    (f : BodyLp O) : ‖p f‖ = Real.sqrt scale * ‖f‖ := by
  calc
    ‖p f‖ = Real.sqrt (‖p f‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := by rw [hp, Real.sqrt_mul hscale, Real.sqrt_sq (norm_nonneg _)]

private theorem sqrt_norm_graph {O : Set Body} {scale : ℝ} (hscale : 0 ≤ scale)
    {S : Graph} {r : ℕ} {z : S r} {rhs : Slots O}
    (hz : ‖z‖ ^ 2 = scale * ∑ a : Words r, ‖rhs (List.ofFn a.2)‖ ^ 2) :
    ‖z‖ ≤ Real.sqrt scale * jetSize r rhs := by
  apply le_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (jetSize_nonneg _ _))
  calc
    ‖z‖ ^ 2 = scale * ∑ a : Words r, ‖rhs (List.ofFn a.2)‖ ^ 2 := hz
    _ ≤ scale * (jetSize r rhs) ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum _ (fun _ => norm_nonneg _)) hscale
    _ = (Real.sqrt scale * jetSize r rhs) ^ 2 :=
      by rw [mul_pow,Real.sq_sqrt hscale]

private theorem recover_compact_primal_gain {O K : Set Body} (hO : IsOpen O)
    (hOc : IsCompact (closure O)) (hK : IsCompact K) (hKO : K ⊆ O)
    (Q : Row O) (hCong : ∀ x y : Slots O, x [] = y [] →
      (∀ j : Fin 4, x [j] = y [j]) → Q x = Q y)
    (S : Graph) (Jr : ∀ r, S r →L[ℝ] HaarLp) (hJrI : ∀ r, Injective (Jr r))
    (hJr : ∀ r (z : S r), Jr r z = WithLp.ofLp (z : G r) (zeroWord r))
    (Cut : ∀ r, S r →L[ℝ] S r) (Ph : ∀ r, S (r+1) →L[ℝ] S r)
    (readBox : Torus → Body) (χ : Body → ℝ) (hχK : ∀ x ∈ K, χ x = 1)
    (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O)
    (hCut : ∀ r (u : S r), (fun t : Torus => Jr r (Cut r u) t) =ᵐ[μT]
      fun t => χ (readBox t) • Jr r u t)
    (hSupportCut : ∀ r (u : S r), torusSupport readBox (tsupport χ) r (Cut r u))
    (periodize : BodyLp O →L[ℝ] HaarLp) (back : HaarLp →L[ℝ] BodyLp O)
    (hLeft : ∀ u, back (periodize u) = u)
    (scale : ℝ) (hscale : 0 < scale) (hNorm : ∀ u, ‖periodize u‖ ^ 2 = scale * ‖u‖ ^ 2)
    (hSupport : ∀ u, Supported K u →
      ∀ᵐ t ∂μT, readBox t ∉ K → periodize u t = 0)
    (hTrans : ExactTransport S readBox periodize back scale)
    (hForward : ∀ r (jets : Slots O), Weak O (r+1) jets → weakSupport (r+1) K jets →
      ∃ z : S (r+1), lowSlots (r+1) z periodize jets ∧
        Jr r (Ph r z) = periodize (Q jets))
    (hRise : ∀ r, ∃ c > (0 : ℝ), ∀ (x₁ rhs : Slots O),
      Weak O 1 x₁ → weakSupport 1 K x₁ → Weak O r rhs → weakSupport r K rhs →
      Q x₁ = rhs [] →
      ∃ z : S (r+1), Jr (r+1) z = periodize (x₁ []) ∧
        ‖z‖ ≤ Real.sqrt scale * (c * (‖x₁ []‖ + jetSize r rhs))) :
    CompactGain K Q (fun r x f => ∃ z : S (r+1),
      lowSlots (r+1) z periodize x ∧ lowSlots r (Ph r z) periodize f) := by
  intro r
  obtain ⟨c,hc,hLift⟩ := hRise r
  refine ⟨c,hc,?_⟩
  intro x₁ rhs hX hx0 hR hRS hQ
  obtain ⟨z,hZero,hBound⟩ := hLift x₁ rhs hX (weak_support hO hOc hK.isClosed hX hx0) hR hRS hQ
  have hFzero : ∀ᵐ t ∂μT, readBox t ∉ K → Jr (r+1) z t = 0 := by rw [hZero]; exact hSupport _ hx0
  have hFixed : Cut (r+1) z = z := by
    apply hJrI (r+1)
    apply Lp.ext
    filter_upwards [hCut (r+1) z,hFzero] with t ht hs
    by_cases h : readBox t ∈ K
    · rw [ht,hχK _ h,one_smul]
    · rw [ht,hs h,smul_zero]
  have hzSupp : torusSupport readBox (tsupport χ) (r+1) z := by
    simpa only [hFixed] using hSupportCut (r+1) z
  obtain ⟨x,hXw,hSlots,_,hReturned⟩ := (hTrans (r+1) (tsupport χ) hχc hχO).2 z hzSupp
  have hX0 : x [] = x₁ [] := by
    calc
      x [] = back (WithLp.ofLp (z : G (r+1)) (zeroWord (r+1))) := by
        simpa only [zeroWord,List.ofFn_zero] using hSlots (zeroWord (r+1))
      _ = back (periodize (x₁ [])) := congrArg back ((hJr (r+1) z).symm.trans hZero)
      _ = x₁ [] := hLeft _
  have hxSupp : weakSupport (r+1) K x := weak_support hO hOc hK.isClosed hXw (hX0.symm ▸ hx0)
  have hXlow : Weak O 1 x := fun w i hw => hXw w i (by omega)
  have hFirst : ∀ j : Fin 4, x [j] = x₁ [j] :=
    fun j => weak_eq_of_zero_eq hO hOc hXlow hX hX0 [j] (by simp)
  have hQx : Q x = rhs [] := (hCong x x₁ hX0 hFirst).trans hQ
  obtain ⟨v,hv,hOut⟩ := hForward r x hXw hxSupp
  obtain ⟨p,hp,_⟩ := (hTrans r K hK hKO).1 rhs hR hRS
  have he : Ph r v = p := by
    apply hJrI r
    rw [hOut,hQx,hJr,hp (zeroWord r)]
    rfl
  refine ⟨x,hXw,hX0,hQx,hxSupp,⟨v,hv,?_⟩,?_⟩
  · simpa only [he] using hp
  · intro w hw
    obtain ⟨a,ha⟩ := word_in_range w hw
    have hs : ‖periodize (x w)‖ ≤ ‖z‖ := by
      rw [← ha,hReturned a]
      exact PiLp.norm_apply_le (p := 2) (z : G (r+1)) a
    rw [sqrt_norm_periodize hscale.le periodize hNorm] at hs
    exact le_of_mul_le_mul_left (hs.trans hBound) (Real.sqrt_pos.2 hscale)

private abbrev LocalJets {O : Set Body} (Q : Row O) (r : ℕ) (L : Set Body) (D : ℝ) :=
  ∀ x₁ rhs : Slots O, Weak O 1 x₁ → Weak O r rhs → Q x₁ = rhs [] →
    ∃ y : Slots O, Weak O r y ∧ On L (y []) (x₁ []) ∧
      jetSize r y ≤ D * (jetSize 1 x₁ + jetSize r rhs)

private abbrev LocalPrimalGain {O : Set Body} (Q : Row O) (same : @SamePeriodic O)
    (r : ℕ) (K L : Set Body) (cut comm : BodyLp O →L[ℝ] BodyLp O) (D : ℝ) :=
  ∀ x₁ rhs : Slots O, Weak O 1 x₁ → Weak O r rhs → Q x₁ = rhs [] →
    ∃ x f : Slots O, Weak O (r+1) x ∧ Weak O r f ∧
      x [] = cut (x₁ []) ∧ f [] = cut (rhs []) + comm (x₁ []) ∧ Q x = f [] ∧
      On L (x []) (x₁ []) ∧ weakSupport (r+1) K x ∧ weakSupport r K f ∧ same r x f ∧
      ∀ w, w.length ≤ r+1 → ‖x w‖ ≤ D * (jetSize 1 x₁ + jetSize r rhs)

private theorem localize_primal_gain {O K L : Set Body} (hO : IsOpen O)
    (hOc : IsCompact (closure O)) (hK : IsClosed K) (hL : IsCompact L)
    (Q : Row O) (same : @SamePeriodic O) (gain : CompactGain K Q same)
    (r : ℕ) (a : Fin 4 → Body → End) (β : Body → ℝ)
    (hβK : tsupport β ⊆ K) (hβL : L ⊆ interior {x | β x = 1})
    (cut comm : BodyLp O →L[ℝ] BodyLp O)
    (hcut : ∀ u : BodyLp O, (fun x : Body => cut u x) =ᵐ[flat O] fun x => β x • u x)
    (hcomm : ∀ u : BodyLp O, (fun x : Body => comm u x) =ᵐ[flat O] fun x =>
      ∑ j : Fin 4, (direction dirs j β x) • a j x (u x))
    (hLeib : ∀ x₁ : Slots O, Weak O 1 x₁ →
       ∃ y : Slots O, Weak O 1 y ∧ y [] = cut (x₁ []) ∧ Q y = cut (Q x₁) + comm (x₁ []))
    (hCutProduct : ∃ D > (0 : ℝ), ∀ jets : Slots O, Weak O r jets →
       ∃ out : Slots O, Weak O r out ∧ out [] = cut (jets []) ∧
         ∀ w, w.length ≤ r → ‖out w‖ ≤ D * jetSize r jets)
    (hCommProduct : ∃ D > (0 : ℝ), ∀ jets : Slots O, Weak O r jets →
       ∃ out : Slots O, Weak O r out ∧ out [] = comm (jets []) ∧
         ∀ w, w.length ≤ r → ‖out w‖ ≤ D * jetSize r jets)
    (hLocal : ∃ D > (0 : ℝ), LocalJets Q r (tsupport β) D) :
    ∃ D > (0 : ℝ), LocalPrimalGain Q same r K L cut comm D := by
  obtain ⟨D₁,hD₁,hProductCut⟩ := hCutProduct
  obtain ⟨D₂,hD₂,hProductComm⟩ := hCommProduct
  obtain ⟨D₃,hD₃,hPrior⟩ := hLocal
  obtain ⟨D,hD,hGain⟩ := gain r
  let number : ℝ := Fintype.card (Words r)
  let price := D₁ + D₂ * D₃
  let cost := 1 + ‖cut‖ + number * price
  have hc : 0 ≤ number := Nat.cast_nonneg _
  have hp : 0 ≤ price := add_nonneg hD₁.le (mul_nonneg hD₂.le hD₃.le)
  have hcost : 0 < cost := by
    dsimp only [cost]
    linarith [norm_nonneg cut, mul_nonneg hc hp]
  refine ⟨D * cost,mul_pos hD hcost,?_⟩
  intro x₁ rhs hx₁ hR hQ
  let budget := jetSize 1 x₁ + jetSize r rhs
  have hBudget : 0 ≤ budget := add_nonneg (jetSize_nonneg _ _) (jetSize_nonneg _ _)
  obtain ⟨p,hP,hP0,hPNorm⟩ := hProductCut rhs hR
  obtain ⟨jy,hJy,hSame,hJyNorm⟩ := hPrior x₁ rhs hx₁ hR hQ
  obtain ⟨e,hE,hE0,hENorm⟩ := hProductComm jy hJy
  have hCommEq : comm (jy []) = comm (x₁ []) := by
    apply Lp.ext
    have hSame' := (eq_on_restrict_iff (isClosed_tsupport β).measurableSet (jy []) (x₁ [])).1 hSame
    filter_upwards [hcomm (jy []), hcomm (x₁ []), hSame'] with x hx hy h
    by_cases hs : x ∈ tsupport β
    · rw [hx,hy,h hs]
    · simp only [hx,hy,direction,fderiv_of_notMem_tsupport ℝ hs,zero_apply,zero_smul,Finset.sum_const_zero]
  let f : Slots O := fun w => p w + e w
  have hF : Weak O r f := weak_add hOc r hP hE
  have hF0 : f [] = cut (rhs []) + comm (x₁ []) := by
    change p [] + e [] = _
    rw [hP0,hE0,hCommEq]
  have hCutSupport (t : BodyLp O) : Supported K (cut t) := by
    filter_upwards [hcut t] with x hx hxK
    have hb : β x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hxK (hβK hs))
    rw [hx,hb,zero_smul]
  have hCommSupport (t : BodyLp O) : Supported K (comm t) := by
    filter_upwards [hcomm t] with x hx hxK
    have hs : x ∉ tsupport β := fun h => hxK (hβK h)
    simp only [hx,direction,fderiv_of_notMem_tsupport ℝ hs,zero_apply,zero_smul,Finset.sum_const_zero]
  have hFS0 : Supported K (f []) := by
    rw [hF0]
    filter_upwards [hCutSupport (rhs []), hCommSupport (x₁ []),
      Lp.coeFn_add (cut (rhs [])) (comm (x₁ []))] with x hx hy hxy hxK
    exact hxy.trans (by change cut (rhs []) x + comm (x₁ []) x = 0; rw [hx hxK,hy hxK,add_zero])
  have hFS := weak_support hO hOc hK hF hFS0
  obtain ⟨y,hy,hY0,hQy⟩ := hLeib x₁ hx₁
  have hQy' : Q y = f [] := by rw [hQy,hQ,hF0]
  have hYS : Supported K (y []) := hY0.symm ▸ hCutSupport (x₁ [])
  obtain ⟨x,hX,hX0,hQx,hXS,hPeriodic,hXNorm⟩ := hGain y f hy hYS hF hFS hQy'
  have hCutX : x [] = cut (x₁ []) := hX0.trans hY0
  have hOn : On L (x []) (x₁ []) := by
    rw [hCutX]
    apply (eq_on_restrict_iff hL.isClosed.measurableSet (cut (x₁ [])) (x₁ [])).2
    filter_upwards [hcut (x₁ [])] with x hx hxL
    have hb : β x = 1 := show x ∈ {t : Body | β t = 1} from interior_subset (hβL hxL)
    rw [hx,hb,one_smul]
  refine ⟨x,f,hX,hF,hCutX,hF0,hQx,hOn,hXS,hFS,hPeriodic,?_⟩
  intro word hw
  have hTerm (w : Word) (hlen : w.length ≤ r) : ‖f w‖ ≤ price * budget := by
    calc
      _ ≤ ‖p w‖ + ‖e w‖ := norm_add_le _ _
      _ ≤ D₁ * jetSize r rhs + D₂ * jetSize r jy :=
        add_le_add (hPNorm w hlen) (hENorm w hlen)
      _ ≤ D₁ * budget + D₂ * (D₃ * budget) := add_le_add
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (jetSize_nonneg 1 x₁)) hD₁.le)
        (mul_le_mul_of_nonneg_left hJyNorm hD₂.le)
      _ = _ := by dsimp only [price]; ring
  have hSize : jetSize r f ≤ number * (price * budget) := by
    calc
      _ ≤ ∑ _ : Words r, price * budget := by
        refine Finset.sum_le_sum fun a _ => hTerm _ ?_
        rw [List.length_ofFn]
        exact Nat.le_of_lt_succ a.1.isLt
      _ = _ := by simp [number]
  have hy0 : ‖x₁ []‖ ≤ budget := (norm_le_jetSize (r := 1) x₁ [] (by simp)).trans
    (le_add_of_nonneg_right (jetSize_nonneg r rhs))
  have hYcut : ‖y []‖ ≤ ‖cut‖ * budget := by
    rw [hY0]
    exact (cut.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy0 (norm_nonneg _))
  calc
    _ ≤ D * (‖y []‖ + jetSize r f) := hXNorm word hw
    _ ≤ D * (‖cut‖ * budget + number * (price * budget)) :=
      mul_le_mul_of_nonneg_left (add_le_add hYcut hSize) hD.le
    _ ≤ (D * cost) * budget := by
      dsimp only [cost]
      nlinarith [mul_nonneg hD.le hBudget]

private theorem nested_primal_gain {O K : Set Body} (hO : IsOpen O)
    (hOc : IsCompact (closure O)) (hK : IsCompact K) (hKO : K ⊆ O)
    (aper a : Fin 4 → Body → End) (b : Body → End)
    (hAper : ∀ j, ContDiff ℝ ∞ (aper j))
    (hCoeff : ∀ x ∈ O, ∀ j, aper j x = a j x)
    (A : Fin 4 → BodyLp O →L[ℝ] BodyLp O) (B : BodyLp O →L[ℝ] BodyLp O)
    (hA : ∀ j (y : BodyLp O), (fun x : Body => A j y x) =ᵐ[flat O] fun x => a j x (y x))
    (hB : ∀ y : BodyLp O, (fun x : Body => B y x) =ᵐ[flat O] fun x => b x (y x))
    (same : @SamePeriodic O) :
    let Q : Row O := fun x₁ => (∑ j : Fin 4, A j (x₁ [j])) + B (x₁ []);
    CompactGain K Q same →
    ∀ (L : Set Body), IsCompact L → L ⊆ interior K → ∀ r : ℕ,
      ∃ D > (0 : ℝ), ∃ (β : Body → ℝ) (cut comm : BodyLp O →L[ℝ] BodyLp O),
        ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ interior K ∧
        L ⊆ interior {x | β x = 1} ∧
        (∀ y : BodyLp O, (fun x : Body => cut y x) =ᵐ[flat O] fun x => β x • y x) ∧
        (∀ y : BodyLp O, (fun x : Body => comm y x) =ᵐ[flat O] fun x =>
          ∑ j : Fin 4, (direction dirs j β x) • a j x (y x)) ∧
        LocalPrimalGain Q same r K L cut comm D := by
  intro Q gain
  let Regular (r : ℕ) := ∀ L : Set Body, IsCompact L → L ⊆ interior K →
    ∃ D > (0 : ℝ), LocalJets Q r L D
  have localized (r : ℕ) (hr : Regular r) (L : Set Body) (hL : IsCompact L)
      (hLK : L ⊆ interior K) :
      ∃ D > (0 : ℝ), ∃ (β : Body → ℝ) (cut comm : BodyLp O →L[ℝ] BodyLp O),
        ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ interior K ∧
        L ⊆ interior {x | β x = 1} ∧
        (∀ y : BodyLp O, (fun x : Body => cut y x) =ᵐ[flat O] fun x => β x • y x) ∧
        (∀ y : BodyLp O, (fun x : Body => comm y x) =ᵐ[flat O] fun x =>
          ∑ j : Fin 4, (direction dirs j β x) • a j x (y x)) ∧
        LocalPrimalGain Q same r K L cut comm D := by
    obtain ⟨β,hβ,hβc,hβs,hβL⟩ := compact_plateau isOpen_interior hL hLK
    have hβK := hβs.trans interior_subset
    obtain ⟨cut,comm,hSmoothC,hSmoothD,hC,hD,hcut,hcomm,hLeib⟩ :=
      compact_cut_data hO hOc a aper b hAper hCoeff A B hA hB β hβ
    have hCutProd := product_norm isOpen_univ hO hOc (subset_univ (closure O))
      hSmoothC.contDiffOn hC r
    have hΓ := product_norm isOpen_univ hO hOc (subset_univ (closure O))
      hSmoothD.contDiffOn hD r
    obtain ⟨C,hC,hResult⟩ := localize_primal_gain hO hOc hK.isClosed hL Q same gain
      r a β hβK hβL cut comm hcut hcomm hLeib hCutProd hΓ (hr (tsupport β) hβc hβs)
    exact ⟨C,hC,β,cut,comm,hβ,hβc,hβs,hβL,hcut,hcomm,hResult⟩
  have allLocal (r : ℕ) : Regular r := by
    induction r with
    | zero =>
      intro L _ _
      let count : ℝ := Fintype.card (Words 0)
      have hcount : 0 ≤ count := Nat.cast_nonneg _
      refine ⟨1+count,by positivity,?_⟩
      intro x₁ rhs _ _ _
      let jets : Slots O := fun _ => x₁ []
      have hWeak : Weak O 0 jets := by
        intro word i hword
        exact (Nat.not_lt_zero _ hword).elim
      refine ⟨jets,hWeak,EventuallyEq.rfl,?_⟩
      have hZero := norm_le_jetSize (r := 1) x₁ [] (by simp)
      calc
        jetSize 0 jets = count * ‖x₁ []‖ := by simp [jets,count]
        _ ≤ (1+count) * (jetSize 1 x₁ + jetSize 0 rhs) := by
          nlinarith [mul_nonneg hcount (jetSize_nonneg 0 rhs),jetSize_nonneg 0 rhs,
            jetSize_nonneg 1 x₁,mul_le_mul_of_nonneg_left hZero hcount]
    | succ r ih =>
      intro L hL hLK
      obtain ⟨D,hD,β,cut,comm,hβ,hβc,hβs,hβL,hcut,hcomm,hLocal⟩ := localized r ih L hL hLK
      let m : ℝ := Fintype.card (Words r)
      let n : ℝ := Fintype.card (Words (r+1))
      have hm : 0 ≤ m := Nat.cast_nonneg _
      have hn : 0 ≤ n := Nat.cast_nonneg _
      have hM : 0 < 1+m := by linarith
      have hN : 0 < 1+n := by linarith
      refine ⟨(1+n) * D * (1+m),mul_pos (mul_pos hN hD) hM,?_⟩
      intro x₁ rhs hx₁ hRhs hQ
      have hWeakR : Weak O r rhs := fun word i hw => hRhs word i (Nat.lt_trans hw (Nat.lt_succ_self r))
      obtain ⟨x,f,hX,_hf,_hx0,_hf0,_hQx,hSame,_hxS,_hfS,_hPeriod,hNorm⟩ :=
        hLocal x₁ rhs hx₁ hWeakR hQ
      refine ⟨x,hX,hSame,?_⟩
      have hMeasure : jetSize r rhs ≤ m * jetSize (r+1) rhs :=
        jetSize_mono_cost (Nat.le_succ r) rhs
      have hBudget : jetSize 1 x₁ + jetSize r rhs ≤
          (1+m) * (jetSize 1 x₁ + jetSize (r+1) rhs) := by
        nlinarith [jetSize_nonneg (r+1) rhs,mul_nonneg hm (jetSize_nonneg 1 x₁)]
      have hPos : 0 ≤ jetSize 1 x₁ + jetSize (r+1) rhs :=
        add_nonneg (jetSize_nonneg _ _) (jetSize_nonneg _ _)
      have hSize : jetSize (r+1) x ≤ n * (D * (jetSize 1 x₁ + jetSize r rhs)) := by
        calc
          _ ≤ ∑ _ : Words (r+1), D * (jetSize 1 x₁ + jetSize r rhs) := by
            refine Finset.sum_le_sum fun a _ => hNorm _ ?_
            rw [List.length_ofFn]
            exact Nat.le_of_lt_succ a.1.isLt
          _ = _ := by simp [n]
      calc
        _ ≤ n * (D * (jetSize 1 x₁ + jetSize r rhs)) := hSize
        _ ≤ n * (D * ((1+m) * (jetSize 1 x₁ + jetSize (r+1) rhs))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBudget hD.le) hn
        _ ≤ _ := by
          nlinarith [mul_nonneg (mul_nonneg hD.le hM.le) hPos]
  intro L hL hLK r
  exact localized r (allLocal r) L hL hLK

theorem the_same_density_conjugated_primal_body_solution_bootstraps_between_nested_cutoffs :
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
                  ∀ (K₀ : Set E), IsCompact K₀ → K₀ ⊆ interior K →
                    ∀ r : ℕ, ∃ Cr > (0 : ℝ),
                      ∃ (β : E → ℝ) (cut comm : F →L[ℝ] F),
                        ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ interior K ∧
                        K₀ ⊆ interior {x : E | β x = 1} ∧
                        (∀ u : F, (fun x : E => cut u x) =ᵐ[flat] fun x => β x • u x) ∧
                        (∀ u : F, (fun x : E => comm u x) =ᵐ[flat] fun x =>
                          ∑ j : Fin 4, (fderiv ℝ β x (d j)) • (Aphys j x (u x))) ∧
                        ∀ (x₁ rhs : List (Fin 4) → F), Weak 1 x₁ → Weak r rhs →
                          Q x₁ = rhs [] →
                          ∃ (v : S (r+1)) (xjet fjet : List (Fin 4) → F),
                            Weak (r+1) xjet ∧ Weak r fjet ∧
                            xjet [] = cut (x₁ []) ∧
                            fjet [] = cut (rhs []) + comm (x₁ []) ∧ Q xjet = fjet [] ∧
                            ((fun x : E => xjet [] x) =ᵐ[flat.restrict K₀] fun x => x₁ [] x) ∧
                            (∀ word, word.length ≤ r+1 → ∀ᵐ x : E ∂flat, x ∉ K → xjet word x = 0) ∧
                            (∀ word, word.length ≤ r → ∀ᵐ x : E ∂flat, x ∉ K → fjet word x = 0) ∧
                            (∀ a : Words (r+1), WithLp.ofLp (v : G (r+1)) a =
                              periodize (xjet (List.ofFn a.2))) ∧
                            (∀ a : Words r, WithLp.ofLp (Ph r v : G r) a =
                              periodize (fjet (List.ofFn a.2))) ∧
                            ∀ word, word.length ≤ r+1 →
                              ‖xjet word‖ ≤ Cr * ((∑ a : Words 1, ‖x₁ (List.ofFn a.2)‖) +
                                ∑ a : Words r, ‖rhs (List.ofFn a.2)‖)
:= by
  classical
  intro E I C M G4 d w box closedBox haarBox Hodge b raw a a0 T ν readBox toT H W1 W2
    fc mult jet1 jet2 κ
  obtain ⟨δ₁,hδ₁,hBody⟩ :=
    OriginalASDPhysicalPrimalBodyAndPeriodicGraphAreTheSame.the_same_density_conjugated_primal_body_has_its_actual_periodic_high_graph κ
  obtain ⟨δ₂,hδ₂,hFourier⟩ :=
    OriginalASDActualPeriodicBodyHighGraphHasBothCompactCutoffCommutators.the_same_actual_periodic_body_cutoff_has_all_order_primal_and_dual_compact_defects κ
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro U O g Γ Aref φ ρ hU hO hCompact hClosure hUbox hg hΓ hAref hφ hρ hData
    ψ weight Aphys cov lower
  have hData₁ (x : E) (hx : x ∈ U) :
      (g x).PosDef ∧ ‖g x - 1‖ < δ₁ ∧ 0 < φ x ∧ 0 < ρ x :=
    ⟨(hData x hx).1, (hData x hx).2.1.trans_le (min_le_left _ _), (hData x hx).2.2⟩
  have hψ : ContDiffOn ℝ ∞ ψ U := hρ.sqrt (fun x hx => (hData x hx).2.2.2.ne')
  have hψPos (x : E) (hx : x ∈ U) : 0 < ψ x := Real.sqrt_pos.2 (hData x hx).2.2.2
  have hWeight : ContDiffOn ℝ ∞ weight U := hφ.div hψ (fun x hx => (hψPos x hx).ne')
  have hData₂ (x : E) (hx : x ∈ U) :
      (g x).PosDef ∧ ‖g x - 1‖ < δ₂ ∧ 0 < weight x :=
    ⟨(hData x hx).1,(hData x hx).2.1.trans_le (min_le_right _ _),
      div_pos (hData x hx).2.2.1 (hψPos x hx)⟩
  obtain ⟨θ,hθ,hθc,hθs,hθ01,hθ1,Aper,Bper,hAper,hBper,hPeriodic,hCoeff,hSmall,hRead,hReader,
    S1,S2,hS1c,hS2c,hS1,hS2,J,I21,P,Pstar,hJin,hJ,hI21,hP,hPstar,hPair,hCore,hEstimate,hGraph,
    S,hSc,hS,Jr,hJrin,hJr,hDown,periodize,back,hPeriodize,hBack,hLeft,hNorm,hCompactBody⟩ :=
    hBody U O g Γ Aref φ ρ hU hO hCompact hClosure hUbox hg hΓ hAref hφ hρ hData₁
  obtain ⟨θ',_hθ',_hθ'c,_hθ's,_hθ'01,hθ'1,Aper',Bper',_hAper',_hBper',_hPeriodic',
    hCoeff',_hSmall',_hRead',_hReader',S1',_S2',_hS1c',_hS2c',_hS1',_hS2',
    J',_I21',P',Pstar',_hJin',_hJ',_hI21',hP',_hPstar',hPair',_hCore',_hEstimate',_hGraph',
    S',_hSc',hS',Jr',_hJrin',hJr',_hDown',hCut'⟩ :=
    hFourier U (closure O) g Γ Aref weight hU hCompact hClosure hUbox hg hΓ hAref hWeight hData₂
  refine ⟨θ,hθ,hθc,hθs,hθ01,hθ1,Aper,Bper,hAper,hBper,hPeriodic,hCoeff,hSmall,hRead,hReader,?_⟩
  refine ⟨S1,S2,hS1c,hS2c,hS1,hS2,J,I21,P,Pstar,hJin,hJ,hI21,hP,hPstar,hPair,hCore,hEstimate,hGraph,?_⟩
  intro Words G zword mword jeth
  refine ⟨S,hSc,hS,Jr,hJrin,hJr,hDown,?_⟩
  intro flat F deltaLocal Weak slot
  refine ⟨periodize,back,hPeriodize,hBack,hLeft,hNorm,?_⟩
  have hOU : O ⊆ U := subset_closure.trans hClosure
  have hOBox : O ⊆ box := hOU.trans hUbox
  have hOHaar : O ⊆ haarBox := fun x hx j => Ioo_subset_Ioc_self (hOBox hx j)
  have hMatch (x : E) (hx : x ∈ O) :
      (∀ j, Aper j x = Aphys j x) ∧ Bper x = lower x := by
    have hOne : θ x = 1 := show x ∈ {y : E | θ y = 1} from interior_subset (hθ1 (subset_closure hx))
    obtain ⟨hA,hB⟩ := hCoeff x (fun j => Ioo_subset_Icc_self (hOBox hx j))
    constructor
    · intro j
      rw [hA j,hOne,one_smul,add_comm (a0 j),sub_add_cancel]
    · rw [hB,hOne,one_smul]
  have hMatch' (x : E) (hx : x ∈ O) :
      (∀ j, Aper' j x = Aphys j x) ∧ Bper' x = lower x := by
    have hOne : θ' x = 1 := show x ∈ {y : E | θ' y = 1} from interior_subset (hθ'1 (subset_closure hx))
    obtain ⟨hA,hB⟩ := hCoeff' x (fun j => Ioo_subset_Icc_self (hOBox hx j))
    constructor
    · intro j
      rw [hA j,hOne,one_smul,add_comm (a0 j),sub_add_cancel]
    · rw [hB,hOne,one_smul]
  obtain ⟨periodize₀,back₀,hP₀,hB₀,_,_,_,hTransport₀⟩ :=
    OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph.the_same_supported_body_weak_jets_and_periodic_fourier_graph_are_exactly_equivalent
      hRead hReader S hS O hO hOBox
  have hPeriodizeEq : periodize₀ = periodize := by
    ext f : 1
    exact Lp.ext ((hP₀ f).trans (hPeriodize f).symm)
  have hBackEq : back₀ = back := by
    ext f : 1
    exact Lp.ext ((hB₀ f).trans (hBack f).symm)
  have hTransport : ExactTransport S readBox periodize back ((w ^ 4)⁻¹) := by
    rw [hPeriodizeEq,hBackEq] at hTransport₀
    intro r L hL hLO
    obtain ⟨fwd,ret⟩ := hTransport₀ r L hL hLO
    constructor
    · intro jets hw hs
      obtain ⟨z,hz,hn⟩ := fwd jets hw hs
      refine ⟨z,fun a => hz a,hn⟩
    · intro z hz
      obtain ⟨jets,hw,ha,hs,hv⟩ := ret z hz
      exact ⟨jets,hw,ha,hs,hv⟩
  have hLeftApply (u : F) : back (periodize u) = u := DFunLike.congr_fun hLeft u
  have hZeroWord (r : ℕ) : List.ofFn (zword r).2 = [] := List.ofFn_zero
  have hFirstWord (r : ℕ) (j : Fin 4) : List.ofFn (slot r j).2 = [j] := by
    change List.ofFn (fun _ : Fin 1 => j) = [j]
    rw [List.ofFn_succ,List.ofFn_zero]
  let rebase (r : ℕ) (z : S r) : S' r := ⟨(z : G r), (hS' r _).2 ((hS r _).1 z.property)⟩
  let restore (r : ℕ) (z : S' r) : S r := ⟨(z : G r), (hS r _).2 ((hS' r _).1 z.property)⟩
  have hRebase (r : ℕ) (z : S r) : Jr' r (rebase r z) = Jr r z := by
    rw [hJr',hJr]
  have hRestore (r : ℕ) (z : S' r) : Jr r (restore r z) = Jr' r z := by
    rw [hJr,hJr']
  intro K hK hKO
  obtain ⟨χ,hχ,hχc,hχs,hχ1,Cut,Ph,Psh,hCutValue,hCutSupport,hHighRows,hOps⟩ :=
    hCompactBody K hK hKO
  refine ⟨χ,hχ,hχc,hχs,hχ1,Cut,Ph,Psh,hCutValue,hCutSupport,hHighRows,?_⟩
  have hχRegion : tsupport χ ⊆ interior {x : E | θ' x = 1} ∩ U := fun x hx =>
    ⟨hθ'1 (subset_closure (hχs hx)),hOU (hχs hx)⟩
  obtain ⟨_Cut',Ph',Psh',_hCutValue',_hCutSupport',_hCoreχ',hHighRows',_hDefects',hGain'⟩ :=
    hCut' χ hχ hχc hχRegion
  intro A B hA hB Q
  have hOpsAB := hOps A B hA hB
  refine ⟨hOpsAB,?_⟩
  have hQRow (x₁ : List (Fin 4) → F) : (fun x : E => Q x₁ x) =ᵐ[flat]
      fun x => (∑ j : Fin 4, Aphys j x (x₁ [j] x)) + lower x (x₁ [] x) :=
    local_row_ae A B Aphys lower hA hB (fun j => x₁ [j]) (x₁ [])
  have hQCong (x y : List (Fin 4) → F) (he : x [] = y []) (hj : ∀ j : Fin 4, x [j] = y [j]) :
      Q x = Q y := by simp only [Q,he,hj]
  have hScale : 0 < (w ^ 4)⁻¹ := inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) _)
  have hRise (r : ℕ) : ∃ c > (0 : ℝ),
      ∀ x₁ rhs : List (Fin 4) → F, Weak 1 x₁ → weakSupport 1 K x₁ →
        Weak r rhs → weakSupport r K rhs → Q x₁ = rhs [] →
        ∃ z : S (r+1), Jr (r+1) z = periodize (x₁ []) ∧
          ‖z‖ ≤ Real.sqrt ((w ^ 4)⁻¹) * (c * (‖x₁ []‖ + jetSize r rhs)) := by
    obtain ⟨c,hc,hG⟩ := hGain' r
    refine ⟨c,hc,?_⟩
    intro x₁ rhs hx hxs hr hrs he
    obtain ⟨x,hxSlots,_⟩ := (hTransport 1 K hK hKO).1 x₁ hx hxs
    obtain ⟨f,hfSlots,hfNorm⟩ := (hTransport r K hK hKO).1 rhs hr hrs
    obtain ⟨u,hu,hu1,_,_⟩ := hHighRows 0 x
    obtain ⟨u',hu',hu1',_,_⟩ := hHighRows' 0 (rebase 1 x)
    have hx0 : Jr 1 x = periodize (x₁ []) := by
      rw [hJr]
      simpa only [hZeroWord] using hxSlots (zword 1)
    have hJ0 : J u = periodize (x₁ []) := hu.trans hx0
    have hJ0' : J' u' = periodize (x₁ []) := hu'.trans ((hRebase 1 x).trans hx0)
    have hJ1 (j : Fin 4) : WithLp.ofLp (u : W1) (some j) = periodize (x₁ [j]) := by
      rw [hu1]
      simpa only [hFirstWord] using hxSlots (slot 0 j)
    have hJ1' (j : Fin 4) : WithLp.ofLp (u' : W1) (some j) = periodize (x₁ [j]) := by
      rw [hu1']
      change WithLp.ofLp (x : G 1) (slot 0 j) = _
      simpa only [hFirstWord] using hxSlots (slot 0 j)
    have hPOld : P u = periodize (Q x₁) :=
      periodized_primal_row hO.measurableSet hOHaar hRead periodize hPeriodize Aper Aphys Bper lower
        hMatch (fun j => x₁ [j]) (x₁ []) (Q x₁) (P u) (hQRow x₁)
        (by simpa only [hJ0,hJ1] using hP u)
    have hPNew : P' u' = periodize (Q x₁) :=
      periodized_primal_row hO.measurableSet hOHaar hRead periodize hPeriodize Aper' Aphys Bper' lower
        hMatch' (fun j => x₁ [j]) (x₁ []) (Q x₁) (P' u') (hQRow x₁)
        (by simpa only [hJ0',hJ1'] using hP' u')
    have hSameP : P' u' = P u := hPNew.trans hPOld.symm
    have hF0 : Jr' r (rebase r f) = periodize (rhs []) := by
      rw [hRebase,hJr]
      simpa only [hZeroWord] using hfSlots (zword r)
    obtain ⟨z,hZ,hNormZ⟩ := (hG (periodize (x₁ [])) (rebase r f)).1 (by
      intro v
      rw [← hJ0',hF0,← he,← hPOld,← hSameP]
      exact (hPair' u' v).symm)
    have hfNorm' : ‖rebase r f‖ ≤ Real.sqrt ((w ^ 4)⁻¹) * jetSize r rhs :=
      sqrt_norm_graph hScale.le hfNorm
    refine ⟨restore (r+1) z,(hRestore _ z).trans hZ,?_⟩
    change ‖z‖ ≤ _
    calc
      _ ≤ c * (‖rebase r f‖ + ‖periodize (x₁ [])‖) := hNormZ
      _ ≤ c * (Real.sqrt ((w ^ 4)⁻¹) * jetSize r rhs +
          Real.sqrt ((w ^ 4)⁻¹) * ‖x₁ []‖) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hfNorm' (sqrt_norm_periodize hScale.le periodize hNorm _).le) hc.le
      _ = _ := by ring
  let Same : @SamePeriodic O := fun r x f =>
    ∃ z : S (r+1), lowSlots (r+1) z periodize x ∧ lowSlots r (Ph r z) periodize f
  have gain : CompactGain K Q Same := by
    apply recover_compact_primal_gain hO hCompact hK hKO Q hQCong S Jr hJrin hJr Cut Ph readBox χ
      (fun x hx => show x ∈ {y : E | χ y = 1} from interior_subset (hχ1 hx)) hχc hχs
      hCutValue hCutSupport periodize back hLeftApply _ hScale hNorm
    · intro u hu
      exact periodized_support hO.measurableSet hOHaar hRead (hPeriodize u) hu
    · exact hTransport
    · intro r jets hj hs
      obtain ⟨u,hu,_,hv,_⟩ := (hOpsAB r).1 jets hj hs
      exact ⟨u,hu,hv⟩
    · exact hRise
  intro K₀ hK₀ hK₀K r
  obtain ⟨Cr,hCr,β,cut,comm,hβ,hβc,hβs,hβK₀,hβCut,hβComm,hResult⟩ :=
    nested_primal_gain hO hCompact hK hKO Aper Aphys lower hAper
      (fun x hx => (hMatch x hx).1) A B hA hB Same gain K₀ hK₀ hK₀K r
  refine ⟨Cr,hCr,β,cut,comm,hβ,hβc,hβs,hβK₀,hβCut,hβComm,?_⟩
  intro x₁ rhs hx hr he
  obtain ⟨x,f,hX,hF,hX0,hF0,hQx,hOn,hXS,hFS,hSame,hBound⟩ := hResult x₁ rhs hx hr he
  obtain ⟨v,hV,hPhV⟩ := hSame
  exact ⟨v,x,f,hX,hF,hX0,hF0,hQx,hOn,hXS,hFS,hV,hPhV,hBound⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs
