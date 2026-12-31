import KnotHolonomy.ProofExecution20261113.OriginalASDCompactAnchorScalarCoulomb
import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
import KnotHolonomy.ProofExecution20261113.OriginalSobolevGaugeActionAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.Constructions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient

universe u v w z s

def original_rc_shifted_scalar_symbol_gives_the_literal_two_sided_normal_inverseExpected : Prop :=
∀ (P : Type u) [MeasurableSpace P] (μ : Measure P)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (Y : Type w) [NormedAddCommGroup Y] [NormedSpace ℂ Y],
  let E := Lp ℂ 2 μ;
  ∀ (s : Bool) (τ omegaSpace : P → ℝ) (γ δ : ℝ),
    Measurable τ → Measurable omegaSpace → 0 < δ → δ < γ →
    (∀ p, γ ≤ omegaSpace p ∨ s = false ∧ omegaSpace p = 0) →
  let κ : ℝ := if s then (0 : ℝ) else -δ;
  let sym : P → ℂ := fun p : P => ((omegaSpace p : ℂ) ^ 2 - ((κ : ℂ) + Complex.I * (τ p : ℂ)) ^ 2);
  let q : P → ℝ := fun p : P => 1 + τ p ^ 2 + omegaSpace p ^ 2;
  ∀ (Fx : X ≃L[ℂ] E) (Fy : Y ≃L[ℂ] E) (L : X →L[ℂ] Y),
    (∀ x : X, (fun p : P => Fy (L x) p) =ᵐ[μ]
      fun p : P => (sym p / (q p : ℂ)) * Fx x p) →
  (∀ p : P, ‖sym p‖ ^ 2 =
    (τ p ^ 2 + (omegaSpace p + κ) ^ 2) * (τ p ^ 2 + (omegaSpace p - κ) ^ 2)) ∧
  ∃ C > (0 : ℝ), (∀ p : P, q p ≤ C * ‖sym p‖) ∧
    ∃ R : Y →L[ℂ] X,
      R.comp L = ContinuousLinearMap.id ℂ X ∧ L.comp R = ContinuousLinearMap.id ℂ Y ∧
      (∀ f : Y, (fun p : P => Fx (R f) p) =ᵐ[μ]
        fun p : P => ((q p : ℂ) / sym p) * Fy f p) ∧
      ‖R‖ ≤ ‖Fx.symm.toContinuousLinearMap‖ * C * ‖Fy.toContinuousLinearMap‖

def original_weighted_scalar_factors_supply_two_exact_compact_defects_and_fredholmExpected : Prop :=
∀ (X : Type u) (M : Type v) (Y : Type w)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y],
  ∀ (A : X →L[ℝ] M) (B : M →L[ℝ] Y)
    (U V : M →L[ℝ] X) (R S : Y →L[ℝ] M) (K : X →L[ℝ] Y),
  let EX := ContinuousLinearMap.id ℝ X - U.comp A;
  let EM := ContinuousLinearMap.id ℝ M - R.comp B;
  let FM := ContinuousLinearMap.id ℝ M - A.comp V;
  let FY := ContinuousLinearMap.id ℝ Y - B.comp S;
  IsCompactOperator (EX : X → X) → IsCompactOperator (EM : M → M) →
  IsCompactOperator (FM : M → M) → IsCompactOperator (FY : Y → Y) →
  IsCompactOperator (K : X → Y) →
  let L := B.comp A + K;
  let left := U.comp R;
  let right := V.comp S;
  let LX := ContinuousLinearMap.id ℝ X - left.comp L;
  let LY := ContinuousLinearMap.id ℝ Y - L.comp right;
  LX = EX + U.comp (EM.comp A) - left.comp K ∧
  LY = FY + B.comp (FM.comp S) - K.comp right ∧
  IsCompactOperator (LX : X → X) ∧ IsCompactOperator (LY : Y → Y) ∧ L.IsFredholm

def original_reference_constant_green_pairing_gives_the_exact_weighted_scalar_inverseExpected : Prop :=
∀ (X : Type u) (Y : Type v) (Xext : Type w) (W : Type z) (Wdual : Type s)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Xext] [InnerProductSpace ℝ Xext] [CompleteSpace Xext]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Wdual] [NormedSpace ℝ Wdual],
  ∀ (split : Xext ≃L[ℝ] X × ℝ) (A : X →L[ℝ] Y) (gR : ℝ →L[ℝ] Y)
    (d : Xext →L[ℝ] W),
  A.IsFredholm →
  let Aext := ((A.comp (ContinuousLinearMap.fst ℝ X ℝ)) +
      (gR.comp (ContinuousLinearMap.snd ℝ X ℝ))).comp split.toContinuousLinearMap;
  let Z := A.rangeᗮ ⊓ gR.rangeᗮ;
  ∀ (slope : Y →L[ℝ] ℝ) (Bnd : Y → ℕ → ℝ),
    (∀ z : Y, z ∈ A.rangeᗮ →
      Tendsto (Bnd z) atTop (nhds (inner ℝ z (gR 1))) ∧ Tendsto (Bnd z) atTop (nhds (slope z))) →
  ∀ (dd : Z →L[ℝ] Wdual) (Jpar : d.ker →L[ℝ] Y)
    (energyP fluxP : Xext → ℕ → ℝ) (energyD fluxD : Z → ℕ → ℝ),
    (∀ x : Xext, d x = 0 → Aext x = 0) →
    (∀ x : Xext, Aext x = 0 →
      (∀ n, energyP x n = fluxP x n) ∧
      Tendsto (energyP x) atTop (nhds (‖d x‖ ^ 2)) ∧
      ∃ C a : ℝ, 0 ≤ C ∧ 0 < a ∧ ∀ n : ℕ, |fluxP x n| ≤ C * Real.exp (-a * (n : ℝ))) →
    (∀ z : Z,
      (∀ n, energyD z n = fluxD z n) ∧
      Tendsto (energyD z) atTop (nhds (‖dd z‖ ^ 2)) ∧
      ∃ C a : ℝ, 0 ≤ C ∧ 0 < a ∧ ∀ n : ℕ, |fluxD z n| ≤ C * Real.exp (-a * (n : ℝ))) →
    (∀ z : Z, dd z = 0 → ∃ x : d.ker, Jpar x = (z : Y)) →
    (∀ x : d.ker, Jpar x ∈ Z) →
  Aext.IsFredholm ∧ Aext.ker = d.ker ∧ Aext.rangeᗮ = Jpar.range ∧
  (∀ z : Y, z ∈ Aext.rangeᗮ ↔ z ∈ A.rangeᗮ ∧ slope z = 0) ∧
  Aext.range = Jpar.rangeᗮ ∧
  let X₀ := d.kerᗮ;
  let Y₀ := Jpar.rangeᗮ;
  ∃ E : X₀ ≃L[ℝ] Y₀,
    (∀ x : X₀, (E x : Y) = Aext x) ∧
    (∀ f : Y₀, Aext (E.symm f) = (f : Y₀).val) ∧
    (∃ C > (0 : ℝ), ∀ f : Y₀, ‖E.symm f‖ ≤ C * ‖f‖)

def original_temporal_intertwiner_has_exact_end_limit_and_a_smaller_weighted_remainderExpected : Prop :=
∀ (B : Type u) [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B],
  ∀ (σ C M γ : ℝ), (σ = 1 ∨ σ = -1) → 0 ≤ C → 0 ≤ M → 0 < γ →
  ∀ (u a b : ℝ → B),
    ContinuousOn u (Ici (0 : ℝ)) → ContinuousOn a (Ici (0 : ℝ)) →
    ContinuousOn b (Ici (0 : ℝ)) →
    (∀ t : ℝ, 0 < t →
      HasDerivAt u (σ • (u t * a t - b t * u t)) t) →
    (∀ t : ℝ, 0 ≤ t →
      ‖u t‖ ≤ M ∧ ‖a t‖ + ‖b t‖ ≤ C * Real.exp (-γ*t)) →
  ∃ h : B, Tendsto u atTop (nhds h) ∧
    (∀ t : ℝ, 0 ≤ t → ‖u t - h‖ ≤ (M * C / γ) * Real.exp (-γ*t)) ∧
    ∀ δ : ℝ, 0 < δ → δ < γ →
      MemLp (fun t : ℝ => Real.exp (δ*t) • (u t-h)) 2
        ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))

def original_normalized_exponential_coulomb_slice_induces_the_same_local_gauge_quotientExpected : Prop :=
∀ (A : Type u) (K : Type v) (Y : Type w) (G : Type z)
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
  ∀ (act : A × K → A) (gauge : A →L[ℝ] Y) (L : K ≃L[ℝ] Y) (O : Set (A × K))
    (R : Setoid A) (tab : G → A → A),
    IsOpen O → (0,0) ∈ O → ContDiffOn ℝ ∞ act O →
    (∀ a : A, (a,0) ∈ O → act (a,0) = a) →
    HasFDerivAt (fun z : A × K => gauge (act z))
      ((gauge.comp (ContinuousLinearMap.fst ℝ A K)) -
        (L.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ A K))) (0,0) →
    (∀ a : A, ∀ x : K, (a,x) ∈ O → R.r a (act (a,x))) →
    (∀ h : G, ∀ a : A, R.r a (tab h a)) →
  ∀ (C B η ρ : ℝ), 0 < C → 0 ≤ B → 0 ≤ η → 0 < ρ → C*η ≤ 1/2 →
    (∀ x : K, ‖x‖ ≤ C * ‖L x‖) →
    (∀ a b : A, ‖a‖ < ρ → ‖b‖ < ρ → gauge a = 0 → gauge b = 0 →
      R.r a b →
      ∃ (h : G) (x : K), tab h (act (a,x)) = b ∧ (a,x) ∈ O ∧
        gauge (act (a,x)) = 0 ∧ ‖L x‖ ≤ B * (‖a‖ + ‖b‖) + η*‖x‖) →
  ∃ (U : Set A) (V : Set K) (σ : A → K),
    IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ 0 ∈ V ∧ σ 0 = 0 ∧
    MapsTo σ U V ∧ ContDiffOn ℝ ∞ σ U ∧
    HasFDerivAt σ (L.symm.toContinuousLinearMap.comp gauge) 0 ∧
    (∀ a ∈ U, ∀ x ∈ V, (a,x) ∈ O ∧ (gauge (act (a,x)) = 0 ↔ x = σ a)) ∧
    let r := fun a => act (a,σ a);
    ContDiffOn ℝ ∞ r U ∧ MapsTo r U U ∧
    (∀ a ∈ U, gauge (r a) = 0 ∧ (r a = a ↔ gauge a = 0)) ∧
    let X := {a : A // a ∈ U};
    let S := {a : A // a ∈ U ∧ gauge a = 0};
    ∃ (RX : Setoid X) (RS : Setoid S),
      (∀ a b : X, RX.r a b ↔ R.r (a : A) (b : A)) ∧
      (∀ a b : S, RS.r a b ↔ R.r (a : A) (b : A)) ∧
      (∀ a b : S, RS.r a b ↔ ∃ h : G, tab h (a : A) = (b : A)) ∧
      ∃ e : Quotient RX ≃ₜ Quotient RS,
        ∀ a : X, ∃ b : S, (b : A) = r (a : A) ∧ e (Quotient.mk RX a) = Quotient.mk RS b

run_cmd Lean.logInfo "AGY28:SCALAR_SYMBOL_BEGIN_NOT_PASS"

private theorem scalar_symbol_norm (t o k : ℝ) :
    ‖(o : ℂ)^2 - ((k : ℂ) + Complex.I*(t : ℂ))^2‖^2 =
      (t^2+(o+k)^2)*(t^2+(o-k)^2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im,
    Complex.sub_im, Complex.mul_im, pow_two]
  <;> ring

private theorem bounded_complex_multiplier
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    (f : P → ℂ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ p, ‖f p‖ ≤ C) :
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ‖T‖ ≤ C ∧
      ∀ x : Lp ℂ 2 μ, (fun p => T x p) =ᵐ[μ] fun p => f p * x p := by
  have hm (x : Lp ℂ 2 μ) : MemLp (fun p => f p * x p) 2 μ :=
    (Lp.memLp x).of_le_mul (hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x))
      (Eventually.of_forall fun p => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _))
  let m : Lp ℂ 2 μ → Lp ℂ 2 μ := fun x => (hm x).toLp _
  have hv (x : Lp ℂ 2 μ) : (fun p => m x p) =ᵐ[μ] fun p => f p * x p :=
    (hm x).coeFn_toLp
  let q : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ := {
    toFun := m
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [hv (x+y), hv x, hv y, Lp.coeFn_add x y,
        Lp.coeFn_add (m x) (m y)] with p h1 h2 h3 h4 h5
      change m (x+y) p = (m x+m y) p
      simp only [Pi.add_apply] at h4 h5
      rw [h1,h5,h4,mul_add,h2,h3]
    map_smul' := by
      intro c x
      apply Lp.ext
      filter_upwards [hv (c • x),hv x,Lp.coeFn_smul c x,Lp.coeFn_smul c (m x)] with p h1 h2 h3 h4
      change m (c • x) p = (c • m x) p
      simp only [Pi.smul_apply,smul_eq_mul] at h3 h4
      rw [h1,h4,h3,h2]
      ring }
  have hn (x : Lp ℂ 2 μ) : ‖q x‖ ≤ C*‖x‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv x] with p hp
    rw [show q x p = m x p from rfl,hp,norm_mul]
    exact mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _)
  exact ⟨q.mkContinuous C hn,q.mkContinuous_norm_le hC hn,hv⟩

private theorem scalar_symbol_uniform_bound (γ δ : ℝ) (hd : 0 < δ) (hdg : δ < γ) :
    ∃ C > (0 : ℝ), ∀ (s : Bool) (t o : ℝ),
      (γ ≤ o ∨ s = false ∧ o = 0) →
      1+t^2+o^2 ≤ C * ‖(o : ℂ)^2 -
        (((if s then 0 else -δ : ℝ) : ℂ) + Complex.I*(t : ℂ))^2‖ := by
  have hg : 0 < γ := hd.trans hdg
  have hgap : 0 < γ^2-δ^2 := by nlinarith
  let H := 1+(1+δ^2)/(γ^2-δ^2)
  let Z := 1+1/δ^2
  have hH : 1 ≤ H := by dsimp [H]; linarith [div_nonneg (by positivity : (0:ℝ) ≤ 1+δ^2) hgap.le]
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 1) (sq_nonneg δ)]
  have hHeq : H*(γ^2-δ^2) = 1+γ^2 := by dsimp [H]; field_simp; ring
  have hZeq : Z*δ^2 = 1+δ^2 := by dsimp [Z]; field_simp; ring
  refine ⟨max H Z,lt_of_lt_of_le (by linarith : 0 < H) (le_max_left _ _),?_⟩
  intro s t o ho
  let k : ℝ := if s then 0 else -δ
  let z : ℂ := (o : ℂ)^2-((k : ℂ)+Complex.I*(t : ℂ))^2
  change 1+t^2+o^2 ≤ max H Z * ‖z‖
  rcases ho with ho | ⟨hs,ho⟩
  · have hk : k^2 ≤ δ^2 := by cases s <;> simp [k] <;> positivity
    have hre : z.re = o^2-k^2+t^2 := by simp [z,Complex.mul_re,Complex.mul_im,pow_two]; ring
    have hn : o^2-δ^2+t^2 ≤ ‖z‖ := by
      have := Complex.re_le_norm z
      rw [hre] at this
      linarith
    have ho2 : γ^2 ≤ o^2 := by nlinarith
    have h1 : 1+t^2+o^2 ≤ H*(o^2-δ^2+t^2) := by
      have := mul_nonneg (sub_nonneg.mpr hH) (sq_nonneg t)
      have := mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr ho2)
      nlinarith
    exact h1.trans ((mul_le_mul_of_nonneg_left hn (by linarith)).trans
      (mul_le_mul_of_nonneg_right (le_max_left H Z) (norm_nonneg z)))
  · subst s
    subst o
    have hn : ‖z‖ = t^2+δ^2 := by
      have hn2 := scalar_symbol_norm t 0 (-δ)
      change ‖z‖^2 = _ at hn2
      have := norm_nonneg z
      nlinarith [sq_nonneg t,sq_nonneg δ]
    have h1 : 1+t^2 ≤ Z*(t^2+δ^2) := by
      have := mul_nonneg (sub_nonneg.mpr hZ) (sq_nonneg t)
      nlinarith
    rw [hn]
    simpa using h1.trans (mul_le_mul_of_nonneg_right (le_max_right H Z) (by positivity))
run_cmd Lean.logInfo "AGY28:SCALAR_SYMBOL_BOUND_END_NOT_PASS"

theorem original_rc_shifted_scalar_symbol_gives_the_literal_two_sided_normal_inverse :
    original_rc_shifted_scalar_symbol_gives_the_literal_two_sided_normal_inverseExpected.{u,v,w} := by
  intro P _ μ X _ _ Y _ _ E s t o γ δ ht ho hd hdg hspec k sym q Fx Fy L hL
  have hsq : ∀ p, ‖sym p‖^2 = (t p^2+(o p+k)^2)*(t p^2+(o p-k)^2) :=
    fun p => scalar_symbol_norm (t p) (o p) k
  obtain ⟨C,hC,hCb⟩ := scalar_symbol_uniform_bound γ δ hd hdg
  have hb (p : P) : q p ≤ C*‖sym p‖ := hCb s (t p) (o p) (hspec p)
  have hq (p : P) : 0 < q p := by dsimp [q]; positivity
  have hn (p : P) : sym p ≠ 0 := by
    intro hz
    have := hb p
    rw [hz,norm_zero,mul_zero] at this
    exact (not_le.mpr (hq p)) this
  have hqm (p : P) : (q p : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (hq p))
  have hmeas : Measurable (fun p => (q p : ℂ)/sym p) := by
    dsimp [q,sym]
    fun_prop
  have hbound (p : P) : ‖(q p : ℂ)/sym p‖ ≤ C := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hq p)]
    exact (div_le_iff₀ (norm_pos_iff.mpr (hn p))).mpr (hb p)
  obtain ⟨T,hT,hTv⟩ := bounded_complex_multiplier μ _ hmeas C hC.le hbound
  let R := Fx.symm.toContinuousLinearMap.comp (T.comp Fy.toContinuousLinearMap)
  have hRv (f : Y) : (fun p => Fx (R f) p) =ᵐ[μ] fun p => ((q p : ℂ)/sym p)*Fy f p := by
    simpa only [R,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using hTv (Fy f)
  refine ⟨hsq,C,hC,hb,R,?_,?_,hRv,?_⟩
  · ext x
    apply Fx.injective
    apply Lp.ext
    filter_upwards [hRv (L x),hL x] with p hp hLp
    change Fx (R (L x)) p = Fx x p
    rw [hp,hLp]
    field_simp [hn p,hqm p]
  · ext f
    apply Fy.injective
    apply Lp.ext
    filter_upwards [hL (R f),hRv f] with p hp hRp
    change Fy (L (R f)) p = Fy f p
    rw [hp,hRp]
    field_simp [hn p,hqm p]
  · calc
      ‖R‖ ≤ ‖Fx.symm.toContinuousLinearMap‖ * ‖T.comp Fy.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Fx.symm.toContinuousLinearMap‖ * (‖T‖ * ‖Fy.toContinuousLinearMap‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖Fx.symm.toContinuousLinearMap‖ * (C * ‖Fy.toContinuousLinearMap‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT (norm_nonneg _)) (norm_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
run_cmd Lean.logInfo "AGY28:SCALAR_NORMAL_INVERSE_END_NOT_PASS"

run_cmd Lean.logInfo "AGY28:SCALAR_FACTOR_DEFECTS_BEGIN_NOT_PASS"
theorem original_weighted_scalar_factors_supply_two_exact_compact_defects_and_fredholm :
    original_weighted_scalar_factors_supply_two_exact_compact_defects_and_fredholmExpected.{u,v,w} := by
  intro X M Y _ _ _ _ _ _ _ _ _ A B U V R S K EX EM FM FY hEX hEM hFM hFY hK L left right LX LY
  have hx : LX = EX + U.comp (EM.comp A) - left.comp K := by
    ext x
    simp [LX, EX, EM, L, left, map_add, map_sub]
    abel
  have hy : LY = FY + B.comp (FM.comp S) - K.comp right := by
    ext y
    simp [LY, FY, FM, L, right, map_add, map_sub]
    abel
  have hcX : IsCompactOperator (LX : X → X) := by
    rw [hx]
    exact (hEX.add ((hEM.comp_clm A).clm_comp U)).sub (hK.clm_comp left)
  have hcY : IsCompactOperator (LY : Y → Y) := by
    rw [hy]
    exact (hFY.add ((hFM.comp_clm S).clm_comp B)).sub (hK.comp_clm right)
  refine ⟨hx, hy, hcX, hcY, ?_⟩
  exact (OriginalASDParametrixGlobalGluing.same_global_real_asd_parametrices_supply_fredholm_and_weighted_index
    X Y X Y L left right (ContinuousLinearEquiv.refl ℝ X) (ContinuousLinearEquiv.refl ℝ Y)
    hcX hcY).1
run_cmd Lean.logInfo "AGY28:SCALAR_FACTOR_DEFECTS_END_NOT_PASS"

run_cmd Lean.logInfo "AGY28:PHYSICAL_GREEN_BEGIN_NOT_PASS"

private theorem zero_of_decaying_energy {E : Type*} [NormedAddCommGroup E]
    (x : E) (e f : ℕ → ℝ) (hef : ∀ n, e n = f n)
    (he : Tendsto e atTop (nhds (‖x‖^2)))
    (hf : ∃ C a : ℝ, 0 ≤ C ∧ 0 < a ∧ ∀ n, |f n| ≤ C*Real.exp (-a*(n : ℝ))) : x = 0 := by
  obtain ⟨C,a,hC,ha,hb⟩ := hf
  have hx : Tendsto (fun n : ℕ => C*Real.exp (-a*(n : ℝ))) atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha)).const_mul C
  have hf0 : Tendsto f atTop (nhds 0) := squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hb n) hx
  have hz : ‖x‖^2 = 0 := tendsto_nhds_unique he (hf0.congr (fun n => (hef n).symm))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

private theorem range_orthogonal_iff {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Q : E →L[ℝ] F) (z : F) : z ∈ Q.rangeᗮ ↔ ∀ x, inner ℝ z (Q x) = 0 := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h x; exact h _ ⟨x,rfl⟩
  · rintro h _ ⟨x,rfl⟩; exact h x

theorem original_reference_constant_green_pairing_gives_the_exact_weighted_scalar_inverse :
    original_reference_constant_green_pairing_gives_the_exact_weighted_scalar_inverseExpected.{u,v,w,z,s} := by
  classical
  intro X Y Xext W Wdual _ _ _ _ _ _ _ _ _ _ _ _ _ split A gR d hA Aext Z slope Bnd hBnd
    dd Jpar energyP fluxP energyD fluxD hdA hP hD hpar hJ
  have hsplit (x : Xext) : Aext x = A (split x).1 + gR (split x).2 := rfl
  have hslope (z : Y) (hz : z ∈ A.rangeᗮ) : inner ℝ z (gR 1) = slope z :=
    tendsto_nhds_unique (hBnd z hz).1 (hBnd z hz).2
  have horth (z : Y) : z ∈ Aext.rangeᗮ ↔ z ∈ Z := by
    rw [range_orthogonal_iff]
    constructor
    · intro h
      refine ⟨(range_orthogonal_iff A z).mpr ?_,(range_orthogonal_iff gR z).mpr ?_⟩
      · intro x
        simpa [hsplit] using h (split.symm (x,0))
      · intro c
        simpa [hsplit] using h (split.symm (0,c))
    · intro hz x
      rw [hsplit,inner_add_right]
      rw [(range_orthogonal_iff A z).mp hz.1, (range_orthogonal_iff gR z).mp hz.2,add_zero]
  have hker : Aext.ker = d.ker := by
    ext x
    change Aext x = 0 ↔ d x = 0
    constructor
    · intro hx
      obtain ⟨hef,he,hf⟩ := hP x hx
      exact zero_of_decaying_energy (d x) _ _ hef he hf
    · exact hdA x
  have hcoker : Aext.rangeᗮ = Jpar.range := by
    ext z
    constructor
    · intro hz
      let zz : Z := ⟨z,(horth z).mp hz⟩
      have hdz : dd zz = 0 := by
        obtain ⟨hef,he,hf⟩ := hD zz
        exact zero_of_decaying_energy (dd zz) _ _ hef he hf
      exact hpar zz hdz
    · rintro ⟨x,rfl⟩
      exact (horth _).mpr (hJ x)
  have hfst : (ContinuousLinearMap.fst ℝ X ℝ).IsFredholm := by
    let F := ContinuousLinearMap.fst ℝ X ℝ
    have hi : Injective ((ContinuousLinearMap.snd ℝ X ℝ).domRestrict F.ker) := by
      intro x y h
      apply Subtype.ext
      apply Prod.ext
      · exact x.property.trans y.property.symm
      · exact h
    have hfin : FiniteDimensional ℝ F.ker := FiniteDimensional.of_injective _ hi
    exact (isQuotientMap_fst : Topology.IsQuotientMap (fun p : X × ℝ => p.1)).isFredholm
      (F.closedComplemented_ker_of_rightInverse (ContinuousLinearMap.inl ℝ X ℝ) (fun _ => rfl)) hfin
  have hfinite : LinearMap.HasFiniteRange (gR.comp (ContinuousLinearMap.snd ℝ X ℝ)).toLinearMap := by
    exact (LinearMap.HasFiniteRange.of_isNoetherian_rng (f := (ContinuousLinearMap.snd ℝ X ℝ).toLinearMap)).comp_left gR.toLinearMap
  have hExt : Aext.IsFredholm := by
    apply ContinuousLinearMap.isFredholm_comp_equiv.mpr
    exact (hA.comp hfst).add_hasFiniteRange hfinite
  letI : CompleteSpace Aext.range := hExt.isClosed_range.isComplete.completeSpace_coe
  have hrange : Aext.range = Jpar.rangeᗮ := by
    rw [← hcoker,Submodule.orthogonal_orthogonal]
  have hslopeiff (z : Y) : z ∈ Aext.rangeᗮ ↔ z ∈ A.rangeᗮ ∧ slope z = 0 := by
    rw [horth]
    constructor
    · intro hz
      refine ⟨hz.1,?_⟩
      rw [← hslope z hz.1]
      exact (range_orthogonal_iff gR z).mp hz.2 1
    · rintro ⟨hz,hs⟩
      refine ⟨hz,(range_orthogonal_iff gR z).mpr ?_⟩
      intro c
      have hg : gR c = c • gR 1 := by rw [← map_smul]; simp
      rw [hg,inner_smul_right,hslope z hz,hs,mul_zero]
  refine ⟨hExt,hker,hcoker,hslopeiff,hrange,?_⟩
  let X₀ := d.kerᗮ
  let Y₀ := Jpar.rangeᗮ
  let T : X₀ →L[ℝ] Y₀ := (Aext.domRestrict X₀).codRestrict Y₀
    (fun x => by change Aext x ∈ Jpar.rangeᗮ; rw [← hrange]; exact ⟨x,rfl⟩)
  have htinj : Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    have hxk : (x : Xext) ∈ d.ker := hker ▸ (show (x : Xext) ∈ Aext.ker from congrArg Subtype.val hx)
    apply Subtype.ext
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp ((d.ker.mem_orthogonal x).mp x.property x hxk)
  letI : CompleteSpace d.ker := d.isClosed_ker.isComplete.completeSpace_coe
  have htsurj : Surjective T := by
    rintro ⟨f,hf⟩
    obtain ⟨x,hx⟩ := (show f ∈ Aext.range from hrange ▸ hf)
    refine ⟨⟨x-d.ker.starProjection x,d.ker.sub_starProjection_mem_orthogonal x⟩,?_⟩
    apply Subtype.ext
    change Aext (x-d.ker.starProjection x) = f
    rw [map_sub,show Aext (d.ker.starProjection x) = 0 from
      hdA _ (d.ker.starProjection_apply_mem x),sub_zero]
    exact hx
  let e := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr htinj) (LinearMap.range_eq_top.mpr htsurj)
  refine ⟨e,(fun x => rfl),(fun f => congrArg Subtype.val (e.apply_symm_apply f)),‖e.symm.toContinuousLinearMap‖+1,by positivity,?_⟩
  intro f
  exact (e.symm.toContinuousLinearMap.le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f))
run_cmd Lean.logInfo "AGY28:PHYSICAL_GREEN_END_NOT_PASS"

run_cmd Lean.logInfo "AGY28:TEMPORAL_INTERTWINER_BEGIN_NOT_PASS"
theorem original_temporal_intertwiner_has_exact_end_limit_and_a_smaller_weighted_remainder :
    original_temporal_intertwiner_has_exact_end_limit_and_a_smaller_weighted_remainderExpected.{u} := by
  intro B _ _ _ σ C M γ hσ hC hM hγ u a b hu ha hb hd hbound
  let v : ℝ → B := fun t => σ • (u t*a t-b t*u t)
  have hσn : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hvcont : ContinuousOn v (Ici 0) := (hu.mul ha |>.sub (hb.mul hu)).const_smul σ
  have hvb (t : ℝ) (ht : 0 ≤ t) : ‖v t‖ ≤ (M*C)*Real.exp (-γ*t) := by
    obtain ⟨hum,hab⟩ := hbound t ht
    calc
      ‖v t‖ = ‖u t*a t-b t*u t‖ := by simp [v,norm_smul,hσn]
      _ ≤ ‖u t*a t‖+‖b t*u t‖ := norm_sub_le _ _
      _ ≤ ‖u t‖*‖a t‖+‖b t‖*‖u t‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = ‖u t‖*(‖a t‖+‖b t‖) := by ring
      _ ≤ M*(C*Real.exp (-γ*t)) := mul_le_mul hum hab (by positivity) hM
      _ = _ := by ring
  have hvi : IntegrableOn v (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hγ) 0).const_mul (M*C)).mono'
      (hvcont.mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hvb t ht.le
  let h : B := limUnder atTop u
  have hlim : Tendsto u atTop (nhds h) :=
    tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun t ht => hd t ht) hvi
  have htail (t : ℝ) (ht : 0 ≤ t) : ‖u t-h‖ ≤ (M*C/γ)*Real.exp (-γ*t) := by
    have hint : IntegrableOn v (Ioi t) := hvi.mono_set (Ioi_subset_Ioi ht)
    have heq : (∫ r in Ioi t, v r) = h-u t :=
      integral_Ioi_of_hasDerivAt_of_tendsto (hu t ht |>.mono (Ici_subset_Ici.mpr ht))
        (fun r hr => hd r (lt_of_le_of_lt ht hr)) hint hlim
    rw [norm_sub_rev,← heq]
    calc
      ‖∫ r in Ioi t, v r‖ ≤ ∫ r in Ioi t, ‖v r‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ r in Ioi t, (M*C)*Real.exp (-γ*r) := by
        apply integral_mono_ae hint.norm ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hγ) t).const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact hvb r (ht.trans hr.le)
      _ = (M*C/γ)*Real.exp (-γ*t) := by
        rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hγ)]
        field_simp
  refine ⟨h,hlim,htail,?_⟩
  intro δ hδ hδγ
  let f : ℝ → B := fun t => Real.exp (δ*t) • (u t-h)
  have hfm : AEStronglyMeasurable f ((volume : Measure ℝ).restrict (Ioi 0)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      ((hu.mono Ioi_subset_Ici_self).sub continuousOn_const)).aestronglyMeasurable measurableSet_Ioi
  have hfb (t : ℝ) (ht : 0 < t) : ‖f t‖ ≤ (M*C/γ)*Real.exp ((δ-γ)*t) := by
    calc
      ‖f t‖ = Real.exp (δ*t)*‖u t-h‖ := by simp [f,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (δ*t)*((M*C/γ)*Real.exp (-γ*t)) :=
        mul_le_mul_of_nonneg_left (htail t ht.le) (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm,← Real.exp_add]; congr 2; ring
  apply (memLp_two_iff_integrable_sq_norm hfm).mpr
  have hi := (integrableOn_exp_mul_Ioi (by linarith : 2*(δ-γ)<0) 0).const_mul ((M*C/γ)^2)
  apply hi.mono' (hfm.norm.pow 2)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hh := sq_le_sq₀ (norm_nonneg (f t)) (by positivity : 0 ≤ (M*C/γ)*Real.exp ((δ-γ)*t)) |>.mpr (hfb t ht)
  convert hh using 1
  rw [mul_pow,← Real.exp_nat_mul]
  congr 2
  ring
run_cmd Lean.logInfo "AGY28:TEMPORAL_INTERTWINER_END_NOT_PASS"

run_cmd Lean.logInfo "AGY28:ORIGINAL_QUOTIENT_BEGIN_NOT_PASS"
theorem original_normalized_exponential_coulomb_slice_induces_the_same_local_gauge_quotient :
    original_normalized_exponential_coulomb_slice_induces_the_same_local_gauge_quotientExpected.{u,v,w,z} := by
  classical
  intro A K Y G _ _ _ _ _ _ _ _ _ act gauge L O R tab hO h0 hact hid hder hactR htabR
    C B η ρ hC hB hη hρ hsmall hinv hlog
  obtain ⟨W,V,sig,hW,hV,h0W,h0V,hs0,hmap,hs,hgraph,hds,hr,hmapr,hfixed⟩ :=
    OriginalASDCompactAnchorScalarCoulomb.original_exponential_gauge_has_an_exact_local_coulomb_retraction
      A K Y act gauge L O hO h0 hact hid hder
  let r : A → A := fun a => act (a,sig a)
  obtain ⟨v,hv,hvball⟩ := Metric.isOpen_iff.mp hV 0 h0V
  let D : ℝ := 4*C*B+1
  have hD : 0 < D := by dsimp [D]; positivity
  let ε : ℝ := min ρ (v/D)
  have hε : 0 < ε := lt_min hρ (div_pos hv hD)
  have hερ : ε ≤ ρ := min_le_left _ _
  have hεD : D*ε ≤ v := by
    have := min_le_right ρ (v/D)
    simpa only [mul_comm] using (le_div_iff₀ hD).mp this
  let W' := W ∩ Metric.ball 0 ε
  let U := W' ∩ r ⁻¹' W'
  have hW' : IsOpen W' := hW.inter Metric.isOpen_ball
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    exact inter_mem (hW'.mem_nhds ha.1)
      ((hr.continuousOn.continuousAt (hW.mem_nhds ha.1.1)).preimage_mem_nhds (hW'.mem_nhds ha.2))
  have hr0 : r 0 = 0 := by simp [r,hs0,hid 0 h0]
  have h0U : (0 : A) ∈ U := by
    have hw' : (0 : A) ∈ W' := ⟨h0W,by simpa using hε⟩
    exact ⟨hw',by change r 0 ∈ W'; rwa [hr0]⟩
  have hUr : MapsTo r U U := by
    intro a ha
    refine ⟨ha.2,?_⟩
    change r (r a) ∈ W'
    have he : r (r a) = r a := (hfixed (r a) ha.2.1).2.mpr (hfixed a ha.1.1).1
    rw [he]
    exact ha.2
  have har (a : A) (ha : a ∈ U) : R.r a (r a) :=
    hactR a (sig a) (hgraph a ha.1.1 (sig a) (hmap ha.1.1)).1
  have hsmallx (a b : A) (ha : a ∈ U) (hb : b ∈ U) (x : K)
      (hx : ‖L x‖ ≤ B*(‖a‖+‖b‖)+η*‖x‖) : x ∈ V := by
    have hna : ‖a‖ < ε := by simpa [Metric.mem_ball,dist_zero_right] using ha.1.2
    have hnb : ‖b‖ < ε := by simpa [Metric.mem_ball,dist_zero_right] using hb.1.2
    have hx1 := (hinv x).trans (mul_le_mul_of_nonneg_left hx hC.le)
    have hx2 : ‖x‖ ≤ 2*C*B*(‖a‖+‖b‖) := by
      have := mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)
      nlinarith
    have hx3 : ‖x‖ < v := by
      have := mul_le_mul_of_nonneg_left (le_of_lt (add_lt_add hna hnb))
        (by positivity : 0 ≤ 2*C*B)
      dsimp [D] at hεD
      nlinarith
    exact hvball (by simpa [Metric.mem_ball,dist_zero_right] using hx3)
  let X := {a : A // a ∈ U}
  let S := {a : A // a ∈ U ∧ gauge a = 0}
  let RX : Setoid X := Setoid.comap (fun a : X => (a : A)) R
  let RS : Setoid S := Setoid.comap (fun a : S => (a : A)) R
  have horbit (a b : S) : RS.r a b ↔ ∃ h : G, tab h (a : A) = (b : A) := by
    constructor
    · intro hab
      obtain ⟨h,x,hxb,hxO,hxg,hxbnd⟩ := hlog a b
        (lt_of_lt_of_le (by simpa [Metric.mem_ball,dist_zero_right] using a.property.1.1.2) hερ)
        (lt_of_lt_of_le (by simpa [Metric.mem_ball,dist_zero_right] using b.property.1.1.2) hερ)
        a.property.2 b.property.2 hab
      have hxV := hsmallx a b a.property.1 b.property.1 x hxbnd
      have hxσ : x = sig a := (hgraph a a.property.1.1.1 x hxV).2.mp hxg
      have hσ0 : (0 : K) = sig a := (hgraph a a.property.1.1.1 0 h0V).2.mp (by
        rw [hid a (hgraph a a.property.1.1.1 0 h0V).1]
        exact a.property.2)
      have hx0 : x = 0 := hxσ.trans hσ0.symm
      refine ⟨h,?_⟩
      simpa [hx0,hid a (hgraph a a.property.1.1.1 0 h0V).1] using hxb
    · rintro ⟨h,hh⟩
      change R.r (a : A) (b : A)
      rw [← hh]
      exact htabR h a
  let f : X → S := fun a => ⟨r a,hUr a.property,(hfixed a a.property.1.1).1⟩
  let i : S → X := fun a => ⟨a,a.property.1⟩
  have hfrel : ∀ a b : X, RX.r a b → RS.r (f a) (f b) := by
    intro a b hab
    exact R.trans (R.symm (har a a.property)) (R.trans hab (har b b.property))
  have hirel : ∀ a b : S, RS.r a b → RX.r (i a) (i b) := fun _ _ h => h
  have hfcont : Continuous f := by
    apply Continuous.subtype_mk
    exact (hr.continuousOn.mono (fun a ha => ha.1.1)).restrict
  have hicont : Continuous i := continuous_subtype_val.subtype_mk _
  let e : Quotient RX ≃ₜ Quotient RS := {
    toFun := Quotient.map f hfrel
    invFun := Quotient.map i hirel
    left_inv := by
      intro q
      induction q using Quotient.inductionOn with
      | h a => exact Quotient.sound (R.symm (har a a.property))
    right_inv := by
      intro q
      induction q using Quotient.inductionOn with
      | h a =>
        apply Quotient.sound
        change R.r (r a) a
        have he : r (a : A) = (a : A) := (hfixed a a.property.1.1.1).2.mpr a.property.2
        rw [he]
    continuous_toFun := hfcont.quotient_map' hfrel
    continuous_invFun := hicont.quotient_map' hirel }
  refine ⟨U,V,sig,hU,hV,h0U,h0V,hs0,(fun a ha => hmap ha.1.1),
    hs.mono (fun a ha => ha.1.1),hds,(fun a ha => hgraph a ha.1.1),
    hr.mono (fun a ha => ha.1.1),hUr,(fun a ha => hfixed a ha.1.1),
    RX,RS,(fun _ _ => Iff.rfl),(fun _ _ => Iff.rfl),horbit,e,?_⟩
  intro a
  exact ⟨f a,rfl,rfl⟩
run_cmd Lean.logInfo "AGY28:ORIGINAL_QUOTIENT_END_NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient
