import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry
import KnotHolonomy.ProofExecution20261113.OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch

noncomputable section
open Set Filter Function KnotHolonomy.ProofExecution20261113
open scoped BigOperators _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B837:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B836_AND_TWO_NATIVE_CHART_MODULES"

private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev Coord4 := (ℝ × ℝ) × ℂ
private abbrev Coord5 := (ℝ × ℝ × ℝ) × ℂ

private def normal4 (x : E4) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I

private def normal5 (x : E5) : ℂ := (x 3 : ℂ) + (x 4 : ℂ) * Complex.I

private def angular (n : ℕ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ n

private theorem coordinates_continuous {Z : Type} [TopologicalSpace Z] {n : ℕ}
    {f : Z → Fin n → ℝ} (hf : ∀ i, Continuous (fun p => f p i)) :
    Continuous (fun p => (WithLp.toLp 2 (f p) : EuclideanSpace ℝ (Fin n))) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (continuous_pi hf)

private def split4 : E4 ≃ₜ Coord4 where
  toFun x := ((x 0,x 1),normal4 x)
  invFun p := !₂[p.1.1,p.1.2,p.2.re,p.2.im]
  left_inv x := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [normal4]
  right_inv p := by
    rcases p with ⟨⟨a,b⟩,z⟩
    change ((a,b),(z.re : ℂ) + (z.im : ℂ) * Complex.I) = ((a,b),z)
    rw [Complex.re_add_im]
  continuous_toFun := by
    have hc (i : Fin 4) := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i
    exact ((hc 0).prodMk (hc 1)).prodMk
      ((Complex.continuous_ofReal.comp (hc 2)).add
        ((Complex.continuous_ofReal.comp (hc 3)).mul continuous_const))
  continuous_invFun := by
    apply coordinates_continuous
    intro i
    fin_cases i
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
    · exact Complex.continuous_re.comp continuous_snd
    · exact Complex.continuous_im.comp continuous_snd

private def split5 : E5 ≃ₜ Coord5 where
  toFun x := ((x 0,x 1,x 2),normal5 x)
  invFun p := !₂[p.1.1,p.1.2.1,p.1.2.2,p.2.re,p.2.im]
  left_inv x := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [normal5]
  right_inv p := by
    rcases p with ⟨⟨a,b,c⟩,z⟩
    change ((a,b,c),(z.re : ℂ) + (z.im : ℂ) * Complex.I) = ((a,b,c),z)
    rw [Complex.re_add_im]
  continuous_toFun := by
    have hc (i : Fin 5) := PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) i
    exact ((hc 0).prodMk ((hc 1).prodMk (hc 2))).prodMk
      ((Complex.continuous_ofReal.comp (hc 3)).add
        ((Complex.continuous_ofReal.comp (hc 4)).mul continuous_const))
  continuous_invFun := by
    apply coordinates_continuous
    intro i
    fin_cases i
    · exact continuous_fst.comp continuous_fst
    · exact continuous_fst.comp (continuous_snd.comp continuous_fst)
    · exact continuous_snd.comp (continuous_snd.comp continuous_fst)
    · exact Complex.continuous_re.comp continuous_snd
    · exact Complex.continuous_im.comp continuous_snd

private theorem ambient_quotient {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    (e : E ≃ₜ X × ℂ) (ν ell : ℕ) (hPos : 0 < 2 * ell) (hLt : 2 * ell < ν) :
    let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ))
    ∃ Q : C(E,E), IsOpenMap Q ∧ Surjective Q ∧
      (∀ x, e (Q x) = ((e x).1,angular ν (e x).2)) ∧
      (∀ x, ‖(e (Q x)).2‖ = ‖(e x).2‖) ∧
      (∀ x y, Q x = Q y ↔ (e x).1 = (e y).1 ∧
        ∃ r : ℕ, r < ν ∧ (e y).2 = ζ ^ r * (e x).2) := by
  intro ζ
  obtain ⟨q,ho,hs,hv,hn,hf,_,_⟩ :=
    OriginalRadiusPreservingKillingGaugeDescendsItsActualClutch.the_original_radius_preserving_killing_gauge_descends_its_actual_clutch
      ν ell hPos hLt X
  let Q : C(E,E) :=
    ⟨e.symm ∘ q ∘ e, e.symm.continuous.comp (q.continuous.comp e.continuous)⟩
  have hRead (x : E) : e (Q x) = q (e x) := e.apply_symm_apply _
  refine ⟨Q,e.symm.isOpenMap.comp (ho.comp e.isOpenMap),
    e.symm.surjective.comp (hs.comp e.surjective),?_,?_,?_⟩
  · exact fun x => (hRead x).trans (hv (e x))
  · intro x
    rw [hRead]
    exact hn (e x)
  · intro x y
    rw [← e.injective.eq_iff, hRead, hRead]
    exact hf _ _

private theorem complex_norm_sq (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

private theorem norm4_sq (x : E4) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + ‖normal4 x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,normal4,complex_norm_sq]
  ring

private theorem norm5_sq (x : E5) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + ‖normal5 x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_four,normal5,complex_norm_sq]
  simp only [show (0 : Fin 4).succ = (1 : Fin 5) from rfl,
    show (1 : Fin 4).succ = (2 : Fin 5) from rfl,
    show (2 : Fin 4).succ = (3 : Fin 5) from rfl,
    show (3 : Fin 4).succ = (4 : Fin 5) from rfl]
  ring

private theorem restrict_sphere {E : Type} [NormedAddCommGroup E]
    (Q : C(E,E)) (ho : IsOpenMap Q) (hs : Surjective Q) (hn : ∀ x, ‖Q x‖ = ‖x‖) :
    let S := ↥(Metric.sphere (0 : E) 1)
    ∃ q : C(S,S), (∀ x, (q x : E) = Q x) ∧ IsOpenMap q ∧ Surjective q := by
  let s := Metric.sphere (0 : E) 1
  have he : s = Q ⁻¹' s := by
    ext x
    change x ∈ s ↔ Q x ∈ s
    simp only [s,mem_sphere_zero_iff_norm,hn]
  have hb (x : s) : Q x ∈ s := by
    change (x : E) ∈ Q ⁻¹' s
    rw [← he]
    exact x.property
  let q : C(s,s) :=
    ⟨fun x => ⟨Q x,hb x⟩, (Q.continuous.comp continuous_subtype_val).subtype_mk hb⟩
  refine ⟨q,fun _ => rfl,?_,?_⟩
  · let e : s ≃ₜ (Q ⁻¹' s) := Homeomorph.setCongr he
    exact (ho.restrictPreimage s).comp e.isOpenMap
  · intro y
    obtain ⟨x,hx⟩ := hs (y : E)
    have hx' : x ∈ s := by
      rw [he]
      change Q x ∈ s
      rw [hx]
      exact y.property
    exact ⟨⟨x,hx'⟩,Subtype.ext hx⟩

private theorem restricted_fibre {E : Type} {s : Set E} (Q : E → E) (q : s → s)
    (hq : ∀ x, (q x : E) = Q x) (x y : s) : q x = q y ↔ Q x = Q y := by
  constructor
  · intro h
    exact (hq x).symm.trans ((congrArg Subtype.val h).trans (hq y))
  · intro h
    exact Subtype.ext ((hq x).trans (h.trans (hq y).symm))

run_cmd recordBoundary "LITERAL_COORDINATES_AND_SATURATED_SPHERE_RESTRICTION"

private theorem eq4_of_coordinates {x y : E4}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (hn : normal4 x = normal4 y) : x = y :=
  split4.injective (Prod.ext (Prod.ext h0 h1) hn)

private theorem eq5_of_coordinates {x y : E5}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (hn : normal5 x = normal5 y) : x = y :=
  split5.injective (Prod.ext (Prod.ext h0 (Prod.ext h1 h2)) hn)

private theorem angular_zero (n : ℕ) : angular n 0 = 0 := by simp [angular]

private theorem angular_scale (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    angular n ((t : ℂ) * z) = (t : ℂ) * angular n z := by
  obtain rfl | hp := ht.eq_or_lt
  · simp [angular_zero]
  · have hn : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    rw [angular,angular,hn,Complex.ofReal_mul,mul_div_mul_left z (‖z‖ : ℂ) ht',mul_assoc]

private theorem normal4_smul (t : ℝ) (x : E4) :
    normal4 (t • x) = (t : ℂ) * normal4 x := by
  change ((t * x 2 : ℝ) : ℂ) + ((t * x 3 : ℝ) : ℂ) * Complex.I =
    (t : ℂ) * ((x 2 : ℂ) + (x 3 : ℂ) * Complex.I)
  push_cast
  ring

private theorem normal4_reflection (x : E4) : normal4 (S4StereographicMetric.reflection x) = normal4 x := rfl

private def chartInput (c : Bool) (x : E4) : E4 :=
  if c then S4StereographicMetric.reflection x else x

private theorem chart_height (c : Bool) (x : E4) :
    S4StereographicMetric.sigma c x 0 =
      if c then (‖x‖ ^ 2 - 1) / S4StereographicMetric.denominator x
      else (1 - ‖x‖ ^ 2) / S4StereographicMetric.denominator x := by
  cases c <;> rfl

private theorem chart_tail (c : Bool) (x : E4) (i : Fin 4) :
    S4StereographicMetric.sigma c x i.succ =
      S4StereographicMetric.conformalFactor x * chartInput c x i := by
  cases c
  · change (2 * x i) / S4StereographicMetric.denominator x =
      (2 / S4StereographicMetric.denominator x) * x i
    ring
  · change (2 * S4StereographicMetric.reflection x i) / S4StereographicMetric.denominator x =
      (2 / S4StereographicMetric.denominator x) * S4StereographicMetric.reflection x i
    ring

private theorem chart_normal (c : Bool) (x : E4) :
    normal5 (S4StereographicMetric.sigma c x) =
      (S4StereographicMetric.conformalFactor x : ℂ) * normal4 x := by
  change ((S4StereographicMetric.sigma c x (2 : Fin 4).succ : ℝ) : ℂ) +
    ((S4StereographicMetric.sigma c x (3 : Fin 4).succ : ℝ) : ℂ) * Complex.I = _
  rw [chart_tail,chart_tail]
  have h2 : chartInput c x 2 = x 2 := by cases c <;> rfl
  have h3 : chartInput c x 3 = x 3 := by cases c <;> rfl
  rw [h2,h3]
  simp only [Complex.ofReal_mul,normal4]
  ring

private theorem ambient_chart_commute (ν : ℕ) (Q4 : E4 → E4) (Q5 : E5 → E5)
    (h4 : ∀ x, Q4 x 0 = x 0 ∧ Q4 x 1 = x 1 ∧ normal4 (Q4 x) = angular ν (normal4 x) ∧ ‖Q4 x‖ = ‖x‖)
    (h5 : ∀ x, Q5 x 0 = x 0 ∧ Q5 x 1 = x 1 ∧ Q5 x 2 = x 2 ∧ normal5 (Q5 x) = angular ν (normal5 x))
    (c : Bool) (x : E4) :
    Q5 (S4StereographicMetric.sigma c x) = S4StereographicMetric.sigma c (Q4 x) := by
  have hn := (h4 x).2.2.2
  have hd : S4StereographicMetric.denominator (Q4 x) = S4StereographicMetric.denominator x := by
    rw [S4StereographicMetric.denominator,S4StereographicMetric.denominator,hn]
  have hf : S4StereographicMetric.conformalFactor (Q4 x) = S4StereographicMetric.conformalFactor x := by
    rw [S4StereographicMetric.conformalFactor,S4StereographicMetric.conformalFactor,hd]
  apply eq5_of_coordinates
  · rw [(h5 _).1,chart_height,chart_height,hn,hd]
  · rw [(h5 _).2.1]
    change S4StereographicMetric.sigma c x (0 : Fin 4).succ =
      S4StereographicMetric.sigma c (Q4 x) (0 : Fin 4).succ
    rw [chart_tail,chart_tail,hf]
    congr 1
    cases c
    · exact (h4 x).1.symm
    · exact congrArg Neg.neg (h4 x).1.symm
  · rw [(h5 _).2.2.1]
    change S4StereographicMetric.sigma c x (1 : Fin 4).succ =
      S4StereographicMetric.sigma c (Q4 x) (1 : Fin 4).succ
    rw [chart_tail,chart_tail,hf]
    congr 1
    cases c <;> exact (h4 x).2.1.symm
  · rw [(h5 _).2.2.2,chart_normal,chart_normal,hf,
      angular_scale ν (S4StereographicMetric.conformalFactor_positive x).le,(h4 x).2.2.1]

private theorem normal5_rotation (θ : ℝ) (x : E5) :
    normal5 (RoundS4CyclicGeometry.ambientRotate θ x) =
      Complex.exp ((θ : ℂ) * Complex.I) * normal5 x := by
  change ((Real.cos θ * x 3 - Real.sin θ * x 4 : ℝ) : ℂ) +
    ((Real.sin θ * x 3 + Real.cos θ * x 4 : ℝ) : ℂ) * Complex.I =
      Complex.exp ((θ : ℂ) * Complex.I) * ((x 3 : ℂ) + (x 4 : ℂ) * Complex.I)
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  push_cast
  linear_combination -(Complex.sin (θ : ℂ) * (x 4 : ℂ)) * Complex.I_sq

private theorem original_power_angle (ν r : ℕ) :
    Complex.exp (((r : ℝ) * (2 * Real.pi / (ν : ℝ)) : ℝ) * Complex.I) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ)) ^ r := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

run_cmd recordBoundary "NATIVE_STEREOGRAPHIC_READS_AND_COMPLEX_ROTATION"

theorem the_original_sphere_angular_quotient_commutes_with_its_two_native_charts :
let E4 := S4StereographicMetric.E4;
let E5 := S4StereographicMetric.E5;
let S4 := S4StereographicMetric.S4;
let S3 := ↥(Metric.sphere (0 : E4) 1);
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let z5 := fun x : E5 => (x 3 : ℂ) + (x 4 : ℂ) * Complex.I;
let normal := fun (n : ℕ) (z : ℂ) => (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ n;
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let alpha := 2 * Real.pi / (ν : ℝ);
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (ν : ℂ));
  ∃ (Q4 : ContinuousMap E4 E4) (Q5 : ContinuousMap E5 E5)
    (q3 : ContinuousMap S3 S3) (q4 : ContinuousMap S4 S4),
    IsOpenMap Q4 ∧ Surjective Q4 ∧ IsOpenMap Q5 ∧ Surjective Q5 ∧
    (∀ x : E4, Q4 x 0 = x 0 ∧ Q4 x 1 = x 1 ∧
      z4 (Q4 x) = normal ν (z4 x) ∧ ‖Q4 x‖ = ‖x‖) ∧
    (∀ x : E5, Q5 x 0 = x 0 ∧ Q5 x 1 = x 1 ∧ Q5 x 2 = x 2 ∧
      z5 (Q5 x) = normal ν (z5 x) ∧ ‖Q5 x‖ = ‖x‖) ∧
    (∀ (t : ℝ) (x : E4), 0 ≤ t → Q4 (t • x) = t • Q4 x) ∧
    (∀ x : E4, Q4 (S4StereographicMetric.reflection x) =
      S4StereographicMetric.reflection (Q4 x)) ∧
    (∀ x : S3, (q3 x : E4) = Q4 x) ∧ (∀ x : S4, (q4 x : E5) = Q5 x) ∧
    IsOpenMap q3 ∧ Surjective q3 ∧ IsOpenMap q4 ∧ Surjective q4 ∧
    (∀ (c : Bool) (x : E4), q4 (S4StereographicMetric.sphereMap c x) =
      S4StereographicMetric.sphereMap c (Q4 x)) ∧
    (∀ x : S3, z4 x = 0 → q3 x = x) ∧
    (∀ x : S4, z5 x = 0 → q4 x = x) ∧
    (∀ x y : S3, q3 x = q3 y ↔
      (x : E4) 0 = (y : E4) 0 ∧ (x : E4) 1 = (y : E4) 1 ∧
        ∃ r : ℕ, r < ν ∧ z4 y = ζ ^ r * z4 x) ∧
    (∀ x y : S4, q4 x = q4 y ↔ ∃ r : ℕ, r < ν ∧
      y = RoundS4CyclicGeometry.sphereRotate ((r : ℝ) * alpha) x) := by
  intro E4' E5' S4 S3 z4 z5 normal ν ell hPos hLt alpha ζ
  obtain ⟨Q4,ho4,hs4,hv4,hn4,hFib4⟩ := ambient_quotient split4 ν ell hPos hLt
  obtain ⟨Q5,ho5,hs5,hv5,hn5,hFib5⟩ := ambient_quotient split5 ν ell hPos hLt
  have h40 (x : E4) : Q4 x 0 = x 0 := congrArg (fun p : Coord4 => p.1.1) (hv4 x)
  have h41 (x : E4) : Q4 x 1 = x 1 := congrArg (fun p : Coord4 => p.1.2) (hv4 x)
  have h4z (x : E4) : normal4 (Q4 x) = angular ν (normal4 x) := congrArg Prod.snd (hv4 x)
  have h4norm (x : E4) : ‖Q4 x‖ = ‖x‖ := by
    have h2 : ‖Q4 x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm4_sq (Q4 x),norm4_sq x,h40,h41]
      exact congrArg (fun r : ℝ => x 0 ^ 2 + x 1 ^ 2 + r ^ 2) (hn4 x)
    nlinarith [norm_nonneg (Q4 x),norm_nonneg x]
  have h50 (x : E5) : Q5 x 0 = x 0 := congrArg (fun p : Coord5 => p.1.1) (hv5 x)
  have h51 (x : E5) : Q5 x 1 = x 1 := congrArg (fun p : Coord5 => p.1.2.1) (hv5 x)
  have h52 (x : E5) : Q5 x 2 = x 2 := congrArg (fun p : Coord5 => p.1.2.2) (hv5 x)
  have h5z (x : E5) : normal5 (Q5 x) = angular ν (normal5 x) := congrArg Prod.snd (hv5 x)
  have h5norm (x : E5) : ‖Q5 x‖ = ‖x‖ := by
    have h2 : ‖Q5 x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm5_sq (Q5 x),norm5_sq x,h50,h51,h52]
      exact congrArg (fun r : ℝ => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + r ^ 2) (hn5 x)
    nlinarith [norm_nonneg (Q5 x),norm_nonneg x]
  have h4 (x : E4) : Q4 x 0 = x 0 ∧ Q4 x 1 = x 1 ∧
      normal4 (Q4 x) = angular ν (normal4 x) ∧ ‖Q4 x‖ = ‖x‖ :=
    ⟨h40 x,h41 x,h4z x,h4norm x⟩
  have h5 (x : E5) : Q5 x 0 = x 0 ∧ Q5 x 1 = x 1 ∧ Q5 x 2 = x 2 ∧
      normal5 (Q5 x) = angular ν (normal5 x) ∧ ‖Q5 x‖ = ‖x‖ :=
    ⟨h50 x,h51 x,h52 x,h5z x,h5norm x⟩
  obtain ⟨q3,hq3,ho3,hs3⟩ := restrict_sphere Q4 ho4 hs4 h4norm
  obtain ⟨q4,hq4,hoQ4,hsQ4⟩ := restrict_sphere Q5 ho5 hs5 h5norm
  refine ⟨Q4,Q5,q3,q4,ho4,hs4,ho5,hs5,h4,h5,?_,?_,hq3,hq4,ho3,hs3,hoQ4,hsQ4,?_,?_,?_,?_,?_⟩
  · intro t x ht
    apply eq4_of_coordinates
    · change Q4 (t • x) 0 = t * Q4 x 0
      rw [h40,h40]
      rfl
    · change Q4 (t • x) 1 = t * Q4 x 1
      rw [h41,h41]
      rfl
    · rw [h4z,normal4_smul,normal4_smul,angular_scale ν ht,h4z]
  · intro x
    apply eq4_of_coordinates
    · change Q4 (S4StereographicMetric.reflection x) 0 = -(Q4 x 0)
      rw [h40,h40]
      rfl
    · change Q4 (S4StereographicMetric.reflection x) 1 = Q4 x 1
      rw [h41,h41]
      rfl
    · rw [h4z,normal4_reflection,normal4_reflection,h4z]
  · intro c x
    apply Subtype.ext
    refine (hq4 (S4StereographicMetric.sphereMap c x)).trans ?_
    exact ambient_chart_commute ν Q4 Q5 h4 (fun y => ⟨h50 y,h51 y,h52 y,h5z y⟩) c x
  · intro x hx
    apply Subtype.ext
    rw [hq3]
    exact eq4_of_coordinates (h40 x) (h41 x) (by rw [h4z]; change angular ν (z4 x) = z4 x; rw [hx,angular_zero])
  · intro x hx
    apply Subtype.ext
    rw [hq4]
    exact eq5_of_coordinates (h50 x) (h51 x) (h52 x)
      (by rw [h5z]; change angular ν (z5 x) = z5 x; rw [hx,angular_zero])
  · intro x y
    rw [restricted_fibre Q4 q3 hq3,hFib4]
    change (((x : E4) 0,(x : E4) 1) = ((y : E4) 0,(y : E4) 1) ∧ _) ↔ _
    rw [Prod.mk.injEq,and_assoc]
    exact Iff.rfl
  · intro x y
    rw [restricted_fibre Q5 q4 hq4,hFib5]
    have hRot (r : ℕ) : normal5 (RoundS4CyclicGeometry.sphereRotate ((r : ℝ) * alpha) x).1 =
        ζ ^ r * normal5 x := by
      change normal5 (RoundS4CyclicGeometry.ambientRotate ((r : ℝ) * alpha) x) = _
      rw [normal5_rotation]
      exact congrArg (fun a : ℂ => a * normal5 x) (original_power_angle ν r)
    constructor
    · rintro ⟨hT,r,hr,hZ⟩
      refine ⟨r,hr,Subtype.ext (eq5_of_coordinates ?_ ?_ ?_ (hZ.trans (hRot r).symm))⟩
      · exact (congrArg (fun p : ℝ × ℝ × ℝ => p.1) hT).symm
      · exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hT).symm
      · exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hT).symm
    · rintro ⟨r,hr,rfl⟩
      exact ⟨rfl,r,hr,hRot r⟩

run_cmd recordBoundary "SAME_SPHERE_MAPS_CHARTS_AXIS_AND_ORBIT_FIBRES"

end KnotHolonomy.ProofExecution20261113.OriginalSphereAngularQuotientCommutesWithItsTwoNativeCharts
