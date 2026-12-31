import KnotHolonomy.ProofExecution20261113.OriginalSobolevGaugeActionAndOrbit
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Maps.Basic

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators Matrix Matrix.Norms.Operator
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace KnotHolonomy.ProofExecution20261113.OriginalGaugeCurvatureAndASDGraph
universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"AGY10:{stage}:NOT_PASS {stamp}"
  IO.FS.withFile "AGY10_BOUNDARIES.log" .append fun out => do
    out.putStrLn message
    out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private theorem strong_l2_sub {μ : Measure E4} {f g : E4 → Mat} {fn gn : ℕ → E4 → Mat}
    (hf : Tendsto (fun n => eLpNorm (fun x => fn n x - f x) 2 μ) atTop (𝓝 0))
    (hg : Tendsto (fun n => eLpNorm (fun x => gn n x - g x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => (fn n x - gn n x) - (f x - g x)) 2 μ) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hf.add hg) (fun _ => bot_le) (fun n => ?_)
  have he : (fun x => (fn n x - gn n x) - (f x - g x)) =
      (fun x => fn n x - f x) - (fun x => gn n x - g x) := by funext x; simp only [Pi.sub_apply]; abel
  rw [he]
  exact eLpNorm_sub_le (p := 2) (by norm_num)

private abbrev dir (i : Fin 4) (f : E4 → Mat) (x : E4) := fderiv ℝ f x (basis i)

private theorem dir_mul (i : Fin 4) {f g : E4 → Mat} {x : E4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir i (fun y => f y * g y) x = dir i f x * g x + f x * dir i g x := by
  unfold dir
  rw [fderiv_fun_mul' hf hg]
  change f x * (fderiv ℝ g x) (basis i) + (fderiv ℝ f x) (basis i) * g x = _
  exact add_comm _ _

private theorem dir_smooth {U : Set E4} (hU : IsOpen U) {f : E4 → Mat}
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin 4) : ContDiffOn ℝ ∞ (dir i f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem dir_comm {U : Set E4} (hU : IsOpen U) {f : E4 → Mat}
    (hf : ContDiffOn ℝ ∞ f U) {x : E4} (hx : x ∈ U) (i j : Fin 4) :
    dir i (dir j f) x = dir j (dir i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_of_isOpen (m := ∞) hU (by simp)).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have he (i j : Fin 4) : dir i (dir j f) x = fderiv ℝ (fderiv ℝ f) x (basis i) (basis j) := by
    unfold dir
    rw [fderiv_clm_apply hd (differentiableAt_const (basis j))]
    simp
  rw [he i j, he j i]
  exact ((hf.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)).eq _ _

private theorem curvature_algebra {R : Type*} [Ring R]
    (g ai aj bi bj gi gj daj dai dbj dbi s : R)
    (hi : bi * g = g * ai - gi) (hj : bj * g = g * aj - gj)
    (hij : dbj * g + bj * gi = gi * aj + g * daj - s)
    (hji : dbi * g + bi * gj = gj * ai + g * dai - s) :
    (dbj - dbi + bi * bj - bj * bi) * g = g * (daj - dai + ai * aj - aj * ai) := by
  have h1 : dbj * g = gi * aj + g * daj - s - bj * gi := eq_sub_of_add_eq hij
  have h2 : dbi * g = gj * ai + g * dai - s - bi * gj := eq_sub_of_add_eq hji
  have h3 : bi * (g * aj) = (g * ai - gi) * aj := by rw [← mul_assoc, hi]
  have h4 : bj * (g * ai) = (g * aj - gj) * ai := by rw [← mul_assoc, hj]
  calc
    _ = (dbj * g - dbi * g) + bi * (bj * g) - bj * (bi * g) := by
      simp only [add_mul, sub_mul, mul_assoc]
    _ = (gi * aj + g * daj - s - bj * gi) - (gj * ai + g * dai - s - bi * gj) +
        bi * (g * aj - gj) - bj * (g * ai - gi) := by rw [h1, h2, hi, hj]
    _ = _ := by
      rw [mul_sub, mul_sub, h3, h4]
      simp only [sub_mul, mul_sub, mul_add, add_mul, mul_assoc]
      abel

private theorem dir_sub (i : Fin 4) {f g : E4 → Mat} {x : E4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir i (fun y => f y - g y) x = dir i f x - dir i g x := by
  unfold dir
  rw [fderiv_fun_sub hf hg]
  rfl



-- Proposed source for corrected contract only. NOT verified against current registered contract.

run_cmd recordBoundary "AGY10_DECL_0_BEGIN"
theorem native_reference_curvature_and_selfdual_rows_transform_by_the_same_gauge :
let M := Matrix (Fin 2) (Fin 2) ℂ;
let Field := E4 → M;
let D := fun (i : Fin 4) (f : Field) (x : E4) => fderiv ℝ f x (basis i);
∀ (U : Set E4), IsOpen U →
∀ (ref a : Fin 4 → Field) (g h : Field),
  (∀ i, ContDiffOn ℝ ∞ (ref i) U) → (∀ i, ContDiffOn ℝ ∞ (a i) U) →
  ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ h U →
  (∀ x ∈ U, g x * h x = 1 ∧ h x * g x = 1) →
  let k := fun i x => D i g x + ref i x * g x - g x * ref i x;
  let ag := fun i x => g x * a i x * h x - k i x * h x;
  let A := fun i x => ref i x + a i x;
  let B := fun i x => ref i x + ag i x;
  let R := fun (v : Fin 4 → Field) (i j : Fin 4) (x : E4) =>
    D i (v j) x - D j (v i) x + v i x * v j x - v j x * v i x;
  let H := fun (q : Fin 4 → Fin 4 → Field) (coeff : Fin 3 → Fin 4 → Fin 4 → E4 → ℝ)
      (r : Fin 3) (x : E4) =>
    ∑ i : Fin 4, ∑ j : Fin 4, coeff r i j x • q i j x;
  (∀ i, ContDiffOn ℝ ∞ (ag i) U) ∧
  (∀ i x, x ∈ U → B i x = g x * A i x * h x - D i g x * h x) ∧
  (∀ i j x, x ∈ U → R B i j x = g x * R A i j x * h x) ∧
  (∀ coeff r x, x ∈ U → H (R B) coeff r x = g x * H (R A) coeff r x * h x) ∧
  (∀ coeff x, x ∈ U → ((∀ r, H (R B) coeff r x = 0) ↔ (∀ r, H (R A) coeff r x = 0)))
 := by
  intro M Field D U hU ref a g h href ha hg hh hgh k ag A B R H
  have hDg (i : Fin 4) : ContDiffOn ℝ ∞ (D i g) U := dir_smooth hU hg i
  have hag (i : Fin 4) : ContDiffOn ℝ ∞ (ag i) U :=
    ((hg.mul (ha i)).mul hh).sub ((((hDg i).add ((href i).mul hg)).sub (hg.mul (href i))).mul hh)
  have hA (i : Fin 4) : ContDiffOn ℝ ∞ (A i) U := (href i).add (ha i)
  have hB (i : Fin 4) : ContDiffOn ℝ ∞ (B i) U := (href i).add (hag i)
  have hformula (i : Fin 4) (x : E4) (hx : x ∈ U) :
      B i x = g x * A i x * h x - D i g x * h x := by
    dsimp [B, A, ag, k]
    simp only [add_mul, sub_mul, mul_add, mul_sub, mul_assoc, (hgh x hx).1, mul_one]
    abel
  have hinter (i : Fin 4) (x : E4) (hx : x ∈ U) :
      B i x * g x = g x * A i x - D i g x := by
    rw [hformula i x hx]
    simp only [sub_mul, mul_assoc, (hgh x hx).2, mul_one]
  have hderiv (i j : Fin 4) (x : E4) (hx : x ∈ U) :
      D i (B j) x * g x + B j x * D i g x =
      D i g x * A j x + g x * D i (A j) x - D i (D j g) x := by
    have hdB := ((hB j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hdA := ((hA j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hdg := (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hddg := ((hDg j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have he : (fun y => B j y * g y) =ᶠ[𝓝 x] (fun y => g y * A j y - D j g y) :=
      Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => hinter j y hy)
    have he' := congrArg (fun F : E4 →L[ℝ] M => F (basis i)) (he.fderiv_eq (𝕜 := ℝ))
    change dir i (fun y => B j y * g y) x = dir i (fun y => g y * A j y - D j g y) x at he'
    rw [dir_mul i hdB hdg, dir_sub i (f := fun y => g y * A j y) (g := D j g) (hdg.mul hdA) hddg, dir_mul i hdg hdA] at he'
    exact he'
  have hcurv (i j : Fin 4) (x : E4) (hx : x ∈ U) :
      R B i j x = g x * R A i j x * h x := by
    have hm := dir_comm hU hg hx i j
    change D i (D j g) x = D j (D i g) x at hm
    have hj := hderiv j i x hx
    rw [← hm] at hj
    have halg := curvature_algebra (g x) (A i x) (A j x) (B i x) (B j x)
      (D i g x) (D j g x) (D i (A j) x) (D j (A i) x) (D i (B j) x) (D j (B i) x)
      (D i (D j g) x) (hinter i x hx) (hinter j x hx) (hderiv i j x hx) hj
    change R B i j x * g x = g x * R A i j x at halg
    have hc := congrArg (fun q : M => q * h x) halg
    simpa only [mul_assoc, (hgh x hx).1, mul_one] using hc
  have hrows (coeff : Fin 3 → Fin 4 → Fin 4 → E4 → ℝ) (r : Fin 3) (x : E4) (hx : x ∈ U) :
      H (R B) coeff r x = g x * H (R A) coeff r x * h x := by
    dsimp [H]
    simp_rw [hcurv _ _ x hx]
    rw [Finset.mul_sum, Finset.sum_mul]
    simp only [Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc]
  refine ⟨hag, hformula, hcurv, hrows, ?_⟩
  intro coeff x hx
  constructor
  · intro hz r
    have he : g x * H (R A) coeff r x * h x = 0 := (hrows coeff r x hx).symm.trans (hz r)
    have hc := congrArg (fun q : M => h x * q * g x) he
    have hcancel (q : M) : h x * (g x * q * h x) * g x = q := by
      calc
        _ = (h x * g x) * q * (h x * g x) := by simp only [mul_assoc]
        _ = q := by rw [(hgh x hx).2, one_mul, mul_one]
    simpa only [hcancel, mul_zero, zero_mul] using hc
  · intro hz r
    rw [hrows coeff r x hx, hz r, mul_zero, zero_mul]


run_cmd recordBoundary "AGY10_DECL_1_BEGIN"
theorem same_bare_curvature_rows_and_quadratic_terms_pass_to_strong_gauge_limits :
let M := Matrix (Fin 2) (Fin 2) ℂ;
let Field := E4 → M;
letI : MeasurableSpace M := borel M;
letI : BorelSpace M := ⟨rfl⟩;
∀ (μ : Measure E4) (L : ℝ), 0 ≤ L →
  ∀ (g h : Field) (gn hn : ℕ → Field),
    Measurable g → Measurable h → (∀ n, Measurable (gn n) ∧ Measurable (hn n)) →
    (∀ᵐ x ∂μ, ‖g x‖ ≤ L ∧ ‖h x‖ ≤ L ∧ ∀ n, ‖gn n x‖ ≤ L ∧ ‖hn n x‖ ≤ L) →
    (∀ᵐ x ∂μ, Tendsto (fun n : ℕ => gn n x) atTop (𝓝 (g x)) ∧
      Tendsto (fun n : ℕ => hn n x) atTop (𝓝 (h x))) →
    ∀ (a : Fin 4 → Field) (an : ℕ → Fin 4 → Field),
      (∀ i, MemLp (a i) 4 μ) → (∀ n i, MemLp (an n i) 4 μ) →
      (∀ i, Tendsto (fun n => eLpNorm (fun x => an n i x - a i x) 4 μ) atTop (𝓝 0)) →
      ∀ (f b : Fin 3 → Field) (fn bn : ℕ → Fin 3 → Field),
        (∀ r, MemLp (f r) 2 μ ∧ MemLp (b r) 2 μ) →
        (∀ n r, MemLp (fn n r) 2 μ ∧ MemLp (bn n r) 2 μ) →
        (∀ r, Tendsto (fun n => eLpNorm (fun x => fn n r x - f r x) 2 μ) atTop (𝓝 0) ∧
          Tendsto (fun n => eLpNorm (fun x => bn n r x - b r x) 2 μ) atTop (𝓝 0)) →
        (∀ n r, bn n r =ᵐ[μ] fun x => gn n x * fn n r x * hn n x) →
        (∀ i j,
          MemLp (fun x => a i x * a j x - a j x * a i x) 2 μ ∧
          (∀ n, MemLp (fun x => an n i x * an n j x - an n j x * an n i x) 2 μ) ∧
          Tendsto (fun n => eLpNorm
            (fun x => (an n i x * an n j x - an n j x * an n i x) -
              (a i x * a j x - a j x * a i x)) 2 μ) atTop (𝓝 0)) ∧
        (∀ r, MemLp (fun x => g x * f r x * h x) 2 μ ∧
          (∀ n, MemLp (fun x => gn n x * fn n r x * hn n x) 2 μ) ∧
          Tendsto (fun n => eLpNorm
            (fun x => gn n x * fn n r x * hn n x - g x * f r x * h x) 2 μ) atTop (𝓝 0) ∧
          (b r =ᵐ[μ] fun x => g x * f r x * h x))
 := by
  intro M Field
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  intro μ L hL g h gn hn hg hh hmn hb hc a an ha han hac f b fn bn hf hfn hfc hbn
  constructor
  · intro i j
    have hp := OriginalSobolevGaugeActionAndOrbit.same_two_positive_gauge_factors_have_strong_l2_product
      μ (a i) (a j) (fun n => an n i) (fun n => an n j) (ha i) (ha j)
      (fun n => ⟨han n i, han n j⟩) (hac i) (hac j)
    have hq := OriginalSobolevGaugeActionAndOrbit.same_two_positive_gauge_factors_have_strong_l2_product
      μ (a j) (a i) (fun n => an n j) (fun n => an n i) (ha j) (ha i)
      (fun n => ⟨han n j, han n i⟩) (hac j) (hac i)
    exact ⟨hp.1.sub hq.1, fun n => (hp.2.2.1 n).sub (hq.2.2.1 n), strong_l2_sub hp.2.2.2 hq.2.2.2⟩
  · intro r
    have hz : Tendsto (fun _n : ℕ => eLpNorm (fun _x : E4 => (0 : M) - 0) 2 μ) atTop (𝓝 0) := by
      simp only [sub_self, eLpNorm_fun_zero]
      exact tendsto_const_nhds
    have ht := OriginalSobolevGaugeActionAndOrbit.same_affine_gauge_values_are_strongly_continuous_in_l2
      μ L hL g h gn hn hg hh hmn hb hc
      (fun _ => f r) (fun _ => 0) (fun n _ => fn n r) (fun _ _ => 0)
      (fun _ => ⟨(hf r).1, MemLp.zero⟩) (fun n _ => ⟨(hfn n r).1, MemLp.zero⟩)
      (fun _ => ⟨(hfc r).1, hz⟩) (0 : Fin 4)
    simp only [Pi.zero_apply, zero_mul, sub_zero] at ht
    refine ⟨ht.1, ht.2.1, ht.2.2, ?_⟩
    have hc' : Tendsto (fun n => eLpNorm (fun x => bn n r x - g x * f r x * h x) 2 μ) atTop (𝓝 0) := by
      apply ht.2.2.congr'
      exact Eventually.of_forall fun n => eLpNorm_congr_ae ((hbn n r).sub EventuallyEq.rfl).symm
    have hbnd (n : ℕ) : eLpNorm (fun x => b r x - g x * f r x * h x) 2 μ ≤
        eLpNorm (fun x => bn n r x - b r x) 2 μ + eLpNorm (fun x => bn n r x - g x * f r x * h x) 2 μ := by
      have he : (fun x => b r x - g x * f r x * h x) =
          (fun x => b r x - bn n r x) + (fun x => bn n r x - g x * f r x * h x) := by
        funext x; simp only [Pi.add_apply]; abel
      rw [he]
      exact (eLpNorm_add_le (p := 2) (by norm_num)).trans_eq (by
        have hcomm : eLpNorm (fun x => b r x - bn n r x) 2 μ = eLpNorm (fun x => bn n r x - b r x) 2 μ :=
          eLpNorm_congr_norm_ae ((hf r).2.sub (hfn n r).2).aestronglyMeasurable
            ((hfn n r).2.sub (hf r).2).aestronglyMeasurable (Eventually.of_forall fun x => norm_sub_rev _ _)
        exact congrArg (fun t => t + eLpNorm (fun x => bn n r x - g x * f r x * h x) 2 μ) hcomm)
    have he0 : eLpNorm (fun x => b r x - g x * f r x * h x) 2 μ = 0 :=
      tendsto_nhds_unique tendsto_const_nhds
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using ((hfc r).2.add hc')) (fun _ => bot_le) hbnd)
    filter_upwards [(eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp he0] with x hx
    exact sub_eq_zero.mp hx


run_cmd recordBoundary "AGY10_DECL_2_BEGIN"
theorem same_bare_asd_graph_zero_fibre_and_direct_orbit_are_gauge_invariant :
∀ (G : Type u) (CoreX CoreY X Y : Type v),
  ∀ [Group G] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G CoreX] [MulAction G CoreY] [MulAction G X] [MulAction G Y],
  ∀ (jx : CoreX → X) (jy : CoreY → Y) (Res : CoreX → CoreY → Prop) (zeroRow : Y → Prop),
    (∀ g : G, Continuous (fun x : X => g • x) ∧ Continuous (fun y : Y => g • y)) →
    (∀ (g : G) (a : CoreX), jx (g • a) = g • jx a) → (∀ (g : G) (b : CoreY), jy (g • b) = g • jy b) →
    (∀ (g : G) (a : CoreX) (b : CoreY), Res a b → Res (g • a) (g • b)) →
    (∀ (g : G) (y : Y), zeroRow y → zeroRow (g • y)) →
    let core : Set (X × Y) := {z | ∃ a b, z.1 = jx a ∧ z.2 = jy b ∧ Res a b};
    let sol := fun x : X => ∃ y : Y, zeroRow y ∧ (x,y) ∈ closure core;
    let Direct := fun x z : {x : X // sol x} => ∃ g : G, g • x.1 = z.1;
    (∀ g : G, (fun z : X × Y => (g • z.1, g • z.2)) '' core = core) ∧
    (∀ (g : G) (x : X) (y : Y), (g • x, g • y) ∈ closure core ↔ (x,y) ∈ closure core) ∧
    (∀ (g : G) (x : X), sol (g • x) ↔ sol x) ∧
    (∀ x z : {x : X // sol x}, Relation.EqvGen Direct x z ↔ Direct x z)
 := by
  intro G CoreX CoreY X Y iG iX iY iCX iCY iAX iAY jx jy Res zeroRow hcts hx hy hRes hzero core sol Direct
  let T (g : G) (z : X × Y) : X × Y := (g • z.1, g • z.2)
  have hcore (g : G) : MapsTo (T g) core core := by
    rintro z ⟨a, b, ha, hb, hab⟩
    refine ⟨g • a, g • b, ?_, ?_, hRes g a b hab⟩
    · change g • z.1 = jx (g • a)
      rw [ha, hx]
    · change g • z.2 = jy (g • b)
      rw [hb, hy]
  have himage (g : G) : T g '' core = core := by
    apply Set.Subset.antisymm
    · rintro z ⟨w, hw, rfl⟩
      exact hcore g hw
    intro z hz
    refine ⟨T g⁻¹ z, hcore g⁻¹ hz, ?_⟩
    simp [T]
  have hcl (g : G) : MapsTo (T g) (closure core) (closure core) :=
    (hcore g).closure (((hcts g).1.comp continuous_fst).prodMk ((hcts g).2.comp continuous_snd))
  have hclosure (g : G) (x : X) (y : Y) :
      (g • x, g • y) ∈ closure core ↔ (x,y) ∈ closure core := by
    constructor
    · intro hh
      have hm := hcl g⁻¹ hh
      simpa [T] using hm
    · intro hz; exact hcl g hz
  have hsol (g : G) (x : X) : sol x → sol (g • x) := by
    rintro ⟨y, hz, hc⟩
    exact ⟨g • y, hzero g y hz, (hclosure g x y).mpr hc⟩
  have heq : Equivalence Direct := {
    refl := fun x => ⟨1, one_smul G x.1⟩
    symm := by
      rintro x z ⟨g, hg⟩
      refine ⟨g⁻¹, ?_⟩
      rw [← hg, inv_smul_smul]
    trans := by
      rintro x z t ⟨g, hg⟩ ⟨h, hh⟩
      refine ⟨h * g, ?_⟩
      rw [mul_smul, hg, hh] }
  exact ⟨himage, hclosure, fun g x => ⟨fun hh => by simpa using hsol g⁻¹ (g • x) hh, hsol g x⟩,
    fun _ _ => heq.eqvGen_iff⟩


run_cmd recordBoundary "AGY10_PROPOSED_SOURCE_EOF"
end KnotHolonomy.ProofExecution20261113.OriginalGaugeCurvatureAndASDGraph
