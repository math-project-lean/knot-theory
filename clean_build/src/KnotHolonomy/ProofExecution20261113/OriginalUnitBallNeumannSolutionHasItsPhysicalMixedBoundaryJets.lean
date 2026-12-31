import KnotHolonomy.ProofExecution20261113.OriginalReflectedCollarHasItsSmoothActualTangentialCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalReflectedNeumannForcingHasItsActualTangentialWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannHasItsActualReflectedTangentTower
import KnotHolonomy.ProofExecution20261113.OriginalNeumannPositiveHalfHasSmoothNormalRecoveryCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalPositiveHalfFiniteMixedNormalTangentialTower

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannSolutionHasItsPhysicalMixedBoundaryJets

open scoped BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1003:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_FIVE_PUBLISHED_PHYSICAL_JET_PARENTS"

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev Dir := {i : Fin 4 // i ≠ n}
private abbrev t (x : X) := inner ℝ x (b n)
private abbrev tang (x : X) := x - t x • b n
private abbrev U : Set X := {x | ‖tang x‖ < 1 ∧ t x < 1}
private abbrev U₀ : Set X := {x | ‖tang x‖ < 1}
private abbrev Orient := X ≃ₗᵢ[ℝ] X
private abbrev Q (r : ℝ) := Metric.ball (0 : X) r
private abbrev P (r : ℝ) := Q r ∩ {x : X | 0 < t x}
private abbrev m : Measure X := volume
private abbrev ν (r : ℝ) := m.restrict (Q r)
private abbrev σ (r : ℝ) := m.restrict (P r)
private abbrev PLp (r : ℝ) := Lp ℝ 2 (ν r)
private abbrev physical (O : Orient) (x : X) :=
  (1 - t x) • O (tang x + Real.sqrt (1 - ‖tang x‖ ^ 2) • b n)
private abbrev gram (O : Orient) (x : X) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => inner ℝ (fderiv ℝ (physical O) x (b i)) (fderiv ℝ (physical O) x (b j))
private abbrev density (O : Orient) (x : X) := Real.sqrt (Matrix.det (gram O x))
private abbrev fold (x : X) := x - (t x - |t x|) • b n
private abbrev d (u : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ u x (b i)

private abbrev WD (Ω : Set X) (u v : X → ℝ) (i : Fin 4) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x, v x * φ x ∂(m.restrict Ω)) = -(∫ x, u x * d φ i x ∂(m.restrict Ω))

private theorem positive_mem (r : ℝ) : ∀ᵐ x ∂(σ r), x ∈ P r := by
  have hP : IsOpen (P r) := Metric.isOpen_ball.inter
    (isOpen_lt continuous_const (continuous_id.inner continuous_const))
  exact ae_restrict_mem hP.measurableSet

private theorem on_positive {r : ℝ} {f g : X → ℝ} (h : f =ᵐ[ν r] g) : f =ᵐ[σ r] g :=
  h.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))

private theorem restrict_test (Ω : Set X) (u : X → ℝ) {φ : X → ℝ} (h : tsupport φ ⊆ Ω) :
    ∫ x, u x * φ x ∂(m.restrict Ω) = ∫ x, u x * φ x ∂m := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (h hx')), mul_zero]

private theorem restrict_wd {r : ℝ} {u v : X → ℝ} {i : Fin 4}
    (h : WD (Q r) u v i) : WD (P r) u v i := by
  intro φ hφ hc hs
  have hd := (tsupport_fderiv_apply_subset ℝ (b i)).trans hs
  rw [restrict_test (P r) v hs, restrict_test (P r) u hd]
  have hw := h φ hφ hc (hs.trans inter_subset_left)
  rw [restrict_test (Q r) v (hs.trans inter_subset_left),
    restrict_test (Q r) u (hd.trans inter_subset_left)] at hw
  exact hw

private theorem coefficient_forcing_smooth (O : Orient) {f : X → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (fun x => density O x * f (physical O x)) U := by
  have ht : ContDiff ℝ ∞ t := contDiff_id.inner ℝ contDiff_const
  have hF : ContDiffOn ℝ ∞ (physical O) U :=
    (OriginalUnitSphereNormalCollarHasActualMetricAndJacobian.the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume.2.2.1 O).2.1
  have hTang : ContDiffOn ℝ ∞ (fun x => density O (tang x)) U₀ := by
    have hc := OriginalReflectedCollarHasItsSmoothActualTangentialCoefficients.the_original_reflected_collar_has_its_smooth_tangential_coefficient_fields_of_every_order.2.2.1 O n n
    simpa only [eq_self, and_self, ite_true] using hc.1
  have hVol : ContDiffOn ℝ ∞ (density O) U := by
    apply (((contDiffOn_const.sub ht.contDiffOn).pow 3).mul
      (hTang.mono (fun _ hx => hx.1))).congr
    intro x hx
    exact ((OriginalSphereCollarCoefficientsSeparateTheirNormalPowers.the_same_original_sphere_collar_metric_inverse_and_reflection_separate_their_exact_normal_powers O).1 x hx).2.2.2
  exact hVol.mul (hf.comp_contDiffOn hF)

private theorem sum_tangential (F : Fin 4 → Fin 4 → ℝ) :
    (∑ i ∈ Finset.univ.erase n, ∑ j ∈ Finset.univ.erase n, F i j) =
      ∑ i : Dir, ∑ j : Dir, F i.val j.val := by
  have h (i : Fin 4) : i ∈ Finset.univ.erase n ↔ i ≠ n := by simp
  calc
    _ = ∑ i : Dir, ∑ j ∈ Finset.univ.erase n, F i.val j :=
      Finset.sum_subtype (Finset.univ.erase n) h _
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_subtype (Finset.univ.erase n) h _

private theorem restrict_fold {r : ℝ} {f : X → ℝ} :
    (fun x => f (fold x)) =ᵐ[σ r] f := by
  filter_upwards [positive_mem r] with x hx
  have ht : 0 < t x := hx.2
  change f (x - (t x - |t x|) • b n) = f x
  rw [abs_of_pos ht, sub_self, zero_smul, sub_zero]

private theorem read_positive {r : ℝ} (R : X → X) (ε : ℝ) (f : X → ℝ) :
    (fun x => if 0 ≤ t x then f x else ε * f (R x)) =ᵐ[σ r] f := by
  filter_upwards [positive_mem r] with x hx
  exact ite_eq_left (le_of_lt hx.2)

run_cmd recordBoundary "SAME_POSITIVE_HALF_RESTRICTED_TABLE"

private theorem restrict_table {r : ℝ} {L : ℕ}
    (u : List Dir → PLp r) (g : List Dir → Fin 4 → PLp r) (H : List Dir → Fin 4 → Fin 4 → PLp r)
    (hRows : ∀ w, w.length ≤ L → (∀ i, WD (Q r) (u w) (g w i) i) ∧
      (∀ i j, WD (Q r) (g w j) (H w i j) i) ∧ ∀ i j, H w i j = H w j i)
    (hWords : ∀ w, w.length < L → ∀ ℓ : Dir, u (w ++ [ℓ]) = g w ℓ.val ∧
      (∀ j, g (w ++ [ℓ]) j = H w j ℓ.val) ∧
      ∀ i j, WD (Q r) (H w i j) (H (w ++ [ℓ]) i j) ℓ.val) :
    (∀ w, w.length ≤ L →
      MemLp (u w) 2 (σ r) ∧ MemLp (g w n) 2 (σ r) ∧ MemLp (H w n n) 2 (σ r) ∧
      WD (P r) (u w) (g w n) n ∧ WD (P r) (g w n) (H w n n) n) ∧
    ∀ w, w.length < L → ∀ ℓ : Dir,
      WD (P r) (u w) (u (w ++ [ℓ])) ℓ.val ∧
      WD (P r) (g w n) (g (w ++ [ℓ]) n) ℓ.val ∧
      WD (P r) (H w n n) (H (w ++ [ℓ]) n n) ℓ.val := by
  have hMeasure : σ r ≤ ν r := Measure.restrict_mono inter_subset_left le_rfl
  constructor
  · intro w hw
    have h := hRows w hw
    exact ⟨(Lp.memLp (u w)).mono_measure hMeasure, (Lp.memLp (g w n)).mono_measure hMeasure,
      (Lp.memLp (H w n n)).mono_measure hMeasure, restrict_wd (h.1 n), restrict_wd (h.2.1 n n)⟩
  · intro w hw ℓ
    have h := hRows w hw.le
    obtain ⟨hu,hg,hH⟩ := hWords w hw ℓ
    have hg' : g (w ++ [ℓ]) n = H w ℓ.val n := (hg n).trans (h.2.2 n ℓ.val)
    exact ⟨hu ▸ restrict_wd (h.1 ℓ.val), hg' ▸ restrict_wd (h.2.1 ℓ.val n),
      restrict_wd (hH n n)⟩

set_option linter.unusedVariables false in
theorem the_same_actual_ball_solution_has_all_finite_positive_half_mixed_weak_jets :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun z : E4 => inner ℝ z (b n);
  let tang := fun z : E4 => z - t z • b n;
  let U : Set E4 := {z | ‖tang z‖ < 1 ∧ t z < 1};
  let θ := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) =>
    O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n);
  let F := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => (1 - t z) • θ O z;
  let D := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => fderiv ℝ (F O) z;
  let G : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j => inner ℝ (D O z (b i)) (D O z (b j));
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  let A : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j =>
      Real.sqrt (Matrix.det (G O z)) *
        (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G O z)) i j;
  let fold := fun z : E4 => z - (t z - |t z|) • b n;
  let Ae : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ := fun O z => A O (fold z);
  let m : Measure E4 := volume;
  let B := Metric.ball (0 : E4) 1;
  let μ := m.restrict B;
  let LpB := Lp ℝ 2 μ;
  let T := PiLp 2 (fun _ : Fin 5 => LpB);
  let V := fun (a : T) => ((a 0 : LpB) : E4 → ℝ);
  let H := fun (a : T) (j : Fin 4) => ((a j.succ : LpB) : E4 → ℝ);
  let W := fun (Ω : Set E4) (v : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ j : Fin 4, (∫ x : E4, g j x * φ x ∂(m.restrict Ω)) =
        -(∫ x : E4, v x * d φ j x ∂(m.restrict Ω));
  let R := fun x : E4 => x - (2 * t x) • b n;
  let s := fun j : Fin 4 => if j = n then (-1 : ℝ) else 1;
  let E := fun (ε : ℝ) (v : E4 → ℝ) (x : E4) =>
    if 0 ≤ t x then v x else ε * v (R x);
  let Dir := {i : Fin 4 // i ≠ n};
  let sg := fun x : ℝ => if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0;
  let vol := fun O z => Real.sqrt (Matrix.det (G O z));
  let q := fun (i j : Fin 4) => if i = n ∧ j = n then 3 else (1 : ℕ);
  let C := fun (O : E4 ≃ₗᵢ[ℝ] E4) (i j : Fin 4) (z : E4) =>
    if i = n ∧ j = n then vol O (tang z)
    else if i ≠ n ∧ j ≠ n then A O (tang z) i j
    else 0;
  let Q := fun r : ℝ => Metric.ball (0 : E4) r;
  let ν := fun r : ℝ => m.restrict (Q r);
  let L2 := fun r : ℝ => Lp ℝ 2 (ν r);
  let WD := fun (r : ℝ) (a b : E4 → ℝ) (i : Fin 4) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q r →
      (∫ x : E4, b x * φ x ∂(ν r)) = -(∫ x : E4, a x * d φ i x ∂(ν r));
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Metric.closedBall (0 : E4) r ⊆ U ∧
    ∀ (O : E4 ≃ₗᵢ[ℝ] E4) (u₀ : T) (f₀ : LpB) (fSmooth : E4 → ℝ),
      ContDiff ℝ ∞ fSmooth → (fun x => f₀ x) =ᵐ[μ] fSmooth →
      W B (V u₀) (H u₀) →
      (∀ v : T, W B (V v) (H v) →
        (∑ i : Fin 4, ∫ x : E4, H u₀ i x * H v i x ∂μ) =
          -(∫ x : E4, f₀ x * V v x ∂μ)) →
      let vol := fun O z => Real.sqrt (Matrix.det (G O z));
      let C := fun (O : E4 ≃ₗᵢ[ℝ] E4) (i j : Fin 4) (z : E4) =>
        if i = n ∧ j = n then vol O (tang z)
        else if i ≠ n ∧ j ≠ n then A O (tang z) i j
        else 0;
      let a := fun x : E4 => 1 - t x;
      let normal := fun x : E4 => a x ^ 3 * C O n n x;
      let cF := fun x : E4 => (normal x)⁻¹;
      let cN := fun x : E4 => 3 * a x ^ 2 * C O n n x * cF x;
      let cG := fun (i j : Dir) x => -(a x * d (C O i.val j.val) i.val x) * cF x;
      let cH := fun (i j : Dir) x => -(a x * C O i.val j.val x) * cF x;
      let fp := fun x : E4 => vol O x * fSmooth (F O x);
      ∀ N : ℕ,
        let ρ := r/(4 : ℝ)^(N+3);
        let P := Metric.ball (0 : E4) ρ ∩ {x : E4 | 0 < t x};
        let σ := m.restrict P;
        let weak := fun (a b : E4 → ℝ) (i : Fin 4) =>
          ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ P →
          (∫ x : E4, b x * φ x ∂σ) = -(∫ x : E4, a x * d φ i x ∂σ);
        let first := fun (j : Fin 4) (x : E4) =>
          ∑ i : Fin 4, H u₀ i (F O x) * inner ℝ (D O x (b j)) (b i);
        ∃ Z : ℕ → List Dir → E4 → ℝ,
          Z 0 [] =ᵐ[σ] (fun z => V u₀ (F O z)) ∧
          Z 1 [] =ᵐ[σ] first n ∧
          (∀ ℓ : Dir, Z 0 [ℓ] =ᵐ[σ] first ℓ.val) ∧
          Z 2 [] =ᵐ[σ] (fun x => cF x * fp x + cN x * Z 1 [] x +
            ∑ i : Dir, ∑ j : Dir, (cG i j x * Z 0 [j] x + cH i j x * Z 0 [j,i] x)) ∧
          (∀ (j : ℕ) (w : List Dir), j+w.length ≤ N → MemLp (Z j w) 2 σ) ∧
          ∀ (j : ℕ) (w : List Dir), j+w.length < N →
            weak (Z j w) (Z (j+1) w) n ∧
            ∀ ℓ : Dir, weak (Z j w) (Z j (w ++ [ℓ])) ℓ.val := by
  intro E4 b₀ n₀ t₀ tang₀ U' θ F D G d₀ A fold₀ Ae m₀ B μ₀ LpB T V H W R₀ s E Dir₀ sg
    vol₀ q C₀ Q₀ ν₀ L2 WD₀
  obtain ⟨r,hr,hrOne,hrGeom,hTower⟩ :=
    OriginalUnitBallNeumannHasItsActualReflectedTangentTower.the_original_ball_neumann_solution_has_its_reflected_all_tangential_weak_jets
  refine ⟨r,hr,hrOne,hrGeom,?_⟩
  intro O u₀ f₀ fSmooth hSmooth hf₀ hu₀ hNeumann vol₁ C₁ a normal cF cN cG cH fp
    N ρ P₀ σ₀ weak first
  have hρ : 0 < ρ := div_pos hr (by positivity)
  have hρr : ρ < r := div_lt_self hr (one_lt_pow₀ (by norm_num) (by omega))
  have hFp : ContDiffOn ℝ ∞ fp (Q r) :=
    (coefficient_forcing_smooth O hSmooth).mono (Metric.ball_subset_closedBall.trans hrGeom)

  -- Use the original tables at the order that gives exactly the contracted radius ρ.
  obtain ⟨u,g,K,hValue,hGradient,hRows,hWords⟩ :=
    hTower O u₀ f₀ fSmooth hSmooth hf₀ hu₀ hNeumann (N+2)
  have hHalf := restrict_table (r := ρ) (L := N+2) u g K
    (fun w hw => ⟨fun i φ hφ hc hs => (hRows w hw).1 φ hφ hc hs i,
      fun i j φ hφ hc hs => (hRows w hw).2.1 j φ hφ hc hs i, (hRows w hw).2.2.1⟩) hWords
  have hCore := hRows [] (by simp)

  have hForcing :=
    OriginalReflectedNeumannForcingHasItsActualTangentialWeakJets.the_original_even_reflected_forcing_has_all_actual_tangential_weak_derivatives
      ρ r hρ hρr hrGeom O f₀ fSmooth hSmooth hf₀
  have hSeed : MemLp (fun x => fp (fold₀ x)) 2 (ν₀ ρ) := (hForcing.2 [] (by simp)).1
  let seed : PLp ρ := hSeed.toLp (fun x => fp (fold₀ x))
  have hSeedRead : (fun x => seed x) =ᵐ[ν₀ ρ] fun x => fp (fold₀ x) := hSeed.coeFn_toLp
  have hSeedHalf : (fun x => seed x) =ᵐ[σ₀] fp :=
    (on_positive (r := ρ) hSeedRead).trans (restrict_fold (r := ρ) (f := fp))
  have hEqn (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ Q₀ ρ) :
      (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, A O (fold₀ x) i j * g [] j x * d₀ φ i x ∂(ν₀ ρ)) =
        -(∫ x : E4, seed x * φ x ∂(ν₀ ρ)) := by
    have hPair : (∫ x : E4, seed x * φ x ∂(ν₀ ρ)) =
        ∫ x : E4, fp (fold₀ x) * φ x ∂(ν₀ ρ) :=
      integral_congr_ae (hSeedRead.mul (EventuallyEq.rfl : φ =ᵐ[ν₀ ρ] φ))
    rw [hPair]
    have h := hCore.2.2.2.2 φ hφ hc hs
    change (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, A O (fold₀ x) i j * g [] j x * d₀ φ i x ∂(ν₀ ρ)) =
      -(∫ x : E4, (fp (fold₀ x) - 0) * φ x ∂(ν₀ ρ)) at h
    simpa only [sub_zero] using h

  obtain ⟨_,hcF,hcN,hcGH,_,hNormal⟩ :=
    OriginalNeumannPositiveHalfHasSmoothNormalRecoveryCoefficients.the_same_positive_half_normal_hessian_has_smooth_bounded_coefficients
      ρ r hρ hρr hrOne O
  have hRead := (hNormal seed (g []) (K []) hCore.2.1 hEqn).1
  have hOne (j : Dir₀) : u [j] = g [] j.val := (hWords [] (by simp) j).1
  have hTwo (i j : Dir₀) : u [j,i] = K [] i.val j.val :=
    ((hWords [j] (by simp) i).1).trans ((hWords [] (by simp) j).2.1 i.val)
  let cGAll (i j : Fin 4) (x : E4) := -(a x * d₀ (C₁ O i j) i x) * cF x
  let cHAll (i j : Fin 4) (x : E4) := -(a x * C₁ O i j x) * cF x
  have hReadHalf : (fun x => K [] n₀ n₀ x) =ᵐ[σ₀] (fun x =>
      cF x * fp x + cN x * g [] n₀ x +
        ∑ i : Dir₀, ∑ j : Dir₀, (cG i j x * u [j] x + cH i j x * u [j,i] x)) := by
    refine hRead.trans ?_
    filter_upwards [hSeedHalf] with x hx
    change cF x * seed x + cN x * g [] n₀ x +
      (∑ i ∈ Finset.univ.erase n, ∑ j ∈ Finset.univ.erase n,
        (cGAll i j x * g [] j x + cHAll i j x * K [] i j x)) = _
    rw [hx, sum_tangential]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hOne j, hTwo i j]
  have hTowerHalf :=
    OriginalPositiveHalfFiniteMixedNormalTangentialTower.exists_exact_mixed_weak_jet_tower_on_the_same_positive_half
      ρ r hρ hρr N (fun x => cF x * fp x) cN cG cH (hcF.mul hFp) hcN
      (fun i j => hcGH i.val j.val) (fun w x => u w x) (fun w x => g w n₀ x)
      (fun w x => K w n₀ n₀ x) hHalf.1 hHalf.2 hReadHalf
  obtain ⟨Z,hBases,hMem,hJets⟩ := hTowerHalf
  refine ⟨Z,?_,?_,?_,?_,hMem,hJets⟩
  · rw [(hBases []).1]
    exact (on_positive (r := ρ) hValue).trans (read_positive R₀ 1 (fun z => V u₀ (F O z)))
  · rw [(hBases []).2.1]
    exact (on_positive (r := ρ) (hGradient n₀)).trans (read_positive R₀ (s n₀) (first n₀))
  · intro ℓ
    rw [(hBases [ℓ]).1]
    rw [hOne ℓ]
    exact (on_positive (r := ρ) (hGradient ℓ.val)).trans (read_positive R₀ (s ℓ.val) (first ℓ.val))
  · simp_rw [(hBases []).2.2, (hBases []).2.1, fun w => (hBases w).1]
    exact hReadHalf

run_cmd recordBoundary "SAME_PHYSICAL_READ_AND_RECOVERED_MIXED_TOWER"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannSolutionHasItsPhysicalMixedBoundaryJets
