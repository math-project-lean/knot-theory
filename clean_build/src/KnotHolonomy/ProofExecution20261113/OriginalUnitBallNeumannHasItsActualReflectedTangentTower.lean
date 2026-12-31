import KnotHolonomy.ProofExecution20261113.OriginalHomogeneousNeumannWeakEquationOnItsActualReflectedCollar
import KnotHolonomy.ProofExecution20261113.OriginalReflectedCollarHasItsSmoothActualTangentialCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalReflectedNeumannForcingHasItsActualTangentialWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalReflectedNeumannHasItsFiniteTangentialWeakJetTower

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannHasItsActualReflectedTangentTower

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B993:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d04f43d2fd45_B993_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B993" then
    IO.FS.withFile "B993_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev normal := b n
private abbrev t (z : X) := inner ℝ z normal
private abbrev tang (z : X) := z - t z • normal
private abbrev fold (z : X) := z - (t z - |t z|) • normal
private abbrev Collar : Set X := {z | ‖tang z‖ < 1 ∧ t z < 1}
private theorem normal_norm : ‖normal‖ = 1 := by
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.norm_eq_one n
  simpa only [EuclideanSpace.basisFun_apply, normal, b, S4StereographicMetric.basis] using h

private theorem t_le_norm (z : X) : t z ≤ ‖z‖ := by
  have h : |t z| ≤ ‖z‖ := by
    simpa only [t, normal_norm, mul_one] using abs_real_inner_le_norm z normal
  exact (le_abs_self _).trans h

private theorem normal_sub_sq (z : X) (a : ℝ) :
    ‖z - a • normal‖ ^ 2 = ‖z‖ ^ 2 - 2 * (a * t z) + a ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, normal_norm, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right]

private theorem tang_norm_le (z : X) : ‖tang z‖ ≤ ‖z‖ := by
  change ‖z - t z • normal‖ ≤ ‖z‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := normal_sub_sq z (t z)
  nlinarith [norm_nonneg (z - t z • normal), norm_nonneg z, sq_nonneg (t z)]

private theorem fold_norm (z : X) : ‖fold z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖z - (t z - |t z|) • normal‖ ^ 2 = ‖z‖ ^ 2
  rw [normal_sub_sq]
  nlinarith [sq_abs (t z)]

private theorem radius_lt_one {r : ℝ} (hr : 0 < r)
    (hBall : Metric.closedBall (0 : X) r ⊆ Collar) : r < 1 := by
  have hNorm : ‖r • normal‖ = r := by rw [norm_smul, normal_norm, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hMem : r • normal ∈ Metric.closedBall (0 : X) r := by
    rw [Metric.mem_closedBall, dist_zero_right, hNorm]
  have ht : t (r • normal) = r := by
    change inner ℝ (r • normal) normal = r
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, normal_norm, one_pow, mul_one]
  have h := (hBall hMem).2
  change t (r • normal) < 1 at h
  rwa [ht] at h

private theorem collar_contains_closed_ball {r : ℝ} (hr : r < 1) :
    Metric.closedBall (0 : X) r ⊆ Collar := by
  intro z hz
  have hNorm : ‖z‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  exact ⟨((tang_norm_le z).trans hNorm).trans_lt hr, ((t_le_norm z).trans hNorm).trans_lt hr⟩


private abbrev Dir := {i : Fin 4 // i ≠ n}
private abbrev ball (r : ℝ) := Metric.ball (0 : X) r
private abbrev ν (r : ℝ) := (volume : Measure X).restrict (ball r)
private abbrev MatField := Fin 4 → Fin 4 → X → ℝ
private abbrev d (f : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ f x (b i)

private def WeakDirection (r : ℝ) (u v : X → ℝ) (i : Fin 4) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball r →
    (∫ x, v x * φ x ∂(ν r)) = -(∫ x, u x * d φ i x ∂(ν r))

private def WeakEquation (r : ℝ) (A : MatField) (g : Fin 4 → X → ℝ) (f : X → ℝ) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball r →
    (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, A i j x * g j x * d φ i x ∂(ν r)) =
      -(∫ x, f x * φ x ∂(ν r))

private theorem ae_lower {ρ r : ℝ} (h : ρ ≤ r) {u v : X → ℝ} (hAE : u =ᵐ[ν r] v) :
    u =ᵐ[ν ρ] v :=
  hAE.filter_mono (Measure.restrict_mono (Metric.ball_subset_ball h) le_rfl).absolutelyContinuous.ae_le

private theorem weak_direction_ae {r : ℝ} {u v u' v' : X → ℝ} {i : Fin 4}
    (hu : u =ᵐ[ν r] u') (hv : v =ᵐ[ν r] v') (hw : WeakDirection r u v i) :
    WeakDirection r u' v' i := by
  intro φ hφ hK hSupp
  calc
    _ = ∫ x, v x * φ x ∂(ν r) := integral_congr_ae (hv.symm.mul Filter.EventuallyEq.rfl)
    _ = -(∫ x, u x * d φ i x ∂(ν r)) := hw φ hφ hK hSupp
    _ = _ := congrArg Neg.neg (integral_congr_ae (hu.mul Filter.EventuallyEq.rfl))

private theorem weak_equation_congr {r : ℝ} {A A' : MatField}
    {g g' : Fin 4 → X → ℝ} {f f' : X → ℝ}
    (hA : ∀ x ∈ ball r, ∀ i j, A i j x = A' i j x)
    (hg : ∀ j, g j =ᵐ[ν r] g' j) (hf : f =ᵐ[ν r] f')
    (he : WeakEquation r A g f) : WeakEquation r A' g' f' := by
  intro φ hφ hK hSupp
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ∫ x, A i j x * g j x * d φ i x ∂(ν r) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure X)) Metric.isOpen_ball.measurableSet, hg j] with x hx hj
      rw [hA x hx i j, hj]
    _ = -(∫ x, f x * φ x ∂(ν r)) := he φ hφ hK hSupp
    _ = _ := congrArg Neg.neg (integral_congr_ae (hf.mul Filter.EventuallyEq.rfl))

private theorem word_fold_map (w : List Dir) (f : X → ℝ) :
    (w.map Subtype.val).foldl d f = w.foldl (fun g ℓ => d g ℓ.val) f := by
  induction w generalizing f with
  | nil => rfl
  | cons ℓ w ih => exact ih (d f ℓ.val)

private theorem map_dirs_tangent (w : List Dir) : ∀ i ∈ w.map Subtype.val, i ≠ n := by
  intro i hi
  obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hi
  exact ℓ.property

run_cmd recordBoundary "ORIGINAL_COLLAR_FOLD_AND_THE_SAME_ORDERED_FORCING_WORDS"

set_option linter.unusedTactic false in
theorem the_original_ball_neumann_solution_has_its_reflected_all_tangential_weak_jets :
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
      let ue := E 1 (fun z => V u₀ (F O z));
      let ge := fun j : Fin 4 => E (s j) (fun z =>
        ∑ i : Fin 4, H u₀ i (F O z) * inner ℝ (D O z (b j)) (b i));
      let fp := fun z : E4 => vol O z * fSmooth (F O z);
      let force := fun (w : List Dir) (z : E4) =>
        (w.foldl (fun g i => d g i.val) fp) (fold z);
          let a := fun x : E4 => 1 - |t x|;
          let cw := fun (w : List Dir) (i j : Fin 4) => w.foldl (fun f ℓ => d f ℓ.val) (C O i j);
          let Aword := fun (w : List Dir) (i j : Fin 4) (x : E4) => a x ^ q i j * cw w i j x;
          let D := fun (w : List Dir) (i j : Fin 4) (x : E4) =>
            a x ^ q i j * d (cw w i j) i x -
              (q i j : ℝ) * a x ^ (q i j - 1) * sg (t x) * inner ℝ (b i) (b n) * cw w i j x;
          let splits := fun (w : List Dir) =>
            w.foldl (fun (z : List (List Dir × List Dir)) ℓ =>
              z.flatMap (fun p => [(p.1 ++ [ℓ], p.2), (p.1, p.2 ++ [ℓ])])) [([], [])];
      ∀ N : ℕ,
        let ρ := r / (4 : ℝ) ^ (N+1);
        ∃ (u : List Dir → L2 ρ) (g : List Dir → Fin 4 → L2 ρ)
          (H : List Dir → Fin 4 → Fin 4 → L2 ρ),
            let divTerm := fun (v w : List Dir) (x : E4) =>
              ∑ i : Fin 4, ∑ j : Fin 4, (D w i j x * g v j x + Aword w i j x * H v i j x);
            let f := fun (w : List Dir) (x : E4) => force w x -
              (((splits w).filter (fun p => !p.2.isEmpty)).map (fun p => divTerm p.1 p.2 x)).sum;
            ((fun x => u [] x) =ᵐ[ν ρ] ue) ∧
            (∀ j, (fun x => g [] j x) =ᵐ[ν ρ] ge j) ∧
            (∀ w, w.length ≤ N →
              W (Q ρ) (u w) (fun i x => g w i x) ∧
              (∀ j, W (Q ρ) (g w j) (fun i x => H w i j x)) ∧
              (∀ i j, H w i j = H w j i) ∧ MemLp (f w) 2 (ν ρ) ∧
              ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q ρ →
                (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, Ae O x i j * g w j x * d φ i x ∂(ν ρ)) =
                  -(∫ x : E4, f w x * φ x ∂(ν ρ))) ∧
            ∀ w, w.length < N → ∀ ℓ : Dir,
              u (w ++ [ℓ]) = g w ℓ.val ∧
              (∀ j, g (w ++ [ℓ]) j = H w j ℓ.val) ∧
              ∀ i j, WD ρ (H w i j) (H (w ++ [ℓ]) i j) ℓ.val := by
  intro E4 b n t tang U θ F D₀ G d A fold Ae m B μ LpB T V H₀ W R s E Dir sg vol q C Q ν L2 WD
  obtain ⟨r, L, hr, hL, hClosed, hReflected⟩ :=
    OriginalHomogeneousNeumannWeakEquationOnItsActualReflectedCollar.the_original_zero_flux_neumann_jet_obeys_the_same_reflected_collar_equation
  have hrUnit : r < 1 := radius_lt_one hr hClosed
  let wide : ℝ := (1 + r) / 2
  have hWideUnit : wide < 1 := by dsimp [wide]; linarith
  have hrWide : r < wide := by dsimp [wide]; linarith
  have hClosedWide : Metric.closedBall (0 : E4) wide ⊆ U := collar_contains_closed_ball hWideUnit
  have hM : 0 ≤ 1 + L*r := by positivity
  refine ⟨r, hr, hrUnit, hClosed, ?_⟩
  intro O u₀ f₀ fSmooth hSmooth hForcingAE hu hNeumann ue ge fp force a cw Aword D splits
  let fe := E 1 (fun z => vol O z * f₀ (F O z))
  obtain ⟨hCont, hBound, hLip, hEll, hReflectedSol⟩ := hReflected O
  obtain ⟨_, hUE, _, hGE, hW, hEq⟩ := hReflectedSol u₀ f₀ hu hNeumann
  have hCoeff :=
    OriginalReflectedCollarHasItsSmoothActualTangentialCoefficients.the_original_reflected_collar_has_its_smooth_tangential_coefficient_fields_of_every_order
  have hC (i j : Fin 4) : ContDiffOn ℝ ∞ (C O i j) (Q wide) :=
    ((hCoeff.2.2.1 O i j).1).mono (fun _ hz => (hClosedWide (Metric.ball_subset_closedBall hz)).1)
  have hARead (z : E4) (hz : z ∈ Q r) (i j : Fin 4) : Ae O z i j = Aword [] i j z := by
    have hf : fold z ∈ U := by
      apply hClosed
      rw [Metric.mem_closedBall, dist_zero_right, fold_norm]
      exact le_of_lt (show ‖z‖ < r by simpa only [Q, Metric.mem_ball, dist_zero_right] using hz)
    exact hCoeff.2.2.2.2.1 O z hf i j
  have hContW (i j : Fin 4) : ContinuousOn (Aword [] i j) (Q r) :=
    (hCont i j).congr (fun z hz => (hARead z hz i j).symm)
  have hBoundW (z : E4) (hz : z ∈ Q r) (i j : Fin 4) : |Aword [] i j z| ≤ 1 + L*r := by
    rw [← hARead z hz i j]
    exact hBound z hz i j
  have hLipW (z : E4) (hz : z ∈ Q r) (y : E4) (hy : y ∈ Q r) (i j : Fin 4) :
      |Aword [] i j z - Aword [] i j y| ≤ L * ‖z-y‖ := by
    rw [← hARead z hz i j, ← hARead y hy i j]
    exact hLip z hz y hy i j
  have hEllW (z : E4) (hz : z ∈ Q r) (ξ : Fin 4 → ℝ) :
      (1/2 : ℝ) * (∑ i, (ξ i)^2) ≤ ∑ i, ∑ j, ξ i * Aword [] i j z * ξ j := by
    simpa only [← hARead z hz] using hEll z hz ξ
  run_tac liftM (recordBoundary "SAME_B970_SOLUTION_AND_B982_COEFFICIENTS")
  obtain ⟨hFeRaw, hForceRaw⟩ :=
    OriginalReflectedNeumannForcingHasItsActualTangentialWeakJets.the_original_even_reflected_forcing_has_all_actual_tangential_weak_derivatives
      r wide hr hrWide hClosedWide O f₀ fSmooth hSmooth hForcingAE
  let forceEven : E4 → ℝ := fun z =>
    if 0 ≤ t z then vol O z * f₀ (F O z) else vol O (R z) * f₀ (F O (R z))
  have hForceNil : forceEven =ᵐ[ν r] force [] := hFeRaw
  have hFeEven : fe =ᵐ[ν r] forceEven := Filter.Eventually.of_forall fun z => by
    simp only [fe, E, forceEven, one_mul]
  have hFe : fe =ᵐ[ν r] force [] := hFeEven.trans hForceNil
  let nativeForce (w : List (Fin 4)) (z : E4) := (w.foldl d fp) (fold z)
  have hWord (w : List Dir) : nativeForce (w.map Subtype.val) = force w := by
    funext z
    exact congrArg (fun f : E4 → ℝ => f (fold z)) (word_fold_map w fp)
  have hFMem (w : List Dir) : MemLp (force w) 2 (ν r) := by
    rw [← hWord w]
    exact (hForceRaw (w.map Subtype.val) (map_dirs_tangent w)).1
  have hFTest (w : List Dir) (ℓ : Dir) : WeakDirection r (force w) (force (w ++ [ℓ])) ℓ.val := by
    have hN : WeakDirection r (nativeForce (w.map Subtype.val))
        (nativeForce ((w.map Subtype.val) ++ [ℓ.val])) ℓ.val :=
      (hForceRaw (w.map Subtype.val) (map_dirs_tangent w)).2 ℓ.val ℓ.property
    have hAppend : (w.map Subtype.val) ++ [ℓ.val] = (w ++ [ℓ]).map Subtype.val := by
      simp
    rw [hAppend, hWord w, hWord (w ++ [ℓ])] at hN
    exact hN
  let uR : L2 r := hUE.toLp ue
  let gR (i : Fin 4) : L2 r := (hGE i).toLp (ge i)
  let FR (w : List Dir) : L2 r := (hFMem w).toLp (force w)
  have huR : (fun z => uR z) =ᵐ[ν r] ue := hUE.coeFn_toLp
  have hgR (i : Fin 4) : (fun z => gR i z) =ᵐ[ν r] ge i := (hGE i).coeFn_toLp
  have hFR (w : List Dir) : (fun z => FR w z) =ᵐ[ν r] force w := (hFMem w).coeFn_toLp
  have hWTower (i : Fin 4) : WeakDirection r uR (gR i) i :=
    weak_direction_ae huR.symm (hgR i).symm (fun φ hφ hK hS => hW φ hφ hK hS i)
  have hFTower (w : List Dir) (ℓ : Dir) : WeakDirection r (FR w) (FR (w ++ [ℓ])) ℓ.val :=
    weak_direction_ae (hFR w).symm (hFR (w ++ [ℓ])).symm (hFTest w ℓ)
  have hEqTower : WeakEquation r (Aword []) (fun i z => gR i z) (FR []) :=
    weak_equation_congr hARead (fun i => (hgR i).symm) (hFe.trans (hFR []).symm) hEq
  run_tac liftM (recordBoundary "SAME_B984_FORCING_WORD_TESTS_AND_ACTUAL_BASE_LP")
  intro N ρ
  obtain ⟨u, g, H, hU0, hG0, hSolved, hLinks⟩ :=
    OriginalReflectedNeumannHasItsFiniteTangentialWeakJetTower.the_same_reflected_neumann_equation_has_its_actual_finite_tangent_tower
      r wide (1 + L*r) L (1/2) hr hrWide hM hL (by norm_num) q (C O) hC
      hContW hBoundW hLipW hEllW uR gR FR hWTower hEqTower hFTower N
  have hρ : ρ ≤ r := by
    have hp : 1 ≤ (4 : ℝ)^(N+1) := one_le_pow₀ (by norm_num)
    change r / (4 : ℝ)^(N+1) ≤ r
    calc
      _ ≤ r / 1 := div_le_div_of_nonneg_left hr.le zero_lt_one hp
      _ = r := div_one r
  refine ⟨u, g, H, hU0.trans (ae_lower hρ huR), fun i => (hG0 i).trans (ae_lower hρ (hgR i)), ?_, hLinks⟩
  intro w hw
  obtain ⟨hwJet, hHess, hSym, hMem, he⟩ := hSolved w hw
  let terms (x : E4) :=
    (((splits w).filter (fun p => !p.2.isEmpty)).map (fun p =>
      ∑ i : Fin 4, ∑ j : Fin 4, (D p.2 i j x * g p.1 j x + Aword p.2 i j x * H p.1 i j x))).sum
  have hForceRead : (fun x => FR w x - terms x) =ᵐ[ν ρ] (fun x => force w x - terms x) :=
    (ae_lower hρ (hFR w)).sub Filter.EventuallyEq.rfl
  refine ⟨fun φ hφ hK hs i => hwJet i φ hφ hK hs,
    fun j φ hφ hK hs i => hHess j i φ hφ hK hs, hSym, (memLp_congr_ae hForceRead).mp hMem, ?_⟩
  exact weak_equation_congr (fun x hx i j => (hARead x (Metric.ball_subset_ball hρ hx) i j).symm)
    (fun _ => Filter.EventuallyEq.rfl) hForceRead he

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannHasItsActualReflectedTangentTower
