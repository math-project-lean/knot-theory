import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3NeumannInverseHasItsActualOrthogonalEquivariance
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3NeumannMapHasItsActualTwoSidedInverse

noncomputable section
open Filter Set MeasureTheory Function
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix Classical

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SameNeumannInverseHasBothActualSides

private abbrev E4 := S4StereographicMetric.E4
private abbrev Ball := Metric.ball (0 : E4) 1
private abbrev Sphere := ↥(Metric.sphere (0 : E4) 1)
private abbrev μ : Measure E4 := (volume : Measure E4).restrict Ball
private abbrev σ : Measure Sphere := (volume : Measure E4).toSphere
private abbrev F := Lp ℝ 2 μ
private abbrev M := Lp ℝ 2 σ
private abbrev A := PiLp 2 (fun _ : Fin 5 => F)
private abbrev C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
private abbrev I := Fin (Module.finrank ℝ C₀)
private abbrev basis := stdOrthonormalBasis ℝ C₀
private abbrev U := Lp C₀ 3 μ
private abbrev B₀ := Lp C₀ 3 σ

private instance : IsFiniteMeasure μ :=
  isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne

private def directional (f : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ f x (S4StereographicMetric.basis i)

private def smoothGraph : Set A := {a | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
  ((a 0 : F) : E4 → ℝ) =ᵐ[μ] f ∧
  ∀ i : Fin 4, ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] directional f i}

private def pack (z : I → ℝ) : C₀ := ∑ i : I, z i • basis i

private def coordinate (j : I) : C₀ →L[ℝ] ℝ := innerSL ℝ (basis j)

private def readTest {H : Submodule ℝ A} (v : I → H) (k : Fin 5) (x : E4) : C₀ :=
  pack (fun j => ((v j).val k : F) x)

private def readTrace {H : Submodule ℝ A} (tr : H →L[ℝ] M) (v : I → H) (θ : Sphere) : C₀ :=
  pack (fun j => (tr (v j) : M) θ)

private theorem memLp_top_ball (f : E4 → ℝ) (hf : Continuous f) : MemLp f ⊤ μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn hf.continuousOn
  refine memLp_top_of_bound hf.aestronglyMeasurable C ?_
  apply (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2
  exact ae_of_all _ fun x hx => hC x (Metric.ball_subset_closedBall hx)

private theorem memLp_top_sphere (f : E4 → ℝ) (hf : Continuous f) :
    MemLp (fun θ : Sphere => f (θ : E4)) ⊤ σ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn hf.continuousOn
  refine memLp_top_of_bound (hf.comp continuous_subtype_val).aestronglyMeasurable C ?_
  exact ae_of_all _ fun θ => hC (θ : E4) (Metric.sphere_subset_closedBall θ.property)

private theorem directional_continuous (f : E4 → ℝ) (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    Continuous (directional f i) :=
  ((hf.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const)

private theorem actual_scalar_test (H : Submodule ℝ A) (hH : (H : Set A) = closure smoothGraph)
    (tr : H →L[ℝ] M)
    (hTrace : ∀ (v : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
      ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] f →
      (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] directional f i) →
      ((tr v : M) : Sphere → ℝ) =ᵐ[σ] (fun θ : Sphere => f (θ : E4)))
    (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ v : H, ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] ψ ∧
      (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] directional ψ i) ∧
      ((tr v : M) : Sphere → ℝ) =ᵐ[σ] (fun θ : Sphere => ψ (θ : E4)) := by
  have h0 : MemLp ψ 2 μ :=
    (memLp_top_ball ψ hψ.continuous).mono_exponent (by simp)
  have hd (i : Fin 4) : MemLp (directional ψ i) 2 μ :=
    (memLp_top_ball _ (directional_continuous ψ hψ i)).mono_exponent (by simp)
  let a : A := WithLp.toLp 2 (Fin.cases (h0.toLp ψ) (fun i : Fin 4 => (hd i).toLp (directional ψ i)))
  have hA0 : ((a 0 : F) : E4 → ℝ) =ᵐ[μ] ψ := h0.coeFn_toLp
  have hAD (i : Fin 4) : ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] directional ψ i := (hd i).coeFn_toLp
  have ha : a ∈ (H : Set A) := by
    rw [hH]
    exact subset_closure ⟨ψ, hψ, hA0, hAD⟩
  let v : H := ⟨a, ha⟩
  exact ⟨v, hA0, hAD, hTrace v ψ hψ hA0 hAD⟩

private theorem pack_single (j : I) (r : ℝ) :
    pack (fun k => if k = j then r else 0) = r • basis j := by
  simp [pack, ite_smul]

private theorem one_basis_read {X : Type*} [MeasurableSpace X] {m : Measure X}
    (z : I → X → ℝ) (j : I) (φ : X → ℝ)
    (hz : ∀ k : I, z k =ᵐ[m] (fun x => if k = j then φ x else 0)) :
    (fun x => pack (fun k => z k x)) =ᵐ[m] (fun x => φ x • basis j) := by
  have H : ∀ᵐ x ∂m, ∀ k, z k x = if k = j then φ x else 0 := Filter.eventually_all.mpr hz
  filter_upwards [H] with x hx
  rw [show (fun k => z k x) = (fun k => if k = j then φ x else 0) from funext hx, pack_single]

private theorem vector_test_integrable {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsFiniteMeasure m] (z : Lp C₀ 3 m) (φ : X → ℝ) (hφ : MemLp φ ⊤ m) :
    Integrable (fun x => φ x • z x) m :=
  ((Lp.memLp z).integrable (by norm_num)).smul_of_top_right hφ

private theorem coordinate_inner (j : I) (z : C₀) (r : ℝ) :
    inner ℝ z (r • basis j) = coordinate j (r • z) := by
  have hComm : inner ℝ z (basis j) = coordinate j z := by
    change inner ℝ z (basis j) = inner ℝ (basis j) z
    exact real_inner_comm (basis j) z
  calc
    inner ℝ z (r • basis j) = r * inner ℝ z (basis j) := real_inner_smul_right z (basis j) r
    _ = r * coordinate j z := congrArg (r * ·) hComm
    _ = coordinate j (r • z) := ((coordinate j).map_smul r z).symm

private theorem coordinate_integral {X : Type*} [MeasurableSpace X] {m : Measure X}
    (z : X → C₀) (φ : X → ℝ) (v : X → C₀) (j : I)
    (hv : v =ᵐ[m] (fun x => φ x • basis j))
    (hI : Integrable (fun x => φ x • z x) m) :
    (∫ x, inner ℝ (z x) (v x) ∂m) = coordinate j (∫ x, φ x • z x ∂m) := by
  calc
    _ = ∫ x, coordinate j (φ x • z x) ∂m := by
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx, coordinate_inner]
    _ = _ := (coordinate j).integral_comp_comm hI


private theorem test_from_basis (H : Submodule ℝ A) (hH : (H : Set A) = closure smoothGraph)
    (tr : H →L[ℝ] M)
    (hTrace : ∀ (v : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
      ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] f →
      (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] directional f i) →
      ((tr v : M) : Sphere → ℝ) =ᵐ[σ] (fun θ : Sphere => f (θ : E4)))
    (f : U) (h : B₀) (g : Fin 4 → U)
    (hVector : ∀ v : I → H,
      (∑ i : Fin 4, ∫ x : E4, inner ℝ (g i x) (readTest v i.succ x) ∂μ) =
        -(∫ θ : Sphere, inner ℝ (h θ) (readTrace tr v θ) ∂σ) -
          (∫ x : E4, inner ℝ (f x) (readTest v 0 x) ∂μ))
    (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    (∑ i : Fin 4, ∫ x : E4, directional ψ i x • g i x ∂μ) =
      -(∫ x : E4, ψ x • f x ∂μ) - (∫ θ : Sphere, ψ (θ : E4) • h θ ∂σ) := by
  obtain ⟨vψ, hBase, hDeriv, hBoundary⟩ := actual_scalar_test H hH tr hTrace ψ hψ
  have hGradI (i : Fin 4) : Integrable (fun x : E4 => directional ψ i x • g i x) μ :=
    vector_test_integrable (g i) _ (memLp_top_ball _ (directional_continuous ψ hψ i))
  have hBulkI : Integrable (fun x : E4 => ψ x • f x) μ :=
    vector_test_integrable f _ (memLp_top_ball _ hψ.continuous)
  have hBoundaryI : Integrable (fun θ : Sphere => ψ (θ : E4) • h θ) σ :=
    vector_test_integrable h _ (memLp_top_sphere _ hψ.continuous)
  apply basis.repr.injective
  ext j
  let v : I → H := fun k => if k = j then vψ else 0
  have hRead0 : readTest v 0 =ᵐ[μ] (fun x : E4 => ψ x • basis j) := by
    apply one_basis_read
    intro k
    by_cases hk : k = j
    · subst k
      simpa [v] using hBase
    · simp only [v, ite_eq_right hk]
      exact Lp.coeFn_zero ℝ 2 μ
  have hReadD (i : Fin 4) : readTest v i.succ =ᵐ[μ] (fun x : E4 => directional ψ i x • basis j) := by
    apply one_basis_read
    intro k
    by_cases hk : k = j
    · subst k
      simpa [v] using hDeriv i
    · simp only [v, ite_eq_right hk]
      exact Lp.coeFn_zero ℝ 2 μ
  have hReadT : readTrace tr v =ᵐ[σ] (fun θ : Sphere => ψ (θ : E4) • basis j) := by
    apply one_basis_read
    intro k
    by_cases hk : k = j
    · subst k
      simpa [v] using hBoundary
    · simp only [v, ite_eq_right hk, map_zero]
      exact Lp.coeFn_zero ℝ 2 σ
  have hGrad :
      (∑ i : Fin 4, ∫ x : E4, inner ℝ (g i x) (readTest v i.succ x) ∂μ) =
        ∑ i : Fin 4, coordinate j (∫ x : E4, directional ψ i x • g i x ∂μ) := by
    apply Finset.sum_congr rfl
    intro i _
    exact coordinate_integral (g i) (directional ψ i) (readTest v i.succ) j (hReadD i) (hGradI i)
  have hBoundaryRead :=
    coordinate_integral h (fun θ : Sphere => ψ (θ : E4)) (readTrace tr v) j hReadT hBoundaryI
  have hBulkRead := coordinate_integral f ψ (readTest v 0) j hRead0 hBulkI
  have he := hVector v
  rw [hGrad, hBoundaryRead, hBulkRead] at he
  have hEq :
      coordinate j (∑ i : Fin 4, ∫ x : E4, directional ψ i x • g i x ∂μ) =
        coordinate j (-(∫ x : E4, ψ x • f x ∂μ) - (∫ θ : Sphere, ψ (θ : E4) • h θ ∂σ)) := by
    rw [map_sum, map_sub, map_neg]
    linarith only [he]
  simpa only [basis.repr_apply_apply, coordinate, innerSL_apply_apply] using hEq


theorem the_same_unit_ball_p3_neumann_inverse_has_both_actual_sides :
  let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let μ := (volume : Measure E4).restrict B;
  let σ : Measure S := (volume : Measure E4).toSphere;
  let F := Lp ℝ 2 μ;
  let M := Lp ℝ 2 σ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let G := WithLp 2 (F × M);
  let V := (μ Set.univ).toReal;
  let b := S4StereographicMetric.basis;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let Smooth : Set A := {a | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
    ((a 0 : F) : E4 → ℝ) =ᵐ[μ] f ∧
    ∀ i : Fin 4, ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i};
  let Weak : Set A := {a | ∀ φ : E4 → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    ∀ i : Fin 4, (∫ x : E4, (a i.succ : F) x * φ x ∂μ) =
      -(∫ x : E4, (a 0 : F) x * d φ i x ∂μ)};
  let C := Metric.closedBall (0 : E4) 1;
  let dc := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  let lapC := fun (u : E4 → ℝ) (x : E4) =>
    ∑ i : Fin 4, fderivWithin ℝ (dc u i) C x (b i);
  let normalC := fun (u : E4 → ℝ) (θ : S) =>
    fderivWithin ℝ u C (θ : E4) (θ : E4);
  let normal := fun (u : E4 → ℝ) (θ : S) => fderiv ℝ u (θ : E4) (θ : E4);
  let lap := fun (u : E4 → ℝ) (x : E4) => ∑ i : Fin 4, fderiv ℝ (d u i) x (b i);
  0 < V ∧
  ∃ (H : Submodule ℝ A) (avg : H →L[ℝ] ℝ) (constant : ℝ →L[ℝ] H) (trace : H →L[ℝ] M),
    (H : Set A) = Weak ∧ (H : Set A) = closure Smooth ∧ IsClosed (H : Set A) ∧
    (∀ u v : H, (u.val 0 : F) = v.val 0 → u = v) ∧
    (∀ u : H, avg u = (∫ x : E4, (u.val 0 : F) x ∂μ) / V) ∧
    (∀ (t : ℝ), avg (constant t) = t ∧
      (((constant t).val 0 : F) : E4 → ℝ) =ᵐ[μ] (fun _ => t) ∧
      ((trace (constant t) : M) : S → ℝ) =ᵐ[σ] (fun _ => t) ∧
      (∀ i : Fin 4, (constant t).val i.succ = 0)) ∧
    (∀ u : H, ‖trace u‖ ^ 2 ≤ 32 * ‖u‖ ^ 2) ∧
    (∀ u : H, avg u = 0 → ‖u‖ ^ 2 ≤ 65 * ∑ i : Fin 4, ‖u.val i.succ‖ ^ 2) ∧
    (∀ (v : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
      ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] f →
      (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i) →
      ((trace v : M) : S → ℝ) =ᵐ[σ] (fun θ : S => f (θ : E4))) ∧
    let test := fun (d : G) (u v : H) =>
      (∑ i : Fin 4, ∫ x : E4, (u.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ * (trace v : M) θ ∂σ) -
          (∫ x : E4, ((WithLp.ofLp d).1 : F) x * (v.val 0 : F) x ∂μ);
    ∃ P : Submodule ℝ G,
      (P : Set G) = {d | (∫ x : E4, ((WithLp.ofLp d).1 : F) x ∂μ) =
                        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ ∂σ)} ∧
      IsClosed (P : Set G) ∧
      ∃ inverse : P →L[ℝ] LinearMap.ker avg.toLinearMap,
        (∀ d : P,
          let u : H := (inverse d).val;
          avg u = 0 ∧
          ‖u‖ ≤ (65 * (1 + Real.sqrt 32)) * ‖d‖ ∧
          (∀ v : H, test d.val u v) ∧
          (∀ u' : H, avg u' = 0 → (∀ v : H, test d.val u' v) → u' = u)) ∧
        (∀ (u : E4 → ℝ) (a : H), ContDiff ℝ ∞ u → avg a = 0 →
          ((a.val 0 : F) : E4 → ℝ) =ᵐ[μ] u →
          (∀ i : Fin 4, ((a.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d u i) →
          ∃ d₀ : P,
            (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] lap u ∧
            (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ] normal u ∧
            (inverse d₀).val = a) ∧
        let p : ℝ := 3;
          let ep : ℝ≥0∞ := 3;
          letI : Fact (1 ≤ ep) := ⟨by norm_num [ep]⟩;
          let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4));
          let surf := fun h : E4 → ℝ =>
            (∫⁻ x : S, ENNReal.ofReal (|h (x : E4)| ^ p) ∂σ) +
            ∫⁻ q : S × S, ENNReal.ofReal (|h (q.2 : E4) - h (q.1 : E4)| ^ p /
              (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
          let N := fun f : E4 → ℝ => (eLpNorm f ep μ).toReal;
          let W₂ := fun f : E4 → ℝ => N f + (∑ i : Fin 4, N (dc f i)) +
            ∑ i : Fin 4, ∑ j : Fin 4, N (dc (dc f i) j);
          ∃ Aₚ > (0 : ℝ),
            (∀ (d₀ : P) (fSmooth hSmooth : E4 → ℝ),
              ContDiff ℝ ∞ fSmooth → ContDiff ℝ ∞ hSmooth →
              surf hSmooth < ⊤ →
              (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] fSmooth →
              (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ]
                (fun θ : S => hSmooth (θ : E4)) →
              let u : H := (inverse d₀).val;
              ∃ (uSmooth : E4 → ℝ) (approximants : ℕ → E4 → ℝ),
                ContDiffOn ℝ ∞ uSmooth C ∧
                ((u.val 0 : F) : E4 → ℝ) =ᵐ[μ] uSmooth ∧
                (∀ i : Fin 4, ((u.val i.succ : F) : E4 → ℝ) =ᵐ[μ] dc uSmooth i) ∧
                EqOn (lapC uSmooth) fSmooth C ∧
                (∀ θ : S, normalC uSmooth θ = hSmooth (θ : E4)) ∧
                ((trace u : M) : S → ℝ) =ᵐ[σ] (fun θ : S => uSmooth (θ : E4)) ∧
                (∫ x : E4, uSmooth x ∂μ) = 0 ∧
                (∀ n, ContDiff ℝ ∞ (approximants n) ∧ HasCompactSupport (approximants n)) ∧
                TendstoUniformlyOn approximants uSmooth atTop C ∧
                (∀ i : Fin 4, TendstoUniformlyOn (fun n => d (approximants n) i) (dc uSmooth i) atTop C) ∧
                TendstoUniformlyOn (fun n => lap (approximants n)) (lapC uSmooth) atTop C ∧
                MemLp uSmooth ep μ ∧ (∀ i : Fin 4, MemLp (dc uSmooth i) ep μ) ∧
                (∀ i j : Fin 4, MemLp (dc (dc uSmooth i) j) ep μ) ∧
                W₂ uSmooth ≤ Aₚ * (N fSmooth + (surf hSmooth).toReal ^ (1 / p))) ∧
            let BN := fun h : S → ℝ =>
              (∫⁻ x : S, ENNReal.ofReal (|h x| ^ p) ∂σ) +
              ∫⁻ q : S × S, ENNReal.ofReal (|h q.2 - h q.1| ^ p /
                (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
            let Jp := Lp ℝ ep μ;
            (∀ (data : P) (h : S → ℝ),
              let f : E4 → ℝ := (WithLp.ofLp data.val).1;
              MemLp f ep μ → Measurable h → BN h < ⊤ →
              (((WithLp.ofLp data.val).2 : M) : S → ℝ) =ᵐ[σ] h →
              let u : H := (inverse data).val;
              ∃ (U₀ : Jp) (U₁ : Fin 4 → Jp) (U₂ : Fin 4 → Fin 4 → Jp),
                (fun x : E4 => U₀ x) =ᵐ[μ] ((u.val 0 : F) : E4 → ℝ) ∧
                (∀ i : Fin 4, (fun x : E4 => U₁ i x) =ᵐ[μ] ((u.val i.succ : F) : E4 → ℝ)) ∧
                (∀ i j : Fin 4, ∀ ψ : E4 → ℝ,
                  ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
                  (∫ x : E4, U₂ i j x * ψ x ∂μ) = -(∫ x : E4, U₁ i x * d ψ j x ∂μ)) ∧
                (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
                N (fun x : E4 => U₀ x) + (∑ i : Fin 4, N (fun x : E4 => U₁ i x)) +
                  (∑ i : Fin 4, ∑ j : Fin 4, N (fun x : E4 => U₂ i j x)) ≤
                    Aₚ * (N f + (BN h).toReal ^ (1 / p))) ∧
            let C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel;
            letI : MeasurableSpace C₀ := borel C₀;
            letI : BorelSpace C₀ := ⟨rfl⟩;
            let I := Fin (Module.finrank ℝ C₀);
            let basis := stdOrthonormalBasis ℝ C₀;
            let coord := fun (a : I) (z : C₀) => (basis.repr z) a;
            let sumCoord := fun (v : I → ℝ) => ∑ a : I, v a • basis a;
            let VNorm := fun (f : E4 → C₀) => (eLpNorm f ep μ).toReal;
            let VB := fun h : S → C₀ =>
              (∫⁻ x : S, ENNReal.ofReal (‖h x‖ ^ p) ∂σ) +
              ∫⁻ q : S × S, ENNReal.ofReal (‖h q.2 - h q.1‖ ^ p /
                (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
            ∃ lift : (I → P) →L[ℝ] (I → LinearMap.ker avg.toLinearMap),
              (∀ (datum : I → P) (a : I), lift datum a = inverse (datum a)) ∧
              (∀ (f : E4 → C₀) (h : S → C₀),
                MemLp f 2 μ → MemLp f ep μ → Measurable h → MemLp h 2 σ → VB h < ⊤ →
                (∫ x : E4, f x ∂μ) + (∫ θ : S, h θ ∂σ) = 0 →
                ∃ datum : I → P,
                  (∀ a : I, (((WithLp.ofLp (datum a).val).1 : F) : E4 → ℝ) =ᵐ[μ]
                    (fun x => coord a (f x))) ∧
                  (∀ a : I, (((WithLp.ofLp (datum a).val).2 : M) : S → ℝ) =ᵐ[σ]
                    (fun θ => -(coord a (h θ)))) ∧
                  let u := fun a : I => (lift datum a).val;
                  let J := fun (v : I → H) (k : Fin 5) (x : E4) =>
                    sumCoord (fun a => ((v a).val k : F) x);
                  let T := fun (v : I → H) (θ : S) => sumCoord (fun a => (trace (v a) : M) θ);
                  let testV := fun (w v : I → H) =>
                    (∑ i : Fin 4, ∫ x : E4, inner ℝ (J w i.succ x) (J v i.succ x) ∂μ) =
                      -(∫ θ : S, inner ℝ (h θ) (T v θ) ∂σ) -
                      (∫ x : E4, inner ℝ (f x) (J v 0 x) ∂μ);
                  (∀ a, avg (u a) = 0) ∧ (∫ x : E4, J u 0 x ∂μ) = 0 ∧
                  (∀ v : I → H, testV u v) ∧
                  (∀ w : I → H, (∀ a, avg (w a) = 0) → (∀ v : I → H, testV w v) → w = u) ∧
                  ∃ (U₀ : E4 → C₀) (U₁ : Fin 4 → E4 → C₀) (U₂ : Fin 4 → Fin 4 → E4 → C₀),
                    U₀ =ᵐ[μ] J u 0 ∧
                    (∀ i : Fin 4, U₁ i =ᵐ[μ] J u i.succ) ∧
                    MemLp U₀ ep μ ∧ (∀ i, MemLp (U₁ i) ep μ) ∧
                    (∀ i j, MemLp (U₂ i j) ep μ) ∧
                    (∀ i j, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                      tsupport ψ ⊆ B →
                      (∫ x : E4, ψ x • U₂ i j x ∂μ) = -(∫ x : E4, d ψ j x • U₁ i x ∂μ)) ∧
                    (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
                    VNorm U₀ + (∑ i : Fin 4, VNorm (U₁ i)) +
                      (∑ i : Fin 4, ∑ j : Fin 4, VNorm (U₂ i j)) ≤
                        (Module.finrank ℝ C₀ : ℝ) * Aₚ *
                          (VNorm f + (VB h).toReal ^ (1 / p))) ∧
              let B₀ := Lp C₀ ep σ;
              let B₁ := Lp C₀ ep (σ.prod σ);
              let gap := fun (h : S → C₀) (q : S × S) =>
                ((dS q.1 q.2) ^ ((p + 2) / p))⁻¹ • (h q.2 - h q.1);
              let U := Lp C₀ ep μ;
              let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U));
              let Weak := fun (f g : U) (i : Fin 4) =>
                ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
                  (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, d ψ i x • f x ∂μ);
              ∃ (Trace : Submodule ℝ (B₀ × B₁)) (W : Submodule ℝ Jets),
                (Trace : Set (B₀ × B₁)) =
                  {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => a.1 θ)} ∧
                (W : Set Jets) = {a | (∀ i : Fin 4, Weak a.1 (a.2.1 i) i) ∧
                  (∀ i j : Fin 4, Weak (a.2.1 i) (a.2.2 i j) j)} ∧
                IsClosed (Trace : Set (B₀ × B₁)) ∧ IsClosed (W : Set Jets) ∧
                CompleteSpace Trace ∧ CompleteSpace W ∧ Function.Injective (fun a : W => a.val.1) ∧
                let Data := U × Trace;
                ∃ (defect : Data →L[ℝ] C₀) (avgV : W →L[ℝ] C₀) (lapV : W →L[ℝ] U),
                  (∀ y : Data, defect y =
                    (∫ x : E4, y.1 x ∂μ) + (∫ θ : S, y.2.val.1 θ ∂σ)) ∧
                  (∀ a : W, avgV a = V⁻¹ • (∫ x : E4, a.val.1 x ∂μ)) ∧
                  (∀ a : W, lapV a = ∑ i : Fin 4, a.val.2.2 i i) ∧
                  let Ya := LinearMap.ker defect.toLinearMap;
                  let Wa := LinearMap.ker avgV.toLinearMap;
                  IsClosed (Ya : Set Data) ∧ IsClosed (Wa : Set W) ∧
                  CompleteSpace Ya ∧ CompleteSpace Wa ∧
                  ∃ J : Ya →L[ℝ] Wa,
                    (∀ y : Ya, ‖(J y).val.val‖ ≤ 3 * (Module.finrank ℝ C₀ : ℝ) * Aₚ * ‖y.val‖) ∧
                    (∀ y : Ya,
                      let f : E4 → C₀ := y.val.1;
                      let h : S → C₀ := y.val.2.val.1;
                      let a : W := (J y).val;
                      lapV a = y.val.1 ∧
                      ∃ datum : I → P,
                        (∀ j : I, (((WithLp.ofLp (datum j).val).1 : F) : E4 → ℝ) =ᵐ[μ]
                          (fun x => coord j (f x))) ∧
                        (∀ j : I, (((WithLp.ofLp (datum j).val).2 : M) : S → ℝ) =ᵐ[σ]
                          (fun θ => -(coord j (h θ)))) ∧
                        let u := fun j : I => (lift datum j).val;
                        let JH := fun (v : I → H) (k : Fin 5) (x : E4) =>
                          sumCoord (fun j => ((v j).val k : F) x);
                        let TH := fun (v : I → H) (θ : S) => sumCoord (fun j => (trace (v j) : M) θ);
                        ((fun x : E4 => a.val.1 x) =ᵐ[μ] JH u 0) ∧
                        (∀ i : Fin 4, (fun x : E4 => a.val.2.1 i x) =ᵐ[μ] JH u i.succ) ∧
                        (∀ v : I → H,
                          (∑ i : Fin 4, ∫ x : E4, inner ℝ (a.val.2.1 i x) (JH v i.succ x) ∂μ) =
                            -(∫ θ : S, inner ℝ (h θ) (TH v θ) ∂σ) -
                            (∫ x : E4, inner ℝ (f x) (JH v 0 x) ∂μ))) ∧
                    (∀ (R : E4 ≃ₗᵢ[ℝ] E4) (Q : C₀ ≃ₗᵢ[ℝ] C₀),
                      let rS := fun θ : S => (⟨R (θ : E4), by
                        change dist (R (θ : E4)) 0 = 1
                        calc
                          dist (R (θ : E4)) 0 = ‖R (θ : E4)‖ := dist_zero_right _
                          _ = ‖(θ : E4)‖ := R.norm_map _
                          _ = dist (θ : E4) 0 := (dist_zero_right _).symm
                          _ = 1 := θ.property
                      ⟩ : S)
                      let r := fun k i : Fin 4 => inner ℝ (b k) (R (b i));
                      ∃ (pullBulk : U ≃ₗᵢ[ℝ] U) (pullTrace : Trace ≃ₗᵢ[ℝ] Trace)
                        (pullY : Ya ≃ₗᵢ[ℝ] Ya) (pullW : W ≃L[ℝ] W)
                        (pullZeroMean : Wa ≃L[ℝ] Wa),
                        (∀ f : U, (fun x : E4 => pullBulk f x) =ᵐ[μ] fun x => Q (f (R x))) ∧
                        (∀ h : Trace, (fun θ : S => (pullTrace h).val.1 θ) =ᵐ[σ]
                          fun θ => Q (h.val.1 (rS θ))) ∧
                        (∀ h : Trace, (fun q : S × S => (pullTrace h).val.2 q) =ᵐ[σ.prod σ]
                          fun q => Q (h.val.2 (rS q.1, rS q.2))) ∧
                        (∀ y : Ya, (pullY y).val = (pullBulk y.val.1, pullTrace y.val.2)) ∧
                        (∀ a : W,
                          (pullW a).val.1 = pullBulk a.val.1 ∧
                          (∀ i : Fin 4, (pullW a).val.2.1 i =
                            ∑ k : Fin 4, r k i • pullBulk (a.val.2.1 k)) ∧
                          (∀ i j : Fin 4, (pullW a).val.2.2 i j =
                            ∑ k : Fin 4, ∑ l : Fin 4, (r k i * r l j) • pullBulk (a.val.2.2 k l))) ∧
                        (∀ a : Wa, (pullZeroMean a).val = pullW a.val) ∧
                        ∀ y : Ya, pullZeroMean (J y) = J (pullY y)) ∧
                    ∃ L : Wa →L[ℝ] Ya,
                      (∀ a : Wa, (L a).val.1 = lapV a.val) ∧
                      (∀ a : Wa, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ →
                        (∑ i : Fin 4, ∫ x : E4, d ψ i x • a.val.val.2.1 i x ∂μ) =
                          -(∫ x : E4, ψ x • (L a).val.1 x ∂μ) -
                            (∫ θ : S, ψ (θ : E4) • (L a).val.2.val.1 θ ∂σ)) ∧
                      L.comp J = ContinuousLinearMap.id ℝ Ya ∧
                      J.comp L = ContinuousLinearMap.id ℝ Wa := by
  have hCriterion :=
    KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3NeumannMapHasItsActualTwoSidedInverse.the_same_unit_ball_p3_neumann_map_has_its_actual_two_sided_inverse
  have hOld :=
    KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3NeumannInverseHasItsActualOrthogonalEquivariance.the_same_unit_ball_p3_neumann_inverse_commutes_with_its_actual_orthogonal_pullback
  obtain ⟨hV, H, avg, constant, trace, hWeak, hClosure, hClosed, hFaith, hAvg, hConst,
    hTraceBound, hPoincare, hTrace, hTail⟩ := hOld
  refine ⟨hV, H, avg, constant, trace, hWeak, hClosure, hClosed, hFaith, hAvg, hConst,
    hTraceBound, hPoincare, hTrace, ?_⟩
  obtain ⟨P, hCompatible, hPClosed, inverse, hWeakSolve, hSmoothSolve, hEstimate⟩ := hTail
  refine ⟨P, hCompatible, hPClosed, inverse, hWeakSolve, hSmoothSolve, ?_⟩
  obtain ⟨Aₚ, hAP, hSmoothP, hRoughP, lift, hLift, hLiftSolve, Trace, W, hTraceClass, hWeakClass,
    hClosedTrace, hClosedW, hCompleteTrace, hCompleteW, hInjective, defect, avgV, lapV, hDefect,
    hAvgV, hLapV, hYClosed, hWClosed, hYComplete, hWComplete, J, hJNorm, hJSolve, hEquiv⟩ := hEstimate
  refine ⟨Aₚ, hAP, hSmoothP, hRoughP, lift, hLift, hLiftSolve, Trace, W, hTraceClass, hWeakClass,
    hClosedTrace, hClosedW, hCompleteTrace, hCompleteW, hInjective, defect, avgV, lapV, hDefect,
    hAvgV, hLapV, hYClosed, hWClosed, hYComplete, hWComplete, J, hJNorm, hJSolve, hEquiv, ?_⟩
  have hExpo : ((3 : ℝ) + 2) / 3 = 5 / 3 := by norm_num
  have hExactTrace : (Trace : Set (B₀ × Lp C₀ 3 (σ.prod σ))) =
      {a | (fun q : Sphere × Sphere => a.2 q) =ᵐ[σ.prod σ]
        (fun q : Sphere × Sphere => ((Real.arccos (inner ℝ (q.1 : E4) (q.2 : E4))) ^ (5 / 3 : ℝ))⁻¹ •
          (a.1 q.2 - a.1 q.1))} := by
    simpa only [hExpo] using hTraceClass
  have hCriterionUse := hCriterion Trace W hExactTrace hCompleteTrace hWeakClass hInjective
    avgV defect hAvgV hDefect
  obtain ⟨Lraw, L, hLval, hBulk, hForwardTest, _, _, hTwoSided⟩ := hCriterionUse
  let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let Ya := LinearMap.ker defect.toLinearMap
  have hDiagonal (y : Ya) : (∑ i : Fin 4, (J y).val.val.2.2 i i) = y.val.1 :=
    (hLapV (J y).val).symm.trans (hJSolve y).1
  have hOriginalTest (y : Ya) (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
      (∑ i : Fin 4, ∫ x : E4, directional ψ i x • (J y).val.val.2.1 i x ∂μ) =
        -(∫ x : E4, ψ x • y.val.1 x ∂μ) -
          (∫ θ : Sphere, ψ (θ : E4) • y.val.2.val.1 θ ∂σ) := by
    refine (hJSolve y).2.elim ?_
    intro datum hDatum
    exact test_from_basis H hClosure trace hTrace y.val.1 y.val.2.val.1 ((J y).val.val.2.1) hDatum.2.2.2.2 ψ hψ
  refine ⟨L, ?_, hForwardTest, ?_⟩
  · intro a
    rw [hLval a, hBulk a.val]
    exact (hLapV a.val).symm
  · exact hTwoSided J hDiagonal hOriginalTest

#print axioms the_same_unit_ball_p3_neumann_inverse_has_both_actual_sides

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SameNeumannInverseHasBothActualSides
