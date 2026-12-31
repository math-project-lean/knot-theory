import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateLocalEllipticEnergy
import KnotHolonomy.ProofExecution20261113.FourCoordinateFriedrichsRemainderBound
import KnotHolonomy.ProofExecution20261113.FourCoordinateDiracFormalAdjoint
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDiracGraphApproximation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDiracLocalH1

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open Filter
open scoped Topology
open scoped MeasureTheory
open scoped ContDiff
open scoped ENNReal
open scoped BigOperators
open scoped InnerProductSpace
open scoped Pointwise BoundedContinuousFunction

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

private abbrev Fiber := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Matrix := Fiber →L[ℂ] Fiber
private abbrev Coefficient := BoundedContinuousFunction E4 Matrix
private abbrev volume4 : Measure E4 := volume
local notation "L2Coeffs" => Lp Fiber 2 volume4

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B346:{label}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private abbrev direction (i : Fin 4) (f : E4 → Fiber) (x : E4) : Fiber :=
  fderiv ℝ f x (basis i)

private abbrev dirac (A : Fin 4 → E4 → Matrix) (B : E4 → Matrix)
    (f : E4 → Fiber) (x : E4) : Fiber :=
  (∑ i : Fin 4, A i x (direction i f x)) + B x (f x)

private def Represents (u : L2Coeffs) (f : E4 → Fiber) : Prop :=
  (fun x : E4 => u x) =ᵐ[volume4] f

private theorem rep_add {u v : L2Coeffs} {f g : E4 → Fiber}
    (hu : Represents u f) (hv : Represents v g) :
    Represents (u + v) (fun x => f x + g x) := by
  unfold Represents at *
  filter_upwards [Lp.coeFn_add u v, hu, hv] with x hx hfx hgx
  exact hx.trans (congrArg₂ (· + ·) hfx hgx)

private theorem rep_sub {u v : L2Coeffs} {f g : E4 → Fiber}
    (hu : Represents u f) (hv : Represents v g) :
    Represents (u - v) (fun x => f x - g x) := by
  unfold Represents at *
  filter_upwards [Lp.coeFn_sub u v, hu, hv] with x hx hfx hgx
  exact hx.trans (congrArg₂ (· - ·) hfx hgx)

private theorem rep_inner {u v : L2Coeffs} {f g : E4 → Fiber}
    (hu : Represents u f) (hv : Represents v g) :
    Integrable (fun x : E4 => inner ℂ (f x) (g x)) volume4 ∧
      inner ℂ u v = ∫ x : E4, inner ℂ (f x) (g x) ∂volume4 := by
  unfold Represents at hu hv
  have hAE : (fun x : E4 => inner ℂ (u x) (v x)) =ᵐ[volume4]
      (fun x : E4 => inner ℂ (f x) (g x)) := by
    filter_upwards [hu, hv] with x hf hg
    exact congrArg₂ (inner ℂ) hf hg
  exact ⟨(MeasureTheory.L2.integrable_inner (𝕜 := ℂ) u v).congr hAE,
    (MeasureTheory.L2.inner_def (𝕜 := ℂ) u v).trans (integral_congr_ae hAE)⟩

private theorem norm_sq_of_rep {u : L2Coeffs} {f : E4 → Fiber} (hu : Represents u f) :
    (∫ x : E4, ‖f x‖ ^ 2 ∂volume4) = ‖u‖ ^ 2 := by
  have h := rep_inner hu hu
  calc
    _ = ∫ x : E4, RCLike.re (inner ℂ (f x) (f x)) ∂volume4 := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f x)
    _ = RCLike.re (∫ x : E4, inner ℂ (f x) (f x) ∂volume4) := integral_re h.1
    _ = _ := by
      rw [← h.2]
      exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u).symm

private theorem energy_of_representatives {u g : L2Coeffs} {w : Fin 4 → L2Coeffs}
    {f p : E4 → Fiber} {D : Fin 4 → E4 → Fiber} {τ M : ℝ}
    (hu : Represents u f) (hg : Represents g p) (hw : ∀ i : Fin 4, Represents (w i) (D i))
    (hEnergy : τ * Real.sqrt (∑ i : Fin 4, ∫ x : E4, ‖D i x‖ ^ 2 ∂volume4) ≤
      Real.sqrt (∫ x : E4, ‖p x‖ ^ 2 ∂volume4) +
        M * Real.sqrt (∫ x : E4, ‖f x‖ ^ 2 ∂volume4)) :
    τ * Real.sqrt (∑ i : Fin 4, ‖w i‖ ^ 2) ≤ ‖g‖ + M * ‖u‖ := by
  have hSum : (∑ i : Fin 4, ∫ x : E4, ‖D i x‖ ^ 2 ∂volume4) =
      ∑ i : Fin 4, ‖w i‖ ^ 2 := Finset.sum_congr rfl (fun i _ => norm_sq_of_rep (hw i))
  rwa [hSum, norm_sq_of_rep hg, norm_sq_of_rep hu, Real.sqrt_sq (norm_nonneg g),
    Real.sqrt_sq (norm_nonneg u)] at hEnergy

private theorem direction_memLp (m : E4 → Fiber) (hm : ContDiff ℝ ∞ m)
    (hmC : HasCompactSupport m) (i : Fin 4) : MemLp (direction i m) 2 volume4 := by
  have hCont : Continuous (direction i m) :=
    (ContinuousLinearMap.apply ℝ Fiber (basis i)).continuous.comp
      (hm.continuous_fderiv (by simp))
  exact hCont.memLp_of_hasCompactSupport (HasCompactSupport.fderiv_apply ℝ hmC (basis i))

private theorem neighborhood_support {K U : Set E4} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ε < δ → K + Metric.closedBall (0 : E4) ε ⊆ U := by
  obtain ⟨δ, hδ, hThickening⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨δ, hδ, ?_⟩
  intro ε hεδ x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hx
  apply hThickening
  refine Metric.mem_thickening_iff.mpr ⟨y, hy, ?_⟩
  have hzNorm : ‖z‖ ≤ ε := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  calc
    dist (y + z) y = ‖z‖ := by rw [dist_eq_norm]; congr 1; abel
    _ ≤ ε := hzNorm
    _ < δ := hεδ

private theorem direction_sub (i : Fin 4) {f g : E4 → Fiber}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E4) :
    direction i (fun y => f y - g y) x = direction i f x - direction i g x := by
  unfold direction
  rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    sub_apply]

private theorem dirac_sub (A : Fin 4 → E4 → Matrix) (B : E4 → Matrix) {f g : E4 → Fiber}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E4) :
    dirac A B (fun y => f y - g y) x = dirac A B f x - dirac A B g x := by
  simp only [dirac, direction_sub _ hf hg, map_sub, Finset.sum_sub_distrib]
  abel

private theorem support_sub_inside {f g : E4 → Fiber} {U : Set E4}
    (hf : tsupport f ⊆ U) (hg : tsupport g ⊆ U) :
    tsupport (fun x => f x - g x) ⊆ U := by
  have hSub : tsupport (fun x => f x - g x) ⊆ tsupport f ∪ tsupport g := by
    apply closure_minimal _ ((isClosed_tsupport f).union (isClosed_tsupport g))
    intro x hx
    by_contra h
    have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport (fun hfx => h (Or.inl hfx))
    have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport (fun hgx => h (Or.inr hgx))
    exact hx (by simp [hf0, hg0])
  exact hSub.trans (union_subset hf hg)

run_cmd recordBoundary "ACTUAL_ELLIPTIC_NORM_CONVERSION_AND_SUPPORT_END"

private theorem smooth_direction_integration (s : E4 → Fiber) (hs : ContDiff ℝ ∞ s)
    (i : Fin 4) (φ : E4 → Fiber) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    (∫ x : E4, inner ℂ (direction i s x) (φ x) ∂volume4) =
      -(∫ x : E4, inner ℂ (s x) (direction i φ x) ∂volume4) := by
  let A (j : Fin 4) (_ : E4) : Matrix := if j = i then ContinuousLinearMap.id ℂ Fiber else 0
  let B (_ : E4) : Matrix := 0
  let adjoint (x : E4) :=
    -(∑ j : Fin 4, direction j (fun y => (A j y).adjoint (φ y)) x) + (B x).adjoint (φ x)
  have hDirect : dirac A B s = direction i s := by
    funext x
    change (∑ j : Fin 4, A j x (direction j s x)) + (0 : Matrix) (s x) = _
    simp only [zero_apply, add_zero]
    rw [Finset.sum_eq_single i]
    · simp [A]
    · intro j _ hj
      simp [A, hj]
    · simp
  have hAdjTerm (j : Fin 4) : (fun y : E4 => (A j y).adjoint (φ y)) =
      if j = i then φ else fun _ : E4 => (0 : Fiber) := by
    by_cases hj : j = i <;> funext y <;> simp [A, hj]
  have hAdj : adjoint = fun x : E4 => -direction i φ x := by
    funext x
    have hZero : (0 : Matrix).adjoint = 0 := by simp
    change -(∑ j : Fin 4, direction j (fun y => (A j y).adjoint (φ y)) x) +
      (0 : Matrix).adjoint (φ x) = -direction i φ x
    simp only [hZero, zero_apply, add_zero]
    rw [Finset.sum_eq_single i]
    · rw [hAdjTerm i, ite_eq_left rfl]
    · intro j _ hj
      rw [hAdjTerm j, ite_eq_right hj]
      simp [direction]
    · simp
  have hGreen : (∫ x : E4, inner ℂ (φ x) (dirac A B s x) ∂volume4) =
      ∫ x : E4, inner ℂ (adjoint x) (s x) ∂volume4 :=
    (FourCoordinateDiracFormalAdjoint.original_euclidean_dirac_formal_adjoint
      A B (fun _ => contDiff_const) contDiff_const s φ hs hφ hφC).2.2
  rw [hDirect, hAdj] at hGreen
  simp only [inner_neg_left, integral_neg] at hGreen
  have swap (f g : E4 → Fiber) :
      (∫ x : E4, inner ℂ (g x) (f x) ∂volume4) =
        Complex.conjCLE (∫ x : E4, inner ℂ (f x) (g x) ∂volume4) := by
    rw [← Complex.conjCLE.integral_comp_comm]
    exact integral_congr_ae (ae_of_all _ fun x => (inner_conj_symm (g x) (f x)).symm)
  rw [swap φ (direction i s), swap (direction i φ) s, hGreen, map_neg]

private theorem direction_cauchy (V G : ℕ → L2Coeffs) (W : ℕ → Fin 4 → L2Coeffs)
    (τ M : ℝ) (hτ : 0 < τ) (hM : 0 ≤ M)
    (hV : CauchySeq V) (hG : CauchySeq G)
    (hEnergy : ∀ n m : ℕ,
      τ * Real.sqrt (∑ i : Fin 4, ‖W n i - W m i‖ ^ 2) ≤ ‖G n - G m‖ + M * ‖V n - V m‖)
    (i : Fin 4) : CauchySeq (fun n : ℕ => W n i) := by
  have hSingle (n m : ℕ) : τ * ‖W n i - W m i‖ ≤ ‖G n - G m‖ + M * ‖V n - V m‖ := by
    have hSquare : ‖W n i - W m i‖ ^ 2 ≤ ∑ j : Fin 4, ‖W n j - W m j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖W n j - W m j‖) (Finset.mem_univ i)
    have hNorm := Real.sqrt_le_sqrt hSquare
    rw [Real.sqrt_sq (norm_nonneg _)] at hNorm
    exact (mul_le_mul_of_nonneg_left hNorm hτ.le).trans (hEnergy n m)
  apply Metric.cauchySeq_iff.2
  intro t ht
  have hDen : 0 < M + 1 := by linarith
  let q := (τ * t) / (M + 1)
  have hq : 0 < q := div_pos (mul_pos hτ ht) hDen
  obtain ⟨NV, hNV⟩ := Metric.cauchySeq_iff.1 hV q hq
  obtain ⟨NG, hNG⟩ := Metric.cauchySeq_iff.1 hG q hq
  refine ⟨max NV NG, ?_⟩
  intro n hn m hm
  have hNV' : ‖V n - V m‖ < q := by
    simpa only [dist_eq_norm] using hNV n ((le_max_left NV NG).trans hn) m ((le_max_left NV NG).trans hm)
  have hNG' : ‖G n - G m‖ < q := by
    simpa only [dist_eq_norm] using hNG n ((le_max_right NV NG).trans hn) m ((le_max_right NV NG).trans hm)
  have hR : ‖G n - G m‖ + M * ‖V n - V m‖ < τ * t := by
    calc
      _ < q + M * q := add_lt_add_of_lt_of_le hNG' (mul_le_mul_of_nonneg_left hNV'.le hM)
      _ = q * (M + 1) := by ring
      _ = τ * t := div_mul_cancel₀ _ hDen.ne'
  rw [dist_eq_norm]
  by_contra! hNot
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hNot hτ.le))
    ((hSingle n m).trans_lt hR)

private def packCoefficient {f : E4 → Matrix} (hCont : Continuous f)
    (hC : HasCompactSupport f) : Coefficient := by
  let M := (hC.bddAbove_image hCont.norm.continuousOn).choose
  have hM := (hC.bddAbove_image hCont.norm.continuousOn).choose_spec
  refine BoundedContinuousFunction.ofNormedAddCommGroup f hCont (max M 0) ?_
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

run_cmd recordBoundary "ACTUAL_SMOOTH_WEAK_DIRECTION_AND_CAUCHY_ESTIMATE_END"

theorem original_weak_dirac_compact_local_h1 :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
      let μ : Measure E4 := volume;
      let H := Lp C 2 μ;
      ∀ (A : Fin 4 → E4 → C →L[ℂ] C) (B : E4 → C →L[ℂ] C),
        (∀ i : Fin 4, ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) →
        ContDiff ℝ ∞ B → HasCompactSupport B →
      ∀ (U : Set E4), IsOpen U →
      ∀ (A₀ : Fin 4 → C →L[ℂ] C) (ellipticity M : ℝ),
        0 < ellipticity → 0 ≤ M →
        (∀ (ξ : E4) (v : C), ellipticity * (∑ i : Fin 4, (ξ i) ^ 2) * ‖v‖ ^ 2 ≤
          ‖∑ i : Fin 4, ξ i • A₀ i v‖ ^ 2) →
        (∀ x : E4, x ∈ U → (∑ i : Fin 4, ‖A i x - A₀ i‖ ^ 2) ≤ ellipticity / 4) →
        (∀ x : E4, x ∈ U → ‖B x‖ ≤ M) →
      ∀ (K : Set E4) (v g : E4 → C), IsCompact K → K ⊆ U →
        Function.support v ⊆ K → Function.support g ⊆ K →
      ∀ (hv : MemLp v 2 μ) (hg : MemLp g 2 μ),
        let testAdj := fun (φ : E4 → C) (x : E4) =>
          -(∑ i : Fin 4, fderiv ℝ (fun y : E4 => (A i y).adjoint (φ y)) x (basis i)) +
            (B x).adjoint (φ x);
        let P := fun (ψ : E4 → C) (x : E4) =>
          (∑ i : Fin 4, A i x (fderiv ℝ ψ x (basis i))) + B x (ψ x);
        (∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x : E4 => inner ℂ (φ x) (g x)) μ ∧
          Integrable (fun x : E4 => inner ℂ (testAdj φ x) (v x)) μ ∧
          (∫ x : E4, inner ℂ (φ x) (g x) ∂μ) = ∫ x : E4, inner ℂ (testAdj φ x) (v x) ∂μ) →
        ∃ w : Fin 4 → H,
          (∀ (i : Fin 4) (φ : E4 → C), ContDiff ℝ ∞ φ → HasCompactSupport φ →
            Integrable (fun x : E4 => inner ℂ (w i x) (φ x)) μ ∧
            Integrable (fun x : E4 => inner ℂ (v x) (fderiv ℝ φ x (basis i))) μ ∧
            (∫ x : E4, inner ℂ (w i x) (φ x) ∂μ) =
              -(∫ x : E4, inner ℂ (v x) (fderiv ℝ φ x (basis i)) ∂μ)) ∧
          (∀ᵐ x ∂μ, (∑ i : Fin 4, A i x (w i x)) + B x (v x) = g x) ∧
          (Real.sqrt ellipticity / 2) * Real.sqrt (∑ i : Fin 4, ‖w i‖ ^ 2) ≤
            ‖hg.toLp g‖ + M * ‖hv.toLp v‖ := by
  intro C μ H A B hA hBS hBC U hU A₀ ℓ M hℓ hM hSymbol hPerturb hBNorm K v g hK hKU
    hvK hgK hv hg testAdj P hWeak
  obtain ⟨k, V, G, _, _, _, _, _, hGraph, hV, hG⟩ :=
    FourCoordinateWeakDiracGraphApproximation.original_weak_dirac_compact_graph_approximation
      A B hA hBS hBC K v g hK hvK hgK hv hg hWeak
  obtain ⟨δ, hδ, hδSupport⟩ := neighborhood_support hK hU hKU
  let ε (n : ℕ) := δ / ((n : ℝ) + 2)
  have hεPos (n : ℕ) : 0 < ε n := div_pos hδ (by positivity)
  have hεSmall (n : ℕ) : ε n < δ := by
    change δ / ((n : ℝ) + 2) < δ
    exact div_lt_self hδ (by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hεLim : Tendsto ε atTop (𝓝[Set.Ioi (0 : ℝ)] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hεPos⟩
    have hNat : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hNat
  let vN (n : ℕ) : L2Coeffs := V (ε n)
  let gN (n : ℕ) : L2Coeffs := G (ε n)
  let m (n : ℕ) (x : E4) := ∫ z : E4, k z • v (x - ε n • z) ∂volume4
  have hGraphN (n : ℕ) := hGraph (ε n) (hεPos n)
  have hSmooth (n : ℕ) : ContDiff ℝ ∞ (m n) := (hGraphN n).1
  have hCompact (n : ℕ) : HasCompactSupport (m n) := (hGraphN n).2.1
  have hSupport (n : ℕ) : tsupport (m n) ⊆ U :=
    (hGraphN n).2.2.1.trans (hδSupport (ε n) (hεSmall n))
  have hVRep (n : ℕ) : Represents (vN n) (m n) := (hGraphN n).2.2.2.2.2.1
  have hGRep (n : ℕ) : Represents (gN n) (P (m n)) := (hGraphN n).2.2.2.2.2.2
  have hvLim : Tendsto vN atTop (𝓝 (hv.toLp v)) := hV.comp hεLim
  have hgLim : Tendsto gN atTop (𝓝 (hg.toLp g)) := hG.comp hεLim
  let hMem (n : ℕ) (i : Fin 4) := direction_memLp (m n) (hSmooth n) (hCompact n) i
  let W (n : ℕ) (i : Fin 4) : L2Coeffs := (hMem n i).toLp (direction i (m n))
  have hWRep (n : ℕ) (i : Fin 4) : Represents (W n i) (direction i (m n)) :=
    (hMem n i).coeFn_toLp
  let τ := Real.sqrt ℓ / 2
  have hτ : 0 < τ := div_pos (Real.sqrt_pos.2 hℓ) (by norm_num)
  have hEnergy (f : E4 → Fiber) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ U) :
      τ * Real.sqrt (∑ i : Fin 4, ∫ x : E4, ‖direction i f x‖ ^ 2 ∂volume4) ≤
        Real.sqrt (∫ x : E4, ‖P f x‖ ^ 2 ∂volume4) +
          M * Real.sqrt (∫ x : E4, ‖f x‖ ^ 2 ∂volume4) :=
    (FourCoordinateLocalEllipticEnergy.local_frozen_symbol_gradient_bound
      U hU A A₀ B ℓ M hℓ hM (fun i => (hA i).1.continuous.continuousOn)
      hBS.continuous.continuousOn hSymbol hPerturb hBNorm f hf hc hs).2
  have hAt (n : ℕ) : τ * Real.sqrt (∑ i : Fin 4, ‖W n i‖ ^ 2) ≤ ‖gN n‖ + M * ‖vN n‖ :=
    energy_of_representatives (hVRep n) (hGRep n) (hWRep n)
      (hEnergy (m n) (hSmooth n) (hCompact n) (hSupport n))
  have hBetween (n l : ℕ) :
      τ * Real.sqrt (∑ i : Fin 4, ‖W n i - W l i‖ ^ 2) ≤ ‖gN n - gN l‖ + M * ‖vN n - vN l‖ := by
    let f := fun x => m n x - m l x
    have hd (i : Fin 4) : Represents (W n i - W l i) (direction i f) :=
      (rep_sub (hWRep n i) (hWRep l i)).trans (ae_of_all _ fun x =>
        (direction_sub i (hSmooth n) (hSmooth l) x).symm)
    have hp : Represents (gN n - gN l) (P f) :=
      (rep_sub (hGRep n) (hGRep l)).trans (ae_of_all _ fun x =>
        (dirac_sub A B (hSmooth n) (hSmooth l) x).symm)
    exact energy_of_representatives (rep_sub (hVRep n) (hVRep l)) hp hd
      (hEnergy f ((hSmooth n).sub (hSmooth l)) ((hCompact n).sub (hCompact l))
        (support_sub_inside (hSupport n) (hSupport l)))
  have hExist (i : Fin 4) : ∃ w : L2Coeffs, Tendsto (fun n => W n i) atTop (𝓝 w) :=
    cauchySeq_tendsto_of_complete
      (direction_cauchy vN gN W τ M hτ hM hvLim.cauchySeq hgLim.cauchySeq hBetween i)
  let w (i : Fin 4) := (hExist i).choose
  have hw (i : Fin 4) : Tendsto (fun n => W n i) atTop (𝓝 (w i)) := (hExist i).choose_spec
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i φ hφ hφC
    have hφMem : MemLp φ 2 volume4 := hφ.continuous.memLp_of_hasCompactSupport hφC
    have hDφMem := direction_memLp φ hφ hφC i
    let F := hφMem.toLp φ
    let DF := hDφMem.toLp (direction i φ)
    have hF : Represents F φ := hφMem.coeFn_toLp
    have hDF : Represents DF (direction i φ) := hDφMem.coeFn_toLp
    have hVV : Represents (hv.toLp v) v := hv.coeFn_toLp
    have hL := rep_inner (u := w i) (f := fun x => w i x) EventuallyEq.rfl hF
    have hR := rep_inner hVV hDF
    have hSeq (n : ℕ) : inner ℂ (W n i) F = -inner ℂ (vN n) DF := by
      rw [(rep_inner (hWRep n i) hF).2, (rep_inner (hVRep n) hDF).2]
      exact smooth_direction_integration (m n) (hSmooth n) i φ hφ hφC
    have hPairL : Tendsto (fun n => inner ℂ (W n i) F) atTop (𝓝 (inner ℂ (w i) F)) :=
      (hw i).inner tendsto_const_nhds
    have hPairR : Tendsto (fun n => -inner ℂ (vN n) DF) atTop (𝓝 (-inner ℂ (hv.toLp v) DF)) :=
      (hvLim.inner tendsto_const_nhds).neg
    have hPair := tendsto_nhds_unique hPairL (hPairR.congr fun n => (hSeq n).symm)
    exact ⟨hL.1, hR.1, hL.2.symm.trans (hPair.trans (congrArg Neg.neg hR.2))⟩
  · let a (i : Fin 4) : Coefficient := packCoefficient (hA i).1.continuous (hA i).2
    let b : Coefficient := packCoefficient hBS.continuous hBC
    obtain ⟨multiplier, _, hMult, _⟩ :=
      FourCoordinateFriedrichsRemainderBound.original_friedrichs_principal_remainder_l2_bound
    let total (u : L2Coeffs) (d : Fin 4 → L2Coeffs) : L2Coeffs :=
      (∑ i : Fin 4, multiplier (a i) (d i)) + multiplier b u
    have hRead {u : L2Coeffs} {d : Fin 4 → L2Coeffs} {f : E4 → Fiber} {p : Fin 4 → E4 → Fiber}
        (hURep : Represents u f) (hDRep : ∀ i : Fin 4, Represents (d i) (p i)) :
        Represents (total u d) (fun x => (∑ i : Fin 4, A i x (p i x)) + B x (f x)) := by
      have hAi (i : Fin 4) : Represents (multiplier (a i) (d i)) (fun x => A i x (p i x)) := by
        unfold Represents at *
        filter_upwards [hMult (a i) (d i), hDRep i] with x hx hy
        exact hx.trans (congrArg (A i x) hy)
      have hAll : ∀ᵐ x ∂volume4, ∀ i : Fin 4, multiplier (a i) (d i) x = A i x (p i x) :=
        ae_all_iff.2 hAi
      have hSum : Represents (∑ i : Fin 4, multiplier (a i) (d i))
          (fun x => ∑ i : Fin 4, A i x (p i x)) :=
        (Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin 4 => multiplier (a i) (d i))).trans
          (hAll.mono fun _ hx => Finset.sum_congr rfl fun i _ => hx i)
      have hBRep : Represents (multiplier b u) (fun x => B x (f x)) := by
        unfold Represents at *
        filter_upwards [hMult b u, hURep] with x hx hy
        exact hx.trans (congrArg (B x) hy)
      exact rep_add hSum hBRep
    have hEqual (n : ℕ) : total (vN n) (W n) = gN n :=
      Lp.ext ((hRead (hVRep n) (hWRep n)).trans (hGRep n).symm)
    have hMpow (i : Fin 4) : Tendsto (fun n => multiplier (a i) (W n i)) atTop
        (𝓝 (multiplier (a i) (w i))) :=
      (multiplier (a i)).continuous.continuousAt.tendsto.comp (hw i)
    have hSumLim : Tendsto (fun n => ∑ i : Fin 4, multiplier (a i) (W n i)) atTop
        (𝓝 (∑ i : Fin 4, multiplier (a i) (w i))) := tendsto_finsetSum _ fun i _ => hMpow i
    have hZeroLim : Tendsto (fun n => multiplier b (vN n)) atTop
        (𝓝 (multiplier b (hv.toLp v))) :=
      (multiplier b).continuous.continuousAt.tendsto.comp hvLim
    have hTotal : Tendsto (fun n => total (vN n) (W n)) atTop (𝓝 (total (hv.toLp v) w)) :=
      hSumLim.add hZeroLim
    have hLimitEq : total (hv.toLp v) w = hg.toLp g :=
      tendsto_nhds_unique hTotal (hgLim.congr fun n => (hEqual n).symm)
    have hReadW : Represents (total (hv.toLp v) w)
        (fun x => (∑ i : Fin 4, A i x (w i x)) + B x (v x)) :=
      hRead hv.coeFn_toLp (fun _ => EventuallyEq.rfl)
    rw [hLimitEq] at hReadW
    exact hReadW.symm.trans hg.coeFn_toLp
  · have hSqSum : Tendsto (fun n => ∑ i : Fin 4, ‖W n i‖ ^ 2) atTop
        (𝓝 (∑ i : Fin 4, ‖w i‖ ^ 2)) := tendsto_finsetSum _ fun i _ => (hw i).norm.pow 2
    have hRoot : Tendsto (fun n => Real.sqrt (∑ i : Fin 4, ‖W n i‖ ^ 2)) atTop
        (𝓝 (Real.sqrt (∑ i : Fin 4, ‖w i‖ ^ 2))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hSqSum
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul hRoot)
      (hgLim.norm.add (tendsto_const_nhds.mul hvLim.norm)) hAt

run_cmd recordBoundary "ACTUAL_WEAK_DERIVATIVES_AND_ELLIPTIC_GRAPH_LIMIT_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDiracLocalH1
