import KnotHolonomy.ProofExecution20261113.OriginalTheLiftedPathCoefficientHasTheMixedRectangularEstimateEvenForTheActualApproximants
import KnotHolonomy.Dots.Development.HolonomyPerturbation.GaugeTransport
import KnotHolonomy.Dots.Development.HolonomyPerturbation.FirstVariation
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option maxRecDepth 30000
set_option maxHeartbeats 53000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.ProofExecution20261113.OriginalTheLiftedPathCoefficientHasTheMixedRectangularEstimateEvenForTheActualApproximants
set_option maxHeartbeats 135000000
set_option maxRecDepth 46000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalUniformSpatialIncrementsOfEveryRescaledChartVelocityCoefficientOnTheWholeTimeStrip

section Slices

variable {E : Type}
  {K : Set E} {I : Set ℝ} {r ε : ℝ}

/-- Outside the specified time we leave the coefficient untouched.
No continuity of the replacement is required on the slice or at its boundary. -/
private theorem extend_on_one_slice
    (A : E × ℝ → Matrix2) (W : E → Matrix2)
    (he : 0 ≤ ε) (hw : ∀ x ∈ K, ‖W x - A (x, r)‖ ≤ ε) :
    ∃ V : E × ℝ → Matrix2,
      (∀ z ∈ K ×ˢ I, ‖V z - A z‖ ≤ ε) ∧
      ∀ x : E, V (x, r) = W x := by
  classical
  let V := fun z : E × ℝ => if z.2 = r then W z.1 else A z
  refine ⟨V, ?_, ?_⟩
  · rintro ⟨x, t⟩ hz
    by_cases ht : t = r
    · subst t
      simpa only [V, ite_eq_left rfl] using hw x hz.1
    · simpa only [V, ite_eq_right ht, sub_self, norm_zero] using he
  · intro x
    exact ite_eq_left rfl

variable [NormedAddCommGroup E]

/-- The first estimate is pulled back along an isometric horizontal
translation. The same argument applies to the Hölder and linear moduli. -/
private theorem first_increment_on_slice
    {D M : ℝ} (hDM : D ≤ M) (he : 0 ≤ ε)
    (modulus : ℝ → ℝ) (hmodulus : ∀ t : ℝ, 0 ≤ t → 0 ≤ modulus t)
    (V : E × ℝ → Matrix2) (W : E → Matrix2)
    (hr : r ∈ I) (hvw : ∀ x, V (x, r) = W x)
    (hfirst : ∀ z ∈ K ×ˢ I, ∀ u : E × ℝ, z + u ∈ K ×ˢ I →
      ‖V (z + u) - V z‖ ≤ D * (modulus ‖u‖ + ε)) :
    ∀ x ∈ K, ∀ h : E, x + h ∈ K →
      ‖W (x + h) - W x‖ ≤ M * (modulus ‖h‖ + ε) := by
  intro x hx h hxh
  have hshift : (x, r) + (h, (0 : ℝ)) = (x + h, r) := by
    exact Prod.ext rfl (add_zero r)
  have hnorm : ‖(h, (0 : ℝ))‖ = ‖h‖ := by
    change max ‖h‖ ‖(0 : ℝ)‖ = ‖h‖
    rw [norm_zero, max_eq_left (norm_nonneg h)]
  have hmem : (x, r) + (h, (0 : ℝ)) ∈ K ×ˢ I := by
    rw [hshift]
    exact ⟨hxh, hr⟩
  have hs := hfirst (x, r) ⟨hx, hr⟩ (h, 0) hmem
  rw [hshift, hvw, hvw, hnorm] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right hDM
    (add_nonneg (hmodulus _ (norm_nonneg h)) he))

/-- Keep the order of the two increments, including the translated
edge in the difference of differences. -/
private theorem rectangular_increment_on_slice
    {D M p : ℝ} (hDM : D ≤ M) (he : 0 ≤ ε)
    (V : E × ℝ → Matrix2) (W : E → Matrix2)
    (hr : r ∈ I) (hvw : ∀ x, V (x, r) = W x)
    (hrect : ∀ z ∈ K ×ˢ I, ∀ u v : E × ℝ,
      z + u ∈ K ×ˢ I → z + v ∈ K ×ˢ I → (z + v) + u ∈ K ×ˢ I →
        ‖(V ((z + v) + u) - V (z + v)) - (V (z + u) - V z)‖ ≤
          D * (‖u‖ * ‖v‖ ^ p + ε)) :
    ∀ x ∈ K, ∀ h k : E,
      x + h ∈ K → x + k ∈ K → (x + k) + h ∈ K →
        ‖(W ((x + k) + h) - W (x + k)) - (W (x + h) - W x)‖ ≤
          M * (‖h‖ * ‖k‖ ^ p + ε) := by
  intro x hx h k hxh hxk hxkh
  have hshift (y a : E) : (y, r) + (a, (0 : ℝ)) = (y + a, r) :=
    Prod.ext rfl (add_zero r)
  have hnorm (a : E) : ‖(a, (0 : ℝ))‖ = ‖a‖ := by
    change max ‖a‖ ‖(0 : ℝ)‖ = ‖a‖
    rw [norm_zero, max_eq_left (norm_nonneg a)]
  have h₁ : (x, r) + (h, (0 : ℝ)) ∈ K ×ˢ I := by
    rw [hshift]
    exact ⟨hxh, hr⟩
  have h₂ : (x, r) + (k, (0 : ℝ)) ∈ K ×ˢ I := by
    rw [hshift]
    exact ⟨hxk, hr⟩
  have h₃ : ((x, r) + (k, (0 : ℝ))) + (h, (0 : ℝ)) ∈ K ×ˢ I := by
    rw [hshift, hshift]
    exact ⟨hxkh, hr⟩
  have hs := hrect (x, r) ⟨hx, hr⟩ (h, 0) (k, 0) h₁ h₂ h₃
  simp only [hshift, hvw, hnorm] at hs
  have hn : 0 ≤ ‖h‖ * ‖k‖ ^ p :=
    mul_nonneg (norm_nonneg h) (Real.rpow_nonneg (norm_nonneg k) p)
  exact hs.trans (mul_le_mul_of_nonneg_right hDM (add_nonneg hn he))

end Slices

/-- A common threshold for a closed finite range, including index zero. -/
private theorem simultaneous_threshold (R : ℕ → ℝ → Prop) (N : ℕ)
    (h : ∀ j ≤ N, ∃ D : ℝ, 0 < D ∧ ∀ M : ℝ, D ≤ M → R j M) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, C ≤ M → ∀ j ≤ N, R j M := by
  induction N with
  | zero =>
    obtain ⟨D, hd, h₀⟩ := h 0 le_rfl
    refine ⟨D, hd, ?_⟩
    intro M hm j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    exact h₀ M hm
  | succ n ih =>
    obtain ⟨C, hc, hprev⟩ := ih (fun j hj => h j (Nat.le_succ_of_le hj))
    obtain ⟨D, _, hlast⟩ := h (n + 1) le_rfl
    refine ⟨max C D, hc.trans_le (le_max_left _ _), ?_⟩
    intro M hm j hj
    rcases lt_or_eq_of_le hj with hj' | rfl
    · exact hprev M ((le_max_left _ _).trans hm) j (Nat.le_of_lt_succ hj')
    · exact hlast M ((le_max_right _ _).trans hm)


theorem one_bound_works_for_all_spatial_slices_and_approximations_of_the_actual_rescaled_coefficients :
  ∀ {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H],
    ∀ (N : ℕ) (p L : ℝ), 0 < p → p ≤ 1 → 0 ≤ L →
    ∀ (K : Set E), IsCompact K → Convex ℝ K →
    let I₀ := Icc (0 : ℝ) 1
    let K₀ := K ×ˢ I₀
    ∀ (Z : ℕ → Set (E × ℝ)) (q : ℕ → E × ℝ → F)
      (P : ℕ → (E × ℝ) × H → (E × ℝ) →L[ℝ] Matrix2),
    (∀ j ≤ N, IsOpen (Z j) ∧ K₀ ⊆ Z j ∧
      ContDiffOn ℝ ∞ (q j) (Z j) ∧ ContDiffOn ℝ ∞ (P j) (Z j ×ˢ Set.univ)) →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, C ≤ M → ∀ nextStep : Prop,
      let control := fun (W : Set F) (a : F → H) =>
        (∀ x ∈ W, ‖a x‖ ≤ L) ∧
        (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
          ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p)
      let input := fun (ε : ℝ) (f : E → Matrix2) =>
        (∀ x ∈ K, ∀ h : E, x + h ∈ K →
          ‖f (x + h) - f x‖ ≤ M * (‖h‖ ^ p + ε)) ∧
        (nextStep →
          (∀ x ∈ K, ∀ h : E, x + h ∈ K →
            ‖f (x + h) - f x‖ ≤ M * (‖h‖ + ε)) ∧
          ∀ x ∈ K, ∀ h k : E, x + h ∈ K → x + k ∈ K → (x + k) + h ∈ K →
            ‖(f ((x + k) + h) - f (x + k)) - (f (x + h) - f x)‖ ≤
              M * (‖h‖ * ‖k‖ ^ p + ε))
      ∀ w : ℕ → F → H, (∀ j ≤ N, control (q j '' K₀) (w j)) →
      let A := fun j (x : E) (r : ℝ) => P j ((x,r), w j (q j (x,r))) (0,1)
      ∀ ε : ℝ, 0 ≤ ε → ∀ j ≤ N, ∀ r ∈ I₀, ∀ W : E → Matrix2,
        (∀ x ∈ K, ‖W x - A j x r‖ ≤ ε) → input ε W := by
  intro E F H _ _ _ _ _ _ _ _ N p L hp hp1 hL K hK hconv I₀ K₀ Z q P hchart
  have hcpt : IsCompact K₀ := hK.prod isCompact_Icc
  have hcv : Convex ℝ K₀ := hconv.prod (convex_Icc (0 : ℝ) 1)
  -- The time vector is in the rescaled chart domain. The given pullback
  -- already contains its speed, so the evaluation is at the unit vector.
  let read := fun j (z : (E × ℝ) × H) => P j z (0, 1)
  have hsmooth : ∀ j ≤ N, ContDiffOn ℝ ∞ (read j) (Z j ×ˢ Set.univ) := by
    intro j hj
    have hconst : ContDiffOn ℝ ∞
        (fun _ : (E × ℝ) × H => ((0 : E), (1 : ℝ))) (Z j ×ˢ Set.univ) :=
      contDiffOn_const
    exact (hchart j hj).2.2.2.clm_apply hconst
  -- The predicate at each index quantifies over the branch and the field.
  -- This keeps both choices inside the quantifier for the common bound.
  let R := fun (j : ℕ) (M : ℝ) =>
    ∀ step : Prop, ∀ a : F → H,
      let J := q j '' K₀
      (∀ x ∈ J, ‖a x‖ ≤ L) →
      (∀ x ∈ J, ∀ y ∈ J, ‖a x - a y‖ ≤ L * dist x y ^ p) →
      (step →
        (∀ x ∈ J, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
        ∀ x ∈ J, ∀ y ∈ J, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p) →
      ∀ ε : ℝ, 0 ≤ ε → ∀ r ∈ I₀, ∀ W : E → Matrix2,
        (∀ x ∈ K, ‖W x - read j ((x, r), a (q j (x, r)))‖ ≤ ε) →
        (∀ x ∈ K, ∀ h : E, x + h ∈ K →
          ‖W (x + h) - W x‖ ≤ M * (‖h‖ ^ p + ε)) ∧
        (step →
          (∀ x ∈ K, ∀ h : E, x + h ∈ K →
            ‖W (x + h) - W x‖ ≤ M * (‖h‖ + ε)) ∧
          ∀ x ∈ K, ∀ h k : E, x + h ∈ K → x + k ∈ K → (x + k) + h ∈ K →
            ‖(W ((x + k) + h) - W (x + k)) - (W (x + h) - W x)‖ ≤
              M * (‖h‖ * ‖k‖ ^ p + ε))
  have hsingle : ∀ j ≤ N, ∃ D : ℝ, 0 < D ∧ ∀ M : ℝ, D ≤ M → R j M := by
    intro j hj
    obtain ⟨ho, hsub, hq, _⟩ := hchart j hj
    obtain ⟨D, hd, hstrip⟩ :=
      uniformly_close_approximations_of_a_smooth_graph_read_have_both_the_first_and_the_rectangular_estimate
        (Z j) K₀ ho hcpt hcv hsub (q j) (read j) hq (hsmooth j hj)
        p L hp hp1 hL
    refine ⟨D, hd, ?_⟩
    intro M hDM step a J ha hholder hstep ε he r hr W hw
    let A := fun z : E × ℝ => read j (z, a (q j z))
    obtain ⟨V, herr, hvw⟩ :=
      extend_on_one_slice (K := K) (I := I₀) (r := r) A W he hw
    have hfull : ∀ z ∈ K₀, ‖V z - A z‖ ≤ ε := herr
    obtain ⟨hfirst, hnext⟩ := hstrip a ha hholder ε he V hfull
    constructor
    · exact first_increment_on_slice (K := K) hDM he (fun t => t ^ p)
        (fun _ ht => Real.rpow_nonneg ht p) V W hr hvw hfirst
    · intro h
      obtain ⟨hderiv, hdiff⟩ := hstep h
      obtain ⟨hlinear, hrect⟩ := hnext hderiv hdiff
      constructor
      · exact first_increment_on_slice (K := K) hDM he (fun t => t)
          (fun _ ht => ht) V W hr hvw hlinear
      · exact rectangular_increment_on_slice (K := K) (p := p)
          hDM he V W hr hvw hrect
  obtain ⟨C, hc, hall⟩ := simultaneous_threshold R N hsingle
  refine ⟨C, hc, ?_⟩
  intro M hm nextStep control input w hw A ε he j hj r hr W herr
  obtain ⟨ha, hholder, hstep⟩ := hw j hj
  exact hall M hm j hj nextStep (w j) ha hholder hstep ε he r hr W herr

end KnotHolonomy.ProofExecution20261113.OriginalUniformSpatialIncrementsOfEveryRescaledChartVelocityCoefficientOnTheWholeTimeStrip
