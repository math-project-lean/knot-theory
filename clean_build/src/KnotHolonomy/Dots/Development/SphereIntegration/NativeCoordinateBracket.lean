import KnotHolonomy.Dots.Development.SphereIntegration.ConeOneFormPairing
import KnotHolonomy.Dots.Development.ChernSimonsFunctional.CoordinateLieBracket

/-! Actual coordinate coefficients of native moving-field brackets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ChernSimonsFunctional

/-- Exact duality of the genuine coordinate differential and coordinate frame. -/
theorem nativeCoordinateCovector_coordinateFrame (K : Representative) (z₀ : Circle)
    (p : Complement K) (i j : Fin 3) :
    nativeCoordinateCovector K z₀ p i (complementCoordinateFrame K z₀ p (Pi.single j 1)) =
      if i = j then 1 else 0 := by
  change (mvfderiv (𝓡 3) (complementCoordinates K z₀) p
    (complementCoordinateFrame K z₀ p (Pi.single j 1))) i = _
  rw [complementCoordinateFrame_velocity]
  simp [Pi.single_apply]

/-- Genuine local smoothness of a native field's scalar coordinate components. -/
theorem nativeFieldCoordinate_contMDiffAt (K : Representative) (z₀ : Circle)
    (X : (q : Complement K) → TangentSpace (𝓡 3) q) (p : Complement K)
    (hX : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) (Complement K))) p) (i : Fin 3) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun q => nativeCoordinateCovector K z₀ q i (X q)) p := by
  let Y : Complement K → TangentBundle (𝓡 3) (Complement K) := fun q => ⟨q, X q⟩
  let f : TangentBundle (𝓡 3) (Complement K) → ℝ := fun u => nativeCoordinateCovector K z₀ u.proj i u.2
  have hf : ContMDiffAt (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞ f (Y p) := nativeCoordinateCovector_contMDiff K z₀ i (Y p)
  change ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f ∘ Y) p
  exact hf.comp p hX

/-- Finite native bracket additivity with actual local regularity. -/
theorem native_mlieBracket_sum_three_left (K : Representative)
    (U : Fin 3 → (q : Complement K) → TangentSpace (𝓡 3) q)
    (W : (q : Complement K) → TangentSpace (𝓡 3) q) (p : Complement K)
    (hU : ∀ i, ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, U i q⟩ : TangentBundle (𝓡 3) (Complement K))) p) :
    VectorField.mlieBracket (𝓡 3) (fun q => ∑ i : Fin 3, U i q) W p =
      ∑ i : Fin 3, VectorField.mlieBracket (𝓡 3) (U i) W p := by
  have he : (fun q => ∑ i : Fin 3, U i q) = U 0 + U 1 + U 2 := by
    funext q
    simp only [Fin.sum_univ_three, Pi.add_apply]
  rw [he, VectorField.mlieBracket_add_left (((hU 0).add_section (hU 1)).mdifferentiableAt (by simp))
    ((hU 2).mdifferentiableAt (by simp)),
    VectorField.mlieBracket_add_left ((hU 0).mdifferentiableAt (by simp)) ((hU 1).mdifferentiableAt (by simp)),
    Fin.sum_univ_three]

theorem native_mlieBracket_sum_three_right (K : Representative)
    (X : (q : Complement K) → TangentSpace (𝓡 3) q)
    (U : Fin 3 → (q : Complement K) → TangentSpace (𝓡 3) q) (p : Complement K)
    (hU : ∀ i, ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, U i q⟩ : TangentBundle (𝓡 3) (Complement K))) p) :
    VectorField.mlieBracket (𝓡 3) X (fun q => ∑ i : Fin 3, U i q) p =
      ∑ i : Fin 3, VectorField.mlieBracket (𝓡 3) X (U i) p := by
  rw [VectorField.mlieBracket_swap_apply, native_mlieBracket_sum_three_left K U X p hU]
  simp only [VectorField.mlieBracket_swap_apply (V := fun q => X q), Finset.sum_neg_distrib]

/-- Bracketing an actual native field with a genuine coordinate direction differentiates its coefficients with a minus sign. -/
theorem nativeCoordinateBracket_with_coordinate (K : Representative) (z₀ : Circle)
    (X : (q : Complement K) → TangentSpace (𝓡 3) q) (p : Complement K)
    (hX : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) (Complement K))) p) (l m : Fin 3) :
    nativeCoordinateCovector K z₀ p m
      (VectorField.mlieBracket (𝓡 3) X (fun q => complementCoordinateFrame K z₀ q (Pi.single l 1)) p) =
      -mvfderiv (𝓡 3) (fun q => nativeCoordinateCovector K z₀ q m (X q)) p
        (complementCoordinateFrame K z₀ p (Pi.single l 1)) := by
  let a (i : Fin 3) (q : Complement K) := nativeCoordinateCovector K z₀ q i (X q)
  let E (i : Fin 3) (q : Complement K) := complementCoordinateFrame K z₀ q (Pi.single i 1)
  let U (i : Fin 3) (q : Complement K) := a i q • E i q
  have ha (i : Fin 3) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (a i) p := nativeFieldCoordinate_contMDiffAt K z₀ X p hX i
  have hE (i : Fin 3) : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, E i q⟩ : TangentBundle (𝓡 3) (Complement K))) p := complementCoordinateFrame_contMDiff K z₀ (Pi.single i 1) p
  have hU (i : Fin 3) : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, U i q⟩ : TangentBundle (𝓡 3) (Complement K))) p := (ha i).smul_section (hE i)
  have he : (fun q => ∑ i : Fin 3, U i q) = X := by
    funext q
    exact nativeCoordinateFrame_expansion K z₀ q (X q)
  have hb : VectorField.mlieBracket (𝓡 3) X (E l) p =
      ∑ i : Fin 3, -mvfderiv (𝓡 3) (a i) p (E l p) • E i p := by
    rw [← he, native_mlieBracket_sum_three_left K U (E l) p hU]
    apply Finset.sum_congr rfl
    intro i _
    have h := VectorField.mlieBracket_smul_left (V := E i) (W := E l)
      ((ha i).mdifferentiableAt (by simp)) ((hE i).mdifferentiableAt (by simp))
    have hz : VectorField.mlieBracket (𝓡 3) (E i) (E l) p = 0 := complementCoordinateFrame_mlieBracket K z₀ _ _ p
    rw [hz, smul_zero, add_zero] at h
    exact h
  have h := congrArg (nativeCoordinateCovector K z₀ p m) hb
  have hEcoord (i : Fin 3) : nativeCoordinateCovector K z₀ p m (E i p) = if m = i then 1 else 0 :=
    nativeCoordinateCovector_coordinateFrame K z₀ p m i
  simp only [map_sum, map_smul, hEcoord, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  exact h

/-- Exact coordinate formula for the genuine native Lie bracket of locally smooth fields. -/
theorem nativeCoordinateBracket_formula (K : Representative) (z₀ : Circle)
    (X Y : (q : Complement K) → TangentSpace (𝓡 3) q) (p : Complement K)
    (hX : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) (Complement K))) p)
    (hY : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle (𝓡 3) (Complement K))) p) (m : Fin 3) :
    nativeCoordinateCovector K z₀ p m (VectorField.mlieBracket (𝓡 3) X Y p) =
      ∑ i : Fin 3,
        (nativeCoordinateCovector K z₀ p i (X p) *
          mvfderiv (𝓡 3) (fun q => nativeCoordinateCovector K z₀ q m (Y q)) p
            (complementCoordinateFrame K z₀ p (Pi.single i 1)) -
        nativeCoordinateCovector K z₀ p i (Y p) *
          mvfderiv (𝓡 3) (fun q => nativeCoordinateCovector K z₀ q m (X q)) p
            (complementCoordinateFrame K z₀ p (Pi.single i 1))) := by
  let a (i : Fin 3) (q : Complement K) := nativeCoordinateCovector K z₀ q i (Y q)
  let E (i : Fin 3) (q : Complement K) := complementCoordinateFrame K z₀ q (Pi.single i 1)
  let U (i : Fin 3) (q : Complement K) := a i q • E i q
  have ha (i : Fin 3) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (a i) p := nativeFieldCoordinate_contMDiffAt K z₀ Y p hY i
  have hE (i : Fin 3) : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, E i q⟩ : TangentBundle (𝓡 3) (Complement K))) p := complementCoordinateFrame_contMDiff K z₀ (Pi.single i 1) p
  have hU (i : Fin 3) : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, U i q⟩ : TangentBundle (𝓡 3) (Complement K))) p := (ha i).smul_section (hE i)
  have he : (fun q => ∑ i : Fin 3, U i q) = Y := by
    funext q
    exact nativeCoordinateFrame_expansion K z₀ q (Y q)
  have hb : VectorField.mlieBracket (𝓡 3) X Y p = ∑ i : Fin 3,
      (mvfderiv (𝓡 3) (a i) p (X p) • E i p + a i p • VectorField.mlieBracket (𝓡 3) X (E i) p) := by
    conv_lhs => arg 3; rw [← he]
    rw [native_mlieBracket_sum_three_right K X U p hU]
    apply Finset.sum_congr rfl
    intro i _
    exact VectorField.mlieBracket_smul_right (V := X) (W := E i)
      ((ha i).mdifferentiableAt (by simp)) ((hE i).mdifferentiableAt (by simp))
  have h := congrArg (nativeCoordinateCovector K z₀ p m) hb
  have hEcoord (i : Fin 3) : nativeCoordinateCovector K z₀ p m (E i p) = if m = i then 1 else 0 :=
    nativeCoordinateCovector_coordinateFrame K z₀ p m i
  have hbr (i : Fin 3) : nativeCoordinateCovector K z₀ p m (VectorField.mlieBracket (𝓡 3) X (E i) p) =
      -mvfderiv (𝓡 3) (fun q => nativeCoordinateCovector K z₀ q m (X q)) p (E i p) :=
    nativeCoordinateBracket_with_coordinate K z₀ X p hX i m
  simp only [map_sum, map_add, map_smul, hEcoord, hbr, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_neg,
    Finset.sum_neg_distrib] at h
  have hv := congrArg (mvfderiv (𝓡 3) (a m) p) (nativeCoordinateFrame_expansion K z₀ p (X p))
  simp only [map_sum, map_smul, smul_eq_mul] at hv
  rw [← hv] at h
  simpa only [Finset.sum_sub_distrib, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib] using h

end KnotHolonomy.Dots.Development.SphereIntegration
