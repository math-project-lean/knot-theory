import GeometryCovariantEnergy
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Function
open scoped Topology BigOperators ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
namespace P038.TensorCoordinates
universe u
variable {D q r : ℕ} {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem basis_expansion (T : NativeOrdered D q W) (w : Fin q → NativeE D) :
    T w = ∑ a : Fin q → Fin D,
      (∏ j, (EuclideanSpace.basisFun (Fin D) ℝ).repr (w j) (a j)) •
        T (fun j => EuclideanSpace.basisFun (Fin D) ℝ (a j)) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin D) ℝ).toBasis
  calc
    _ = T (fun j => ∑ k : Fin D, b.repr (w j) k • b k) :=
      congrArg (fun v : Fin q → NativeE D => T v) (funext (fun j => (b.sum_repr (w j)).symm))
    _ = _ := by
      rw [T.map_sum]
      apply Finset.sum_congr rfl
      intro a ha
      exact T.map_smul_univ _ _

/-- All literal fixed-coordinate tensor coefficients in the same colour frame. -/
def extract (c : W ≃L[ℝ] NativeE 3) :
    NativeOrdered D q W →L[ℝ] (Fin q → Fin D) → NativeE 3 :=
  ContinuousLinearMap.pi (fun a => c.toContinuousLinearMap.comp
    (orderedEvaluation (fun j => EuclideanSpace.basisFun (Fin D) ℝ (a j))))

@[simp] theorem extract_apply (c : W ≃L[ℝ] NativeE 3) (T : NativeOrdered D q W)
    (a : Fin q → Fin D) :
    extract c T a = c (T (fun j => EuclideanSpace.basisFun (Fin D) ℝ (a j))) := rfl

theorem extract_injective (c : W ≃L[ℝ] NativeE 3) : Function.Injective (extract (D:=D) (q:=q) c) := by
  intro T U h
  have hbase (a : Fin q → Fin D) :
      T (fun j => EuclideanSpace.basisFun (Fin D) ℝ (a j)) =
        U (fun j => EuclideanSpace.basisFun (Fin D) ℝ (a j)) :=
    c.injective (congrFun h a)
  ext w
  rw [basis_expansion T w,basis_expansion U w]
  simp only [hbase]

def tensorFinite (c : W ≃L[ℝ] NativeE 3) : FiniteDimensional ℝ (NativeOrdered D q W) :=
  FiniteDimensional.of_injective (extract (D:=D) (q:=q) c).toLinearMap (extract_injective c)

/-- A fixed coefficient isomorphism changes the literal finite tensor energy
by two positive constants, independent of the tensor or chart point. -/
theorem fixed_two_sided (c : W ≃L[ℝ] NativeE 3)
    (L : NativeOrdered D q W ≃L[ℝ] NativeE r) :
    ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ T : NativeOrdered D q W,
      ‖L T‖^2 ≤ F * ∑ a : Fin q → Fin D, ‖extract c T a‖^2 ∧
      (∑ a : Fin q → Fin D, ‖extract c T a‖^2) ≤ G * ‖L T‖^2 := by
  classical
  letI : FiniteDimensional ℝ (NativeOrdered D q W) := tensorFinite c
  obtain ⟨K,hK,hanti⟩ := (extract (D:=D) (q:=q) c).toLinearMap.injective_iff_antilipschitz.mp
    (extract_injective c)
  let F : ℝ := 1 + (‖L.toContinuousLinearMap‖ * (K:ℝ))^2
  let G : ℝ := 1 + (Fintype.card (Fin q → Fin D) : ℝ) *
    (‖extract (D:=D) (q:=q) c‖ * ‖L.symm.toContinuousLinearMap‖)^2
  refine ⟨F,G,by dsimp [F]; positivity,by dsimp [G]; positivity,?_⟩
  intro T
  let E := ∑ a : Fin q → Fin D, ‖extract c T a‖^2
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hextract : ‖extract c T‖ ≤ Real.sqrt E := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg E)).2
    intro a
    apply (Real.le_sqrt (norm_nonneg _) hE).2
    exact Finset.single_le_sum (f := fun b : Fin q → Fin D => ‖extract c T b‖^2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  have hnorm : ‖T‖ ≤ (K:ℝ) * ‖extract c T‖ := by
    have h := hanti.le_mul_dist T 0
    change dist T 0 ≤ (K:ℝ) * dist (extract c T) (extract c 0) at h
    simpa only [map_zero,dist_zero_right] using h
  have hnormL : ‖L T‖ ≤ (‖L.toContinuousLinearMap‖*(K:ℝ)) * Real.sqrt E := by
    calc
      _ ≤ ‖L.toContinuousLinearMap‖ * ‖T‖ := L.toContinuousLinearMap.le_opNorm T
      _ ≤ ‖L.toContinuousLinearMap‖ * ((K:ℝ)*Real.sqrt E) :=
        mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul_of_nonneg_left hextract K.property)) (norm_nonneg L.toContinuousLinearMap)
      _ = _ := (mul_assoc _ _ _).symm
  constructor
  · calc
      _ ≤ ((‖L.toContinuousLinearMap‖*(K:ℝ))*Real.sqrt E)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnormL 2
      _ = (‖L.toContinuousLinearMap‖*(K:ℝ))^2 * E := by rw [mul_pow,Real.sq_sqrt hE]
      _ ≤ F * E := by apply mul_le_mul_of_nonneg_right _ hE; dsimp [F]; linarith
  · have hslot (a : Fin q → Fin D) :
        ‖extract c T a‖ ≤ (‖extract (D:=D) (q:=q) c‖ * ‖L.symm.toContinuousLinearMap‖) * ‖L T‖ := by
      calc
        _ ≤ ‖extract c T‖ := norm_le_pi_norm _ a
        _ ≤ ‖extract (D:=D) (q:=q) c‖ * ‖T‖ := (extract c).le_opNorm T
        _ = ‖extract (D:=D) (q:=q) c‖ * ‖L.symm (L T)‖ := by rw [L.symm_apply_apply]
        _ ≤ ‖extract (D:=D) (q:=q) c‖ * (‖L.symm.toContinuousLinearMap‖ * ‖L T‖) :=
          mul_le_mul_of_nonneg_left (L.symm.toContinuousLinearMap.le_opNorm _) (norm_nonneg (extract (D:=D) (q:=q) c))
        _ = _ := (mul_assoc _ _ _).symm
    calc
      _ ≤ ∑ _ : Fin q → Fin D,
          ((‖extract (D:=D) (q:=q) c‖ * ‖L.symm.toContinuousLinearMap‖) * ‖L T‖)^2 :=
        Finset.sum_le_sum (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hslot a) 2)
      _ = (Fintype.card (Fin q → Fin D) : ℝ) *
          (‖extract (D:=D) (q:=q) c‖ * ‖L.symm.toContinuousLinearMap‖)^2 * ‖L T‖^2 := by
        simp [mul_pow,mul_assoc]
      _ ≤ G * ‖L T‖^2 := by apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); dsimp [G]; linarith

end P038.TensorCoordinates
