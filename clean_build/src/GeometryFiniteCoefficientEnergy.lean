import GeometryTensorJetEnergy
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set Function
open scoped Topology BigOperators ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeEuclideanL2
namespace P038.FiniteCoefficientEnergy
universe u v
variable {D r : ℕ} {ι : Type v} [Fintype ι]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A fixed coefficient isomorphism changes the literal finite tensor energy
by two positive constants, independent of the tensor or chart point. -/
theorem fixed_two_sided (B : E →L[ℝ] (ι → NativeE 3))
    (hinj : Function.Injective B) (L : E ≃L[ℝ] NativeE r) :
    ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ T : E,
      ‖L T‖^2 ≤ F * ∑ a : ι, ‖B T a‖^2 ∧
      (∑ a : ι, ‖B T a‖^2) ≤ G * ‖L T‖^2 := by
  classical
  letI : FiniteDimensional ℝ (E) := FiniteDimensional.of_injective B.toLinearMap hinj
  obtain ⟨K,hK,hanti⟩ := (B).toLinearMap.injective_iff_antilipschitz.mp
    hinj
  let F : ℝ := 1 + (‖L.toContinuousLinearMap‖ * (K:ℝ))^2
  let G : ℝ := 1 + (Fintype.card (ι) : ℝ) *
    (‖B‖ * ‖L.symm.toContinuousLinearMap‖)^2
  refine ⟨F,G,by dsimp [F]; positivity,by dsimp [G]; positivity,?_⟩
  intro T
  let E := ∑ a : ι, ‖B T a‖^2
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hextract : ‖B T‖ ≤ Real.sqrt E := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg E)).2
    intro a
    apply (Real.le_sqrt (norm_nonneg _) hE).2
    exact Finset.single_le_sum (f := fun b : ι => ‖B T b‖^2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  have hnorm : ‖T‖ ≤ (K:ℝ) * ‖B T‖ := by
    have h := hanti.le_mul_dist T 0
    change dist T 0 ≤ (K:ℝ) * dist (B T) (B 0) at h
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
  · have hslot (a : ι) :
        ‖B T a‖ ≤ (‖B‖ * ‖L.symm.toContinuousLinearMap‖) * ‖L T‖ := by
      calc
        _ ≤ ‖B T‖ := norm_le_pi_norm _ a
        _ ≤ ‖B‖ * ‖T‖ := (B).le_opNorm T
        _ = ‖B‖ * ‖L.symm (L T)‖ := by rw [L.symm_apply_apply]
        _ ≤ ‖B‖ * (‖L.symm.toContinuousLinearMap‖ * ‖L T‖) :=
          mul_le_mul_of_nonneg_left (L.symm.toContinuousLinearMap.le_opNorm _) (norm_nonneg (B))
        _ = _ := (mul_assoc _ _ _).symm
    calc
      _ ≤ ∑ _ : ι,
          ((‖B‖ * ‖L.symm.toContinuousLinearMap‖) * ‖L T‖)^2 :=
        Finset.sum_le_sum (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hslot a) 2)
      _ = (Fintype.card (ι) : ℝ) *
          (‖B‖ * ‖L.symm.toContinuousLinearMap‖)^2 * ‖L T‖^2 := by
        simp [mul_pow,mul_assoc]
      _ ≤ G * ‖L T‖^2 := by apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); dsimp [G]; linarith


/-- The same ordinary jets in every tensor coefficient. -/
def coefficientEnergy (B : E →L[ℝ] (ι → NativeE 3)) (m : ℕ)
    (f : NativeE D → E) (x : NativeE D) : ℝ :=
  ∑ a : JetIndex D m, ∑ b : ι,
    ‖iteratedFDeriv ℝ a.1.val (fun y => B (f y) b) x
      (reverseBasisTuple D a.1.val a.2)‖^2

theorem coefficient_derivative (B : E →L[ℝ] (ι → NativeE 3))
    (f : NativeE D → E) (x : NativeE D)
    (hf : ContDiffAt ℝ ∞ f x) (n : ℕ) (w : Fin n → NativeE D) (b : ι) :
    iteratedFDeriv ℝ n (fun y => B (f y) b) x w =
      B (iteratedFDeriv ℝ n f x w) b := by
  let L := (ContinuousLinearMap.proj b).comp (B)
  have h := L.iteratedFDeriv_comp_left hf (show (n:ℕ∞) ≤ ∞ by simp)
  exact congrArg (fun T => T w) h

theorem fixed_jet_two_sided (B : E →L[ℝ] (ι → NativeE 3))
    (hinj : Function.Injective B) (L : E ≃L[ℝ] NativeE r) :
    ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ (m : ℕ) (f : NativeE D → E)
      (x : NativeE D), ContDiffAt ℝ ∞ f x →
      P038.FlatJetEnergy.energy D r m (L ∘ f) x ≤ F * coefficientEnergy B m f x ∧
      coefficientEnergy B m f x ≤ G * P038.FlatJetEnergy.energy D r m (L ∘ f) x := by
  classical
  obtain ⟨F,G,hF,hG,hbound⟩ := fixed_two_sided B hinj L
  refine ⟨F,G,hF,hG,?_⟩
  intro m f x hf
  have hL (a : JetIndex D m) :
      iteratedFDeriv ℝ a.1.val (L ∘ f) x (reverseBasisTuple D a.1.val a.2) =
        L (iteratedFDeriv ℝ a.1.val f x (reverseBasisTuple D a.1.val a.2)) :=
    congrArg (fun T => T (reverseBasisTuple D a.1.val a.2)) L.iteratedFDeriv_comp_left
  simp only [P038.FlatJetEnergy.energy,coefficientEnergy,hL,
    coefficient_derivative B f x hf,Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro a ha
    simpa only [Finset.mul_sum] using
      (hbound (iteratedFDeriv ℝ a.1.val f x (reverseBasisTuple D a.1.val a.2))).1
  · apply Finset.sum_le_sum
    intro a ha
    exact (hbound _).2

end P038.FiniteCoefficientEnergy
