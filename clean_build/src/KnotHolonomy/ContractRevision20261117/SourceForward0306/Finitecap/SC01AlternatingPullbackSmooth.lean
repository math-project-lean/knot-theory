import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeCarrier
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function ContinuousMultilinearMap ContinuousAlternatingMap
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem finiteDimensional_cml [FiniteDimensional ℝ E] (k : ℕ) :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℂ) := by
  classical
  let B := Module.finBasis ℝ E
  let Ev : (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℂ) →ₗ[ℝ]
      ((Fin k → Fin (Module.finrank ℝ E)) → ℂ) :=
    { toFun := fun a i => a (fun j => B (i j))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective Ev
  intro a b hab
  ext v
  have h (i : Fin k) : v i =
      ∑ j : Fin (Module.finrank ℝ E), (B.repr (v i) j) • B j := (B.sum_repr (v i)).symm
  unfold Ev at hab
  change (fun i : Fin k → Fin (Module.finrank ℝ E) => a (fun j => B (i j))) = (fun i => b (fun j => B (i j))) at hab
  calc
    a v = a (fun i => ∑ j ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
        (B.repr (v i) j) • B j) := congrArg a (funext h)
    _ = b (fun i => ∑ j ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
        (B.repr (v i) j) • B j) := by
      rw [a.map_sum_finset, b.map_sum_finset]
      apply Finset.sum_congr rfl
      intro j _
      rw [a.map_smul_univ, b.map_smul_univ, congrFun hab j]
    _ = b v := (congrArg b (funext h)).symm

theorem contDiffOn_alternatingPullback [FiniteDimensional ℝ E] {k : ℕ} {s : Set X}
    {a : X → F [⋀^Fin k]→L[ℝ] ℂ} {l : X → E →L[ℝ] F}
    (ha : ContDiffOn ℝ ∞ a s) (hl : ContDiffOn ℝ ∞ l s) :
    ContDiffOn ℝ ∞ (fun x => (a x).compContinuousLinearMap (l x)) s := by
  letI := finiteDimensional_cml (E := E) k
  let J := toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E) (F := ℂ) (ι := Fin k)
  let J' := toContinuousMultilinearMapLI (𝕜 := ℝ) (E := F) (F := ℂ) (ι := Fin k)
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective J.toLinearMap (LinearMap.ker_eq_bot.mpr J.injective)
  let K := LinearMap.toContinuousLinearMap r
  let Rep : (E →L[ℝ] F) →L[ℝ] (Fin k → E →L[ℝ] F) :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ (E →L[ℝ] F))
  have hf : ContDiff ℝ ∞ (fun p : (Fin k → E →L[ℝ] F) ×
      ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℂ => p.2.compContinuousLinearMap p.1) :=
    (ContinuousMultilinearMap.analyticOnNhd_uncurry_compContinuousLinearMap (t := univ)).contDiff
  have hA := J'.toContinuousLinearMap.contDiff.comp_contDiffOn ha
  have hL := Rep.contDiff.comp_contDiffOn hl
  have hS := K.contDiff.comp_contDiffOn (hf.comp_contDiffOn (hL.prodMk hA))
  apply hS.congr
  intro x hx
  have h := LinearMap.congr_fun hr ((a x).compContinuousLinearMap (l x))
  exact h.symm

#print axioms contDiffOn_alternatingPullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
