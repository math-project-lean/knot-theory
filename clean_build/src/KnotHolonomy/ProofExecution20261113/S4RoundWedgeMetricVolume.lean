import KnotHolonomy.ProofExecution20261113.S4OrientedRoundBasis
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolume
import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Hom

noncomputable section

open Manifold Module
open KnotHolonomy.ProofExecution20261113
open scoped Manifold

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4RoundWedgeMetricVolume

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B208:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f12d304ef3b5_B208_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B208" then
    IO.FS.withFile "B208_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev S4 := S4StereographicMetric.S4
private abbrev E5 := S4StereographicMetric.E5
private abbrev Tangent (p : S4) := TangentSpace (𝓡 4) p
private abbrev tangentDim (p : S4) := Module.finrank ℝ (Tangent p)
private abbrev TopExterior (p : S4) := (⋀[ℝ]^(tangentDim p) (Tangent p))

private def tangentAmbient (p : S4) : Tangent p →ₗ[ℝ] E5 :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E5)).toLinearMap.comp
    (mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) p).toLinearMap

def roundTangentBilinForm :
  ∀ p : S4StereographicMetric.S4,
    LinearMap.BilinForm ℝ (TangentSpace (𝓡 4) p) :=
  fun p => LinearMap.BilinForm.comp (innerₗ E5) (tangentAmbient p) (tangentAmbient p)

private theorem roundTangentBilinForm_apply (p : S4) (v w : Tangent p) :
    roundTangentBilinForm p v w = S4StereographicMetric.roundInner p v w :=
  rfl

private theorem roundTangentBilinForm_basis_coordinate (p : S4)
    (b : Basis (Fin 4) ℝ (Tangent p))
    (hb : ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (v : Tangent p) (i : Fin 4) :
    roundTangentBilinForm p v (b i) = b.repr v i := by
  calc
    roundTangentBilinForm p v (b i) =
        ∑ j : Fin 4, b.repr v j • roundTangentBilinForm p (b j) (b i) := by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    _ = b.repr v i := by
      simp only [roundTangentBilinForm_apply, hb]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · simp

private theorem roundTangentBilinForm_bijective (p : S4) :
    Function.Bijective (roundTangentBilinForm p) := by
  obtain ⟨b, _, hb⟩ := S4OrientedRoundBasis.oriented_round_orthonormal_basis_exists p
  let : Module.Finite ℝ (Tangent p) := Module.Finite.of_basis b
  have hinj : Function.Injective (roundTangentBilinForm p) := by
    intro v w hvw
    apply b.repr.injective
    ext i
    calc
      b.repr v i = roundTangentBilinForm p v (b i) :=
        (roundTangentBilinForm_basis_coordinate p b hb v i).symm
      _ = roundTangentBilinForm p w (b i) := LinearMap.congr_fun hvw (b i)
      _ = b.repr w i := roundTangentBilinForm_basis_coordinate p b hb w i
  have hdim : Module.finrank ℝ (Tangent p) = Module.finrank ℝ (Module.Dual ℝ (Tangent p)) :=
    Subspace.dual_finrank_eq.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩

run_cmd recordBoundary "BILINEAR_FORM_END"

private theorem tangentDim_eq_four (p : S4) : tangentDim p = 4 := by
  obtain ⟨b, _, _⟩ := S4OrientedRoundBasis.oriented_round_orthonormal_basis_exists p
  simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b

private def outwardTopExteriorLinear (p : S4) : TopExterior p →ₗ[ℝ] ℝ :=
  exteriorPower.alternatingMapLinearEquiv
    ((S4OutwardRoundVolume.outwardRoundVolume p).toAlternatingMap.domDomCongr
      (finCongr (tangentDim_eq_four p)).symm)

private theorem outwardTopExteriorLinear_ιMulti (p : S4)
    (v : Fin (tangentDim p) → Tangent p) (hn : tangentDim p = 4) :
    outwardTopExteriorLinear p (exteriorPower.ιMulti ℝ (tangentDim p) v) =
      S4OutwardRoundVolume.outwardRoundVolume p (v ∘ (finCongr hn).symm) := by
  rw [outwardTopExteriorLinear, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private theorem outwardTopExteriorLinear_bijective (p : S4) :
    Function.Bijective (outwardTopExteriorLinear p) := by
  obtain ⟨b, ho, hb⟩ := S4OrientedRoundBasis.oriented_round_orthonormal_basis_exists p
  let : Module.Finite ℝ (Tangent p) := Module.Finite.of_basis b
  let e := finCongr (tangentDim_eq_four p)
  let w := exteriorPower.ιMulti ℝ (tangentDim p) (fun i => b (e i))
  have hbVolume : S4OutwardRoundVolume.outwardRoundVolume p b = 1 := by
    change (S4OutwardRoundVolume.outwardRoundVolume p).toAlternatingMap b = 1
    rw [(S4OutwardRoundVolume.outwardRoundVolume_exact p).2 b ho hb, b.det_self]
  have hw : outwardTopExteriorLinear p w = 1 := by
    change outwardTopExteriorLinear p (exteriorPower.ιMulti ℝ (tangentDim p) (fun i => b (e i))) = 1
    rw [outwardTopExteriorLinear_ιMulti p _ (tangentDim_eq_four p)]
    have heval : (fun i => b (e i)) ∘ e.symm = ⇑b := by
      funext i
      exact congrArg (fun j => b j) (e.apply_symm_apply i)
    exact (congrArg (S4OutwardRoundVolume.outwardRoundVolume p) heval).trans hbVolume
  have hsurj : Function.Surjective (outwardTopExteriorLinear p) := by
    intro x
    refine ⟨x • w, ?_⟩
    rw [map_smul, hw, smul_eq_mul, mul_one]
  have hdim : Module.finrank ℝ (TopExterior p) = Module.finrank ℝ ℝ := by
    rw [exteriorPower.finrank_eq, Nat.choose_self, Module.finrank_self]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj, hsurj⟩

def outwardTopExteriorVolume :
  ∀ p : S4StereographicMetric.S4,
    (⋀[ℝ]^(Module.finrank ℝ (TangentSpace (𝓡 4) p)) (TangentSpace (𝓡 4) p)) ≃ₗ[ℝ] ℝ :=
  fun p => LinearEquiv.ofBijective (outwardTopExteriorLinear p) (outwardTopExteriorLinear_bijective p)

run_cmd recordBoundary "OUTWARD_TOP_VOLUME_END"

theorem roundWedgeMetricVolume_exact :
  ∀ p : S4StereographicMetric.S4,
    (∀ u v : TangentSpace (𝓡 4) p,
      roundTangentBilinForm p u v = S4StereographicMetric.roundInner p u v) ∧
    Function.Bijective (roundTangentBilinForm p) ∧
    ∀ (v : Fin (Module.finrank ℝ (TangentSpace (𝓡 4) p)) → TangentSpace (𝓡 4) p)
      (hn : Module.finrank ℝ (TangentSpace (𝓡 4) p) = 4),
      outwardTopExteriorVolume p
        (exteriorPower.ιMulti ℝ (Module.finrank ℝ (TangentSpace (𝓡 4) p)) v) =
        S4OutwardRoundVolume.outwardRoundVolume p (v ∘ (finCongr hn).symm) := by
  intro p
  refine ⟨roundTangentBilinForm_apply p, roundTangentBilinForm_bijective p, ?_⟩
  intro v hn
  exact outwardTopExteriorLinear_ιMulti p v hn

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4RoundWedgeMetricVolume
