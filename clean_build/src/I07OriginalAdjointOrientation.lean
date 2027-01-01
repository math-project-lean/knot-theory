import I07OriginalAdjointAlgebra

/-! The original three-dimensional metric-Lie orientation, expressed as
one half of the actual trace-metric commutator pairing. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalAdjointOrientation
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open I07OriginalAdjointAlgebra

theorem colour_finrank : Module.finrank ℝ AdjointModel = 3 := by
  calc
    Module.finrank ℝ AdjointModel = Module.finrank ℝ HilbertSU2 :=
      nativeHilbertEquiv.finrank_eq
    _ = Module.finrank ℝ (ℝ × ℂ) := (WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq
    _ = 3 := by simp [Module.finrank_prod]

def volume (a b c : AdjointModel) : ℝ :=
  let A := nativeHilbertEquiv a
  let B := nativeHilbertEquiv b
  let C := nativeHilbertEquiv c
  A.fst * (B.snd.re * C.snd.im - B.snd.im * C.snd.re) -
    A.snd.re * (B.fst * C.snd.im - B.snd.im * C.fst) +
    A.snd.im * (B.fst * C.snd.re - B.snd.re * C.fst)

theorem hilbert_inner_coordinates (a b : HilbertSU2) :
    inner ℝ a b = a.fst*b.fst+a.snd.re*b.snd.re+a.snd.im*b.snd.im := by
  simp [WithLp.prod_inner_apply]
  ring

theorem bracket_volume (a b c : AdjointModel) :
    inner ℝ (actualModelBracket a b) c = 2 * volume a b c := by
  rw [← nativeHilbertEquiv_inner, actualModelBracket_hilbert, hilbert_inner_coordinates]
  simp [bracketCoordinates, volume, Complex.mul_re, Complex.mul_im]
  ring

def volumeMultilinear : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => AdjointModel) ℝ where
  toMultilinearMap := MultilinearMap.mk'
    (fun v : Fin 3 → AdjointModel => inner ℝ (actualBracketCLM (v 0) (v 1)) (v 2) / 2)
    (by
      intro v i a b
      fin_cases i <;>
        simp [Function.update, inner_add_left, inner_add_right, add_div])
    (by
      intro v i r a
      fin_cases i <;>
        simp [Function.update, inner_smul_left, inner_smul_right, mul_div_assoc])
  cont := by fun_prop

theorem volumeMultilinear_apply (v : Fin 3 → AdjointModel) :
    volumeMultilinear v = volume (v 0) (v 1) (v 2) := by
  change inner ℝ (actualModelBracket (v 0) (v 1)) (v 2) / 2 = _
  rw [bracket_volume]
  ring

def orientation : ContinuousAlternatingMap ℝ AdjointModel ℝ (Fin 3) where
  toContinuousMultilinearMap := volumeMultilinear
  map_eq_zero_of_eq' v i j h hij := by
    change volumeMultilinear v = 0
    rw [volumeMultilinear_apply]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change v 0 = v 1 at h
      rw [h]
      unfold volume
      ring
    · change v 0 = v 2 at h
      rw [h]
      unfold volume
      ring
    · change v 1 = v 0 at h
      rw [h]
      unfold volume
      ring
    · exact (hij rfl).elim
    · change v 1 = v 2 at h
      rw [h]
      unfold volume
      ring
    · change v 2 = v 0 at h
      rw [h]
      unfold volume
      ring
    · change v 2 = v 1 at h
      rw [h]
      unfold volume
      ring
    · exact (hij rfl).elim

theorem orientation_apply (v : Fin 3 → AdjointModel) :
    orientation v = volume (v 0) (v 1) (v 2) := volumeMultilinear_apply v

theorem orientation_bracket (v : Fin 3 → AdjointModel) :
    2 * orientation v = inner ℝ (actualModelBracket (v 0) (v 1)) (v 2) := by
  rw [orientation_apply, bracket_volume]

theorem orientation_nonzero : orientation ≠ 0 := by
  intro h
  have he := congrArg (fun F : ContinuousAlternatingMap ℝ AdjointModel ℝ (Fin 3) =>
    F ![nativeHilbertEquiv.symm (SU2HilbertTrace.diagonal 1),
        nativeHilbertEquiv.symm (root 1), nativeHilbertEquiv.symm (root Complex.I)]) h
  simp [orientation_apply, volume, SU2HilbertTrace.diagonal, root] at he

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalAdjointOrientation

open KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalAdjointOrientation
#print axioms colour_finrank
#print axioms orientation_nonzero
