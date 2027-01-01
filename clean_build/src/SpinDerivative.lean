import PhysicalBlocks

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open Filter Topology
open scoped Matrix Kronecker

namespace Knot036.Chart

def fibre_entry (i j : Row) : FlatOp →L[ℝ] ℝ :=
  (EuclideanSpace.proj (pack i)).comp
    (ContinuousLinearMap.apply ℝ Fibre (EuclideanSpace.single (pack j) 1))

def colour_entry (i j : Fin 3) : ColOp →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ RGB (EuclideanSpace.single j 1))

theorem fibre_entry_apply (i j : Row) (L : FlatOp) :
    fibre_entry i j L = fibreMatrix L i j := rfl

theorem colour_entry_apply (i j : Fin 3) (L : ColOp) :
    colour_entry i j L = colourMatrix L i j := rfl

theorem fibre_deriv (F : Plane → FlatOp) (z v : Plane) (h : DifferentiableAt ℝ F z) (i j : Row) :
    fibreMatrix (fderiv ℝ F z v) i j = fderiv ℝ (fun y => fibreMatrix (F y) i j) z v := by
  have hd := ((fibre_entry i j).hasFDerivAt.comp z h.hasFDerivAt).fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, fibre_entry_apply] using
    (congrArg (fun D : Plane →L[ℝ] ℝ => D v) hd).symm

theorem colour_deriv (F : Plane → ColOp) (z v : Plane) (h : DifferentiableAt ℝ F z)
    (i j : Fin 3) :
    colourMatrix (fderiv ℝ F z v) i j = fderiv ℝ (fun y => colourMatrix (F y) i j) z v := by
  have hd := ((colour_entry i j).hasFDerivAt.comp z h.hasFDerivAt).fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, colour_entry_apply] using
    (congrArg (fun D : Plane →L[ℝ] ℝ => D v) hd).symm

private theorem spin_entries (L : FlatOp) :
    IsSpin L ↔ ∀ (i j : Fin 4) (a b : Fin 3),
      fibreMatrix L (i, a) (j, b) = if a = b then fibreMatrix L (i, 0) (j, 0) else 0 := by
  constructor
  · rintro ⟨σ, hσ⟩ i j a b
    by_cases hab : a = b
    · subst b
      simp [hσ, Matrix.kronecker_apply, Matrix.one_apply]
    · simp [hσ, Matrix.kronecker_apply, Matrix.one_apply, hab]
  · intro h
    let σ : Spin := Matrix.of (fun i j => fibreMatrix L (i, 0) (j, 0))
    refine ⟨σ, Matrix.ext ?_⟩
    rintro ⟨i, a⟩ ⟨j, b⟩
    rw [h i j a b, Matrix.kronecker_apply, Matrix.one_apply]
    by_cases hab : a = b <;> simp [σ, hab]

theorem IsSpin.deriv (F : Plane → FlatOp) (z v : Plane) (h : DifferentiableAt ℝ F z)
    (hs : ∀ᶠ y in 𝓝 z, IsSpin (F y)) :
    IsSpin (fderiv ℝ F z v) := by
  apply (spin_entries _).mpr
  intro i j a b
  by_cases hab : a = b
  · have hEq : (fun y => fibreMatrix (F y) (i, a) (j, b)) =ᶠ[𝓝 z]
        (fun y => fibreMatrix (F y) (i, 0) (j, 0)) :=
      hs.mono fun y hy => by simpa only [if_pos hab] using (spin_entries _).mp hy i j a b
    rw [if_pos hab, fibre_deriv F z v h (i, a) (j, b), fibre_deriv F z v h (i, 0) (j, 0)]
    exact congrArg (fun D : Plane →L[ℝ] ℝ => D v) hEq.fderiv_eq
  · have hEq : (fun y => fibreMatrix (F y) (i, a) (j, b)) =ᶠ[𝓝 z]
        (fun _ : Plane => (0 : ℝ)) :=
      hs.mono fun y hy => by simpa only [if_neg hab] using (spin_entries _).mp hy i j a b
    rw [if_neg hab, fibre_deriv F z v h (i, a) (j, b), hEq.fderiv_eq (𝕜 := ℝ)]
    simp

#print axioms fibre_entry
#print axioms colour_entry
#print axioms fibre_entry_apply
#print axioms colour_entry_apply
#print axioms fibre_deriv
#print axioms colour_deriv
#print axioms IsSpin.deriv

end Knot036.Chart
