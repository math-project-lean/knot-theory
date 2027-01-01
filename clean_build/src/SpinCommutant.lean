import PhysicalASDSymbol

noncomputable section

open scoped Matrix Kronecker

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

theorem readCol_ext {v w : Fibre} (h : ∀ j, readCol j v = readCol j w) : v = w := by
  apply stack.symm.injective
  funext j
  exact h j

private theorem injectCol_colour (j : Fin 4) (K : ColOp) (v : RGB) :
    injectCol j (K v) = spread K (injectCol j v) := by
  apply readCol_ext
  intro i
  by_cases hij : i = j <;> simp [readCol_inject, readCol_spread, hij]

private def colourUnit (b : Fin 3) : ColOp :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single b (1 : ℝ))

private theorem colourUnit_apply (b : Fin 3) (v : RGB) :
    colourUnit b v = v 0 • EuclideanSpace.single b (1 : ℝ) := rfl

theorem spin_of_commutes (L : FlatOp)
    (h : ∀ K : ColOp, ∀ v : Fibre, L (spread K v) = spread K (L v)) : IsSpin L := by
  have hBlock (i j : Fin 4) (K : ColOp) (v : RGB) :
      block L i j (K v) = K (block L i j v) := by
    change readCol i (L (injectCol j (K v))) = K (readCol i (L (injectCol j v)))
    rw [injectCol_colour, h K, readCol_spread]
  have hBasis (i j : Fin 4) (b : Fin 3) :
      block L i j (EuclideanSpace.single b (1 : ℝ)) =
        (block L i j (EuclideanSpace.single 0 (1 : ℝ))) 0 •
          EuclideanSpace.single b (1 : ℝ) := by
    have hSingle : colourUnit b (EuclideanSpace.single 0 (1 : ℝ)) =
        EuclideanSpace.single b (1 : ℝ) := by
      simp [colourUnit_apply, EuclideanSpace.single_apply]
    have he := hBlock i j (colourUnit b) (EuclideanSpace.single 0 (1 : ℝ))
    rw [hSingle, colourUnit_apply] at he
    exact he
  let P : Spin := Matrix.of (fun i j => (block L i j (EuclideanSpace.single 0 (1 : ℝ))) 0)
  refine ⟨P, Matrix.ext ?_⟩
  rintro ⟨i, a⟩ ⟨j, b⟩
  rw [fibreMatrix_block, Matrix.kronecker_apply]
  change (block L i j (EuclideanSpace.single b (1 : ℝ))) a =
    (block L i j (EuclideanSpace.single 0 (1 : ℝ))) 0 * (1 : Hue) a b
  rw [hBasis, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply, Matrix.one_apply]

#print axioms Knot036.Chart.readCol_ext
#print axioms Knot036.Chart.spin_of_commutes

end Knot036.Chart
