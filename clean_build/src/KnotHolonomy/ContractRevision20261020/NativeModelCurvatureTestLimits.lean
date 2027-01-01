import KnotHolonomy.ContractRevision20261020.NativeCompactTestConvergence
import KnotHolonomy.ContractRevision20261020.NativeModelCurvatureCyclic

/-! Compact-test limits of the SAME full-cover curvature and its SAME
Bianchi source. The actual Jacobi identity is applied before passage to
the limit, leaving only finite linear tests and genuine L2×L2 pairings. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantWeakSobolev
open NativeCovariantCalculus NativeModelScalarCoordinates NativeCoverCoefficientCurvature
open NativeSmoothBianchi

/-- The actual finite commutator polynomial preserves convergence of
its specified scalar product tests. -/
theorem nativeModelTensorCommutator_compactTestConvergence {n p r t : ℕ}
    (b : Module.Basis (Fin t) ℝ AdjointModel) (U : Set (Model n))
    (fN : ℕ → Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) AdjointModel)
    (hN : ℕ → Model n → ContinuousMultilinearMap ℝ (fun _ : Fin r => Model n) AdjointModel)
    (f : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model n) AdjointModel)
    (h : Model n → ContinuousMultilinearMap ℝ (fun _ : Fin r => Model n) AdjointModel)
    (hproducts : ∀ (index : Fin p → Fin n) (out : Fin t)
        (index' : Fin r → Fin n) (out' : Fin t),
      nativeCompactTestConvergence U
        (fun N z => nativeModelScalarTensorCoefficient b (fN N) index out z*
          nativeModelScalarTensorCoefficient b (hN N) index' out' z)
        (fun z => nativeModelScalarTensorCoefficient b f index out z*
          nativeModelScalarTensorCoefficient b h index' out' z))
    (index : Fin (p+r) → Fin n) (out : Fin t) :
    nativeCompactTestConvergence U
      (fun N => nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator (fN N) (hN N)) index out)
      (nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator f h) index out) := by
  have hsum : nativeCompactTestConvergence U
      (fun N z => ∑ left : Fin t, ∑ right : Fin t, nativeCommutatorConstant b out left right*
        (nativeModelScalarTensorCoefficient b (fN N) (fun i => index (Fin.castAdd r i)) left z*
          nativeModelScalarTensorCoefficient b (hN N) (fun i => index (Fin.natAdd p i)) right z))
      (fun z => ∑ left : Fin t, ∑ right : Fin t, nativeCommutatorConstant b out left right*
        (nativeModelScalarTensorCoefficient b f (fun i => index (Fin.castAdd r i)) left z*
          nativeModelScalarTensorCoefficient b h (fun i => index (Fin.natAdd p i)) right z)) := by
    apply nativeCompactTestConvergence_finsetSum Finset.univ U
    intro left hl
    apply nativeCompactTestConvergence_finsetSum Finset.univ U
    intro right hr
    exact nativeCompactTestConvergence_mul_continuousOn
      (hproducts (fun i => index (Fin.castAdd r i)) left (fun i => index (Fin.natAdd p i)) right)
      (fun _ => nativeCommutatorConstant b out left right) continuousOn_const
  apply nativeCompactTestConvergence_congr hsum
  · intro N z
    simpa only [mul_assoc] using
      (nativeModelTensorCommutator_scalarCoefficient b (fN N) (hN N) index out z).symm
  · intro z
    simpa only [mul_assoc] using (nativeModelTensorCommutator_scalarCoefficient b f h index out z).symm

theorem nativeModelWeakCurvature_compactTestConvergence {t : ℕ}
    (b : Module.Basis (Fin t) ℝ AdjointModel) (U : Set (Model 4))
    (aN : ℕ → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (dN : ℕ → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (da Fref : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hFref : ∀ index out, LocallyL2 U (nativeModelScalarTensorCoefficient b Fref index out))
    (hda : ∀ index out, nativeCompactTestConvergence U
      (fun N => nativeModelScalarTensorCoefficient b (dN N) index out)
      (nativeModelScalarTensorCoefficient b da index out))
    (haa : ∀ index out, nativeCompactTestConvergence U
      (fun N => nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator (aN N) (aN N)) index out)
      (nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a a) index out))
    (index : Fin 2 → Fin 4) (out : Fin t) :
    nativeCompactTestConvergence U
      (fun N => nativeModelScalarTensorCoefficient b (nativeModelWeakCurvature (aN N) (dN N) Fref) index out)
      (nativeModelScalarTensorCoefficient b (nativeModelWeakCurvature a da Fref) index out) := by
  have h := nativeCompactTestConvergence_add
    (nativeCompactTestConvergence_add
      (nativeCompactTestConvergence_const U (nativeModelScalarTensorCoefficient b Fref index out)
        (hFref index out))
      (nativeCompactTestConvergence_sub (hda index out) (hda (index ∘ Equiv.swap (0 : Fin 2) 1) out)))
    (haa index out)
  exact nativeCompactTestConvergence_congr h
    (fun N z => (nativeModelWeakCurvature_scalarCoefficient b (aN N) (dN N) Fref index out z).symm)
    (fun z => (nativeModelWeakCurvature_scalarCoefficient b a da Fref index out z).symm)

/-- An explicitly written scalar version of actual cyclic Jacobi. -/
private theorem nativeModelLower_cyclic_expansion {t : ℕ}
    (b : Module.Basis (Fin t) ℝ AdjointModel) (B : CoverCoefficients)
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (da Fref : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (i j k : Fin 4) (out : Fin t) (z : Model 4) :
    let F := nativeModelWeakCurvature a da Fref
    let c := fun direction v w => ∑ input : Fin t,
      nativeModelConnectionScalarCoefficient b B direction out input z*
        nativeModelScalarTensorCoefficient b F ![v,w] input z
    let r := fun direction v w =>
      nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a Fref) ![direction,v,w] out z
    let d := fun direction v w =>
      nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a da) ![direction,v,w] out z
    ((c i j k-c j i k+c k i j)+(r i j k-r j i k+r k i j))+
      ((d i j k-d i k j)-(d j i k-d j k i)+(d k i j-d k j i)) =
      nativeModelCurvatureLowerCoefficient b B a F i j k out z-
        nativeModelCurvatureLowerCoefficient b B a F j i k out z+
        nativeModelCurvatureLowerCoefficient b B a F k i j out z := by
  dsimp only
  rw [nativeModelCurvatureLowerCoefficient_eq,nativeModelCurvatureLowerCoefficient_eq,
    nativeModelCurvatureLowerCoefficient_eq]
  have h := nativeModelWeakCurvature_cyclicBracket_coefficient b a da Fref i j k out z
  dsimp only at h
  linarith

/-- The actual cyclic lower term converges after exact cubic
cancellation. No a_N*F_N convergence is assumed or estimated. -/
theorem nativeModelCurvatureLower_cyclic_compactTestConvergence {t : ℕ}
    (b : Module.Basis (Fin t) ℝ AdjointModel) (U : Set (Model 4))
    (B : CoverCoefficients) (hB : ContDiffOn ℝ ∞ B U)
    (aN : ℕ → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (dN : ℕ → Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (a : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (da Fref : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hF : ∀ index out, nativeCompactTestConvergence U
      (fun N => nativeModelScalarTensorCoefficient b (nativeModelWeakCurvature (aN N) (dN N) Fref) index out)
      (nativeModelScalarTensorCoefficient b (nativeModelWeakCurvature a da Fref) index out))
    (hR : ∀ index out, nativeCompactTestConvergence U
      (fun N => nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator (aN N) Fref) index out)
      (nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a Fref) index out))
    (hD : ∀ index out, nativeCompactTestConvergence U
      (fun N => nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator (aN N) (dN N)) index out)
      (nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a da) index out))
    (i j k : Fin 4) (out : Fin t) :
    nativeCompactTestConvergence U
      (fun N z => nativeModelCurvatureLowerCoefficient b B (aN N)
          (nativeModelWeakCurvature (aN N) (dN N) Fref) i j k out z-
        nativeModelCurvatureLowerCoefficient b B (aN N)
          (nativeModelWeakCurvature (aN N) (dN N) Fref) j i k out z+
        nativeModelCurvatureLowerCoefficient b B (aN N)
          (nativeModelWeakCurvature (aN N) (dN N) Fref) k i j out z)
      (fun z => nativeModelCurvatureLowerCoefficient b B a (nativeModelWeakCurvature a da Fref) i j k out z-
        nativeModelCurvatureLowerCoefficient b B a (nativeModelWeakCurvature a da Fref) j i k out z+
        nativeModelCurvatureLowerCoefficient b B a (nativeModelWeakCurvature a da Fref) k i j out z) := by
  let FN := fun N => nativeModelWeakCurvature (aN N) (dN N) Fref
  let F := nativeModelWeakCurvature a da Fref
  let cN := fun direction v w N z => ∑ input : Fin t,
    nativeModelConnectionScalarCoefficient b B direction out input z*
      nativeModelScalarTensorCoefficient b (FN N) ![v,w] input z
  let c := fun direction v w z => ∑ input : Fin t,
    nativeModelConnectionScalarCoefficient b B direction out input z*
      nativeModelScalarTensorCoefficient b F ![v,w] input z
  let rN := fun direction v w N =>
    nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator (aN N) Fref) ![direction,v,w] out
  let r := fun direction v w =>
    nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a Fref) ![direction,v,w] out
  let dN' := fun direction v w N =>
    nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator (aN N) (dN N)) ![direction,v,w] out
  let d := fun direction v w =>
    nativeModelScalarTensorCoefficient b (nativeModelTensorCommutator a da) ![direction,v,w] out
  have hc (direction v w : Fin 4) : nativeCompactTestConvergence U (cN direction v w) (c direction v w) := by
    apply nativeCompactTestConvergence_finsetSum Finset.univ U
    intro input hi
    exact nativeCompactTestConvergence_mul_continuousOn (hF ![v,w] input)
      (nativeModelConnectionScalarCoefficient b B direction out input)
      (nativeModelConnectionScalarCoefficient_contDiffOn b B U hB direction out input).continuousOn
  have hr (direction v w : Fin 4) : nativeCompactTestConvergence U (rN direction v w) (r direction v w) :=
    hR ![direction,v,w] out
  have hd (direction v w : Fin 4) : nativeCompactTestConvergence U (dN' direction v w) (d direction v w) :=
    hD ![direction,v,w] out
  have hcc := nativeCompactTestConvergence_add
    (nativeCompactTestConvergence_sub (hc i j k) (hc j i k)) (hc k i j)
  have hrc := nativeCompactTestConvergence_add
    (nativeCompactTestConvergence_sub (hr i j k) (hr j i k)) (hr k i j)
  have hdc := nativeCompactTestConvergence_add
    (nativeCompactTestConvergence_sub
      (nativeCompactTestConvergence_sub (hd i j k) (hd i k j))
      (nativeCompactTestConvergence_sub (hd j i k) (hd j k i)))
    (nativeCompactTestConvergence_sub (hd k i j) (hd k j i))
  have hsum := nativeCompactTestConvergence_add (nativeCompactTestConvergence_add hcc hrc) hdc
  exact nativeCompactTestConvergence_congr hsum
    (fun N z => nativeModelLower_cyclic_expansion b B (aN N) (dN N) Fref i j k out z)
    (fun z => nativeModelLower_cyclic_expansion b B a da Fref i j k out z)

end KnotHolonomy.ContractRevision20261020.NativeModelCurvaturePolynomial
