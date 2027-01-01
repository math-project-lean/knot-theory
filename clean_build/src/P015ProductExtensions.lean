import P015ProductCore

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Pointwise
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Product

theorem rawTranslate_image (a : ℝ) (s : Set Model) :
    rawTranslate a '' s = (((0 : BoundaryCoord), a) : Model) +ᵥ s := by
  change rawTranslate a '' s = (fun q : Model => ((0 : BoundaryCoord),a) + q) '' s
  congr 1
  funext q
  simp [rawTranslate, Prod.add_def, add_comm]

theorem iteratedFDerivWithin_rawTranslate {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : Model → F) (a : ℝ) (k : ℕ) (s : Set Model) (p : Model) :
    iteratedFDerivWithin ℝ k (fun q => f (rawTranslate a q)) s p =
      iteratedFDerivWithin ℝ k f (rawTranslate a '' s) (rawTranslate a p) := by
  rw [rawTranslate_image]
  simpa [rawTranslate, Prod.add_def] using
    (iteratedFDerivWithin_comp_add_right (𝕜 := ℝ) (f := f) (s := s)
      k ((0 : BoundaryCoord),a) p)

theorem iteratedFDerivWithin_rawTranslate_slots {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : Model → F) (a : ℝ) (k : ℕ) (s : Set Model) (p : Model)
    (v : Fin k → Model) :
    iteratedFDerivWithin ℝ k (fun q => f (rawTranslate a q)) s p v =
      iteratedFDerivWithin ℝ k f (rawTranslate a '' s) (rawTranslate a p) v := by
  rw [iteratedFDerivWithin_rawTranslate]

theorem chart_cover {Y ι : Type*} [TopologicalSpace Y]
    (atlas : ι → OpenPartialHomeomorph Y BoundaryCoord)
    (hcover : ∀ y, ∃ i, y ∈ (atlas i).source) (a : ι → ℝ) (p : Y × ℝ) :
    ∃ i, p ∈ (chart (atlas i) (a i)).source := by
  obtain ⟨i,hi⟩ := hcover p.1
  exact ⟨i,hi,mem_univ _⟩

theorem chart_transition_eq_liftMap {Y : Type*} [TopologicalSpace Y]
    (e f : OpenPartialHomeomorph Y BoundaryCoord) (a b : ℝ) :
    (fun q => ((chart e a).symm.trans (chart f b)) q) =
      liftMap (fun u => f (e.symm u)) (b-a) := by
  funext q
  exact chart_transition_apply e f a b q

theorem chart_transition_fderiv {Y : Type*} [TopologicalSpace Y]
    (e f : OpenPartialHomeomorph Y BoundaryCoord) (a b : ℝ) (q v : Model)
    (h : DifferentiableAt ℝ (fun u => f (e.symm u)) q.1) :
    fderiv ℝ (fun z => ((chart e a).symm.trans (chart f b)) z) q v =
      (fderiv ℝ (fun u => f (e.symm u)) q.1 v.1,v.2) := by
  rw [chart_transition_eq_liftMap]
  exact liftMap_fderiv_apply _ _ _ _ h

theorem liftMap_positive_jet_independent_shift (f : BoundaryCoord → BoundaryCoord)
    (a : ℝ) (k : ℕ) (p : Model) (hf : ContDiff ℝ (k+1) f) :
    iteratedFDeriv ℝ (k+1) (liftMap f a) p =
      iteratedFDeriv ℝ (k+1) (liftMap f 0) p := by
  have h : liftMap f a = liftMap f 0 + (fun _ : Model => ((0 : BoundaryCoord),a)) := by
    funext q
    simp [liftMap, Pi.add_apply, Prod.add_def]
  rw [h, iteratedFDeriv_add_apply (liftMap_contDiff f 0 (k+1) hf).contDiffAt contDiffAt_const]
  simp [iteratedFDeriv_succ_const]

theorem liftMap_positive_jet_time_independent (f : BoundaryCoord → BoundaryCoord)
    (a b : ℝ) (k : ℕ) (p : Model) (hf : ContDiff ℝ (k+1) f) :
    iteratedFDeriv ℝ (k+1) (liftMap f a) (rawTranslate b p) =
      iteratedFDeriv ℝ (k+1) (liftMap f a) p := by
  rw [← iteratedFDeriv_rawTranslate (liftMap f a) b (k+1) p]
  have h : (fun q => liftMap f a (rawTranslate b q)) = liftMap f (a+b) := by
    funext q
    simp [liftMap,rawTranslate,add_assoc,add_comm,add_left_comm]
  rw [h, liftMap_positive_jet_independent_shift f (a+b) k p hf,
    liftMap_positive_jet_independent_shift f a k p hf]

def boundaryGram (g : BoundaryCoord →L[ℝ] BoundaryCoord →L[ℝ] ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := fun i j => g (Pi.single i 1) (Pi.single j 1)

def basisVector : (Fin 3 ⊕ Fin 1) → Model
  | .inl i => (Pi.single i 1,0)
  | .inr _ => (0,1)

def modelCoordinates (p : Model) : (Fin 3 ⊕ Fin 1) → ℝ
  | .inl i => p.1 i
  | .inr _ => p.2

theorem productGram_is_actual_form (g : BoundaryCoord →L[ℝ] BoundaryCoord →L[ℝ] ℝ)
    (i j : Fin 3 ⊕ Fin 1) :
    productGram (boundaryGram g) i j = productForm g (basisVector i) (basisVector j) := by
  rcases i with i|i <;> rcases j with j|j
  · simp [productGram,Matrix.fromBlocks,boundaryGram,basisVector]
  · simp [productGram,Matrix.fromBlocks,basisVector]
  · simp [productGram,Matrix.fromBlocks,basisVector]
  · simp [productGram,Matrix.fromBlocks,basisVector,Subsingleton.elim i j]

theorem reflectionMatrix_is_actual_derivative (i j : Fin 3 ⊕ Fin 1) :
    reflectionMatrix i j = modelCoordinates (reflectionDerivative (basisVector j)) i := by
  rcases i with i|i <;> rcases j with j|j
  · simp [reflectionMatrix,Matrix.fromBlocks,Matrix.one_apply,modelCoordinates,
      reflectionDerivative,basisVector,Pi.single_apply,eq_comm]
  · simp [reflectionMatrix,Matrix.fromBlocks,modelCoordinates,reflectionDerivative,basisVector]
  · simp [reflectionMatrix,Matrix.fromBlocks,modelCoordinates,reflectionDerivative,basisVector]
  · simp [reflectionMatrix,Matrix.fromBlocks,modelCoordinates,reflectionDerivative,
      basisVector,Subsingleton.elim i j]

def dt : Model →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ BoundaryCoord ℝ

theorem dt_rawTranslate_tangent (a : ℝ) (p v : Model) :
    dt (fderiv ℝ (rawTranslate a : Model → Model) p v) = dt v := by
  rw [rawTranslate_fderiv]
  rfl

theorem dt_rawReflection_tangent (p v : Model) :
    dt (fderiv ℝ (rawReflection : Model → Model) p v) = - dt v := by
  rw [rawReflection_fderiv_apply]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Product
