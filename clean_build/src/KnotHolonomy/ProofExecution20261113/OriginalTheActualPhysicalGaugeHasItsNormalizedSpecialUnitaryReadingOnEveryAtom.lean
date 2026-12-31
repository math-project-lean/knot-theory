import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private actual_normalized_frame_det from
  KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
set_option synthInstance.maxHeartbeats 1200000
set_option maxRecDepth 47000
set_option maxHeartbeats 23000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualPhysicalGaugeHasItsNormalizedSpecialUnitaryReadingOnEveryAtom

universe u

private theorem read_column (M : Matrix2) (i j : Fin 2) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (op M (EuclideanSpace.basisFun (Fin 2) ℂ j)) i = M i j := by
  intro op
  change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M
    (EuclideanSpace.basisFun (Fin 2) ℂ j)).ofLp i = M i j
  rw [Matrix.ofLp_toEuclideanCLM, EuclideanSpace.basisFun_apply,
    PiLp.ofLp_single, Matrix.mulVec_single_one]
  rfl

private theorem hermitian_reading_is_unitary (M : Matrix2) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ x y, inner ℂ (op M x) (op M y) = inner ℂ x y) →
      M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  intro op h
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  have hcol (i j : Fin 2) : (op M (e j)) i = M i j :=
    read_column M i j
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose]
  ext i j
  change (Mᴴ * M) i j = (1 : Matrix2) i j
  calc
    (Mᴴ * M) i j =
        ∑ k : Fin 2, star ((op M (e i)) k) * (op M (e j)) k := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hcol]
    _ = inner ℂ (op M (e i)) (op M (e j)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    _ = inner ℂ (e i) (e j) := h _ _
    _ = (e j) i := by
      simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    _ = (1 : Matrix2) i j := by
      simp [e, Matrix.one_apply, EuclideanSpace.basisFun_apply,
        PiLp.single_apply]

private theorem read_in_normalized_frame
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S) (q : P S)
    (F : S.bundle.Fiber q ≃L[ℂ] S.bundle.Fiber q) :
    let E := S.bundle
    let R := restrictedFrame E X.frameChart q
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ v w, E.Hermitian q (F v) (F w) = E.Hermitian q v w) →
    (∀ v w, E.Determinant q (F v) (F w) = E.Determinant q v w) →
    ∃ g : SU2, ∀ w, op g (R w) = R (F w) := by
  intro E R op hH hDet
  let T : SU2Model →L[ℂ] SU2Model :=
    (R.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (F.toContinuousLinearMap.comp R.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  let M : Matrix2 := op.symm T
  have hop : op M = T := op.apply_symm_apply T
  have hT (z : SU2Model) : op M z = R (F (R.symm z)) := by
    rw [hop]
    rfl
  have hread (w : E.Fiber q) : op M (R w) = R (F w) := by
    rw [hT, R.symm_apply_apply]
  have hinner (x y : SU2Model) :
      inner ℂ (op M x) (op M y) = inner ℂ x y := by
    rw [hT, hT]
    calc
      _ = E.Hermitian q (F (R.symm x)) (F (R.symm y)) :=
        R.inner_map_map _ _
      _ = E.Hermitian q (R.symm x) (R.symm y) := hH _ _
      _ = inner ℂ x y := R.symm.inner_map_map _ _
  have hU : M ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    hermitian_reading_is_unitary M hinner
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  have hnorm (x y : SU2Model) :
      E.Determinant q (R.symm x) (R.symm y) = x 0 * y 1 - x 1 * y 0 :=
    actual_normalized_frame_det E X.frameChart q x y
  have hpull (x : SU2Model) : R.symm (op M x) = F (R.symm x) := by
    rw [hT, R.symm_apply_apply]
  have hone : E.Determinant q (R.symm (e 0)) (R.symm (e 1)) = 1 := by
    rw [hnorm]
    simp [e, EuclideanSpace.basisFun_apply]
  have hcol (i j : Fin 2) : (op M (e j)) i = M i j :=
    read_column M i j
  have hdet : M.det = 1 := by
    calc
      M.det = M 0 0 * M 1 1 - M 1 0 * M 0 1 := by
        rw [Matrix.det_fin_two, mul_comm (M 0 1) (M 1 0)]
      _ = E.Determinant q (R.symm (op M (e 0))) (R.symm (op M (e 1))) := by
        rw [hnorm, hcol, hcol, hcol, hcol]
      _ = E.Determinant q (F (R.symm (e 0))) (F (R.symm (e 1))) := by
        rw [hpull, hpull]
      _ = E.Determinant q (R.symm (e 0)) (R.symm (e 1)) := hDet _ _
      _ = 1 := hone
  have hSU : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hU, hdet⟩
  exact ⟨⟨M, hSU⟩, hread⟩

private theorem transport_special_unitary_reading
    (D : Matrix2) (hD : D * star D = 1) (hD' : star D * D = 1)
    (g : SU2) :
    let M : Matrix2 := star D * (g : Matrix2) * D
    M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      (g : Matrix2) = D * M * star D := by
  intro M
  obtain ⟨hgU, hgdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp g.property
  have hg : (g : Matrix2) * star (g : Matrix2) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hgU
  have hcancel : (star D).det * D.det = 1 := by
    rw [← Matrix.det_mul, hD', Matrix.det_one]
  have hdet : M.det = 1 := by
    unfold M
    rw [Matrix.det_mul, Matrix.det_mul, hgdet, mul_one]
    exact hcancel
  have hleft : D * M = (g : Matrix2) * D := by
    unfold M
    rw [← mul_assoc, ← mul_assoc, hD, one_mul]
  have hright : M * star D = star D * (g : Matrix2) := by
    unfold M
    rw [mul_assoc, hD, mul_one]
  have hU : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    have hs : star M = star D * (star (g : Matrix2) * D) := by
      unfold M
      rw [star_mul, star_mul, star_star]
    rw [hs, ← mul_assoc, hright, ← mul_assoc,
      mul_assoc (star D) (g : Matrix2), hg, mul_one, hD']
  refine ⟨Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hU, hdet⟩, ?_⟩
  rw [hleft, mul_assoc, hD, mul_one]

private theorem read_in_any_unitary_frame
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (R B : W ≃ₗᵢ[ℂ] SU2Model) (F : ℕ → W → W) (g : ℕ → SU2) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let D := op.symm ((B.symm.trans R).toContinuousLinearEquiv.toContinuousLinearMap)
    (∀ n w, op (g n) (R w) = R (F n w)) →
    D * star D = 1 ∧ star D * D = 1 ∧
    (∃! Q : ℕ → SU2, ∀ n w, op (Q n) (B w) = B (F n w)) ∧
    ∀ (n : ℕ) (M : Matrix2), (∀ w, op M (B w) = B (F n w)) →
      M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      (g n : Matrix2) = D * M * star D := by
  intro op D hg
  let e := B.symm.trans R
  have he : op D = e.toContinuousLinearEquiv.toContinuousLinearMap :=
    op.apply_symm_apply _
  have hforward (z : SU2Model) : op D z = e z := by
    rw [he]
    rfl
  have hunit : D ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    apply hermitian_reading_is_unitary D
    intro x y
    change inner ℂ (op D x) (op D y) = inner ℂ x y
    rw [hforward, hforward]
    exact e.inner_map_map _ _
  have hD : D * star D = 1 := Matrix.mem_unitaryGroup_iff.mp hunit
  have hD' : star D * D = 1 := Matrix.mem_unitaryGroup_iff'.mp hunit
  have hframe (w : W) : op D (B w) = R w := by
    rw [hforward]
    change R (B.symm (B w)) = R w
    rw [B.symm_apply_apply]
  have hinv (w : W) : op (star D) (R w) = B w := by
    calc
      op (star D) (R w) = op (star D) (op D (B w)) :=
        congrArg (op (star D)) (hframe w).symm
      _ = op (star D * D) (B w) := by
        rw [map_mul]
        rfl
      _ = B w := by
        rw [hD', map_one]
        rfl
  let N : ℕ → Matrix2 := fun n => star D * (g n : Matrix2) * D
  have hN (n : ℕ) :
      N n ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      (g n : Matrix2) = D * N n * star D :=
    transport_special_unitary_reading D hD hD' (g n)
  have hact (n : ℕ) (w : W) : op (N n) (B w) = B (F n w) := by
    change op (star D * (g n : Matrix2) * D) (B w) = _
    rw [map_mul, map_mul]
    change op (star D) (op (g n) (op D (B w))) = _
    rw [hframe, hg, hinv]
  have huniq (n : ℕ) (M : Matrix2)
      (hm : ∀ w, op M (B w) = B (F n w)) : M = N n := by
    apply op.injective
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := B.surjective z
    exact (hm w).trans (hact n w).symm
  refine ⟨hD, hD', ?_, ?_⟩
  · let Q : ℕ → SU2 := fun n => ⟨N n, (hN n).1⟩
    refine ⟨Q, hact, ?_⟩
    intro Q' hQ'
    funext n
    apply Subtype.ext
    exact huniq n (Q' n) (hQ' n)
  · intro n M hm
    rw [huniq n M hm]
    exact hN n


theorem each_actual_fiber_action_has_one_normalized_special_unitary_reading_and_the_same_fixed_frame_changes :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (f : ℕ → ∀ q : P S, S.bundle.Fiber q ≃L[ℂ] S.bundle.Fiber q),
    let E := S.bundle
    let R := restrictedFrame E X.frameChart
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ n q v w, E.Hermitian q (f n q v) (f n q w) = E.Hermitian q v w) →
    (∀ n q v w, E.Determinant q (f n q v) (f n q w) = E.Determinant q v w) →
    ∃ g : ℕ → P S → SU2,
      (∀ n q w, op (g n q) (R q w) = R q (f n q w)) ∧
      ∀ (q : P S) (B : E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
        let D := op.symm ((B.symm.trans (R q)).toContinuousLinearEquiv.toContinuousLinearMap)
        D * star D = 1 ∧ star D * D = 1 ∧
        (∃! Q : ℕ → SU2, ∀ n w, op (Q n) (B w) = B (f n q w)) ∧
        ∀ (n : ℕ) (M : Matrix2), (∀ w, op M (B w) = B (f n q w)) →
          M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
          (g n q : Matrix2) = D * M * star D := by
  intro Knot disk ν omega S X f E R op hH hDet
  have hpoint (n : ℕ) (q : P S) :
      ∃ g : SU2, ∀ w, op g (R q w) = R q (f n q w) :=
    read_in_normalized_frame S X q (f n q) (hH n q) (hDet n q)
  let g : ℕ → P S → SU2 := fun n q => Classical.choose (hpoint n q)
  have hg (n : ℕ) (q : P S) (w : E.Fiber q) :
      op (g n q) (R q w) = R q (f n q w) :=
    Classical.choose_spec (hpoint n q) w
  refine ⟨g, hg, ?_⟩
  intro q B
  exact read_in_any_unitary_frame (R q) B (fun n w => f n q w)
    (fun n => g n q) (fun n w => hg n q w)

end KnotHolonomy.ProofExecution20261113.OriginalTheActualPhysicalGaugeHasItsNormalizedSpecialUnitaryReadingOnEveryAtom
