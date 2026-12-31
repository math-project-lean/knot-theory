import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 750000
set_option maxHeartbeats 1100000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy
universe u

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section Wedge

variable {X A : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup A] [Module ℝ A]

private def pairValue (F : X [⋀^Fin 2]→ₗ[ℝ] A) (x y : X) : A := F ![x,y]

private theorem pairValue_diag (F : X [⋀^Fin 2]→ₗ[ℝ] A) (x : X) :
    pairValue F x x = 0 := by
  exact F.map_eq_zero_of_eq ![x,x] (i := 0) (j := 1) rfl (by decide)

private theorem pairValue_flip (F : X [⋀^Fin 2]→ₗ[ℝ] A) (x y : X) :
    pairValue F x y = -pairValue F y x := by
  have h : (![y,x] : Fin 2 → X) ∘ Equiv.swap 0 1 = ![x,y] := by
    funext i
    fin_cases i <;> rfl
  change F ![x,y] = -F ![y,x]
  rw [← h]
  exact F.map_swap (v := ![y,x]) (i := 0) (j := 1) (by decide)

private theorem pairValue_add_left (F : X [⋀^Fin 2]→ₗ[ℝ] A) (x y z : X) :
    pairValue F (x + y) z = pairValue F x z + pairValue F y z := by
  exact F.map_vecCons_add ![z] x y

private theorem pairValue_smul_left (F : X [⋀^Fin 2]→ₗ[ℝ] A) (r : ℝ) (x y : X) :
    pairValue F (r • x) y = r • pairValue F x y := by
  exact F.map_vecCons_smul ![y] r x

private theorem pairValue_add_right (F : X [⋀^Fin 2]→ₗ[ℝ] A) (x y z : X) :
    pairValue F x (y + z) = pairValue F x y + pairValue F x z := by
  rw [pairValue_flip F x (y + z), pairValue_add_left, pairValue_flip F x y,
    pairValue_flip F x z, neg_add]

private theorem pairValue_smul_right (F : X [⋀^Fin 2]→ₗ[ℝ] A) (r : ℝ) (x y : X) :
    pairValue F x (r • y) = r • pairValue F x y := by
  rw [pairValue_flip F x (r • y), pairValue_smul_left, pairValue_flip F x y, smul_neg]

private theorem four_slots (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide

private theorem four_ordered_pairs (i j : Fin 4) (h : i < j) :
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
  revert i j
  decide

private theorem four_distinct :
    (0 : Fin 4) ≠ 1 ∧ (0 : Fin 4) ≠ 2 ∧ (0 : Fin 4) ≠ 3 ∧
      (1 : Fin 4) ≠ 2 ∧ (1 : Fin 4) ≠ 3 ∧ (2 : Fin 4) ≠ 3 := by decide

private def pairedWedge (B : A →ₗ[ℝ] A →ₗ[ℝ] ℝ) (hB : ∀ a b, B a b = B b a)
    (F : X [⋀^Fin 2]→ₗ[ℝ] A) : X [⋀^Fin 4]→ₗ[ℝ] ℝ where
  toFun v :=
    2 * (B (pairValue F (v 0) (v 1)) (pairValue F (v 2) (v 3)) -
      B (pairValue F (v 0) (v 2)) (pairValue F (v 1) (v 3)) +
      B (pairValue F (v 0) (v 3)) (pairValue F (v 1) (v 2)))
  map_update_add' v i x y := by
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := four_distinct
    rcases four_slots i with rfl | rfl | rfl | rfl <;>
      simp only [Function.update_apply, ite_true, ite_false,
        h01, h01.symm, h02, h02.symm, h03, h03.symm, h12, h12.symm,
        h13, h13.symm, h23, h23.symm,
        pairValue_add_left, pairValue_add_right, map_add, LinearMap.add_apply] <;> ring
  map_update_smul' v i r x := by
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := four_distinct
    rcases four_slots i with rfl | rfl | rfl | rfl <;>
      simp only [Function.update_apply, ite_true, ite_false,
        h01, h01.symm, h02, h02.symm, h03, h03.symm, h12, h12.symm,
        h13, h13.symm, h23, h23.symm,
        pairValue_smul_left, pairValue_smul_right, map_smul, LinearMap.smul_apply, smul_eq_mul] <;> ring
  map_eq_zero_of_eq' v := by
    suffices h : ∀ (i j : Fin 4), i < j → v i = v j →
        2 * (B (pairValue F (v 0) (v 1)) (pairValue F (v 2) (v 3)) -
          B (pairValue F (v 0) (v 2)) (pairValue F (v 1) (v 3)) +
          B (pairValue F (v 0) (v 3)) (pairValue F (v 1) (v 2))) = 0 by
      intro i j hij hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h i j hlt hij
      · exact h j i hgt hij.symm
    intro i j hij hv
    rcases four_ordered_pairs i j hij with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      rw [hv]
      simp only [pairValue_diag, map_zero, LinearMap.zero_apply, zero_add, zero_sub, add_zero, sub_zero]
    · rw [hB (pairValue F (v 1) (v 2)) (pairValue F (v 1) (v 3))]
      ring
    · rw [pairValue_flip F (v 2) (v 1), map_neg, LinearMap.neg_apply,
        hB (pairValue F (v 2) (v 3)) (pairValue F (v 1) (v 2))]
      ring
    · rw [pairValue_flip F (v 3) (v 1), pairValue_flip F (v 3) (v 2), map_neg,
        LinearMap.neg_apply, map_neg, LinearMap.neg_apply,
        hB (pairValue F (v 2) (v 3)) (pairValue F (v 1) (v 3))]
      ring
    · ring
    · rw [pairValue_flip F (v 3) (v 2), map_neg]
      ring
    · ring

private theorem pairedWedge_eq_sum (B : A →ₗ[ℝ] A →ₗ[ℝ] ℝ)
    (hB : ∀ a b, B a b = B b a) (F : X [⋀^Fin 2]→ₗ[ℝ] A) (v : Fin 4 → X) :
    pairedWedge B hB F v = ∑ l : Fin 6,
      B (F ![v (ASDGeometry.pairFirst l),v (ASDGeometry.pairSecond l)])
        (F ![v (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l)),
             v (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l))]) := by
  change 2 * (B (pairValue F (v 0) (v 1)) (pairValue F (v 2) (v 3)) -
      B (pairValue F (v 0) (v 2)) (pairValue F (v 1) (v 3)) +
      B (pairValue F (v 0) (v 3)) (pairValue F (v 1) (v 2))) = _
  change _ = ∑ l : Fin 6,
      B (pairValue F (v (ASDGeometry.pairFirst l)) (v (ASDGeometry.pairSecond l)))
        (pairValue F (v (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l)))
          (v (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l))))
  simp only [Fin.sum_univ_six, ASDGeometry.pairFirst, ASDGeometry.pairSecond,
    ASDGeometry.complementaryPair, Matrix.cons_val_zero]
  change _ = B (pairValue F (v 0) (v 1)) (pairValue F (v 2) (v 3)) +
    B (pairValue F (v 0) (v 2)) (pairValue F (v 3) (v 1)) +
    B (pairValue F (v 0) (v 3)) (pairValue F (v 1) (v 2)) +
    B (pairValue F (v 2) (v 3)) (pairValue F (v 0) (v 1)) +
    B (pairValue F (v 3) (v 1)) (pairValue F (v 0) (v 2)) +
    B (pairValue F (v 1) (v 2)) (pairValue F (v 0) (v 3))
  rw [hB (pairValue F (v 2) (v 3)) (pairValue F (v 0) (v 1)),
    hB (pairValue F (v 3) (v 1)) (pairValue F (v 0) (v 2)),
    hB (pairValue F (v 1) (v 2)) (pairValue F (v 0) (v 3)),
    pairValue_flip F (v 3) (v 1)]
  simp only [map_neg, LinearMap.neg_apply]
  ring

end Wedge


section Trace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

private def matrixCoeff (b : Basis (Fin 2) ℂ V) (A : V →L[ℂ] V) : Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toMatrix b b A.toLinearMap

private theorem trace_comp_matrix (b : Basis (Fin 2) ℂ V) (A B : V →L[ℂ] V) :
    LinearMap.trace ℂ V (A.toLinearMap.comp B.toLinearMap) =
      Matrix.trace (matrixCoeff b A * matrixCoeff b B) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  exact congrArg Matrix.trace (LinearMap.toMatrix_mul b A.toLinearMap B.toLinearMap)

private theorem trace_comp_coefficients (b : OrthonormalBasis (Fin 2) ℂ V)
    (A B : V →L[ℂ] V) :
    LinearMap.trace ℂ V (A.toLinearMap.comp B.toLinearMap) =
      ∑ i : Fin 2, ∑ j : Fin 2, b.repr (A (b j)) i * b.repr (B (b i)) j := by
  rw [trace_comp_matrix b.toBasis]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matrixCoeff, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
  rfl

private theorem skew_adjoint_complement_coefficients (b : OrthonormalBasis (Fin 2) ℂ V)
    (a c : ASDAdjoint.AdjointFiber V) (hc : c = -a) (i j : Fin 2) :
    (b.repr (ASDAdjoint.AdjointFiber.toEnd V a (b j)) i *
      b.repr (ASDAdjoint.AdjointFiber.toEnd V c (b i)) j).re =
      ‖b.repr (ASDAdjoint.AdjointFiber.toEnd V a (b j)) i‖ ^ 2 := by
  let A := ASDAdjoint.AdjointFiber.toEnd V a
  have hA : A.adjoint = -A := skewAdjoint.mem_iff.mp a.property.1
  have hC : ASDAdjoint.AdjointFiber.toEnd V c = A.adjoint := by
    rw [hc, hA]
    rfl
  have hCoef : b.repr (ASDAdjoint.AdjointFiber.toEnd V c (b i)) j =
      starRingEnd ℂ (b.repr (A (b j)) i) := by
    rw [hC]
    simp only [OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    exact (inner_conj_symm _ _).symm
  rw [hCoef, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

private def fiberEnd : ASDAdjoint.AdjointFiber V →ₗ[ℝ] Module.End ℂ V where
  toFun a := (ASDAdjoint.AdjointFiber.toEnd V a).toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def tracePair : ASDAdjoint.AdjointFiber V →ₗ[ℝ] ASDAdjoint.AdjointFiber V →ₗ[ℝ] ℝ :=
  let reTrace : Module.End ℂ V →ₗ[ℝ] ℝ :=
    Complex.reCLM.toLinearMap.comp ((LinearMap.trace ℂ V).restrictScalars ℝ)
  LinearMap.mk₂ ℝ (fun a b => reTrace (fiberEnd a * fiberEnd b))
    (by intros; rw [map_add, add_mul, map_add])
    (by intros; rw [map_smul, smul_mul_assoc, map_smul])
    (by intros; rw [map_add, mul_add, map_add])
    (by intros; rw [map_smul, mul_smul_comm, map_smul])

private theorem tracePair_symmetric (a b : ASDAdjoint.AdjointFiber V) :
    tracePair a b = tracePair b a :=
  congrArg Complex.re (LinearMap.trace_mul_comm ℂ (fiberEnd a) (fiberEnd b))

private theorem tracePair_value (a b : ASDAdjoint.AdjointFiber V) :
    tracePair a b = (LinearMap.trace ℂ V
      ((ASDAdjoint.AdjointFiber.toEnd V a).toLinearMap.comp
        (ASDAdjoint.AdjointFiber.toEnd V b).toLinearMap)).re := rfl

private theorem trace_conjugate_products
    (U : V ≃L[ℂ] V) (A B C D : V →L[ℂ] V)
    (hC : ∀ z, C z = U (A (U.symm z))) (hD : ∀ z, D z = U (B (U.symm z))) :
    LinearMap.trace ℂ V (A.toLinearMap.comp B.toLinearMap) =
      LinearMap.trace ℂ V (C.toLinearMap.comp D.toLinearMap) := by
  have h : C.toLinearMap.comp D.toLinearMap =
      U.toLinearEquiv.conj (A.toLinearMap.comp B.toLinearMap) := by
    ext z
    change C (D z) = U (A (B (U.symm z)))
    rw [hC, hD, U.symm_apply_apply]
  rw [h, LinearMap.trace_conj']

end Trace


section PhysicalFrame

open Module
open scoped Matrix

private def axis (i : Fin 4) : Model 4 := EuclideanSpace.single i (1 : ℝ)

set_option linter.style.haveILetI false in
private theorem signed_volume_mul_det
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q),
      let w := ASDGeometry.tangentFrame G q
      let v := fun j : Fin 4 => e (axis j)
      let c := ASDGeometry.tangentCoordinates G q
      let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map c.symm.toLinearEquiv
      (∀ i j : Fin 4, g.tensor q (v i) (v j) = if i = j then 1 else 0) →
      0 < ASDGeometry.orientationForm G q v →
      ASDGeometry.volumeCoefficient G g q * b.det v = 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro e w v c b hGram hOrient
  let H := ASDGeometry.metricGram G g q
  let Q := b.toMatrix v
  let O := ASDGeometry.orientationForm G q
  have hb : (b : Fin 4 → TangentSpace (𝓡 4) q) = w := rfl
  have hCoord (i : Fin 4) : v i = ∑ k, Q k i • w k := by
    rw [← hb]
    exact (b.sum_repr (v i)).symm
  have hChange : (1 : Matrix (Fin 4) (Fin 4) ℝ) = Qᵀ * (H * Q) := by
    ext i j
    rw [Matrix.one_apply, ← hGram i j, hCoord i, hCoord j]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    change Q l j * (Q k i * H k l) = Q k i * (H k l * Q l j)
    ring
  have hDet : Q.det ^ 2 * H.det = 1 := by
    have h := congrArg Matrix.det hChange
    rw [Matrix.det_one, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
    calc
      Q.det ^ 2 * H.det = Q.det * (H.det * Q.det) := by ring
      _ = 1 := h.symm
  have hDet' : b.det v = Q.det := b.det_apply v
  have hSqrt : |Q.det| * Real.sqrt H.det = 1 := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg Q.det), hDet, Real.sqrt_one]
  have hO : O v = O w * Q.det := by
    have h := congrArg (fun t : TangentSpace (𝓡 4) q [⋀^Fin 4]→ₗ[ℝ] ℝ => t v)
      (O.toAlternatingMap.eq_smul_basis_det b)
    change O v = O b * b.det v at h
    rw [hb, hDet'] at h
    exact h
  rw [hO] at hOrient
  change O w * Q.det > 0 at hOrient
  rw [hDet']
  change (if 0 < O w then (1 : ℝ) else -1) * Real.sqrt H.det * Q.det = 1
  rcases mul_pos_iff.mp hOrient with h | h
  · rw [ite_eq_left h.1, one_mul, mul_comm, ← abs_of_pos h.2]
    exact hSqrt
  · rw [ite_eq_right (not_lt_of_ge h.1.le)]
    calc
      (-1 : ℝ) * Real.sqrt H.det * Q.det = |Q.det| * Real.sqrt H.det := by
        rw [abs_of_neg h.2]
        ring
      _ = 1 := hSqrt

set_option linter.style.haveILetI false in
private theorem kappa_in_physical_frame
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (g : ASDGeometry.Metric G)
    (F : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : ASDGeometry.Complement G) (e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q)
      (o : OrthonormalBasis (Fin 2) ℂ (E.Fiber q)),
      let v := fun j : Fin 4 => e (axis j)
      (∀ i j : Fin 4, g.tensor q (v i) (v j) = if i = j then 1 else 0) →
      0 < ASDGeometry.orientationForm G q v →
      let M := fun (l : Fin 6) (i j : Fin 2) =>
        o.repr (ASDAdjoint.AdjointFiber.toEnd _
          (F q ![v (ASDGeometry.pairFirst l),v (ASDGeometry.pairSecond l)]) (o j)) i
      ASDClosedGraph.curvatureKappaDensity E g F q =
        (∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2,
          (M l i j * M (ASDGeometry.complementaryPair l) j i).re) / (8 * Real.pi ^ 2) := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q e o v hGram hOrient M
  let c := ASDGeometry.tangentCoordinates G q
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map c.symm.toLinearEquiv
  let W := pairedWedge tracePair tracePair_symmetric (F q).toAlternatingMap
  have hw : ASDClosedGraph.traceWedgeCoefficient E F q = W b := by
    rw [show W b = _ from pairedWedge_eq_sum tracePair tracePair_symmetric
      (F q).toAlternatingMap b]
    unfold ASDClosedGraph.traceWedgeCoefficient
    simp only [map_sum, tracePair_value]
    rfl
  have hv : W v = ∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2,
      (M l i j * M (ASDGeometry.complementaryPair l) j i).re := by
    rw [show W v = _ from pairedWedge_eq_sum tracePair tracePair_symmetric
      (F q).toAlternatingMap v]
    apply Finset.sum_congr rfl
    intro l _
    rw [tracePair_value, trace_comp_coefficients o]
    simp only [map_sum]
    rfl
  have hW : W v = W b * b.det v := by
    exact congrArg (fun t : TangentSpace (𝓡 4) q [⋀^Fin 4]→ₗ[ℝ] ℝ => t v)
      (W.eq_smul_basis_det b)
  have hVol : ASDGeometry.volumeCoefficient G g q * b.det v = 1 :=
    signed_volume_mul_det G g q e hGram hOrient
  have hVolNe : ASDGeometry.volumeCoefficient G g q ≠ 0 := by
    intro h
    rw [h, zero_mul] at hVol
    norm_num at hVol
  have hCancel : W b = W v * ASDGeometry.volumeCoefficient G g q := by
    rw [hW, mul_assoc, mul_comm (b.det v), hVol, mul_one]
  rw [ASDClosedGraph.curvatureKappaDensity, hw, hCancel, ← hv]
  rw [mul_comm (8 * Real.pi ^ 2), mul_comm (W v)]
  exact mul_div_mul_left _ _ hVolNe

end PhysicalFrame


section CartanComparison

open Module
open scoped Bundle

open private globalize_section_germ from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

open private originalFiberSmooth from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

private theorem smooth_extend_germ
    {P V : Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : P → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace V E)]
    [FiberBundle V E] [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E (𝓡 4)]
    (q : P) (w : E q) :
    ∃ s : ∀ x, E x,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,V)) ∞
        (fun x => (⟨x,s x⟩ : TotalSpace V E)) ∧
      (∀ᶠ x in 𝓝 q, s x = FiberBundle.extend V w x) := by
  obtain ⟨U, hU, hSmooth⟩ :=
    FiberBundle.exists_contMDiffOn_extend (I := 𝓡 4) (k := ∞) V w
  obtain ⟨W, hWU, hW, hq⟩ := mem_nhds_iff.mp hU
  exact globalize_section_germ W hW _ (hSmooth.mono hWU) q hq

set_option linter.style.haveILetI false in
private theorem original_cartan_coefficients
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (A : ASDConfiguration.SmoothSU2Connection E)
    (F : ASDClosedGraph.TwoForm E) (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : ASDGeometry.Complement G) (i j : Fin 4),
      let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.map
        (ASDConfiguration.fiberCoordinates E q).symm.toLinearEquiv
      ASDConfiguration.curvatureMatrixEntry E A q i j =
        matrixCoeff b (ASDAdjoint.AdjointFiber.toEnd _
          (F q ![ASDGeometry.tangentFrame G q i, ASDGeometry.tangentFrame G q j])) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := originalFiberSmooth E
  intro q i j b
  ext a k
  let P := ASDGeometry.Complement G
  let D := A.val.val
  let X₀ : ASDConfiguration.VectorField (G := G) :=
    FiberBundle.extend (Model 4) (ASDGeometry.tangentFrame G q i)
  let Y₀ : ASDConfiguration.VectorField (G := G) :=
    FiberBundle.extend (Model 4) (ASDGeometry.tangentFrame G q j)
  let s₀ : ASDConfiguration.Section E :=
    FiberBundle.extend SU2Model (ASDConfiguration.fiberBasis E q k)
  obtain ⟨X, hX, hXX⟩ := smooth_extend_germ (V := Model 4) q (ASDGeometry.tangentFrame G q i)
  obtain ⟨Y, hY, hYY⟩ := smooth_extend_germ (V := Model 4) q (ASDGeometry.tangentFrame G q j)
  obtain ⟨s, hs, hss⟩ := smooth_extend_germ (V := SU2Model) q (ASDConfiguration.fiberBasis E q k)
  change X =ᶠ[𝓝 q] X₀ at hXX
  change Y =ᶠ[𝓝 q] Y₀ at hYY
  change ∀ᶠ p in 𝓝 q, s p = s₀ p at hss
  have hAlong (Z : ASDConfiguration.VectorField (G := G))
      (hZ : ASDConfiguration.SmoothVectorField Z) :
      ASDConfiguration.SmoothSection E (fun p => D s p (Z p)) := by
    have hsOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ((∞ : ℕ∞ω) + 1)
        (fun p : P => (⟨p,s p⟩ : TotalSpace SU2Model E.Fiber)) univ := by
      simpa using hs.contMDiffOn
    have hDs := A.val.property.contMDiff.contMDiff (σ := s) hsOn
    intro p
    exact ((hDs p (mem_univ p)).contMDiffAt univ_mem).clm_bundle_apply (hZ p)
  have hDeriv (t t' : ASDConfiguration.Section E)
      (ht : ASDConfiguration.SmoothSection E t) (h : ∀ᶠ p in 𝓝 q, t p = t' p) :
      ∀ᶠ p in 𝓝 q, D t p = D t' p := by
    filter_upwards [eventually_eventually_nhds.mpr h] with p hp
    have ht' : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun x : P => (⟨x,t' x⟩ : TotalSpace SU2Model E.Fiber)) p := by
      apply (ht p).congr_of_eventuallyEq
      filter_upwards [hp] with x hx
      simp only [hx, ASDConfiguration.sectionTotal]
    exact D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((ht p).mdifferentiableAt (by simp)) (ht'.mdifferentiableAt (by simp)) univ_mem hp
  have hDs := hDeriv s s₀ hs hss
  have hStep (Z Z₀ : ASDConfiguration.VectorField (G := G))
      (hZ : ASDConfiguration.SmoothVectorField Z) (hZZ : Z =ᶠ[𝓝 q] Z₀) :
      ∀ᶠ p in 𝓝 q, D (fun x => D s x (Z x)) p =
        D (fun x => D s₀ x (Z₀ x)) p := by
    apply hDeriv _ _ (hAlong Z hZ)
    filter_upwards [hDs, hZZ] with p hp hz
    rw [hp, hz]
  have hCurv := hF X Y s hX hY hs q
  have hXq : X q = ASDGeometry.tangentFrame G q i :=
    hXX.self_of_nhds.trans (FiberBundle.extend_apply_self (Model 4) (ASDGeometry.tangentFrame G q i))
  have hYq : Y q = ASDGeometry.tangentFrame G q j :=
    hYY.self_of_nhds.trans (FiberBundle.extend_apply_self (Model 4) (ASDGeometry.tangentFrame G q j))
  have hsq : s q = ASDConfiguration.fiberBasis E q k :=
    hss.self_of_nhds.trans (FiberBundle.extend_apply_self SU2Model (ASDConfiguration.fiberBasis E q k))
  change ASDClosedGraph.nativeCurvatureAction E D X Y s q = _ at hCurv
  rw [hXq, hYq, hsq] at hCurv
  have hAction : ASDConfiguration.curvatureAction E A X₀ Y₀ s₀ q =
      ASDClosedGraph.nativeCurvatureAction E D X Y s q := by
    change D (fun p => D s₀ p (Y₀ p)) q (X₀ q) - D (fun p => D s₀ p (X₀ p)) q (Y₀ q) -
      D s₀ q (_root_.VectorField.mlieBracket (𝓡 4) X₀ Y₀ q) =
      D (fun p => D s p (Y p)) q (X q) - D (fun p => D s p (X p)) q (Y q) -
      D s q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    rw [(hStep Y Y₀ hY hYY).self_of_nhds, (hStep X X₀ hX hXX).self_of_nhds,
      hDs.self_of_nhds, hXX.self_of_nhds, hYY.self_of_nhds,
      hXX.mlieBracket_vectorField_eq hYY]
  change ASDConfiguration.fiberCoordinates E q
    (ASDConfiguration.curvatureAction E A X₀ Y₀ s₀ q) a = _
  rw [hAction, hCurv, matrixCoeff, LinearMap.toMatrix_apply]
  rfl

set_option linter.style.haveILetI false in
private theorem smooth_kappa_agrees
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (g : ASDGeometry.Metric G)
    (A : ASDConfiguration.SmoothSU2Connection E)
    (F : ASDClosedGraph.TwoForm E) (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F)
    (q : ASDGeometry.Complement G) :
    ASDClosedGraph.curvatureKappaDensity E g F q = ASDConfiguration.kappaDensity E g A q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  unfold ASDClosedGraph.curvatureKappaDensity ASDConfiguration.kappaDensity
  congr 2
  unfold ASDClosedGraph.traceWedgeCoefficient ASDConfiguration.curvatureTraceCoefficient
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro l _
  rw [original_cartan_coefficients E A F hF, original_cartan_coefficients E A F hF]
  exact trace_comp_matrix _ _ _

end CartanComparison


section Integrals

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}

private theorem real_product_integrable {f g : P → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun q => (f q * g q).re) μ := by
  exact Complex.reCLM.integrable_comp (hf.integrable_mul hg)

private theorem product_seminorm_le {f g : P → ℂ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f * g) 1 μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  change eLpNorm (fun q => f q * g q) 1 μ ≤ _
  simpa only [ENNReal.coe_one, one_mul] using
    (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (r := 1) (· * ·) 1 continuous_mul hf hg
      (Eventually.of_forall (fun x => by simp [norm_mul])))

private theorem product_difference_tends_to_zero {f g : ℕ → P → ℂ} {a b : P → ℂ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hfa : Tendsto (fun n => eLpNorm (f n - a) 2 μ) atTop (𝓝 0))
    (hgb : Tendsto (fun n => eLpNorm (g n - b) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n * g n - a * b) 1 μ) atTop (𝓝 0) := by
  have hbTop : eLpNorm b 2 μ ≠ (∞ : ℝ≥0∞) := ne_of_lt hb.eLpNorm_lt_top
  have haTop : eLpNorm a 2 μ ≠ (∞ : ℝ≥0∞) := ne_of_lt ha.eLpNorm_lt_top
  have hUpper n : eLpNorm (g n) 2 μ ≤ eLpNorm (g n - b) 2 μ + eLpNorm b 2 μ := by
    calc
      _ = eLpNorm (g n - b + b) 2 μ := by rw [sub_add_cancel]
      _ ≤ _ := eLpNorm_add_le (by norm_num)
  have hBound n : eLpNorm (f n * g n - a * b) 1 μ ≤
      eLpNorm (f n - a) 2 μ * (eLpNorm (g n - b) 2 μ + eLpNorm b 2 μ) +
        eLpNorm a 2 μ * eLpNorm (g n - b) 2 μ := by
    rw [show f n * g n - a * b = (f n - a) * g n + a * (g n - b) by ring]
    exact (eLpNorm_add_le le_rfl).trans <| add_le_add
        ((product_seminorm_le ((hf n).sub ha).aestronglyMeasurable (hg n).aestronglyMeasurable).trans <|
          by gcongr; exact hUpper n)
        (product_seminorm_le ha.aestronglyMeasurable ((hg n).sub hb).aestronglyMeasurable)
  have hgBound : Tendsto (fun n => eLpNorm (g n - b) 2 μ + eLpNorm b 2 μ)
      atTop (𝓝 (eLpNorm b 2 μ)) := by simpa only [zero_add] using hgb.add tendsto_const_nhds
  have hFirst : Tendsto (fun n => eLpNorm (f n - a) 2 μ *
      (eLpNorm (g n - b) 2 μ + eLpNorm b 2 μ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ENNReal.Tendsto.mul hfa (Or.inr hbTop) hgBound (Or.inr ENNReal.zero_ne_top)
  have hSecond : Tendsto (fun n => eLpNorm a 2 μ * eLpNorm (g n - b) 2 μ)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hgb (Or.inr haTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hFirst.add hSecond) (fun _ => zero_le) hBound

private theorem real_product_difference_tends_to_zero
    {f g : ℕ → P → ℂ} {a b : P → ℂ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hfa : Tendsto (fun n => eLpNorm (f n - a) 2 μ) atTop (𝓝 0))
    (hgb : Tendsto (fun n => eLpNorm (g n - b) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun q => (f n q * g n q).re - (a q * b q).re) 1 μ)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (product_difference_tends_to_zero hf hg ha hb hfa hgb) (fun _ => zero_le) ?_
  intro n
  refine eLpNorm_mono_ae
    ((real_product_integrable (hf n) (hg n)).sub (real_product_integrable ha hb)).1 ?_
  exact Eventually.of_forall fun q => by
    rw [Real.norm_eq_abs, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _

private theorem finite_sum_tends_to_zero {I : Type*} (s : Finset I) (f : I → ℕ → P → ℝ)
    (h : ∀ i ∈ s, Tendsto (fun n => eLpNorm (f i n) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (∑ i ∈ s, f i n) 1 μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => zero_le) (fun n => eLpNorm_sum_le le_rfl)
  simpa using tendsto_finsetSum s h

private theorem integral_tendsto_of_l1 {f : ℕ → P → ℝ} {g : P → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have hf' := fun n => (memLp_one_iff_integrable.mpr (hf n))
  have hg' := memLp_one_iff_integrable.mpr hg
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf' g hg').mpr h
  have hInt := (MeasureTheory.continuous_integral.tendsto (hg'.toLp g)).comp hLp
  change Tendsto (fun n => ∫ x, (hf' n).toLp (f n) x ∂μ) atTop
    (𝓝 (∫ x, hg'.toLp g x ∂μ)) at hInt
  rw [integral_congr_ae (hg'.coeFn_toLp)] at hInt
  exact hInt.congr fun n => integral_congr_ae ((hf' n).coeFn_toLp)

end Integrals


section CoefficientEnergy

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}

private def coefficientTrace (M : P → Fin 6 → Fin 2 → Fin 2 → ℂ) (q : P) : ℝ :=
  ∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2,
    (M q l i j * M q (ASDGeometry.complementaryPair l) j i).re

private def coefficientEnergy (M : P → Fin 6 → Fin 2 → Fin 2 → ℂ) (q : P) : ℝ :=
  ∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2, ‖M q l i j‖ ^ 2

private def kappaScale : ℝ := 8 * Real.pi ^ 2

private theorem trace_and_energy_integrable (M : P → Fin 6 → Fin 2 → Fin 2 → ℂ)
    (hM : ∀ l i j, MemLp (fun q => M q l i j) 2 μ) :
    Integrable (fun q => coefficientTrace M q / kappaScale) μ ∧
      Integrable (coefficientEnergy M) μ := by
  constructor
  · apply Integrable.div_const
    apply integrable_finsetSum
    intro l _
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact real_product_integrable (hM l i j) (hM (ASDGeometry.complementaryPair l) j i)
  · apply integrable_finsetSum
    intro l _
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (memLp_two_iff_integrable_sq_norm (hM l i j).aestronglyMeasurable).mp (hM l i j)

private theorem normalized_trace_tends_to_limit
    (M : ℕ → P → Fin 6 → Fin 2 → Fin 2 → ℂ) (A : P → Fin 6 → Fin 2 → Fin 2 → ℂ)
    (hM : ∀ n l i j, MemLp (fun q => M n q l i j) 2 μ)
    (hA : ∀ l i j, MemLp (fun q => A q l i j) 2 μ)
    (hLimit : ∀ l i j,
      Tendsto (fun n => eLpNorm (fun q => M n q l i j - A q l i j) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun q => coefficientTrace (M n) q / kappaScale -
      coefficientTrace A q / kappaScale) 1 μ) atTop (𝓝 0) := by
  let term := fun (l : Fin 6) (i j : Fin 2) n q =>
    (M n q l i j * M n q (ASDGeometry.complementaryPair l) j i).re -
    (A q l i j * A q (ASDGeometry.complementaryPair l) j i).re
  have hSum : Tendsto (fun n => eLpNorm (fun q =>
      ∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2, term l i j n q) 1 μ) atTop (𝓝 0) := by
    apply finite_sum_tends_to_zero Finset.univ (fun l n q =>
      ∑ i : Fin 2, ∑ j : Fin 2, term l i j n q)
    intro l _
    apply finite_sum_tends_to_zero Finset.univ (fun i n q => ∑ j : Fin 2, term l i j n q)
    intro i _
    apply finite_sum_tends_to_zero Finset.univ (term l i)
    intro j _
    exact real_product_difference_tends_to_zero
      (fun n => hM n l i j) (fun n => hM n (ASDGeometry.complementaryPair l) j i)
      (hA l i j) (hA (ASDGeometry.complementaryPair l) j i)
      (hLimit l i j) (hLimit (ASDGeometry.complementaryPair l) j i)
  have hDiff (n : ℕ) : (fun q => coefficientTrace (M n) q / kappaScale -
      coefficientTrace A q / kappaScale) =
      kappaScale⁻¹ • (fun q => ∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2, term l i j n q) := by
    funext q
    simp only [coefficientTrace, term, Finset.sum_sub_distrib, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hDiff, eLpNorm_const_smul]
  have hTop : ‖kappaScale⁻¹‖ₑ ≠ (∞ : ℝ≥0∞) := enorm_ne_top
  simpa only [mul_zero] using
    ENNReal.Tendsto.const_mul hSum (Or.inr hTop)

end CoefficientEnergy



set_option linter.style.haveILetI false in
theorem the_same_original_curvature_supplies_its_kappa_energy_and_integral_limits :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  0 < ν → S.GeometryConditions →
  let TForm := ASDClosedGraph.TwoForm E;
  let axis := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let Kappa := ASDClosedGraph.curvatureKappaDensity E g;
  let Repr := ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference Dref S.order;
  let Relation := ASDClosedGraph.OriginalKappaRelation E J S.atlas g μ S.reference Dref S.order;
  (ASDClosedGraph.OriginalKappaUniquenessGoal E J S.atlas g μ S.reference Dref S.order) ∧
  (∀ (x : S.Configuration) (A : ASDConfiguration.SmoothSU2Connection E) (F : TForm),
    Repr x F → ASDClosedGraph.CurvatureRepresents E A.val.val F →
    (∀ q, Kappa F q = ASDConfiguration.kappaDensity E g A q) ∧
    (ASDConfiguration.KappaIntegrable E g μ A → Relation x (ASDConfiguration.kappa E g μ A))) ∧
  (∀ (F H : TForm) (U : ∀ q : P, E.Fiber q ≃L[ℂ] E.Fiber q),
    (∀ᵐ q ∂μ, ∀ (v w : Tan q) (z : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (H q ![v,w]) z =
        U q (ASDAdjoint.AdjointFiber.toEnd _ (F q ![v,w]) ((U q).symm z))) →
    Kappa F =ᵐ[μ] Kappa H ∧ (Integrable (Kappa F) μ ↔ Integrable (Kappa H) μ) ∧
    (∫ q, Kappa F q ∂μ) = ∫ q, Kappa H q ∂μ) ∧
  ∀ (e : ∀ q : P, Model 4 ≃L[ℝ] Tan q)
    (o : ∀ q : P, OrthonormalBasis (Fin 2) ℂ (E.Fiber q)),
    (∀ q, ∀ i j : Fin 4, g.tensor q (e q (axis i)) (e q (axis j)) = if i = j then 1 else 0) →
    (∀ q, 0 < ASDGeometry.orientationForm G q (fun i => e q (axis i))) →
    let T := fun (F : TForm) (q : P) (l : Fin 6) =>
      ASDAdjoint.AdjointFiber.toEnd _
        (F q ![e q (axis (ASDGeometry.pairFirst l)),e q (axis (ASDGeometry.pairSecond l))]);
    let M := fun (F : TForm) (q : P) (l : Fin 6) (i j : Fin 2) =>
      (o q).repr (T F q l (o q j)) i;
    let Energy := fun (F : TForm) (q : P) =>
      ∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2, ‖M F q l i j‖ ^ 2;
    let FiniteEnergy := fun (F : TForm) =>
      ∀ (l : Fin 6) (i j : Fin 2), MemLp (fun q => M F q l i j) 2 μ;
    (∀ (F : TForm) (q : P),
      Kappa F q = (∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2,
        (M F q l i j * M F q (ASDGeometry.complementaryPair l) j i).re) / (8 * Real.pi ^ 2) ∧
      (ASDClosedGraph.selfDualPart E g F q = 0 →
        Kappa F q = Energy F q / (8 * Real.pi ^ 2))) ∧
    (∀ F : TForm, FiniteEnergy F →
      Integrable (Kappa F) μ ∧ Integrable (Energy F) μ ∧
      ((∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F q = 0) →
        (∫ q, Kappa F q ∂μ) = (∫ q, Energy F q ∂μ) / (8 * Real.pi ^ 2))) ∧
    (∀ (x : S.Configuration) (F : TForm), Repr x F → FiniteEnergy F →
      Relation x (∫ q, Kappa F q ∂μ)) ∧
    ∀ (F : ℕ → TForm) (F₀ : TForm),
      (∀ n, FiniteEnergy (F n)) → FiniteEnergy F₀ →
      (∀ (l : Fin 6) (i j : Fin 2),
        Tendsto (fun n => eLpNorm (fun q => M (F n) q l i j - M F₀ q l i j) 2 μ) atTop (𝓝 0)) →
      Tendsto (fun n => eLpNorm (fun q => Kappa (F n) q - Kappa F₀ q) 1 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ q, Kappa (F n) q ∂μ) atTop (𝓝 (∫ q, Kappa F₀ q ∂μ)) := by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let g := S.metricData.metric
  let μ := S.measure
  let Kappa := ASDClosedGraph.curvatureKappaDensity E g
  dsimp only
  intro hν hGeom
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x c d hc hd
    obtain ⟨F, hF, _, rfl⟩ := hc
    obtain ⟨H, hH, _, rfl⟩ := hd
    obtain ⟨a, da, Ra, ha, hda, hRa, hFa⟩ := hF
    obtain ⟨b, db, Rb, hb, hdb, hRb, hFb⟩ := hH
    have hEq :=
      OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration.the_same_original_weak_curvature_is_determined_by_the_completed_configuration
        S hGeom x a b da db F H Ra Rb ha hb hda hdb hRa hRb hFa hFb
    apply integral_congr_ae
    filter_upwards [hEq] with q hq
    change Kappa F q = Kappa H q
    unfold Kappa ASDClosedGraph.curvatureKappaDensity
    congr 1
    unfold ASDClosedGraph.traceWedgeCoefficient
    dsimp only
    rw [hq.2.2]
  · intro x A F hF hCartan
    have hDensity (q : P) : Kappa F q = ASDConfiguration.kappaDensity E g A q :=
      smooth_kappa_agrees E g A F hCartan q
    refine ⟨hDensity, fun hInt => ⟨F, hF, ?_, ?_⟩⟩
    · exact hInt.congr (Eventually.of_forall fun q => (hDensity q).symm)
    · exact integral_congr_ae (Eventually.of_forall fun q => (hDensity q).symm)
  · intro F H U hU
    have hDensity : Kappa F =ᵐ[μ] Kappa H := by
      filter_upwards [hU] with q hq
      unfold Kappa ASDClosedGraph.curvatureKappaDensity
      apply congrArg (fun r : ℝ => r / _)
      unfold ASDClosedGraph.traceWedgeCoefficient
      apply congrArg Complex.re
      apply Finset.sum_congr rfl
      intro l _
      apply trace_conjugate_products (U q)
      · apply hq
      · apply hq
    exact ⟨hDensity, ⟨fun h => h.congr hDensity, fun h => h.congr hDensity.symm⟩,
      integral_congr_ae hDensity⟩
  · intro e o he hOr
    let TForm := ASDClosedGraph.TwoForm E
    let v := fun q i => e q (axis i)
    let a := fun (F : TForm) (q : P) (l : Fin 6) =>
      F q ![v q (ASDGeometry.pairFirst l),v q (ASDGeometry.pairSecond l)]
    let M := fun (F : TForm) (q : P) (l : Fin 6) (i j : Fin 2) =>
      (o q).repr (ASDAdjoint.AdjointFiber.toEnd _ (a F q l) (o q j)) i
    have hFormula (F : TForm) (q : P) : Kappa F q = coefficientTrace (M F) q / kappaScale :=
      kappa_in_physical_frame E g F q (e q) (o q) (he q) (hOr q)
    have hASD (F : TForm) (q : P) (h : ASDClosedGraph.selfDualPart E g F q = 0) :
        Kappa F q = coefficientEnergy (M F) q / kappaScale := by
      have hHodge :=
        (OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms.the_same_original_metric_hodge_respects_its_physical_frames_and_orbifold_two_forms
          S hν hGeom F).1 q (e q) (he q) (hOr q)
      have hsum : F q + ASDGeometry.hodgeAt G g q (F q) = 0 := by
        change (1 / 2 : ℝ) • (F q + ASDGeometry.hodgeAt G g q (F q)) = 0 at h
        exact (smul_eq_zero.mp h).resolve_left (by norm_num)
      have hComplement (l : Fin 6) : a F q (ASDGeometry.complementaryPair l) = -a F q l := by
        let vals : Fin 2 → TangentSpace (𝓡 4) q :=
          ![v q (ASDGeometry.pairFirst l),v q (ASDGeometry.pairSecond l)]
        have hval := congrArg (fun B => B vals) hsum
        simp only [ContinuousAlternatingMap.add_apply] at hval
        change a F q l + ASDGeometry.hodgeAt G g q (F q) vals = 0 at hval
        rw [show ASDGeometry.hodgeAt G g q (F q) vals =
          a F q (ASDGeometry.complementaryPair l) from hHodge l] at hval
        exact eq_neg_of_add_eq_zero_right hval
      rw [hFormula]
      congr 1
      unfold coefficientTrace coefficientEnergy
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact skew_adjoint_complement_coefficients (o q) _ _ (hComplement l) i j
    have hIntegrable (F : TForm) (hF : ∀ l i j, MemLp (fun q => M F q l i j) 2 μ) :
        Integrable (Kappa F) μ ∧ Integrable (coefficientEnergy (M F)) μ := by
      have h := trace_and_energy_integrable (M F) hF
      exact ⟨h.1.congr (Eventually.of_forall fun q => (hFormula F q).symm), h.2⟩
    refine ⟨fun F q => ⟨hFormula F q, hASD F q⟩, ?_, ?_, ?_⟩
    · intro F hF
      have hint := hIntegrable F hF
      refine ⟨hint.1, hint.2, fun h => ?_⟩
      have hEq : (∫ q, Kappa F q ∂μ) =
          ∫ q, coefficientEnergy (M F) q / kappaScale ∂μ :=
        integral_congr_ae (h.mono fun q hq => hASD F q hq)
      rw [hEq, integral_div]
      rfl
    · intro x F hF hEnergy
      exact ⟨F, hF, (hIntegrable F hEnergy).1, rfl⟩
    · intro F A hF hA hLim
      have ht := normalized_trace_tends_to_limit (fun n => M (F n)) (M A) hF hA hLim
      have hL1 : Tendsto (fun n => eLpNorm (fun q => Kappa (F n) q - Kappa A q) 1 μ)
          atTop (𝓝 0) := by simpa only [hFormula] using ht
      exact ⟨hL1, integral_tendsto_of_l1 (fun n => (hIntegrable (F n) (hF n)).1)
        (hIntegrable A hA).1 hL1⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy
