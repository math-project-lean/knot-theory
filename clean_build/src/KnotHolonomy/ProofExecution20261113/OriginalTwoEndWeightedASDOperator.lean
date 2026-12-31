import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombCutoff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Compact.Basic

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set ContinuousLinearMap Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators Matrix _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace KnotHolonomy.ProofExecution20261113.OriginalTwoEndWeightedASDOperator
universe u v w z

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"AGY11:{stage}:NOT_PASS {stamp}"
  IO.FS.withFile "AGY11_BOUNDARIES.log" .append fun out => do
    out.putStrLn message
    out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem compact_transport {E : Type*} {F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (S : E ≃L[ℝ] F) (d : E →L[ℝ] E) (dw : F →L[ℝ] F)
    (h : ∀ x, dw (S x) = S (d x)) : IsCompactOperator d ↔ IsCompactOperator dw := by
  have hw : dw = S.toContinuousLinearMap.comp (d.comp S.symm.toContinuousLinearMap) := by
    ext x
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using h (S.symm x)
  have hd : d = S.symm.toContinuousLinearMap.comp (dw.comp S.toContinuousLinearMap) := by
    ext x
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using congrArg S.symm (h x).symm
  constructor
  · intro hc
    rw [hw]
    exact (hc.comp_clm S.symm.toContinuousLinearMap).clm_comp S.toContinuousLinearMap
  · intro hc
    rw [hd]
    exact (hc.comp_clm S.toContinuousLinearMap).clm_comp S.symm.toContinuousLinearMap


run_cmd recordBoundary "AGY11_DECL_0_BEGIN"

 theorem literal_rescaled_asd_local_operator_has_original_reducible_and_central_end_shifts :
∀ n m : ℕ,
  let E := EuclideanSpace ℝ (Fin n);
  let F := EuclideanSpace ℝ (Fin m);
  ∀ (O R C : Set E4), IsOpen O → IsOpen R → IsOpen C → R ⊆ O → C ⊆ O →
    ∀ (φ : E4 → ℝ) (δ : ℝ),
      ContDiffOn ℝ ∞ φ O → (∀ x ∈ O, 0 < φ x) → 0 < δ →
      (∀ x ∈ R, φ x = Real.exp (-δ * x 0)) → (∀ x ∈ C, φ x = 1) →
      ∀ (A : Fin 4 → E4 → E →L[ℝ] F) (B : E4 → E →L[ℝ] F)
        (K : (E4 → E) → E4 → F) (u : E4 → E), ContDiffOn ℝ ∞ u O →
        let localOp := fun (v : E4 → E) (x : E4) =>
          (∑ i : Fin 4, A i x (fderiv ℝ v x (basis i))) + B x (v x);
        let q := fun x : E4 => (φ x)⁻¹ •
          (localOp (fun y => φ y • u y) x + K (fun y => φ y • u y) x);
        let nonlocalTerm := fun x : E4 => (φ x)⁻¹ • K (fun y => φ y • u y) x;
        (∀ x ∈ O, q x = localOp u x +
          (∑ i : Fin 4, (fderiv ℝ (fun y => Real.log (φ y)) x (basis i)) • A i x (u x)) +
          nonlocalTerm x) ∧
        (∀ x ∈ R, q x = localOp u x - δ • A 0 x (u x) + nonlocalTerm x) ∧
        (∀ x ∈ C, q x = localOp u x + nonlocalTerm x)
 := by
  intro n m E F O R C hO hR hC hRO hCO φ δ hφ hpos _hδ hφR hφC A B K u hu localOp q nonlocalTerm
  have hprod (x : E4) (hx : x ∈ O) (i : Fin 4) :
      fderiv ℝ (fun y => φ y • u y) x (basis i) =
        φ x • fderiv ℝ u x (basis i) + (fderiv ℝ φ x (basis i)) • u x := by
    rw [fderiv_fun_smul ((hφ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
      ((hu.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))]
    rfl
  have hlog (x : E4) (hx : x ∈ O) :
      fderiv ℝ (fun y => Real.log (φ y)) x = (φ x)⁻¹ • fderiv ℝ φ x :=
    (((hφ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.log (hpos x hx).ne').fderiv
  have hlocal (x : E4) (hx : x ∈ O) :
      (φ x)⁻¹ • localOp (fun y => φ y • u y) x = localOp u x +
        ∑ i : Fin 4, ((φ x)⁻¹ * fderiv ℝ φ x (basis i)) • A i x (u x) := by
    change (φ x)⁻¹ • ((∑ i : Fin 4, A i x (fderiv ℝ (fun y => φ y • u y) x (basis i))) +
      B x (φ x • u x)) = ((∑ i : Fin 4, A i x (fderiv ℝ u x (basis i))) + B x (u x)) + _
    simp only [hprod x hx, map_add, map_smul, smul_add, Finset.smul_sum, smul_smul,
      inv_mul_cancel₀ (hpos x hx).ne', one_smul, Finset.sum_add_distrib]
    abel
  have hformula (x : E4) (hx : x ∈ O) : q x = localOp u x +
      (∑ i : Fin 4, (fderiv ℝ (fun y => Real.log (φ y)) x (basis i)) • A i x (u x)) + nonlocalTerm x := by
    change (φ x)⁻¹ • (localOp (fun y => φ y • u y) x + K (fun y => φ y • u y) x) = _
    rw [smul_add, hlocal x hx]
    rw [hlog x hx]
    rfl
  refine ⟨hformula, ?_, ?_⟩
  · intro x hx
    have he : (fun y => Real.log (φ y)) =ᶠ[𝓝 x] (fun y : E4 => -δ * y 0) := by
      filter_upwards [hR.mem_nhds hx] with y hy
      rw [hφR y hy, Real.log_exp]
    have hd : HasFDerivAt (fun y : E4 => -δ * y 0)
        ((-δ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.const_smul (-δ)
    have hr : fderiv ℝ (fun y => Real.log (φ y)) x = (-δ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) :=
      (he.fderiv_eq).trans hd.fderiv
    have hb (i : Fin 4) : fderiv ℝ (fun y => Real.log (φ y)) x (basis i) = if i = 0 then -δ else 0 := by
      rw [hr]
      by_cases hi : i = 0
      · subst i; simp [basis, EuclideanSpace.basisFun_apply, PiLp.single_apply]
      · simp [basis, EuclideanSpace.basisFun_apply, PiLp.single_apply, hi, Ne.symm hi]
    have hs : (∑ i : Fin 4, (fderiv ℝ (fun y => Real.log (φ y)) x (basis i)) • A i x (u x)) = -δ • A 0 x (u x) := by
      simp [hb, ite_smul]
    rw [hformula x (hRO hx), hs]
    simp only [neg_smul, sub_eq_add_neg]
  · intro x hx
    have he : (fun y => Real.log (φ y)) =ᶠ[𝓝 x] (fun _ : E4 => (0 : ℝ)) := by
      filter_upwards [hC.mem_nhds hx] with y hy
      rw [hφC y hy, Real.log_one]
    have hd : fderiv ℝ (fun y => Real.log (φ y)) x = 0 :=
      calc
        _ = fderiv ℝ (fun _ : E4 => (0 : ℝ)) x := he.fderiv_eq
        _ = 0 := by simp
    rw [hformula x (hCO hx)]
    simp only [hd, zero_apply, zero_smul, Finset.sum_const_zero, add_zero]


run_cmd recordBoundary "AGY11_DECL_1_BEGIN"

 theorem original_weak_coulomb_graph_accepts_the_same_local_weight_and_inverse :
let μ : Measure E4 := volume;
  let S := fun (ξ : Fin 4 → ℝ) =>
    (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
       -ξ 1,  ξ 0, -ξ 3,  ξ 2;
       -ξ 2,  ξ 3,  ξ 0, -ξ 1;
       -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
  let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
  let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
  ∀ (p p' r r' : ENNReal)
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r'],
    p ≤ r →
    let X := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph p p' r r';
    ∀ (O : Set E4), IsOpen O →
    ∀ (φ η : E4 → ℝ), ContDiff ℝ ∞ φ → (∀ x, 0 < φ x) →
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ O →
      ∀ (u : Fin 4 → E4 → ℝ) (v : Fin 4 → Fin 4 → E4 → ℝ),
        (∀ i : Fin 4, MemLp (u i) r (μ.restrict O)) →
        (∀ j i : Fin 4, MemLp (v j i) p (μ.restrict O)) →
        (∀ (i j : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ O →
            Integrable (fun x : E4 => v j i x * φ x) (μ.restrict O) ∧
            Integrable (fun x : E4 => u i x * D φ j x) (μ.restrict O) ∧
            (∫ x : E4, v j i x * φ x ∂(μ.restrict O)) =
              -(∫ x : E4, u i x * D φ j x ∂(μ.restrict O))) →
        ∀ e : Bool,
          let g := fun x : E4 => if e then φ x else (φ x)⁻¹;
          let χ := fun x : E4 => η x * g x;
          ∃ w : X,
            (∀ i, (fun x : E4 => (WithLp.ofLp w.1).1 i x) =ᵐ[μ]
              (fun x : E4 => χ x * u i x)) ∧
            (∀ j i, (fun x : E4 => (WithLp.ofLp w.1).2 j i x) =ᵐ[μ]
              (fun x : E4 => χ x * v j i x +
                (D η j x * g x + η x * D g j x) * u i x)) ∧
            (∀ a : Fin 4,
              (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * (WithLp.ofLp w.1).2 j i x) =ᵐ[μ]
              (fun x : E4 =>
                χ x * (∑ j : Fin 4, ∑ i : Fin 4, A j a i * v j i x) +
                (∑ j : Fin 4, ∑ i : Fin 4, A j a i *
                  (D η j x * g x + η x * D g j x) * u i x)))
 := by
  intro μ S A D p p' r r' hp hp' hr hr' hpp hrr hpr X O hO φ η hφ hpos hη hηc hηO u v hu hv hweak e g χ
  have hg : ContDiff ℝ ∞ g := by
    cases e
    · exact hφ.inv (fun x => (hpos x).ne')
    · exact hφ
  have hχ : ContDiff ℝ ∞ χ := hη.mul hg
  have hχc : HasCompactSupport χ := hηc.mul_right
  have hχO : tsupport χ ⊆ O := tsupport_mul_subset_left.trans hηO
  have hdχ (j : Fin 4) (x : E4) : fderiv ℝ χ x (basis j) = D η j x * g x + η x * D g j x := by
    change fderiv ℝ (fun y => η y * g y) x (basis j) = _
    rw [fderiv_fun_mul (hη.differentiable (by simp) x) (hg.differentiable (by simp) x)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  obtain ⟨w, hw, hd, hrow⟩ := FourCoordinateWeakCoulombCutoff.original_weak_coulomb_cutoff_graph_and_commutator
    p p' r r' hpr O hO χ hχ hχc hχO u v hu hv hweak
  refine ⟨w, hw, ?_, ?_⟩
  · intro j i
    simpa only [hdχ] using hd j i
  · intro a
    simpa only [hdχ] using hrow a


run_cmd recordBoundary "AGY11_DECL_2_BEGIN"

 theorem same_two_sided_asd_parametrix_and_fredholm_index_transport_under_weight :
∀ (X : Type u) (Xw : Type v) (Y : Type w) (Yw : Type z),
  ∀ [NormedAddCommGroup X] [NormedAddCommGroup Xw]
    [NormedAddCommGroup Y] [NormedAddCommGroup Yw]
    [NormedSpace ℝ X] [NormedSpace ℝ Xw] [NormedSpace ℝ Y] [NormedSpace ℝ Yw]
    [CompleteSpace X] [CompleteSpace Xw] [CompleteSpace Y] [CompleteSpace Yw],
  ∀ (S : X ≃L[ℝ] Xw) (T : Y ≃L[ℝ] Yw) (P : Xw →L[ℝ] Yw),
    let Q : X →L[ℝ] Y := T.symm.toContinuousLinearMap.comp (P.comp S.toContinuousLinearMap);
    (∀ (x : X), Q x = 0 ↔ P (S x) = 0) ∧
    (IsClosed (Q.range : Set Y) ↔ IsClosed (P.range : Set Yw)) ∧
    (Q.IsFredholm ↔ P.IsFredholm) ∧
    (P.IsFredholm → Q.index = P.index) ∧
    ∀ W : Y →L[ℝ] X,
      let Ww : Yw →L[ℝ] Xw := S.toContinuousLinearMap.comp (W.comp T.symm.toContinuousLinearMap);
      let dX := ContinuousLinearMap.id ℝ X - W.comp Q;
      let dY := ContinuousLinearMap.id ℝ Y - Q.comp W;
      let dXw := ContinuousLinearMap.id ℝ Xw - Ww.comp P;
      let dYw := ContinuousLinearMap.id ℝ Yw - P.comp Ww;
      (∀ x : X, dXw (S x) = S (dX x)) ∧
      (∀ y : Y, dYw (T y) = T (dY y)) ∧
      (IsCompactOperator dX ↔ IsCompactOperator dXw) ∧
      (IsCompactOperator dY ↔ IsCompactOperator dYw)
 := by
  intro X Xw Y Yw iX iXw iY iYw sX sXw sY sYw cX cXw cY cYw S T P Q
  have hk (x : X) : Q x = 0 ↔ P (S x) = 0 := by
    change T.symm (P (S x)) = 0 ↔ P (S x) = 0
    exact T.symm.map_eq_zero_iff
  have hrange : (Q.range : Set Y) = T ⁻¹' (P.range : Set Yw) := by
    ext y
    change (∃ x, Q x = y) ↔ ∃ xw, P xw = T y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨S x, by simp [Q]⟩
    · rintro ⟨xw, hxw⟩
      exact ⟨S.symm xw, by simp [Q, hxw]⟩
  have hclosed : IsClosed (Q.range : Set Y) ↔ IsClosed (P.range : Set Yw) := by
    rw [hrange]
    exact T.toHomeomorph.isClosed_preimage
  have hFred : Q.IsFredholm ↔ P.IsFredholm := by
    dsimp only [Q]
    rw [ContinuousLinearMap.isFredholm_equiv_comp, ContinuousLinearMap.isFredholm_comp_equiv]
  have hindex : P.IsFredholm → Q.index = P.index := by
    intro hP
    have hS : S.toContinuousLinearMap.index = 0 := LinearMap.index_of_bijective S.bijective
    have hT : T.symm.toContinuousLinearMap.index = 0 := LinearMap.index_of_bijective T.symm.bijective
    change (T.symm.toContinuousLinearMap.comp (P.comp S.toContinuousLinearMap)).index = P.index
    rw [T.symm.isFredholm.index_comp (hP.comp S.isFredholm), hP.index_comp S.isFredholm, hS, hT, zero_add, add_zero]
  refine ⟨hk, hclosed, hFred, hindex, ?_⟩
  intro W Ww dX dY dXw dYw
  have hdX (x : X) : dXw (S x) = S (dX x) := by
    simp [dXw, dX, Ww, Q]
  have hdY (y : Y) : dYw (T y) = T (dY y) := by
    simp [dYw, dY, Ww, Q]
  exact ⟨hdX, hdY, compact_transport S dX dXw hdX, compact_transport T dY dYw hdY⟩




run_cmd recordBoundary "AGY11_SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalTwoEndWeightedASDOperator
