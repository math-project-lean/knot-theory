import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationTargetReturn

noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap
open scoped Topology BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002TargetFrameReturn
open OriginalASDRegularSourcePRO002RealizationTargetReturn

/-- The fixed, measurable target frame returns every bounded L2 row in its
actual range through one bounded linear map. This keeps the supplied frame
and literal pointwise row, so it can be composed with the same published IY. -/
theorem same_actual_target_frame_has_the_bounded_L2_return
    {P F E X i : Type*} [MeasurableSpace P] [Fintype i]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (mu : Measure P) (b : OrthonormalBasis i ℝ F)
    (frame : P → F →ₗᵢ[ℝ] E)
    (hColumns : ∀ a, AEStronglyMeasurable (fun q => frame q (b a)) mu)
    (J : X →L[ℝ] Lp E 2 mu)
    (hRange : ∀ x, ∀ᵐ q ∂mu, J x q ∈ Set.range (frame q)) :
    ∃ R : X →L[ℝ] Lp F 2 mu,
      (∀ x, (fun q => frame q (R x q)) =ᵐ[mu] J x) ∧
      (∀ x, ‖R x‖ = ‖J x‖) ∧ ‖R‖ ≤ ‖J‖ := by
  classical
  have hReturn (x : X) : ∃ f : Lp F 2 mu,
      (fun q => frame q (f q)) =ᵐ[mu] J x ∧ ‖f‖ = ‖J x‖ := by
    obtain ⟨f,hf,hnorm⟩ := same_frame_has_an_exact_L2_preimage mu b frame
      (J x) hColumns (Lp.memLp (J x)) (hRange x)
    refine ⟨f,hf,?_⟩
    simpa only [Lp.toLp_coeFn] using hnorm
  choose R hRead hNorm using hReturn
  have hAdd (x y : X) : R (x+y) = R x + R y := by
    apply Lp.ext
    have hXY : (fun q => J (x+y) q) =ᵐ[mu] fun q => J x q + J y q := by
      rw [map_add]
      exact Lp.coeFn_add _ _
    filter_upwards [hRead (x+y),hRead x,hRead y,hXY,Lp.coeFn_add (R x) (R y)]
      with q hxy hx hy hj hr
    apply (frame q).injective
    rw [hr]
    simp only [Pi.add_apply]
    rw [map_add,hxy,hx,hy,hj]
  have hSmul (a : ℝ) (x : X) : R (a • x) = a • R x := by
    apply Lp.ext
    have hAX : (fun q => J (a • x) q) =ᵐ[mu] fun q => a • J x q := by
      rw [map_smul]
      exact Lp.coeFn_smul _ _
    filter_upwards [hRead (a • x),hRead x,hAX,Lp.coeFn_smul a (R x)]
      with q hax hx hj hr
    apply (frame q).injective
    rw [hr]
    simp only [Pi.smul_apply]
    rw [map_smul,hax,hx,hj]
  let Rlin : X →ₗ[ℝ] Lp F 2 mu :=
    { toFun := R
      map_add' := hAdd
      map_smul' := fun a x => by simpa only [RingHom.id_apply] using hSmul a x }
  have hBound (x : X) : ‖Rlin x‖ ≤ ‖J‖ * ‖x‖ := by
    change ‖R x‖ ≤ _
    rw [hNorm]
    exact J.le_opNorm x
  let Rout := Rlin.mkContinuous ‖J‖ hBound
  exact ⟨Rout,hRead,hNorm,Rout.opNorm_le_bound (norm_nonneg J) hBound⟩

/-- The literal coefficient inverse of the same target frame is bounded on
all L2 rows. On rows in the actual frame range it is the exact inverse; for
arbitrary rows it gives the same frame's orthogonal projection. No source or
target carrier is changed and no new self-duality premise is imposed. -/
theorem same_actual_target_frame_has_its_bounded_coefficient_return
    {P F E X i : Type*} [MeasurableSpace P] [Fintype i]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (mu : Measure P) (b : OrthonormalBasis i ℝ F)
    (frame : P → F →ₗᵢ[ℝ] E)
    (hColumns : ∀ a, AEStronglyMeasurable (fun q => frame q (b a)) mu)
    (J : X →L[ℝ] Lp E 2 mu) :
    ∃ R : X →L[ℝ] Lp F 2 mu,
      (∀ x, (fun q => R x q) =ᵐ[mu]
        fun q => ∑ a, inner ℝ (frame q (b a)) (J x q) • b a) ∧
      ‖R‖ ≤ (Fintype.card i : ℝ) * ‖J‖ ∧
      (∀ x, (∀ᵐ q ∂mu, J x q ∈ Set.range (frame q)) →
        (fun q => frame q (R x q)) =ᵐ[mu] J x) := by
  classical
  let N : ℝ := Fintype.card i
  let row : X → P → F := fun x q => ∑ a, inner ℝ (frame q (b a)) (J x q) • b a
  have hMeas (x : X) : AEStronglyMeasurable (row x) mu :=
    Finset.univ.aestronglyMeasurable_fun_sum (fun a _ =>
      ((hColumns a).inner (Lp.memLp (J x)).aestronglyMeasurable).smul aestronglyMeasurable_const)
  have hPoint (q : P) (v : E) :
      ‖∑ a, inner ℝ (frame q (b a)) v • b a‖ ≤ N * ‖v‖ := by
    calc
      _ ≤ ∑ a, ‖inner ℝ (frame q (b a)) v • b a‖ := norm_sum_le _ _
      _ ≤ ∑ _a : i, ‖v‖ := by
        apply Finset.sum_le_sum
        intro a _
        rw [norm_smul,b.norm_eq_one,mul_one]
        simpa only [(frame q).norm_map,b.norm_eq_one,one_mul] using
          norm_inner_le_norm (frame q (b a)) v
      _ = _ := by simp [N]
  have hMem (x : X) : MemLp (row x) 2 mu :=
    (Lp.memLp (J x)).of_le_mul (hMeas x)
      (Filter.Eventually.of_forall (fun q => hPoint q (J x q)))
  let ret : X → Lp F 2 mu := fun x => (hMem x).toLp (row x)
  have hRead (x : X) : (fun q => ret x q) =ᵐ[mu] row x := (hMem x).coeFn_toLp
  have hNorm (x : X) : ‖ret x‖ ≤ N * ‖J x‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hRead x] with q hq
    rw [hq]
    exact hPoint q (J x q)
  have hAdd (x y : X) : ret (x+y) = ret x + ret y := by
    apply Lp.ext
    have hJ : (fun q => J (x+y) q) =ᵐ[mu] fun q => J x q + J y q := by
      rw [map_add]
      exact Lp.coeFn_add _ _
    filter_upwards [hRead (x+y),hRead x,hRead y,hJ,Lp.coeFn_add (ret x) (ret y)]
      with q hxy hx hy hj hr
    rw [hr]
    simp only [Pi.add_apply]
    rw [hxy,hx,hy]
    simp only [row,hj,inner_add_right,add_smul,Finset.sum_add_distrib]
  have hSmul (a : ℝ) (x : X) : ret (a • x) = a • ret x := by
    apply Lp.ext
    have hJ : (fun q => J (a • x) q) =ᵐ[mu] fun q => a • J x q := by
      rw [map_smul]
      exact Lp.coeFn_smul _ _
    filter_upwards [hRead (a • x),hRead x,hJ,Lp.coeFn_smul a (ret x)]
      with q hax hx hj hr
    rw [hr]
    simp only [Pi.smul_apply]
    rw [hax,hx]
    simp only [row,hj,inner_smul_right,smul_smul,Finset.smul_sum]
  let Rlin : X →ₗ[ℝ] Lp F 2 mu :=
    { toFun := ret
      map_add' := hAdd
      map_smul' := fun a x => by simpa only [RingHom.id_apply] using hSmul a x }
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hBound (x : X) : ‖Rlin x‖ ≤ (N * ‖J‖) * ‖x‖ :=
    (hNorm x).trans ((mul_le_mul_of_nonneg_left (J.le_opNorm x) hN).trans_eq
      (mul_assoc N ‖J‖ ‖x‖).symm)
  let R := Rlin.mkContinuous (N * ‖J‖) hBound
  refine ⟨R,hRead,R.opNorm_le_bound (mul_nonneg hN (norm_nonneg J)) hBound,?_⟩
  intro x hRange
  filter_upwards [hRead x,hRange] with q hq hRangeq
  change frame q (ret x q) = J x q
  rw [hq]
  obtain ⟨v,hv⟩ := hRangeq
  change frame q (∑ a, inner ℝ (frame q (b a)) (J x q) • b a) = J x q
  rw [←hv]
  simp only [LinearIsometry.inner_map_map,b.sum_repr']

/-- Two independently returned actual tensor rows combine into the same
scalar plus two-tensor L2 row by fixed linear inclusions. -/
theorem same_two_L2_returns_have_the_literal_product_row
    {P X E F : Type*} [MeasurableSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mu : Measure P) (J0 : X →L[ℝ] Lp E 2 mu) (J2 : X →L[ℝ] Lp F 2 mu) :
    ∃ J : X →L[ℝ] Lp (WithLp 2 (E × F)) 2 mu,
      ∀ x, (fun q => J x q) =ᵐ[mu] fun q => WithLp.toLp 2 (J0 x q,J2 x q) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm
  let i0 : E →L[ℝ] WithLp 2 (E × F) :=
    e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E F)
  let i2 : F →L[ℝ] WithLp 2 (E × F) :=
    e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E F)
  let J := (i0.compLpL 2 mu).comp J0 + (i2.compLpL 2 mu).comp J2
  refine ⟨J,?_⟩
  intro x
  filter_upwards [Lp.coeFn_add (i0.compLpL 2 mu (J0 x)) (i2.compLpL 2 mu (J2 x)),
    i0.coeFn_compLpL (J0 x),i2.coeFn_compLpL (J2 x)] with q hs h0 h2
  change (i0.compLpL 2 mu (J0 x) + i2.compLpL 2 mu (J2 x)) q = _
  rw [hs]
  simp only [Pi.add_apply]
  rw [h0,h2]
  change WithLp.toLp 2 (J0 x q,0) + WithLp.toLp 2 (0,J2 x q) = _
  exact congrArg (WithLp.toLp 2) (by simp)

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002TargetFrameReturn
