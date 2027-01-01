import KnotHolonomy.ContractRevision20261029.ActualRegularCompactRemainder

/-! Only the coercive direction needed after compactness of the original
boundary graph.  Reuses the already verified compact-remainder argument.
The compactness premise below is an explicit intermediate obligation;
this file does not assert compactness or a gap for the actual Hessian.
No spectral theorem or self-adjointness is needed for this direction. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ClosedGraphCompactGap
open KnotHolonomy.ContractRevision20261029.ActualRegularCompactRemainder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem closedGraph_gap_of_compact_fst
    (G : Submodule ℝ (E × E)) (hG : IsClosed (G : Set (E × E)))
    (hcompact : IsCompactOperator ((ContinuousLinearMap.fst ℝ E E).comp G.subtypeL)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : E, (u,v) ∈ G →
      (∀ z : E, (z,0) ∈ G → inner ℝ z u = 0) → ‖u‖ ≤ C * ‖v‖ := by
  letI : CompleteSpace G := hG.completeSpace_coe
  let J : G →L[ℝ] E := (ContinuousLinearMap.fst ℝ E E).comp G.subtypeL
  let L : G →L[ℝ] E := (ContinuousLinearMap.snd ℝ E E).comp G.subtypeL
  let K : Submodule ℝ E := G.comap (LinearMap.inl ℝ E E)
  let N : Submodule ℝ G := Kᗮ.comap J.toLinearMap
  have hN : IsClosed (N : Set G) := K.isClosed_orthogonal.preimage J.continuous
  letI : CompleteSpace N := hN.completeSpace_coe
  let L0 : N →L[ℝ] E := L.comp N.subtypeL
  let J0 : N →L[ℝ] E := J.comp N.subtypeL
  have hJ0 : IsCompactOperator J0 := hcompact.comp_clm N.subtypeL
  have hinj : Injective L0 := by
    intro x y hxy
    have hker : J (x.val - y.val) ∈ K := by
      change (J (x.val-y.val),0) ∈ G
      have hz := (x.val-y.val).property
      have hv : (x.val-y.val).val.2 = 0 := by
        change L x.val - L y.val = 0
        change L x.val = L y.val at hxy
        exact sub_eq_zero.mpr hxy
      change ((x.val-y.val).val.1,0) ∈ G
      simpa only [← hv] using hz
    have horth : J (x.val-y.val) ∈ Kᗮ := by
      rw [map_sub]
      exact Kᗮ.sub_mem x.property y.property
    have hzero : J (x.val-y.val) = 0 :=
      Submodule.disjoint_def.mp K.orthogonal_disjoint _ hker horth
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change J x.val = J y.val
      exact sub_eq_zero.mp (by simpa only [map_sub] using hzero)
    · exact hxy
  have hbound (x : N) : ‖x‖ ≤ (1 : ℝ) * (‖L0 x‖ + ‖J0 x‖) := by
    change max ‖J x.val‖ ‖L x.val‖ ≤ 1 * (‖L x.val‖ + ‖J x.val‖)
    rw [one_mul]
    exact max_le (le_add_of_nonneg_left (norm_nonneg _))
      (le_add_of_nonneg_right (norm_nonneg _))
  obtain ⟨D,hD⟩ := antilipschitz_of_injective_compact_remainder
    (X := N) (Y := E) (Z := E) L0 J0 hJ0 1 (by norm_num) hbound hinj
  refine ⟨(D : ℝ)+1,by positivity,?_⟩
  intro u v huv hu
  let x : G := ⟨(u,v),huv⟩
  have hxN : x ∈ N := by
    change J x ∈ Kᗮ
    intro z hz
    exact hu z hz
  have hd : ‖(⟨x,hxN⟩ : N)‖ ≤ (D : ℝ) * ‖L0 ⟨x,hxN⟩‖ := by
    exact AntilipschitzWith.le_mul_norm (f := (L0 : N → E)) hD (map_zero L0) (⟨x,hxN⟩ : N)
  have huNorm : ‖u‖ ≤ ‖(⟨x,hxN⟩ : N)‖ := le_max_left _ _
  change ‖(⟨x,hxN⟩ : N)‖ ≤ (D : ℝ) * ‖v‖ at hd
  exact (huNorm.trans hd).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (by norm_num : (0 : ℝ) ≤ 1)) (norm_nonneg v))

#print axioms closedGraph_gap_of_compact_fst
end KnotHolonomy.ContractRevision20261030.ClosedGraphCompactGap
end
