import KnotHolonomy.ProofExecution20261113.TensorHSBasisChange

noncomputable section
open Set Function
open KnotHolonomy.ProofExecution20261113
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherTensorDeckCoordinates
universe u v

/-- The literal Hilbert--Schmidt tensor coordinates preserve their norm
under simultaneous orthogonal source and fiber changes in every rank. -/
theorem same_tensor_coordinate_norm_is_preserved_by_orthogonal_frame_action
    {n r p : ℕ} {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (bE : OrthonormalBasis (Fin n) ℝ E) (bF : OrthonormalBasis (Fin r) ℝ F)
    (D : E ≃ₗᵢ[ℝ] E) (rho : F ≃ₗᵢ[ℝ] F)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F) :
    ‖TensorHSReadout.coord bE bF
      (rho.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        (T.compContinuousLinearMap (fun _ => D.symm.toContinuousLinearEquiv.toContinuousLinearMap)))‖ =
      ‖TensorHSReadout.coord bE bF T‖ := by
  have hSq :
      ‖TensorHSReadout.coord bE bF
        (rho.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ => D.symm.toContinuousLinearEquiv.toContinuousLinearMap)))‖ ^ 2 =
        ‖TensorHSReadout.coord (bE.map D.symm) bF T‖ ^ 2 := by
    rw [TensorHSReadout.coord_norm_sq,TensorHSReadout.coord_norm_sq]
    apply Finset.sum_congr rfl
    intro a _
    simp
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq).trans
    (TensorHSBasisChange.coord_norm_basis_independent bE (bE.map D.symm) bF bF T).symm

/-- Any given continuous tensor-coordinate equivalence with the literal
Hilbert--Schmidt values carries the induced orthogonal frame action as a
linear isometric equivalence. The given coordinate map is retained. -/
theorem same_given_tensor_coordinates_carry_induced_orthogonal_frame_actions
    {n r p : ℕ} {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (bE : OrthonormalBasis (Fin n) ℝ E) (bF : OrthonormalBasis (Fin r) ℝ F)
    (coord : (ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F) ≃L[ℝ]
      EuclideanSpace ℝ (TensorHSReadout.Index n r p))
    (hCoord : ∀ T, coord T = TensorHSReadout.coord bE bF T) :
    ∃ lift : (E ≃ₗᵢ[ℝ] E) → (F ≃ₗᵢ[ℝ] F) →
      (EuclideanSpace ℝ (TensorHSReadout.Index n r p) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (TensorHSReadout.Index n r p)),
      ∀ (D : E ≃ₗᵢ[ℝ] E) (rho : F ≃ₗᵢ[ℝ] F)
        (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F),
        lift D rho (coord T) = coord
          (rho.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
            (T.compContinuousLinearMap (fun _ =>
              D.symm.toContinuousLinearEquiv.toContinuousLinearMap))) := by
  let phi := fun (D : E ≃ₗᵢ[ℝ] E) (rho : F ≃ₗᵢ[ℝ] F) =>
    ((coord.symm.trans
      (ContinuousLinearEquiv.continuousMultilinearMapCongrLeft F
        (fun _ : Fin p => D.symm.toContinuousLinearEquiv))).trans
      (rho.toContinuousLinearEquiv.continuousMultilinearMapCongrRight
        (fun _ : Fin p => E))).trans coord
  have hNorm (D : E ≃ₗᵢ[ℝ] E) (rho : F ≃ₗᵢ[ℝ] F)
      (a : EuclideanSpace ℝ (TensorHSReadout.Index n r p)) : ‖phi D rho a‖ = ‖a‖ := by
    change ‖coord
      (rho.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        ((coord.symm a).compContinuousLinearMap (fun _ =>
          D.symm.toContinuousLinearEquiv.toContinuousLinearMap)))‖ = ‖a‖
    rw [hCoord,same_tensor_coordinate_norm_is_preserved_by_orthogonal_frame_action]
    rw [← hCoord,coord.apply_symm_apply]
  let lift := fun (D : E ≃ₗᵢ[ℝ] E) (rho : F ≃ₗᵢ[ℝ] F) =>
    ({ toLinearEquiv := (phi D rho).toLinearEquiv
       norm_map' := hNorm D rho } :
      EuclideanSpace ℝ (TensorHSReadout.Index n r p) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (TensorHSReadout.Index n r p))
  refine ⟨lift,?_⟩
  intro D rho T
  change coord
    (rho.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
      ((coord.symm (coord T)).compContinuousLinearMap (fun _ =>
        D.symm.toContinuousLinearEquiv.toContinuousLinearMap))) = _
  rw [coord.symm_apply_apply]

/-- The induced coordinate action respects the literal product law, so it
can be used on the image of the original finite deck subgroup. -/
theorem same_given_tensor_coordinates_carry_the_literal_frame_group_action
    {n r p : ℕ} {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (bE : OrthonormalBasis (Fin n) ℝ E) (bF : OrthonormalBasis (Fin r) ℝ F)
    (coord : (ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F) ≃L[ℝ]
      EuclideanSpace ℝ (TensorHSReadout.Index n r p))
    (hCoord : ∀ T, coord T = TensorHSReadout.coord bE bF T) :
    ∃ lift : ((E ≃ₗᵢ[ℝ] E) × (F ≃ₗᵢ[ℝ] F)) →*
      (EuclideanSpace ℝ (TensorHSReadout.Index n r p) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (TensorHSReadout.Index n r p)),
      ∀ (g : (E ≃ₗᵢ[ℝ] E) × (F ≃ₗᵢ[ℝ] F))
        (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F),
        lift g (coord T) = coord
          (g.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
            (T.compContinuousLinearMap (fun _ =>
              g.1.symm.toContinuousLinearEquiv.toContinuousLinearMap))) := by
  obtain ⟨act,hAct⟩ :=
    same_given_tensor_coordinates_carry_induced_orthogonal_frame_actions bE bF coord hCoord
  have hOne (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F) :
      act 1 1 (coord T) = coord T := by
    rw [hAct]
    congr 1
  have hMul (g h : (E ≃ₗᵢ[ℝ] E) × (F ≃ₗᵢ[ℝ] F))
      (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F) :
      act (g * h).1 (g * h).2 (coord T) = act g.1 g.2 (act h.1 h.2 (coord T)) := by
    rw [hAct (g * h).1 (g * h).2 T,hAct h.1 h.2 T,hAct]
    congr 1
  let lift : ((E ≃ₗᵢ[ℝ] E) × (F ≃ₗᵢ[ℝ] F)) →*
      (EuclideanSpace ℝ (TensorHSReadout.Index n r p) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (TensorHSReadout.Index n r p)) :=
    { toFun := fun g => act g.1 g.2
      map_one' := by
        apply LinearIsometryEquiv.ext
        intro a
        change act 1 1 a = a
        simpa only [coord.apply_symm_apply] using hOne (coord.symm a)
      map_mul' := by
        intro g h
        apply LinearIsometryEquiv.ext
        intro a
        change act (g * h).1 (g * h).2 a = act g.1 g.2 (act h.1 h.2 a)
        simpa only [coord.apply_symm_apply] using hMul g h (coord.symm a) }
  exact ⟨lift,fun g T => hAct g.1 g.2 T⟩

/-- The fixed full-cover coefficient formula is exactly the standard
Hilbert--Schmidt readout, including its original coordinate indexing. -/
theorem same_literal_full_cover_coordinates_equal_the_standard_tensor_readout
    {n r p : ℕ} {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (bF : OrthonormalBasis (Fin r) ℝ F)
    (coord : (ContinuousMultilinearMap ℝ (fun _ : Fin p => EuclideanSpace ℝ (Fin n)) F) ≃L[ℝ]
      EuclideanSpace ℝ (TensorHSReadout.Index n r p))
    (hLiteral : ∀ (T : ContinuousMultilinearMap ℝ
        (fun _ : Fin p => EuclideanSpace ℝ (Fin n)) F)
      (a : TensorHSReadout.Index n r p),
      (coord T).ofLp a = (bF.repr
        (T (fun j => EuclideanSpace.single (a.1 j) (1 : ℝ)))).ofLp a.2) :
    ∀ T, coord T = TensorHSReadout.coord (EuclideanSpace.basisFun (Fin n) ℝ) bF T := by
  intro T
  ext a
  change (coord T).ofLp a =
    (TensorHSReadout.coord (EuclideanSpace.basisFun (Fin n) ℝ) bF T).ofLp a
  rw [hLiteral,TensorHSReadout.coord_apply]
  simp only [EuclideanSpace.basisFun_apply,OrthonormalBasis.repr_apply_apply,real_inner_comm]


/-- The original finite source/fiber deck subgroup has a finite image in the
same source coordinates and the given literal all-rank tensor coordinates.
The source action is unchanged; only its required tensor representation is
formed, rather than using the rank-zero fiber action at higher rank. -/
theorem same_finite_deck_subgroup_has_its_literal_all_rank_coordinate_image
    {n r p : ℕ} {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (bE : OrthonormalBasis (Fin n) ℝ E) (bF : OrthonormalBasis (Fin r) ℝ F)
    (coord : (ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F) ≃L[ℝ]
      EuclideanSpace ℝ (TensorHSReadout.Index n r p))
    (hCoord : ∀ T, coord T = TensorHSReadout.coord bE bF T)
    (Gamma : Subgroup ((E ≃ₗᵢ[ℝ] E) × (F ≃ₗᵢ[ℝ] F))) [Fintype Gamma] :
    ∃ Phi : ((E ≃ₗᵢ[ℝ] E) × (F ≃ₗᵢ[ℝ] F)) →*
        ((E ≃ₗᵢ[ℝ] E) × (EuclideanSpace ℝ (TensorHSReadout.Index n r p) ≃ₗᵢ[ℝ]
          EuclideanSpace ℝ (TensorHSReadout.Index n r p))),
      (∀ g, (Phi g).1 = g.1) ∧
      (∀ (g : (E ≃ₗᵢ[ℝ] E) × (F ≃ₗᵢ[ℝ] F))
        (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F),
        (Phi g).2 (coord T) = coord
          (g.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
            (T.compContinuousLinearMap (fun _ =>
              g.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) ∧
      (↑(Gamma.map Phi) : Set ((E ≃ₗᵢ[ℝ] E) ×
        (EuclideanSpace ℝ (TensorHSReadout.Index n r p) ≃ₗᵢ[ℝ]
          EuclideanSpace ℝ (TensorHSReadout.Index n r p)))).Finite := by
  classical
  obtain ⟨lift,hLift⟩ :=
    same_given_tensor_coordinates_carry_the_literal_frame_group_action bE bF coord hCoord
  let Phi := (MonoidHom.fst (E ≃ₗᵢ[ℝ] E) (F ≃ₗᵢ[ℝ] F)).prod lift
  refine ⟨Phi,fun _ => rfl,fun g T => hLift g T,?_⟩
  rw [Subgroup.coe_map]
  have hFinite : (Gamma : Set ((E ≃ₗᵢ[ℝ] E) × (F ≃ₗᵢ[ℝ] F))).Finite :=
    Set.finite_coe_iff.mp (inferInstance : Finite Gamma)
  exact hFinite.image Phi

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherTensorDeckCoordinates
