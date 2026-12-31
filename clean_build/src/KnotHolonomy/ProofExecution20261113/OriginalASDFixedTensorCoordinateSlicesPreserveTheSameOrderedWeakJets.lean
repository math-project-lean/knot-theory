import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalConnectionIncrementsHaveTheirSameUnweightedNormalizedWeakJets

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFixedTensorCoordinateSlicesPreserveTheSameOrderedWeakJets

theorem the_actual_tensor_coordinate_slices_preserve_ordered_weak_jets_and_local_l2_energy :
∀ (r : ℕ),
  let V := EuclideanSpace ℝ (Fin 4);
  let F := EuclideanSpace ℝ (Fin r);
  let I := fun p : ℕ => TensorHSReadout.Index 4 r p;
  let J := fun p => EuclideanSpace ℝ (I p);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let vol := (volume : Measure V);
  let Test := fun (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (O : Set V) (v : V → H) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let Weak := fun (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (O : Set V) (k : ℕ) (a : List (Fin 4) → Lp H 2 (vol.restrict O)) =>
    ∀ word (i : Fin 4), word.length < k → ∀ v : V → H, Test H O v →
      (∫ z : V, inner ℝ (a (i :: word) z) (v z) ∂(vol.restrict O)) =
        -(∫ z : V, inner ℝ (a word z) (fderiv ℝ v z (dir i)) ∂(vol.restrict O));
  ∃ take : (p : ℕ) → (Fin p → Fin 4) → J p →L[ℝ] F,
    (∀ p a v i, (take p a v).ofLp i = v.ofLp (a,i)) ∧
    (∀ p a, ‖take p a‖ ≤ 1) ∧
    ∀ (p : ℕ) (a : Fin p → Fin 4) (O : Set V) (k : ℕ)
      (jet : List (Fin 4) → Lp (J p) 2 (vol.restrict O)),
      Weak (J p) O k jet →
      let out := fun w => (take p a).compLp (jet w);
      Weak F O k out ∧
      (∀ word, (fun z : V => out word z) =ᵐ[vol.restrict O] fun z => take p a (jet word z)) ∧
      (∀ word, ‖out word‖ ≤ ‖jet word‖) ∧
      ∀ (m : Measure V), m ≪ vol.restrict O →
        ∀ (word : List (Fin 4)) (v : Lp (J p) 2 m),
          ((fun z : V => v z) =ᵐ[m] fun z => jet word z) →
          let w := (take p a).compLp v;
          ((fun z : V => w z) =ᵐ[m] fun z => out word z) ∧ ‖w‖ ≤ ‖v‖ := by

  classical
  intro r V F I J dir vol Test Weak
  let take (p : ℕ) (a : Fin p → Fin 4) : J p →L[ℝ] F :=
    ({ toFun := fun v => WithLp.toLp 2 (fun i : Fin r => v.ofLp (a,i))
       map_add' := by intro v u; apply PiLp.ext; intro i; rfl
       map_smul' := by intro t v; apply PiLp.ext; intro i; rfl } :
      J p →ₗ[ℝ] F).toContinuousLinearMap
  have hcoord (p : ℕ) (a : Fin p → Fin 4) (v : J p) (i : Fin r) :
      (take p a v).ofLp i = v.ofLp (a,i) := rfl
  have hnorm (p : ℕ) (a : Fin p → Fin 4) : ‖take p a‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro v
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [hcoord]
    let emb : Fin r ↪ I p := ⟨fun i => (a,i), fun _ _ hi => congrArg Prod.snd hi⟩
    calc
      (∑ i : Fin r, (v.ofLp (a,i))^2) =
          ∑ i ∈ (Finset.univ : Finset (Fin r)).map emb, (v.ofLp i)^2 := by
        rw [Finset.sum_map]
        rfl
      _ ≤ ∑ i : I p, (v.ofLp i)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  refine ⟨take, hcoord, hnorm, ?_⟩
  intro p a O k jet hJet out
  let L : J p →L[ℝ] F := take p a
  have hNorm {m : Measure V} (v : Lp (J p) 2 m) : ‖L.compLp v‖ ≤ ‖v‖ :=
    (L.norm_compLp_le v).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hnorm p a) (norm_nonneg v))
  have hRead (word : List (Fin 4)) :
      (fun z : V => out word z) =ᵐ[vol.restrict O] fun z => L (jet word z) :=
    L.coeFn_compLp (jet word)
  refine ⟨?_, hRead, fun word => hNorm (jet word), ?_⟩
  · intro word i hi v hv
    let v' : V → J p := L.adjoint ∘ v
    have hSupp : tsupport v' ⊆ tsupport v := by
      apply closure_minimal ?_ (isClosed_tsupport _)
      intro x hx
      by_contra hnx
      exact hx (by
        change L.adjoint (v x) = 0
        rw [image_eq_zero_of_notMem_tsupport hnx, map_zero])
    have hv' : Test (J p) O v' :=
      ⟨L.adjoint.contDiff.comp hv.1, hv.2.1.of_isClosed_subset (isClosed_tsupport _) hSupp,
        hSupp.trans hv.2.2⟩
    have hvDiff (x : V) : fderiv ℝ v' x (dir i) = L.adjoint (fderiv ℝ v x (dir i)) := by
      change fderiv ℝ (L.adjoint ∘ v) x (dir i) = _
      rw [fderiv_comp x L.adjoint.differentiableAt (hv.1.differentiable (by simp) x), L.adjoint.fderiv]
      rfl
    have hInnerL :
        (∫ x : V, inner ℝ (out (i :: word) x) (v x) ∂(vol.restrict O)) =
          ∫ x : V, inner ℝ (jet (i :: word) x) (v' x) ∂(vol.restrict O) := by
      apply integral_congr_ae
      filter_upwards [hRead (i :: word)] with x hx
      exact (congrArg (fun w : F => inner ℝ w (v x)) hx).trans
        (L.adjoint_inner_right (jet (i :: word) x) (v x)).symm
    have hInnerR :
        (∫ x : V, inner ℝ (out word x) (fderiv ℝ v x (dir i)) ∂(vol.restrict O)) =
          ∫ x : V, inner ℝ (jet word x) (fderiv ℝ v' x (dir i)) ∂(vol.restrict O) := by
      apply integral_congr_ae
      filter_upwards [hRead word] with x hx
      rw [hx, ← L.adjoint_inner_right, hvDiff]
    rw [hInnerL, hInnerR]
    exact hJet word i hi v' hv'
  · intro m hm word v hv physical
    refine ⟨?_, hNorm v⟩
    filter_upwards [L.coeFn_compLp v, hm.ae_eq (hRead word), hv] with x hx hx' hvx
    change L.compLp v x = out word x
    rw [hx, hx', hvx]

end KnotHolonomy.ProofExecution20261113.OriginalASDFixedTensorCoordinateSlicesPreserveTheSameOrderedWeakJets
