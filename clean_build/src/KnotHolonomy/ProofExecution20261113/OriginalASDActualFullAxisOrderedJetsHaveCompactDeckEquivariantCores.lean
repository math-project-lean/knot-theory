import KnotHolonomy.ProofExecution20261113.OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore
import KnotHolonomy.ProofExecution20261113.OriginalASDSameDensityEndGreenHoldsForEveryActualCoverTest
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDLocallyTransportedEndJetsHaveOneGlobalL2Representative

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisOrderedJetsHaveCompactDeckEquivariantCores

private abbrev Phys := EuclideanSpace ℝ (Fin 4)
private abbrev Color (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev Word := List (Fin 4)
private abbrev Deck (r : ℕ) := (Phys ≃ₗᵢ[ℝ] Phys) × (Color r ≃ₗᵢ[ℝ] Color r)
private abbrev basisDir (i : Fin 4) : Phys := EuclideanSpace.single i (1 : ℝ)

private abbrev dirDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : Phys → F) (x : Phys) : F :=
  fderiv ℝ f x (basisDir i)

private abbrev wordDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Word) (f : Phys → F) : Phys → F :=
  w.foldr dirDeriv f

private abbrev deckAct {r : ℕ} {Gamma : Subgroup (Deck r)} (h : Gamma)
    (f : Phys → Color r) (x : Phys) : Color r :=
  h.val.2 (f (h.val.1.symm x))

private def deckMix {r : ℕ} {Gamma : Subgroup (Deck r)} (h : Gamma)
    (k : ℕ) (i a : Fin k → Fin 4) : ℝ :=
  ∏ j : Fin k, (h.val.1.symm (basisDir (i j))).ofLp (a j)

private abbrev deckAvg {r : ℕ} (Gamma : Subgroup (Deck r)) [Fintype Gamma]
    (f : Phys → Color r) (x : Phys) : Color r :=
  (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, deckAct h f x

private def finConsEquiv (k : ℕ) : (Fin 4 × (Fin k → Fin 4)) ≃ (Fin (k + 1) → Fin 4) where
  toFun p := Fin.cons p.1 p.2
  invFun a := (a 0, fun j => a j.succ)
  left_inv p := by
    ext
    · rfl
    · simp
  right_inv a := by
    funext j
    refine Fin.cases ?_ ?_ j <;> simp

private theorem ae_forall_fintype {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
    {P : ι → α → Prop} (hP : ∀ i : ι, ∀ᵐ x ∂μ, P i x) :
    ∀ᵐ x ∂μ, ∀ i : ι, P i x := by
  filter_upwards [(Finset.univ : Finset ι).eventually_all.2 fun i _ => hP i] with x hx i
  exact hx i (Finset.mem_univ i)

private theorem dirDeriv_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Phys → F} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (dirDeriv i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem wordDeriv_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Phys → F} (hf : ContDiff ℝ ∞ f) (w : Word) :
    ContDiff ℝ ∞ (wordDeriv w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact dirDeriv_smooth ih i

private theorem deckAct_smooth {r : ℕ} {Gamma : Subgroup (Deck r)} (h : Gamma)
    {f : Phys → Color r} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deckAct h f) :=
  h.val.2.toLinearIsometry.toContinuousLinearMap.contDiff.comp
    (hf.comp h.val.1.symm.toLinearIsometry.toContinuousLinearMap.contDiff)

private theorem deck_mul_symm {r : ℕ} {Gamma : Subgroup (Deck r)} (g h : Gamma) (x : Phys) :
    (g * h).val.1.symm x = h.val.1.symm (g.val.1.symm x) := by
  apply (g * h).val.1.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change x = g.val.1 (h.val.1 (h.val.1.symm (g.val.1.symm x)))
  simp only [LinearIsometryEquiv.apply_symm_apply]

private theorem deckAct_mul {r : ℕ} {Gamma : Subgroup (Deck r)} (g h : Gamma)
    (f : Phys → Color r) (x : Phys) :
    deckAct g (deckAct h f) x = deckAct (g * h) f x := by
  change g.val.2 (h.val.2 (f (h.val.1.symm (g.val.1.symm x)))) =
    (g * h).val.2 (f ((g * h).val.1.symm x))
  rw [deck_mul_symm]
  rfl

private theorem deckAct_avg {r : ℕ} {Gamma : Subgroup (Deck r)} [Fintype Gamma]
    (g : Gamma) (f : Phys → Color r) :
    deckAct g (deckAvg Gamma f) = deckAvg Gamma f := by
  funext x
  change g.val.2 ((Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, deckAct h f (g.val.1.symm x)) =
    (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, deckAct h f x
  rw [map_smul, map_sum]
  congr 1
  have hTerm (h : Gamma) : g.val.2 (deckAct h f (g.val.1.symm x)) = deckAct (g * h) f x :=
    deckAct_mul g h f x
  simp_rw [hTerm]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl

private theorem deckAct_tsupport_subset {r : ℕ} {Gamma : Subgroup (Deck r)} (h : Gamma)
    (f : Phys → Color r) :
    tsupport (deckAct h f) ⊆ (h.val.1 : Phys → Phys) '' tsupport f := by
  intro x hx
  refine ⟨h.val.1.symm x, ?_, LinearIsometryEquiv.apply_symm_apply _ _⟩
  by_contra hNot
  have h0 : f =ᶠ[𝓝 (h.val.1.symm x)] fun _ => (0 : Color r) :=
    notMem_tsupport_iff_eventuallyEq.mp hNot
  have hCont : ContinuousAt (h.val.1.symm : Phys → Phys) x :=
    h.val.1.symm.continuous.continuousAt
  have hPull : deckAct h f =ᶠ[𝓝 x] fun _ => (0 : Color r) := by
    filter_upwards [hCont.tendsto h0] with y hy
    change h.val.2 (f (h.val.1.symm y)) = 0
    rw [hy, map_zero]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hPull) hx

private theorem phys_basis_expansion (y : Phys) :
    y = ∑ b : Fin 4, y.ofLp b • basisDir b := by
  apply PiLp.ext
  intro t
  have hSum : (∑ b : Fin 4, y.ofLp b • basisDir b).ofLp t =
      ∑ b : Fin 4, (y.ofLp b • basisDir b).ofLp t := by
    change (EuclideanSpace.proj (𝕜 := ℝ) t) (∑ b : Fin 4, y.ofLp b • basisDir b) =
      ∑ b : Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) t) (y.ofLp b • basisDir b)
    exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) t) _ Finset.univ
  rw [hSum]
  have hTerm (b : Fin 4) : (y.ofLp b • basisDir b).ofLp t = if t = b then y.ofLp b else 0 := by
    simp only [PiLp.smul_apply, basisDir, PiLp.single_apply, smul_eq_mul]
    split_ifs <;> simp
  simp_rw [hTerm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem dirDeriv_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Phys → F} (hf : ContDiff ℝ ∞ f) (c : ℝ) (i : Fin 4) (x : Phys) :
    dirDeriv i (fun y => c • f y) x = c • dirDeriv i f x := by
  change fderiv ℝ (fun y => c • f y) x (basisDir i) = c • fderiv ℝ f x (basisDir i)
  rw [fderiv_fun_const_smul (hf.differentiable (by simp) x) c]
  rfl

private theorem dirDeriv_finset_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (f : ι → Phys → F) (hf : ∀ a ∈ s, ContDiff ℝ ∞ (f a))
    (i : Fin 4) (x : Phys) :
    dirDeriv i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, dirDeriv i (f a) x := by
  have hSum := (HasFDerivAt.fun_sum (u := s)
    (fun a ha => ((hf a ha).differentiable (by simp) x).hasFDerivAt)).fderiv
  change fderiv ℝ (fun y => ∑ a ∈ s, f a y) x (basisDir i) = _
  rw [hSum, _root_.sum_apply]

private theorem wordDeriv_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Phys → F} (hf : ContDiff ℝ ∞ f) (c : ℝ) (w : Word) :
    wordDeriv w (fun y => c • f y) = fun x => c • wordDeriv w f x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    change dirDeriv i (wordDeriv w (fun y => c • f y)) x = c • dirDeriv i (wordDeriv w f) x
    rw [ih]
    exact dirDeriv_const_smul (wordDeriv_smooth hf w) c i x

private theorem wordDeriv_finset_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (f : ι → Phys → F) (hf : ∀ a ∈ s, ContDiff ℝ ∞ (f a)) (w : Word) :
    wordDeriv w (fun y => ∑ a ∈ s, f a y) = fun x => ∑ a ∈ s, wordDeriv w (f a) x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    change dirDeriv i (wordDeriv w (fun y => ∑ a ∈ s, f a y)) x =
      ∑ a ∈ s, dirDeriv i (wordDeriv w (f a)) x
    rw [ih]
    exact dirDeriv_finset_sum s (fun a => wordDeriv w (f a))
      (fun a ha => wordDeriv_smooth (hf a ha) w) i x

private theorem fderiv_deckAct_apply {r : ℕ} {Gamma : Subgroup (Deck r)} (h : Gamma)
    {u : Phys → Color r} (hu : ContDiff ℝ ∞ u) (x z : Phys) :
    fderiv ℝ (deckAct h u) x z = h.val.2 (fderiv ℝ u (h.val.1.symm x) (h.val.1.symm z)) := by
  let L₁ : Phys →L[ℝ] Phys := h.val.1.symm.toLinearIsometry.toContinuousLinearMap
  let L₂ : Color r →L[ℝ] Color r := h.val.2.toLinearIsometry.toContinuousLinearMap
  have hComp : HasFDerivAt (fun y => L₂ (u (L₁ y)))
      (L₂.comp ((fderiv ℝ u (L₁ x)).comp L₁)) x :=
    L₂.hasFDerivAt.comp x
      (((hu.differentiable (by simp) (L₁ x)).hasFDerivAt).comp x L₁.hasFDerivAt)
  change fderiv ℝ (fun y => L₂ (u (L₁ y))) x z = _
  rw [hComp.fderiv]
  rfl

private theorem dirDeriv_deckAct {r : ℕ} {Gamma : Subgroup (Deck r)} (h : Gamma)
    {u : Phys → Color r} (hu : ContDiff ℝ ∞ u) (j : Fin 4) (x : Phys) :
    dirDeriv j (deckAct h u) x =
      ∑ b : Fin 4, (h.val.1.symm (basisDir j)).ofLp b • deckAct h (dirDeriv b u) x := by
  calc
    dirDeriv j (deckAct h u) x
        = h.val.2 (fderiv ℝ u (h.val.1.symm x) (h.val.1.symm (basisDir j))) :=
          fderiv_deckAct_apply h hu x (basisDir j)
    _ = h.val.2 (fderiv ℝ u (h.val.1.symm x)
          (∑ b : Fin 4, (h.val.1.symm (basisDir j)).ofLp b • basisDir b)) := by
          rw [← phys_basis_expansion (h.val.1.symm (basisDir j))]
    _ = ∑ b : Fin 4, (h.val.1.symm (basisDir j)).ofLp b • deckAct h (dirDeriv b u) x := by
          rw [map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro b _
          rw [map_smul, map_smul]

private theorem sum_dirDeriv_deckAct_inv {r : ℕ} {Gamma : Subgroup (Deck r)} (h : Gamma)
    {φ : Phys → Color r} (hφ : ContDiff ℝ ∞ φ) (j : Fin 4) (y : Phys) :
    (∑ b : Fin 4, (h.val.1.symm (basisDir j)).ofLp b • dirDeriv b (deckAct h⁻¹ φ) y) =
      deckAct h⁻¹ (dirDeriv j φ) y := by
  have hStep (b : Fin 4) :
      (h.val.1.symm (basisDir j)).ofLp b • dirDeriv b (deckAct h⁻¹ φ) y =
        fderiv ℝ (deckAct h⁻¹ φ) y ((h.val.1.symm (basisDir j)).ofLp b • basisDir b) := by
    rw [map_smul]
  simp_rw [hStep, ← map_sum, ← phys_basis_expansion]
  rw [fderiv_deckAct_apply h⁻¹ hφ y (h.val.1.symm (basisDir j))]
  change h.val.2.symm (fderiv ℝ φ (h.val.1 y) (h.val.1 (h.val.1.symm (basisDir j)))) =
    h.val.2.symm (fderiv ℝ φ (h.val.1 y) (basisDir j))
  rw [LinearIsometryEquiv.apply_symm_apply]

private theorem wordDeriv_deckAct {r : ℕ} {Gamma : Subgroup (Deck r)}
    (v : Phys → Color r) (hv : ContDiff ℝ ∞ v) (h : Gamma) (k : ℕ) :
    ∀ (i : Fin k → Fin 4) (x : Phys),
      wordDeriv (List.ofFn i) (deckAct h v) x =
        ∑ a : Fin k → Fin 4,
          deckMix h k i a • h.val.2 (wordDeriv (List.ofFn a) v (h.val.1.symm x)) := by
  induction k with
  | zero =>
    intro i x
    have hUniv : (Finset.univ : Finset (Fin 0 → Fin 4)) = {Fin.elim0} := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun j => Fin.elim0 j
    rw [List.ofFn_zero, hUniv, Finset.sum_singleton]
    change deckAct h v x =
      (∏ j : Fin 0, (h.val.1.symm (basisDir (i j))).ofLp (Fin.elim0 j)) •
        h.val.2 (wordDeriv (List.ofFn (Fin.elim0 : Fin 0 → Fin 4)) v (h.val.1.symm x))
    rw [Finset.prod_eq_one (fun j _ => Fin.elim0 j), one_smul, List.ofFn_zero]
    rfl
  | succ k ih =>
    intro i x
    let i' : Fin k → Fin 4 := fun j => i j.succ
    have hIH : wordDeriv (List.ofFn i') (deckAct h v) =
        fun y => ∑ a' : Fin k → Fin 4,
          deckMix h k i' a' • deckAct h (wordDeriv (List.ofFn a') v) y :=
      funext fun y => ih i' y
    rw [List.ofFn_succ]
    change dirDeriv (i 0) (wordDeriv (List.ofFn i') (deckAct h v)) x = _
    rw [hIH]
    have hSm (a' : Fin k → Fin 4) :
        ContDiff ℝ ∞ (fun y => deckMix h k i' a' • deckAct h (wordDeriv (List.ofFn a') v) y) :=
      (deckAct_smooth h (wordDeriv_smooth hv (List.ofFn a'))).const_smul _
    rw [dirDeriv_finset_sum Finset.univ _ (fun a' _ => hSm a') (i 0) x]
    have hTerm (a' : Fin k → Fin 4) :
        dirDeriv (i 0) (fun y => deckMix h k i' a' • deckAct h (wordDeriv (List.ofFn a') v) y) x =
          ∑ b : Fin 4, (deckMix h k i' a' * (h.val.1.symm (basisDir (i 0))).ofLp b) •
            deckAct h (wordDeriv (b :: List.ofFn a') v) x := by
      rw [dirDeriv_const_smul (deckAct_smooth h (wordDeriv_smooth hv (List.ofFn a'))) _ (i 0) x,
        dirDeriv_deckAct h (wordDeriv_smooth hv (List.ofFn a')) (i 0) x, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [smul_smul]
      rfl
    simp_rw [hTerm]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finConsEquiv k) _ _ fun p => ?_
    rcases p with ⟨b, a'⟩
    have hMix : deckMix h (k + 1) i (finConsEquiv k (b, a')) =
        (h.val.1.symm (basisDir (i 0))).ofLp b * deckMix h k i' a' := by
      unfold deckMix
      rw [Fin.prod_univ_succ]
      rfl
    have hList : List.ofFn (finConsEquiv k (b, a')) = b :: List.ofFn a' := by
      rw [List.ofFn_succ]
      rfl
    rw [hMix, hList, mul_comm]

private theorem isometry_preimage_ball (e : Phys ≃ₗᵢ[ℝ] Phys) (radius : ℝ) :
    (e : Phys → Phys) ⁻¹' Metric.ball (0 : Phys) radius = Metric.ball (0 : Phys) radius := by
  ext x
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]

private theorem isometry_measurePreserving_restrict {e : Phys ≃ₗᵢ[ℝ] Phys} {W : Set Phys}
    (hW : (e : Phys → Phys) ⁻¹' W = W) :
    MeasurePreserving (e : Phys → Phys) ((volume : Measure Phys).restrict W)
      ((volume : Measure Phys).restrict W) := by
  have h := e.measurePreserving
  have he : MeasurableEmbedding (e : Phys → Phys) :=
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  refine ⟨h.measurable, ?_⟩
  calc
    Measure.map e ((volume : Measure Phys).restrict W)
        = (Measure.map e (volume : Measure Phys)).restrict W := by rw [he.restrict_map, hW]
    _ = (volume : Measure Phys).restrict W :=
        congrArg (fun ν : Measure Phys => ν.restrict W) h.map_eq

private theorem integral_deckAct_pairing {r : ℕ} {Gamma : Subgroup (Deck r)}
    {radius : ℝ} (h : Gamma) (g φ : Phys → Color r) :
    (∫ x : Phys, inner ℝ (deckAct h g x) (φ x)
      ∂(volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)) =
      ∫ y : Phys, inner ℝ (g y) (deckAct h⁻¹ φ y)
        ∂(volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius) := by
  have hMP := isometry_measurePreserving_restrict (isometry_preimage_ball h.val.1.symm radius)
  have hPt (x : Phys) : inner ℝ (deckAct h g x) (φ x) =
      inner ℝ (g (h.val.1.symm x)) (deckAct h⁻¹ φ (h.val.1.symm x)) := by
    change inner ℝ (h.val.2 (g (h.val.1.symm x))) (φ x) =
      inner ℝ (g (h.val.1.symm x)) (h.val.2.symm (φ (h.val.1 (h.val.1.symm x))))
    rw [LinearIsometryEquiv.apply_symm_apply]
    calc
      inner ℝ (h.val.2 (g (h.val.1.symm x))) (φ x)
          = inner ℝ (h.val.2 (g (h.val.1.symm x))) (h.val.2 (h.val.2.symm (φ x))) := by
            rw [LinearIsometryEquiv.apply_symm_apply]
      _ = inner ℝ (g (h.val.1.symm x)) (h.val.2.symm (φ x)) :=
            LinearIsometryEquiv.inner_map_map h.val.2 _ _
  simp_rw [hPt]
  exact hMP.integral_comp h.val.1.symm.toHomeomorph.measurableEmbedding
    (fun y => inner ℝ (g y) (deckAct h⁻¹ φ y))

private theorem ae_eq_of_forall_test_pairing_eq {r : ℕ} {B : Set Phys} (hB : IsOpen B)
    {a b : Phys → Color r} (ha : MemLp a 2 ((volume : Measure Phys).restrict B))
    (hb : MemLp b 2 ((volume : Measure Phys).restrict B))
    (hPair : ∀ φ : Phys → Color r, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      (∫ x : Phys, inner ℝ (a x) (φ x) ∂(volume : Measure Phys).restrict B) =
        ∫ x : Phys, inner ℝ (b x) (φ x) ∂(volume : Measure Phys).restrict B) :
    a =ᵐ[(volume : Measure Phys).restrict B] b := by
  let μ := (volume : Measure Phys).restrict B
  let diff (x : Phys) : Color r := a x - b x
  have hDiff : MemLp diff 2 μ := ha.sub hb
  have hLocal : LocallyIntegrableOn diff B (volume : Measure Phys) :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hDiff.locallyIntegrable (by norm_num))
  have hSeparate (g : Phys → ℝ) (hg : ContDiff ℝ ∞ g) (hgK : HasCompactSupport g)
      (hgB : tsupport g ⊆ B) : (∫ x : Phys, g x • diff x ∂volume) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)
      (f := fun x => g x • diff x) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hgB h)), zero_smul])]
    have hgL : MemLp g 2 μ := hg.continuous.memLp_of_hasCompactSupport hgK
    have hInt : Integrable (fun x => g x • diff x) μ :=
      memLp_one_iff_integrable.mp (hgL.smul hDiff)
    apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hInt
    intro w
    let φ (x : Phys) : Color r := g x • w
    have hφSupp : tsupport φ ⊆ tsupport g := tsupport_smul_subset_left g (fun _ => w)
    have hφSm : ContDiff ℝ ∞ φ := hg.smul contDiff_const
    have hφK : HasCompactSupport φ := hgK.of_isClosed_subset (isClosed_tsupport _) hφSupp
    have hφB : tsupport φ ⊆ B := hφSupp.trans hgB
    have hIntegrable (q : Phys → Color r) (hq : MemLp q 2 μ) :
        Integrable (fun x => inner ℝ (q x) (φ x)) μ := by
      have hφL : MemLp φ 2 μ := hφSm.continuous.memLp_of_hasCompactSupport hφK
      refine (L2.integrable_inner (𝕜 := ℝ) (hq.toLp q) (hφL.toLp φ)).congr ?_
      filter_upwards [hq.coeFn_toLp, hφL.coeFn_toLp] with x hqx hφx
      rw [hqx, hφx]
    calc
      (∫ x : Phys, inner ℝ w (g x • diff x) ∂μ)
          = ∫ x : Phys, (inner ℝ (a x) (φ x) - inner ℝ (b x) (φ x)) ∂μ := by
            apply integral_congr_ae
            refine Eventually.of_forall fun x => ?_
            dsimp only
            rw [real_inner_comm (g x • diff x) w]
            simp only [φ, diff, real_inner_smul_left, real_inner_smul_right, inner_sub_left, mul_sub]
      _ = 0 := by
            rw [integral_sub (hIntegrable a ha) (hIntegrable b hb), hPair φ hφSm hφK hφB, sub_self]
  have hAe := (ae_restrict_iff' hB.measurableSet).mpr
    (hB.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLocal hSeparate)
  exact hAe.mono fun x hx => sub_eq_zero.mp (show a x - b x = 0 from hx)

private theorem actLp_memLp {r : ℕ} {Gamma : Subgroup (Deck r)} {radius : ℝ} (h : Gamma)
    (f : Lp (Color r) 2 ((volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius))) :
    MemLp (deckAct h (fun y => f y)) 2
      ((volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)) := by
  have hMP := isometry_measurePreserving_restrict (isometry_preimage_ball h.val.1.symm radius)
  have hComp : MemLp (fun x => f (h.val.1.symm x)) 2
      ((volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)) :=
    (Lp.memLp f).comp_measurePreserving hMP
  apply hComp.of_le_mul (c := 1)
    (h.val.2.continuous.comp_aestronglyMeasurable hComp.aestronglyMeasurable)
  exact ae_of_all _ fun x => by
    change ‖h.val.2 (f (h.val.1.symm x))‖ ≤ 1 * ‖f (h.val.1.symm x)‖
    rw [LinearIsometryEquiv.norm_map, one_mul]

private def actLpFun {r : ℕ} {Gamma : Subgroup (Deck r)} {radius : ℝ} (h : Gamma)
    (f : Lp (Color r) 2 ((volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius))) :
    Lp (Color r) 2 ((volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)) :=
  (actLp_memLp h f).toLp (deckAct h (fun y => f y))

private def actLpCLM {r : ℕ} {Gamma : Subgroup (Deck r)} {radius : ℝ} (h : Gamma) :
    Lp (Color r) 2 ((volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)) →L[ℝ]
      Lp (Color r) 2 ((volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)) :=
  let μ := (volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)
  LinearMap.mkContinuous
    { toFun := actLpFun h
      map_add' := fun f₁ f₂ => by
        have hMP := isometry_measurePreserving_restrict (isometry_preimage_ball h.val.1.symm radius)
        have hAdd := hMP.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f₁ f₂)
        apply Lp.ext
        filter_upwards [(actLp_memLp h (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add (actLpFun h f₁) (actLpFun h f₂),
          (actLp_memLp h f₁).coeFn_toLp, (actLp_memLp h f₂).coeFn_toLp, hAdd]
          with x h12 hSum h1 h2 ha
        change actLpFun h (f₁ + f₂) x = (actLpFun h f₁ + actLpFun h f₂) x
        rw [hSum, Pi.add_apply]
        change (actLp_memLp h (f₁ + f₂)).toLp _ x =
          (actLp_memLp h f₁).toLp _ x + (actLp_memLp h f₂).toLp _ x
        rw [h12, h1, h2]
        change h.val.2 ((f₁ + f₂) (h.val.1.symm x)) =
          h.val.2 (f₁ (h.val.1.symm x)) + h.val.2 (f₂ (h.val.1.symm x))
        dsimp only [Function.comp_apply] at ha
        rw [ha, Pi.add_apply, map_add]
      map_smul' := fun c f => by
        have hMP := isometry_measurePreserving_restrict (isometry_preimage_ball h.val.1.symm radius)
        have hSml := hMP.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)
        apply Lp.ext
        dsimp only [RingHom.id_apply]
        filter_upwards [(actLp_memLp h (c • f)).coeFn_toLp,
          Lp.coeFn_smul c (actLpFun h f), (actLp_memLp h f).coeFn_toLp, hSml]
          with x hcf hSm hf hs
        change actLpFun h (c • f) x = (c • actLpFun h f) x
        rw [hSm, Pi.smul_apply]
        change (actLp_memLp h (c • f)).toLp _ x = c • (actLp_memLp h f).toLp _ x
        rw [hcf, hf]
        change h.val.2 ((c • f) (h.val.1.symm x)) = c • h.val.2 (f (h.val.1.symm x))
        dsimp only [Function.comp_apply] at hs
        rw [hs, Pi.smul_apply, map_smul] }
    1 fun f => by
      have hMP := isometry_measurePreserving_restrict (isometry_preimage_ball h.val.1.symm radius)
      change ‖actLpFun h f‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      have hEq : eLpNorm (actLpFun h f) 2 μ = eLpNorm (deckAct h (fun y => f y)) 2 μ := by
        unfold actLpFun
        exact eLpNorm_congr_ae (actLp_memLp h f).coeFn_toLp
      rw [hEq]
      have hLe : eLpNorm (deckAct h (fun y => f y)) 2 μ ≤
          ENNReal.ofReal 1 * eLpNorm ((f : Phys → Color r) ∘ h.val.1.symm) 2 μ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (h.val.2.continuous.comp_aestronglyMeasurable
            ((Lp.memLp f).comp_measurePreserving hMP).aestronglyMeasurable)
          (ae_of_all _ fun x => by
            change ‖h.val.2 (f (h.val.1.symm x))‖ ≤ 1 * ‖f (h.val.1.symm x)‖
            rw [LinearIsometryEquiv.norm_map, one_mul]) 2
      rw [ENNReal.ofReal_one, one_mul,
        eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hMP] at hLe
      exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top hLe

private theorem actLpCLM_coeFn {r : ℕ} {Gamma : Subgroup (Deck r)} {radius : ℝ} (h : Gamma)
    (f : Lp (Color r) 2 ((volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius))) :
    (fun x : Phys => actLpCLM h f x) =ᵐ[(volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)]
      deckAct h (fun y => f y) :=
  (actLp_memLp h f).coeFn_toLp

private theorem toPhys_memLp {r : ℕ} {μ : Measure Phys} {ρ : Phys → ℝ} {M : ℝ}
    (hPhysLe : μ.withDensity (fun x => ENNReal.ofReal (ρ x)) ≤ ENNReal.ofReal M • μ)
    (f : Lp (Color r) 2 μ) :
    MemLp (f : Phys → Color r) 2 (μ.withDensity (fun x => ENNReal.ofReal (ρ x))) :=
  (Lp.memLp f).of_measure_le_smul ENNReal.ofReal_ne_top hPhysLe

private def toPhysFun {r : ℕ} {μ : Measure Phys} {ρ : Phys → ℝ} {M : ℝ}
    (hPhysLe : μ.withDensity (fun x => ENNReal.ofReal (ρ x)) ≤ ENNReal.ofReal M • μ)
    (f : Lp (Color r) 2 μ) :
    Lp (Color r) 2 (μ.withDensity (fun x => ENNReal.ofReal (ρ x))) :=
  (toPhys_memLp hPhysLe f).toLp f

private def toPhysCLM {r : ℕ} {μ : Measure Phys} {ρ : Phys → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hPhysLe : μ.withDensity (fun x => ENNReal.ofReal (ρ x)) ≤ ENNReal.ofReal M • μ) :
    Lp (Color r) 2 μ →L[ℝ] Lp (Color r) 2 (μ.withDensity (fun x => ENNReal.ofReal (ρ x))) :=
  let phys := μ.withDensity (fun x => ENNReal.ofReal (ρ x))
  LinearMap.mkContinuous
    { toFun := toPhysFun hPhysLe
      map_add' := fun f₁ f₂ => by
        have hAC := withDensity_absolutelyContinuous μ (fun x => ENNReal.ofReal (ρ x))
        have hAdd := hAC.ae_eq (Lp.coeFn_add f₁ f₂)
        apply Lp.ext
        filter_upwards [(toPhys_memLp hPhysLe (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add (toPhysFun hPhysLe f₁) (toPhysFun hPhysLe f₂),
          (toPhys_memLp hPhysLe f₁).coeFn_toLp, (toPhys_memLp hPhysLe f₂).coeFn_toLp, hAdd]
          with x h12 hSum h1 h2 ha
        change toPhysFun hPhysLe (f₁ + f₂) x = (toPhysFun hPhysLe f₁ + toPhysFun hPhysLe f₂) x
        rw [hSum, Pi.add_apply]
        change (toPhys_memLp hPhysLe (f₁ + f₂)).toLp _ x =
          (toPhys_memLp hPhysLe f₁).toLp _ x + (toPhys_memLp hPhysLe f₂).toLp _ x
        rw [h12, h1, h2, ha, Pi.add_apply]
      map_smul' := fun c f => by
        have hAC := withDensity_absolutelyContinuous μ (fun x => ENNReal.ofReal (ρ x))
        have hSml := hAC.ae_eq (Lp.coeFn_smul c f)
        apply Lp.ext
        dsimp only [RingHom.id_apply]
        filter_upwards [(toPhys_memLp hPhysLe (c • f)).coeFn_toLp,
          Lp.coeFn_smul c (toPhysFun hPhysLe f), (toPhys_memLp hPhysLe f).coeFn_toLp, hSml]
          with x hcf hSm hf hs
        change toPhysFun hPhysLe (c • f) x = (c • toPhysFun hPhysLe f) x
        rw [hSm, Pi.smul_apply]
        change (toPhys_memLp hPhysLe (c • f)).toLp _ x = c • (toPhys_memLp hPhysLe f).toLp _ x
        rw [hcf, hf, hs, Pi.smul_apply] }
    (Real.sqrt M) fun f => by
      change ‖toPhysFun hPhysLe f‖ ≤ Real.sqrt M * ‖f‖
      rw [Lp.norm_def, Lp.norm_def]
      have hEq : eLpNorm (toPhysFun hPhysLe f) 2 phys = eLpNorm (f : Phys → Color r) 2 phys := by
        unfold toPhysFun
        exact eLpNorm_congr_ae (toPhys_memLp hPhysLe f).coeFn_toLp
      rw [hEq]
      have h2 : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
      have hSqrt : (ENNReal.ofReal M) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt M) := by
        rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hM (by norm_num)]
      have hE : eLpNorm (f : Phys → Color r) 2 phys ≤
          ENNReal.ofReal (Real.sqrt M) * eLpNorm (f : Phys → Color r) 2 μ := by
        have h0 := eLpNorm_le_of_measure_le_smul hPhysLe (f := (f : Phys → Color r)) (p := 2)
        rw [h2, hSqrt] at h0
        exact h0
      have hFin : ENNReal.ofReal (Real.sqrt M) * eLpNorm (f : Phys → Color r) 2 μ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top
      rw [← ENNReal.toReal_ofReal (Real.sqrt_nonneg M), ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono hFin hE

private theorem toPhysCLM_coeFn {r : ℕ} {μ : Measure Phys} {ρ : Phys → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hPhysLe : μ.withDensity (fun x => ENNReal.ofReal (ρ x)) ≤ ENNReal.ofReal M • μ)
    (f : Lp (Color r) 2 μ) :
    (fun x : Phys => toPhysCLM hM hPhysLe f x) =ᵐ[μ.withDensity (fun x => ENNReal.ofReal (ρ x))]
      fun x => f x :=
  (toPhys_memLp hPhysLe f).coeFn_toLp

private theorem weak_jets_equivariant {r : ℕ} {Gamma : Subgroup (Deck r)} {radius : ℝ}
    {m : ℕ}
    (jets : Word → Lp (Color r) 2 ((volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)))
    (hInv0 : ∀ h : Gamma,
      deckAct h (fun x : Phys => jets [] x) =ᵐ[(volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)]
        fun x => jets [] x)
    (hWeak : ∀ (word : Word) (i : Fin 4), word.length < m →
      ∀ φ : Phys → Color r, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball (0 : Phys) radius →
        (∫ x : Phys, inner ℝ (jets (i :: word) x) (φ x)
          ∂(volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)) =
          -(∫ x : Phys, inner ℝ (jets word x) (dirDeriv i φ x)
            ∂(volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)))
    (h : Gamma) (k : ℕ) :
    ∀ (i : Fin k → Fin 4), k ≤ m →
      (fun x : Phys => ∑ a : Fin k → Fin 4,
        deckMix h k i a • deckAct h (fun y => jets (List.ofFn a) y) x)
        =ᵐ[(volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)]
        fun x => jets (List.ofFn i) x := by
  induction k with
  | zero =>
    intro i _
    have hUniv : (Finset.univ : Finset (Fin 0 → Fin 4)) = {Fin.elim0} := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun j => Fin.elim0 j
    filter_upwards [hInv0 h] with x hx
    rw [List.ofFn_zero, hUniv, Finset.sum_singleton]
    change (∏ j : Fin 0, (h.val.1.symm (basisDir (i j))).ofLp (Fin.elim0 j)) •
      deckAct h (fun y => jets (List.ofFn (Fin.elim0 : Fin 0 → Fin 4)) y) x = jets [] x
    rw [Finset.prod_eq_one (fun j _ => Fin.elim0 j), one_smul, List.ofFn_zero]
    exact hx
  | succ k ih =>
    intro i hkm
    let B := Metric.ball (0 : Phys) radius
    let μ := (volume : Measure Phys).restrict B
    let j₀ : Fin 4 := i 0
    let i' : Fin k → Fin 4 := fun j => i j.succ
    have hklt : k < m := Nat.lt_of_succ_le hkm
    have hIH := ih i' hklt.le
    have hLhsMem : MemLp (fun x : Phys => ∑ a : Fin (k + 1) → Fin 4,
        deckMix h (k + 1) i a • deckAct h (fun y => jets (List.ofFn a) y) x) 2 μ := by
      refine memLp_finsetSum Finset.univ fun a _ => ?_
      have hSm : MemLp (fun x : Phys =>
          deckMix h (k + 1) i a • deckAct h (fun y => jets (List.ofFn a) y) x) 2 μ :=
        (actLp_memLp h (jets (List.ofFn a))).const_smul (deckMix h (k + 1) i a)
      exact hSm
    refine ae_eq_of_forall_test_pairing_eq Metric.isOpen_ball hLhsMem
      (Lp.memLp (jets (List.ofFn i))) ?_
    intro φ hφ hφK hφB
    have hIntInner (g : Phys → Color r) (hg : MemLp g 2 μ)
        (ψ : Phys → Color r) (hψ : ContDiff ℝ ∞ ψ) (hψK : HasCompactSupport ψ) :
        Integrable (fun x : Phys => inner ℝ (g x) (ψ x)) μ := by
      have hψL : MemLp ψ 2 μ := hψ.continuous.memLp_of_hasCompactSupport hψK
      refine (L2.integrable_inner (𝕜 := ℝ) (hg.toLp g) (hψL.toLp ψ)).congr ?_
      filter_upwards [hg.coeFn_toLp, hψL.coeFn_toLp] with x hgx hψx
      rw [hgx, hψx]
    have hActφSm : ContDiff ℝ ∞ (deckAct h⁻¹ φ) := deckAct_smooth h⁻¹ hφ
    have hActφSupp : tsupport (deckAct h⁻¹ φ) ⊆ B := by
      refine (deckAct_tsupport_subset h⁻¹ φ).trans ?_
      rintro _ ⟨y, hy, rfl⟩
      have hyB : y ∈ Metric.ball (0 : Phys) radius := hφB hy
      change (h.val.1.symm y) ∈ Metric.ball (0 : Phys) radius
      simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hyB
    have hActφK : HasCompactSupport (deckAct h⁻¹ φ) :=
      (hφK.image h.val.1.symm.continuous).of_isClosed_subset
        (isClosed_tsupport _) (deckAct_tsupport_subset h⁻¹ φ)
    have hTermInt (a : Fin (k + 1) → Fin 4) :
        Integrable (fun x : Phys =>
          inner ℝ (deckMix h (k + 1) i a • deckAct h (fun y => jets (List.ofFn a) y) x) (φ x)) μ := by
      simp_rw [real_inner_smul_left]
      exact (hIntInner (deckAct h (fun y => jets (List.ofFn a) y))
        (actLp_memLp h (jets (List.ofFn a))) φ hφ hφK).const_mul (deckMix h (k + 1) i a)
    have hLhsSplit :
        (∫ x : Phys, inner ℝ (∑ a : Fin (k + 1) → Fin 4,
          deckMix h (k + 1) i a • deckAct h (fun y => jets (List.ofFn a) y) x) (φ x) ∂μ) =
          ∑ a : Fin (k + 1) → Fin 4, deckMix h (k + 1) i a *
            ∫ x : Phys, inner ℝ (deckAct h (fun y => jets (List.ofFn a) y) x) (φ x) ∂μ := by
      simp_rw [sum_inner]
      rw [integral_finsetSum Finset.univ fun a _ => hTermInt a]
      apply Finset.sum_congr rfl
      intro a _
      simp_rw [real_inner_smul_left, integral_const_mul]
    rw [hLhsSplit]
    have hReindex :
        (∑ a : Fin (k + 1) → Fin 4, deckMix h (k + 1) i a *
          ∫ x : Phys, inner ℝ (deckAct h (fun y => jets (List.ofFn a) y) x) (φ x) ∂μ) =
        ∑ p : Fin 4 × (Fin k → Fin 4),
          deckMix h (k + 1) i (finConsEquiv k p) *
            ∫ x : Phys, inner ℝ (deckAct h (fun y => jets (List.ofFn (finConsEquiv k p)) y) x)
              (φ x) ∂μ :=
      (Fintype.sum_equiv (finConsEquiv k)
        (fun p => deckMix h (k + 1) i (finConsEquiv k p) *
          ∫ x : Phys, inner ℝ (deckAct h (fun y => jets (List.ofFn (finConsEquiv k p)) y) x)
            (φ x) ∂μ)
        (fun a => deckMix h (k + 1) i a *
          ∫ x : Phys, inner ℝ (deckAct h (fun y => jets (List.ofFn a) y) x) (φ x) ∂μ)
        (fun _ => rfl)).symm
    rw [hReindex, Fintype.sum_prod_type, Finset.sum_comm]
    have hInnerStep (a' : Fin k → Fin 4) :
        (∑ b : Fin 4, deckMix h (k + 1) i (finConsEquiv k (b, a')) *
          ∫ x : Phys, inner ℝ (deckAct h (fun y => jets (List.ofFn (finConsEquiv k (b, a'))) y) x)
            (φ x) ∂μ) =
          -(deckMix h k i' a' *
            ∫ x : Phys, inner ℝ (deckAct h (fun y => jets (List.ofFn a') y) x)
              (dirDeriv j₀ φ x) ∂μ) := by
      have hMix (b : Fin 4) : deckMix h (k + 1) i (finConsEquiv k (b, a')) =
          (h.val.1.symm (basisDir j₀)).ofLp b * deckMix h k i' a' := by
        unfold deckMix
        rw [Fin.prod_univ_succ]
        rfl
      have hList (b : Fin 4) : List.ofFn (finConsEquiv k (b, a')) = b :: List.ofFn a' := by
        rw [List.ofFn_succ]
        rfl
      have hEach (b : Fin 4) :
          (∫ x : Phys, inner ℝ (deckAct h (fun y => jets (b :: List.ofFn a') y) x) (φ x) ∂μ) =
            -(∫ y : Phys, inner ℝ (jets (List.ofFn a') y) (dirDeriv b (deckAct h⁻¹ φ) y) ∂μ) := by
        rw [integral_deckAct_pairing h (fun y => jets (b :: List.ofFn a') y) φ]
        exact hWeak (List.ofFn a') b (by rw [List.length_ofFn]; exact hklt)
          (deckAct h⁻¹ φ) hActφSm hActφK hActφSupp
      have hStepRewrite (b : Fin 4) :
          deckMix h (k + 1) i (finConsEquiv k (b, a')) *
            ∫ x : Phys, inner ℝ (deckAct h (fun y => jets (List.ofFn (finConsEquiv k (b, a'))) y) x)
              (φ x) ∂μ =
            -(deckMix h k i' a' *
              ∫ y : Phys, inner ℝ (jets (List.ofFn a') y)
                ((h.val.1.symm (basisDir j₀)).ofLp b • dirDeriv b (deckAct h⁻¹ φ) y) ∂μ) := by
        rw [hMix b, hList b, hEach b]
        simp_rw [real_inner_smul_right, integral_const_mul]
        ring
      simp_rw [hStepRewrite, Finset.sum_neg_distrib, ← Finset.mul_sum]
      congr 1
      congr 1
      have hDirInt (b : Fin 4) :
          Integrable (fun y : Phys =>
            inner ℝ (jets (List.ofFn a') y)
              ((h.val.1.symm (basisDir j₀)).ofLp b • dirDeriv b (deckAct h⁻¹ φ) y)) μ := by
        simp_rw [real_inner_smul_right]
        exact (hIntInner (fun y => jets (List.ofFn a') y) (Lp.memLp (jets (List.ofFn a')))
          (dirDeriv b (deckAct h⁻¹ φ)) (dirDeriv_smooth hActφSm b)
          (hActφK.of_isClosed_subset (isClosed_tsupport _)
            (tsupport_fderiv_apply_subset ℝ (basisDir b)))).const_mul _
      rw [← integral_finsetSum Finset.univ fun b _ => hDirInt b]
      have hSumInner (y : Phys) :
          (∑ b : Fin 4, inner ℝ (jets (List.ofFn a') y)
            ((h.val.1.symm (basisDir j₀)).ofLp b • dirDeriv b (deckAct h⁻¹ φ) y)) =
            inner ℝ (jets (List.ofFn a') y) (deckAct h⁻¹ (dirDeriv j₀ φ) y) := by
        rw [← inner_sum, sum_dirDeriv_deckAct_inv h hφ j₀ y]
      simp_rw [hSumInner]
      exact (integral_deckAct_pairing h (fun y => jets (List.ofFn a') y) (dirDeriv j₀ φ)).symm
    simp_rw [hInnerStep, Finset.sum_neg_distrib]
    have hDirφK : HasCompactSupport (dirDeriv j₀ φ) :=
      hφK.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ (basisDir j₀))
    have hSumInt (a' : Fin k → Fin 4) :
        Integrable (fun x : Phys =>
          inner ℝ (deckMix h k i' a' • deckAct h (fun y => jets (List.ofFn a') y) x)
            (dirDeriv j₀ φ x)) μ := by
      simp_rw [real_inner_smul_left]
      exact (hIntInner (deckAct h (fun y => jets (List.ofFn a') y))
        (actLp_memLp h (jets (List.ofFn a'))) (dirDeriv j₀ φ)
        (dirDeriv_smooth hφ j₀) hDirφK).const_mul (deckMix h k i' a')
    have hPullBack :
        (∑ a' : Fin k → Fin 4, deckMix h k i' a' *
          ∫ x : Phys, inner ℝ (deckAct h (fun y => jets (List.ofFn a') y) x) (dirDeriv j₀ φ x) ∂μ) =
          ∫ x : Phys, inner ℝ (∑ a' : Fin k → Fin 4,
            deckMix h k i' a' • deckAct h (fun y => jets (List.ofFn a') y) x) (dirDeriv j₀ φ x) ∂μ := by
      simp_rw [sum_inner]
      rw [integral_finsetSum Finset.univ fun a' _ => hSumInt a']
      apply Finset.sum_congr rfl
      intro a' _
      simp_rw [real_inner_smul_left, integral_const_mul]
    rw [hPullBack]
    have hCon :
        (∫ x : Phys, inner ℝ (∑ a' : Fin k → Fin 4,
          deckMix h k i' a' • deckAct h (fun y => jets (List.ofFn a') y) x) (dirDeriv j₀ φ x) ∂μ) =
          ∫ x : Phys, inner ℝ (jets (List.ofFn i') x) (dirDeriv j₀ φ x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hIH] with x hx
      rw [hx]
    rw [hCon, List.ofFn_succ]
    exact (hWeak (List.ofFn i') j₀ (by rw [List.length_ofFn]; exact hklt) φ hφ hφK hφB).symm

private def avgJetLp {r : ℕ} (Gamma : Subgroup (Deck r)) [Fintype Gamma] {radius : ℝ}
    (J : Word → Lp (Color r) 2 ((volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)))
    (word : Word) :
    Lp (Color r) 2 ((volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)) :=
  (Fintype.card Gamma : ℝ)⁻¹ •
    ∑ h : Gamma, ∑ a : Fin word.length → Fin 4,
      deckMix h word.length word.get a • actLpCLM h (J (List.ofFn a))

private theorem avgJetLp_coeFn {r : ℕ} (Gamma : Subgroup (Deck r)) [Fintype Gamma] {radius : ℝ}
    (J : Word → Lp (Color r) 2 ((volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)))
    (word : Word) :
    (fun x : Phys => avgJetLp Gamma J word x)
      =ᵐ[(volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)]
      fun x => (Fintype.card Gamma : ℝ)⁻¹ •
        ∑ h : Gamma, ∑ a : Fin word.length → Fin 4,
          deckMix h word.length word.get a • deckAct h (fun y => J (List.ofFn a) y) x := by
  let μ := (volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)
  have hInner (h : Gamma) :
      (fun x : Phys => (∑ a : Fin word.length → Fin 4,
        deckMix h word.length word.get a • actLpCLM h (J (List.ofFn a))) x) =ᵐ[μ]
        fun x => ∑ a : Fin word.length → Fin 4,
          deckMix h word.length word.get a • deckAct h (fun y => J (List.ofFn a) y) x := by
    have hTerm (a : Fin word.length → Fin 4) :
        (fun x : Phys => (deckMix h word.length word.get a • actLpCLM h (J (List.ofFn a))) x) =ᵐ[μ]
          fun x => deckMix h word.length word.get a • deckAct h (fun y => J (List.ofFn a) y) x := by
      filter_upwards [Lp.coeFn_smul (deckMix h word.length word.get a) (actLpCLM h (J (List.ofFn a))),
        actLpCLM_coeFn h (J (List.ofFn a))] with x h1 h2
      rw [h1, Pi.smul_apply, h2]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun a : Fin word.length → Fin 4 =>
          deckMix h word.length word.get a • actLpCLM h (J (List.ofFn a))),
      ae_forall_fintype hTerm] with x hSum hTerms
    rw [hSum]
    exact Finset.sum_congr rfl fun a _ => hTerms a
  filter_upwards [Lp.coeFn_smul (Fintype.card Gamma : ℝ)⁻¹
      (∑ h : Gamma, ∑ a : Fin word.length → Fin 4,
        deckMix h word.length word.get a • actLpCLM h (J (List.ofFn a))),
    Lp.coeFn_fun_finsetSum Finset.univ (fun h : Gamma =>
      ∑ a : Fin word.length → Fin 4,
        deckMix h word.length word.get a • actLpCLM h (J (List.ofFn a))),
    ae_forall_fintype hInner] with x hSm hSum hIn
  unfold avgJetLp
  rw [hSm, Pi.smul_apply, hSum]
  exact congrArg _ (Finset.sum_congr rfl fun h _ => hIn h)

private theorem avgJetLp_tendsto {r : ℕ} (Gamma : Subgroup (Deck r)) [Fintype Gamma] {radius : ℝ}
    (A : Word → ℕ → Lp (Color r) 2 ((volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)))
    (L : Word → Lp (Color r) 2 ((volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)))
    (word : Word)
    (hLim : ∀ a : Fin word.length → Fin 4, Tendsto (A (List.ofFn a)) atTop (𝓝 (L (List.ofFn a)))) :
    Tendsto (fun n => avgJetLp Gamma (fun w => A w n) word) atTop (𝓝 (avgJetLp Gamma L word)) := by
  have hOuter : Tendsto (fun n => ∑ h : Gamma, ∑ a : Fin word.length → Fin 4,
        deckMix h word.length word.get a • actLpCLM h (A (List.ofFn a) n))
      atTop (𝓝 (∑ h : Gamma, ∑ a : Fin word.length → Fin 4,
        deckMix h word.length word.get a • actLpCLM h (L (List.ofFn a)))) := by
    refine tendsto_finsetSum Finset.univ fun h _ => ?_
    refine tendsto_finsetSum Finset.univ fun a _ => ?_
    have hAct : Tendsto (fun n => actLpCLM h (A (List.ofFn a) n)) atTop
        (𝓝 (actLpCLM h (L (List.ofFn a)))) :=
      ((actLpCLM h).continuous.tendsto _).comp (hLim a)
    exact tendsto_const_nhds.smul hAct
  exact tendsto_const_nhds.smul hOuter

private theorem avgJetLp_smooth_value {r : ℕ} (Gamma : Subgroup (Deck r)) [Fintype Gamma]
    {radius : ℝ}
    (A : Word → Lp (Color r) 2 ((volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)))
    (u : Phys → Color r) (hu : ContDiff ℝ ∞ u) (word : Word)
    (hVal : ∀ a : Fin word.length → Fin 4,
      (fun x : Phys => A (List.ofFn a) x)
        =ᵐ[(volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)]
        wordDeriv (List.ofFn a) u) :
    (fun x : Phys => avgJetLp Gamma A word x)
      =ᵐ[(volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)]
      wordDeriv word (deckAvg Gamma u) := by
  have hMuPres (h : Gamma) :
      MeasurePreserving (h.val.1.symm : Phys → Phys)
        ((volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius))
        ((volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)) :=
    isometry_measurePreserving_restrict (isometry_preimage_ball h.val.1.symm radius)
  have hPull (h : Gamma) (a : Fin word.length → Fin 4) :
      deckAct h (fun y => A (List.ofFn a) y)
        =ᵐ[(volume : Measure Phys).restrict (Metric.ball (0 : Phys) radius)]
        deckAct h (wordDeriv (List.ofFn a) u) := by
    filter_upwards [(hMuPres h).quasiMeasurePreserving.ae_eq_comp (hVal a)] with x hx
    exact congrArg h.val.2 hx
  filter_upwards [avgJetLp_coeFn Gamma A word,
    ae_forall_fintype fun h => ae_forall_fintype (hPull h)] with x hExp hP
  rw [hExp]
  have hEach (h : Gamma) :
      (∑ a : Fin word.length → Fin 4,
        deckMix h word.length word.get a • deckAct h (fun y => A (List.ofFn a) y) x) =
        wordDeriv word (deckAct h u) x := by
    calc
      (∑ a : Fin word.length → Fin 4,
        deckMix h word.length word.get a • deckAct h (fun y => A (List.ofFn a) y) x)
          = ∑ a : Fin word.length → Fin 4,
              deckMix h word.length word.get a • deckAct h (wordDeriv (List.ofFn a) u) x :=
            Finset.sum_congr rfl fun a _ => congrArg _ (hP h a)
      _ = wordDeriv (List.ofFn word.get) (deckAct h u) x :=
            (wordDeriv_deckAct u hu h word.length word.get x).symm
      _ = wordDeriv word (deckAct h u) x := by rw [List.ofFn_get word]
  simp_rw [hEach]
  have hAvg : wordDeriv word (deckAvg Gamma u) x =
      (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, wordDeriv word (deckAct h u) x := by
    change wordDeriv word (fun y => (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, deckAct h u y) x = _
    rw [wordDeriv_const_smul (ContDiff.sum fun h _ => deckAct_smooth h hu),
      wordDeriv_finset_sum Finset.univ (fun h => deckAct h u) (fun h _ => deckAct_smooth h hu)]
  exact hAvg.symm

theorem the_same_full_axis_weak_jets_have_one_equivariant_compact_smooth_core_in_both_measures :
∀ r : ℕ,
  let E := EuclideanSpace ℝ (Fin 4);
  let A := EuclideanSpace ℝ (Fin r);
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
  let vol := (volume : Measure E);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let δ := fun (v : E → A) (i : Fin 4) x => fderiv ℝ v x (d i);
  let Test := fun (O : Set E) (v : E → A) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let δword := fun (word : List (Fin 4)) (v : E → A) =>
    word.foldr (fun i v => fun x => δ v i x) v;
  ∀ (Gamma : Subgroup ((E ≃ₗᵢ[ℝ] E) × (A ≃ₗᵢ[ℝ] A))) [Fintype Gamma],
  let act := fun (h : Gamma) (f : E → A) (x : E) => h.val.2 (f (h.val.1.symm x));
  let mix := fun (h : Gamma) (k : ℕ) (i a : Fin k → Fin 4) =>
    ∏ j : Fin k, (h.val.1.symm (d (i j))).ofLp (a j);
  let avg := fun (f : E → A) (x : E) =>
    (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, act h f x;
  ∀ (radius : ℝ), 0 < radius → Metric.closedBall (0 : E) radius ⊆ openBox →
    let B := Metric.ball (0 : E) radius;
    let μ := vol.restrict B;
    ∀ (Q : Set E), IsCompact Q → Q ⊆ B →
      (∀ h : Gamma, MapsTo (h.val.1 : E → E) Q Q) →
    ∀ (ρ : E → ℝ), ContinuousOn ρ (Metric.closedBall (0 : E) radius) →
      (∀ x ∈ Metric.closedBall (0 : E) radius, 0 < ρ x) →
      (∀ h : Gamma, ∀ x ∈ B, ρ (h.val.1 x) = ρ x) →
    let phys := μ.withDensity (fun x => ENNReal.ofReal (ρ x));
    (∀ (v : E → A), ContDiff ℝ ∞ v → ∀ (h : Gamma) (k : ℕ) (i : Fin k → Fin 4) (x : E),
      δword (List.ofFn i) (act h v) x =
        ∑ a : Fin k → Fin 4, mix h k i a • h.val.2 (δword (List.ofFn a) v (h.val.1.symm x))) ∧
    ∀ (m : ℕ) (jets : List (Fin 4) → Lp A 2 μ),
      (∀ h : Gamma, act h (fun x : E => jets [] x) =ᵐ[μ] fun x => jets [] x) →
      (∀ (word : List (Fin 4)) (i : Fin 4), word.length < m → ∀ v, Test B v →
        (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂μ) =
          -(∫ x : E, inner ℝ (jets word x) (δ v i x) ∂μ)) →
      ∃ (Kc : Set E) (w v : ℕ → E → A)
        (localJets : List (Fin 4) → Lp A 2 μ) (approx : List (Fin 4) → ℕ → Lp A 2 μ)
        (localPhys : List (Fin 4) → Lp A 2 phys) (approxPhys : List (Fin 4) → ℕ → Lp A 2 phys),
        IsCompact Kc ∧ Kc ⊆ B ∧ (∀ h : Gamma, MapsTo (h.val.1 : E → E) Kc Kc) ∧
        (∀ n, ContDiff ℝ ∞ (w n) ∧ HasCompactSupport (w n) ∧ tsupport (w n) ⊆ Kc ∧
          v n = avg (w n)) ∧
        (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧ tsupport (v n) ⊆ Kc ∧
          ∀ h : Gamma, act h (v n) = v n) ∧
        ∀ word, word.length ≤ m →
          ((fun x : E => localJets word x) =ᵐ[vol.restrict Q] fun x => jets word x) ∧
          ((fun x : E => localJets word x) =ᵐ[μ.restrict Kcᶜ] fun _ => 0) ∧
          (∀ n, (fun x : E => approx word n x) =ᵐ[μ] δword word (v n)) ∧
          Tendsto (approx word) atTop (𝓝 (localJets word)) ∧
          ((fun x : E => localPhys word x) =ᵐ[phys] fun x => localJets word x) ∧
          (∀ n, ((fun x : E => approxPhys word n x) =ᵐ[phys] δword word (v n))) ∧
          Tendsto (approxPhys word) atTop (𝓝 (localPhys word))
:= by
  intro r E A openBox vol d δ Test δword Gamma _ act mix avg radius hrad hClosed B μ
    Q hQ hQB hQMap ρ hρCont _ _ phys
  refine ⟨fun v hv h k i x => wordDeriv_deckAct v hv h k i x, ?_⟩
  intro m jets hInv0 hWeak
  have hWeak' : ∀ (word : Word) (i : Fin 4), word.length < m →
      ∀ φ : E → A, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
        (∫ x : E, inner ℝ (jets (i :: word) x) (φ x) ∂μ) =
          -(∫ x : E, inner ℝ (jets word x) (dirDeriv i φ x) ∂μ) :=
    fun word i hlt φ hφ hφK hφB => hWeak word i hlt φ ⟨hφ, hφK, hφB⟩
  obtain ⟨χ, η, _, _, _, _, hη_compact, hη_tsupp, _, hη_one, hAGY54⟩ :=
    OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore.the_same_cutoff_local_weak_jets_have_one_compact_smooth_physical_core
      r (0 : E) radius hrad hClosed Q hQ hQB
  obtain ⟨_, _, hCore54⟩ := hAGY54 m
  obtain ⟨localJets₀, w, approx₀, hw54, hWord54, _⟩ := hCore54 jets hWeak
  let Kc : Set E := ⋃ h : Gamma, (h.val.1 : E → E) '' tsupport η
  have hKc_compact : IsCompact Kc :=
    isCompact_iUnion fun h => hη_compact.image h.val.1.continuous
  have hKc_sub_B : Kc ⊆ B := by
    intro x hx
    obtain ⟨h, y, hy, rfl⟩ := mem_iUnion.mp hx
    have hyB : y ∈ Metric.ball (0 : E) radius := hη_tsupp hy
    change h.val.1 y ∈ Metric.ball (0 : E) radius
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hyB
  have hKc_maps (g : Gamma) : MapsTo (g.val.1 : E → E) Kc Kc := by
    intro x hx
    obtain ⟨h, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨g * h, y, hy, rfl⟩
  have hEta_sub_Kc : tsupport η ⊆ Kc := fun y hy => mem_iUnion.mpr ⟨1, y, hy, rfl⟩
  have hChi_sub_Eta : tsupport χ ⊆ tsupport η := by
    intro x hx
    have h1x : η x = 1 := (hη_one x hx).eq_of_nhds
    exact subset_tsupport η (by simp [Function.mem_support, h1x])
  let v (n : ℕ) : E → A := avg (w n)
  let localJets (word : Word) : Lp A 2 μ := avgJetLp Gamma localJets₀ word
  let approx (word : Word) (n : ℕ) : Lp A 2 μ := avgJetLp Gamma (fun u => approx₀ u n) word
  obtain ⟨Rρ, hRρ⟩ := (isCompact_closedBall (0 : E) radius).exists_bound_of_continuousOn hρCont
  let Mρ : ℝ := max 0 Rρ
  have hMρ : 0 ≤ Mρ := le_max_left 0 Rρ
  have hρ_le_ae : (fun x : E => ENNReal.ofReal (ρ x)) ≤ᵐ[μ] fun _ => ENNReal.ofReal Mρ := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hxC : x ∈ Metric.closedBall (0 : E) radius := Metric.ball_subset_closedBall hx
    have hAbs : |ρ x| ≤ Rρ := by
      rw [← Real.norm_eq_abs]
      exact hRρ x hxC
    have hLe : ρ x ≤ Mρ := (le_abs_self (ρ x)).trans (hAbs.trans (le_max_right 0 Rρ))
    exact ENNReal.ofReal_le_ofReal hLe
  have hPhysLe : phys ≤ ENNReal.ofReal Mρ • μ :=
    (withDensity_mono hρ_le_ae).trans (withDensity_const (ENNReal.ofReal Mρ)).le
  let toPhys : Lp A 2 μ →L[ℝ] Lp A 2 phys := toPhysCLM hMρ hPhysLe
  let localPhys (word : Word) : Lp A 2 phys := toPhys (localJets word)
  let approxPhys (word : Word) (n : ℕ) : Lp A 2 phys := toPhys (approx word n)
  have hCardNe : (Fintype.card Gamma : ℝ) ≠ 0 := by
    have : Nonempty Gamma := ⟨1⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hMuQ : μ.restrict Q = vol.restrict Q := Measure.restrict_restrict_of_subset hQB
  have hQPres (h : Gamma) :
      MeasurePreserving (h.val.1.symm : E → E) (vol.restrict Q) (vol.restrict Q) := by
    apply isometry_measurePreserving_restrict
    ext x
    constructor
    · intro hx
      have h1 : h.val.1 (h.val.1.symm x) ∈ Q := hQMap h hx
      simpa only [LinearIsometryEquiv.apply_symm_apply] using h1
    · intro hx
      exact hQMap h⁻¹ hx
  have hMuPres (h : Gamma) : MeasurePreserving (h.val.1.symm : E → E) μ μ :=
    isometry_measurePreserving_restrict (isometry_preimage_ball h.val.1.symm radius)
  have hAC := withDensity_absolutelyContinuous μ (fun x => ENNReal.ofReal (ρ x))
  refine ⟨Kc, w, v, localJets, approx, localPhys, approxPhys,
    hKc_compact, hKc_sub_B, hKc_maps, ?_, ?_, ?_⟩
  · intro n
    exact ⟨(hw54 n).1, (hw54 n).2.1, (hw54 n).2.2.trans hEta_sub_Kc, rfl⟩
  · intro n
    have hvSmooth : ContDiff ℝ ∞ (v n) :=
      (ContDiff.sum fun h _ => deckAct_smooth h (hw54 n).1).const_smul _
    have hvSupp : tsupport (v n) ⊆ Kc := by
      intro x hx
      by_contra hxKc
      have hEach (h : Gamma) : deckAct h (w n) =ᶠ[𝓝 x] fun _ => (0 : A) := by
        apply notMem_tsupport_iff_eventuallyEq.mp
        intro hmem
        have hSub : tsupport (deckAct h (w n)) ⊆ Kc :=
          (deckAct_tsupport_subset h (w n)).trans
            ((image_mono (hw54 n).2.2).trans (subset_iUnion (fun g : Gamma =>
              (g.val.1 : E → E) '' tsupport η) h))
        exact hxKc (hSub hmem)
      have hv0 : v n =ᶠ[𝓝 x] fun _ => (0 : A) := by
        filter_upwards [(Finset.univ : Finset Gamma).eventually_all.2 fun h _ => hEach h] with y hy
        change (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, deckAct h (w n) y = 0
        have hZero (h : Gamma) : deckAct h (w n) y = 0 := hy h (Finset.mem_univ h)
        simp only [hZero, Finset.sum_const_zero, smul_zero]
      exact (notMem_tsupport_iff_eventuallyEq.mpr hv0) hx
    have hvCompact : HasCompactSupport (v n) :=
      hKc_compact.of_isClosed_subset (isClosed_tsupport (v n)) hvSupp
    exact ⟨hvSmooth, hvCompact, hvSupp, fun h => deckAct_avg h (w n)⟩
  · intro word hw
    have hLen (a : Fin word.length → Fin 4) : (List.ofFn a).length ≤ m := by
      simpa only [List.length_ofFn] using hw
    have hLocalExp := avgJetLp_coeFn Gamma localJets₀ word
    have hOnQ : (fun x : E => localJets word x) =ᵐ[vol.restrict Q] fun x => jets word x := by
      have hLocalExpQ :
          (fun x : E => localJets word x) =ᵐ[vol.restrict Q] fun x =>
            (Fintype.card Gamma : ℝ)⁻¹ •
              ∑ h : Gamma, ∑ a : Fin word.length → Fin 4,
                deckMix h word.length word.get a •
                  deckAct h (fun y => localJets₀ (List.ofFn a) y) x := by
        rw [← hMuQ]
        exact ae_restrict_of_ae hLocalExp
      have hPullQ (h : Gamma) (a : Fin word.length → Fin 4) :
          deckAct h (fun y => localJets₀ (List.ofFn a) y) =ᵐ[vol.restrict Q]
            deckAct h (fun y => jets (List.ofFn a) y) := by
        have h0 := (hWord54 (List.ofFn a) (hLen a)).2.2.1
        filter_upwards [(hQPres h).quasiMeasurePreserving.ae_eq_comp h0] with x hx
        exact congrArg h.val.2 hx
      have hEquivQ (h : Gamma) :
          (fun x : E => ∑ a : Fin word.length → Fin 4,
            deckMix h word.length word.get a • deckAct h (fun y => jets (List.ofFn a) y) x) =ᵐ[vol.restrict Q]
            fun x => jets word x := by
        have hEq := weak_jets_equivariant jets hInv0 hWeak' h word.length word.get hw
        rw [List.ofFn_get word] at hEq
        rw [← hMuQ]
        exact ae_restrict_of_ae hEq
      filter_upwards [hLocalExpQ, ae_forall_fintype (fun h => ae_forall_fintype (hPullQ h)),
        ae_forall_fintype hEquivQ] with x hExp hP hE
      rw [hExp]
      have hEach (h : Gamma) :
          (∑ a : Fin word.length → Fin 4,
            deckMix h word.length word.get a • deckAct h (fun y => localJets₀ (List.ofFn a) y) x) =
            jets word x := by
        calc
          (∑ a : Fin word.length → Fin 4,
            deckMix h word.length word.get a • deckAct h (fun y => localJets₀ (List.ofFn a) y) x)
              = ∑ a : Fin word.length → Fin 4,
                  deckMix h word.length word.get a • deckAct h (fun y => jets (List.ofFn a) y) x :=
                Finset.sum_congr rfl fun a _ => congrArg _ (hP h a)
          _ = jets word x := hE h
      simp_rw [hEach]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hCardNe, one_smul]
    have hZeroKc : (fun x : E => localJets word x) =ᵐ[μ.restrict Kcᶜ] fun _ => 0 := by
      have hTermZero (h : Gamma) (a : Fin word.length → Fin 4) :
          ∀ᵐ x ∂μ, x ∉ Kc → deckAct h (fun y => localJets₀ (List.ofFn a) y) x = 0 := by
        have h0 : ∀ᵐ y ∂μ, y ∉ tsupport χ → localJets₀ (List.ofFn a) y = 0 :=
          (ae_restrict_iff' (isClosed_tsupport χ).isOpen_compl.measurableSet).mp
            (hWord54 (List.ofFn a) (hLen a)).2.1
        filter_upwards [(hMuPres h).quasiMeasurePreserving.ae h0] with x hx hxKc
        have hyNotEta : h.val.1.symm x ∉ tsupport η := by
          intro hEta
          exact hxKc (mem_iUnion.mpr ⟨h, h.val.1.symm x, hEta,
            LinearIsometryEquiv.apply_symm_apply _ _⟩)
        have hyNotChi : h.val.1.symm x ∉ tsupport χ := fun hChi => hyNotEta (hChi_sub_Eta hChi)
        change h.val.2 (localJets₀ (List.ofFn a) (h.val.1.symm x)) = 0
        rw [hx hyNotChi, map_zero]
      filter_upwards [ae_restrict_of_ae hLocalExp,
        ae_restrict_of_ae (ae_forall_fintype fun h => ae_forall_fintype (hTermZero h)),
        ae_restrict_mem hKc_compact.isClosed.isOpen_compl.measurableSet] with x hExp hZ hxKc
      rw [hExp]
      have hAllZero (h : Gamma) (a : Fin word.length → Fin 4) :
          deckMix h word.length word.get a • deckAct h (fun y => localJets₀ (List.ofFn a) y) x = 0 := by
        rw [hZ h a hxKc, smul_zero]
      simp_rw [hAllZero, Finset.sum_const_zero, smul_zero]
    have hApproxVal (n : ℕ) : (fun x : E => approx word n x) =ᵐ[μ] δword word (v n) :=
      avgJetLp_smooth_value Gamma (fun u => approx₀ u n) (w n) (hw54 n).1 word
        fun a => (hWord54 (List.ofFn a) (hLen a)).2.2.2.1 n
    have hApproxLim : Tendsto (approx word) atTop (𝓝 (localJets word)) :=
      avgJetLp_tendsto Gamma approx₀ localJets₀ word fun a =>
        (hWord54 (List.ofFn a) (hLen a)).2.2.2.2
    refine ⟨hOnQ, hZeroKc, hApproxVal, hApproxLim,
      toPhysCLM_coeFn hMρ hPhysLe (localJets word), ?_,
      (toPhys.continuous.tendsto _).comp hApproxLim⟩
    intro n
    exact (toPhysCLM_coeFn hMρ hPhysLe (approx word n)).trans (hAC.ae_eq (hApproxVal n))

end KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisOrderedJetsHaveCompactDeckEquivariantCores
