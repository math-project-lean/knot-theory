import KnotHolonomy.ProofExecution20261113.OriginalASDBodyHasItsExactTwelveSelfDualCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenOrdinaryBodyShowsItsNativeCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOrdinaryBodyReadsItsNativeTensorWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOrdinaryBodyUnitaryDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyHasItsPrimalDualMetricGrams

universe u

open scoped Matrix MatrixOrder Kronecker

open private contDiff_inverse_entry euclideanCLM formProjection from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyHasItsExactTwelveSelfDualCoordinates
open private ordinaryAffineLocalDiffeo from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularEndPatchReadsItsActualPerturbationAndGainsOrder
open private axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedOrdinaryChartHasItsActualMetricAndFirstConnectionCoefficients
open private alternating_pair_expansion selected_pair_sign pairSign from
  KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients

private abbrev Ax := Fin 4
private abbrev Col := Fin 3
private abbrev M4 := Matrix Ax Ax ℝ
private abbrev C12 := EuclideanSpace ℝ (Col × Ax)
private abbrev Scalar := EuclideanSpace ℝ Col
private abbrev Six := EuclideanSpace ℝ (Col × Fin 6)
private abbrev Full := WithLp 2 (Scalar × Six)
private abbrev FullTwo := EuclideanSpace ℝ (Col × (Ax × Ax))

private def matrixOperator {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  let e := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
  ({ toFun := e, map_add' := map_add e, map_smul' := map_smul e } :
    Matrix ι ι ℝ →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)).toContinuousLinearMap

private def colorMatrix {ι : Type*} (M : Matrix ι ι ℝ) : Matrix (Col × ι) (Col × ι) ℝ :=
  (1 : Matrix Col Col ℝ) ⊗ₖ Mᵀ

private theorem color_matrix_entries {ι : Type*} (M : Matrix ι ι ℝ) (a b : Col × ι) :
    colorMatrix M a b = (if a.1 = b.1 then (1 : ℝ) else 0) * M b.2 a.2 := by
  rw [colorMatrix,Matrix.kronecker_apply,Matrix.transpose_apply,Matrix.one_apply]

private theorem color_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v w : EuclideanSpace ℝ (Col × ι)) :
    inner ℝ (matrixOperator (colorMatrix M) v) w =
      ∑ c : Col, ∑ i : ι, ∑ j : ι, M i j * v.ofLp (c,i) * w.ofLp (c,j) := by
  change inner ℝ (Matrix.toEuclideanCLM (n := Col × ι) (𝕜 := ℝ) (colorMatrix M) v) w = _
  rw [real_inner_comm,Matrix.inner_toEuclideanCLM]
  have hRow (q : Col × ι) : (colorMatrix M *ᵥ v.ofLp) q = ∑ i : ι, M i q.2 * v.ofLp (q.1,i) := by
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,color_matrix_entries]
    rw [Finset.sum_eq_single q.1]
    · simp only [ite_true,one_mul]
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  simp only [dotProduct,Fintype.sum_prod_type,hRow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem colorOperator_smooth {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [DecidableEq ι] {U : Set X} {M : X → Matrix ι ι ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) U) :
    ContDiffOn ℝ ∞ (fun x => matrixOperator (colorMatrix (M x))) U := by
  apply (matrixOperator : Matrix (Col × ι) (Col × ι) ℝ →L[ℝ] _).contDiff.comp_contDiffOn
  apply contDiffOn_pi.mpr
  intro a
  apply contDiffOn_pi.mpr
  intro b
  simp only [color_matrix_entries]
  exact contDiffOn_const.mul (hM b.2 a.2)

private theorem matrix_operator_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.IsHermitian) : (matrixOperator M).adjoint = matrixOperator M := by
  have h := map_star (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) M
  change matrixOperator (star M) = (matrixOperator M).adjoint at h
  rw [← h]
  have hStar : star M = M := hM
  rw [hStar]

private theorem matrix_operator_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (v : EuclideanSpace ℝ ι) (hv : v ≠ 0) :
    0 < inner ℝ (matrixOperator M v) v := by
  change 0 < inner ℝ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M v) v
  rw [real_inner_comm,Matrix.inner_toEuclideanCLM]
  have hz : v.ofLp ≠ 0 := fun h => hv (WithLp.ofLp_injective 2 h)
  exact hM.dotProduct_mulVec_pos hz

private abbrev scalarPart : Full →L[ℝ] Scalar := WithLp.fstL 2 ℝ Scalar Six

private def expandTwo : Full →L[ℝ] FullTwo :=
  euclideanCLM fun a => ∑ j : Fin 6, pairSign a.2.1 a.2.2 j • formProjection a.1 j

private theorem expandTwo_value (y : Full) (c : Col) (i j : Ax) :
    (expandTwo y).ofLp (c,i,j) = ∑ l : Fin 6, pairSign i j l * y.ofLp.2.ofLp (c,l) := by
  change (∑ l : Fin 6, pairSign i j l • formProjection c l) y = _
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  rfl

private theorem expandTwo_selected (y : Full) (c : Col) (l : Fin 6) :
    (expandTwo y).ofLp (c,ASDGeometry.pairFirst l,ASDGeometry.pairSecond l) = y.ofLp.2.ofLp (c,l) := by
  rw [expandTwo_value]
  simp only [selected_pair_sign]
  simp [ite_mul]

private theorem expandTwo_scalar_injective {y : Full}
    (h₀ : scalarPart y = 0) (h₂ : expandTwo y = 0) : y = 0 := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact h₀
  · apply PiLp.ext
    rintro ⟨c,l⟩
    rw [← expandTwo_selected y c l,h₂]
    rfl

private abbrev formGram (M : M4) : FullTwo →L[ℝ] FullTwo :=
  matrixOperator (colorMatrix (M ⊗ₖ M))

private def targetGram (M : M4) (r : C12 →L[ℝ] Full) : C12 →L[ℝ] C12 :=
  let r₀ := scalarPart.comp r
  let r₂ := expandTwo.comp r
  r₀.adjoint.comp r₀ + r₂.adjoint.comp ((formGram M).comp r₂)

private theorem target_pair (M : M4) (r : C12 →L[ℝ] Full) (v w : C12) :
    inner ℝ (targetGram M r v) w =
      inner ℝ (r v).ofLp.1 (r w).ofLp.1 +
        ∑ c : Col, ∑ i : Ax, ∑ j : Ax, ∑ k : Ax, ∑ l : Ax,
          M i k * M j l * (expandTwo (r v)).ofLp (c,i,j) * (expandTwo (r w)).ofLp (c,k,l) := by
  simp only [targetGram,_root_.add_apply,ContinuousLinearMap.comp_apply,inner_add_left,
    ContinuousLinearMap.adjoint_inner_left]
  congr 1
  rw [color_pair]
  simp only [Fintype.sum_prod_type,Matrix.kronecker_apply]

private theorem target_positive (M : M4) (hM : M.PosDef) (r : C12 →L[ℝ] Full)
    (hr : Function.Injective r) (v : C12) (hv : v ≠ 0) :
    0 < inner ℝ (targetGram M r v) v := by
  let y := r v
  have hy : y ≠ 0 := fun h => hv (hr (h.trans r.map_zero.symm))
  have hp : (colorMatrix (M ⊗ₖ M)).PosDef :=
    (Matrix.PosDef.one : (1 : Matrix Col Col ℝ).PosDef).kronecker (hM.kronecker hM).transpose
  simp only [targetGram,_root_.add_apply,ContinuousLinearMap.comp_apply,inner_add_left,
    ContinuousLinearMap.adjoint_inner_left]
  change 0 < inner ℝ (scalarPart y) (scalarPart y) +
    inner ℝ (formGram M (expandTwo y)) (expandTwo y)
  by_cases he : expandTwo y = 0
  · rw [he,map_zero,inner_zero_right,add_zero]
    exact real_inner_self_pos.mpr (fun h => hy (expandTwo_scalar_injective h he))
  · exact add_pos_of_nonneg_of_pos real_inner_self_nonneg (matrix_operator_pos hp _ he)

private theorem target_adjoint (M : M4) (hM : M.PosDef) (r : C12 →L[ℝ] Full) :
    (targetGram M r).adjoint = targetGram M r := by
  have hp : (colorMatrix (M ⊗ₖ M)).PosDef :=
    (Matrix.PosDef.one : (1 : Matrix Col Col ℝ).PosDef).kronecker (hM.kronecker hM).transpose
  have hAdj : (formGram M).adjoint = formGram M := matrix_operator_adjoint _ hp.isHermitian
  simp only [targetGram,map_add,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,hAdj,ContinuousLinearMap.comp_assoc]

private theorem smooth_adjoint {X A B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    {U : Set X} {r : X → A →L[ℝ] B} (hr : ContDiffOn ℝ ∞ r U) :
    ContDiffOn ℝ ∞ (fun x => (r x).adjoint) U := by
  let e := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := A) (F := B)
  let J : (A →L[ℝ] B) →L[ℝ] (B →L[ℝ] A) :=
    { toFun := e
      map_add' := map_add e
      map_smul' := fun c L => by simpa only [starRingEnd_apply,star_trivial,RingHom.id_apply] using map_smulₛₗ e c L
      cont := e.continuous }
  exact J.contDiff.comp_contDiffOn hr

private theorem target_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {M : X → M4} {r : X → C12 →L[ℝ] Full}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) U) (hr : ContDiffOn ℝ ∞ r U) :
    ContDiffOn ℝ ∞ (fun x => targetGram (M x) (r x)) U := by
  have h₀ : ContDiffOn ℝ ∞ (fun x => scalarPart.comp (r x)) U := contDiffOn_const.clm_comp hr
  have h₂ : ContDiffOn ℝ ∞ (fun x => expandTwo.comp (r x)) U := contDiffOn_const.clm_comp hr
  have hG : ContDiffOn ℝ ∞ (fun x => formGram (M x)) U := by
    apply colorOperator_smooth (ι := Ax × Ax) (M := fun x => M x ⊗ₖ M x)
    intro i j
    change ContDiffOn ℝ ∞ (fun x => M x i.1 j.1 * M x i.2 j.2) U
    exact (hM i.1 j.1).mul (hM i.2 j.2)
  exact ((smooth_adjoint h₀).clm_comp h₀).add
    ((smooth_adjoint h₂).clm_comp (hG.clm_comp h₂))

private theorem finite_contraction {κ ι : Type*} [Fintype κ] [Fintype ι]
    (L : κ → ι → ℝ) (v w : ι → ℝ) :
    (∑ a : κ, (∑ i : ι, L a i * v i) * (∑ j : ι, L a j * w j)) =
      ∑ i : ι, ∑ j : ι, (∑ a : κ, L a i * L a j) * v i * w j := by
  let z (a : κ) (i j : ι) := L a i * v i * (L a j * w j)
  calc
    _ = ∑ a : κ, ∑ i : ι, ∑ j : ι, z a i j := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum,z]
    _ = ∑ i : ι, ∑ a : κ, ∑ j : ι, z a i j := Finset.sum_comm
    _ = ∑ i : ι, ∑ j : ι, ∑ a : κ, z a i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by dsimp [z]; ring

/-- The metric inverse raises one independent index for every tensor slot. -/
private theorem tensor_contraction {X F : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {p : ℕ}
    (o : OrthonormalBasis Ax ℝ X) (D : Module.Basis Ax ℝ X) (φ : F →ₗᵢ[ℝ] Scalar)
    (T R : ContinuousMultilinearMap ℝ (fun _ : Fin p => X) F) :
    (∑ α : Fin p → Ax, inner ℝ (T (fun j => o (α j))) (R (fun j => o (α j)))) =
      ∑ c : Col, ∑ i : Fin p → Ax, ∑ j : Fin p → Ax,
        (∏ a : Fin p, (Matrix.gram ℝ D)⁻¹ (i a) (j a)) *
          (φ (T (fun a => D (i a)))).ofLp c * (φ (R (fun a => D (j a)))).ofLp c := by
  classical
  let A : M4 := o.toBasis.toMatrix D
  let B : M4 := D.toMatrix o.toBasis
  have hAB : A * B = 1 := o.toBasis.toMatrix_mul_toMatrix_flip D
  have hBA : B * A = 1 := D.toMatrix_mul_toMatrix_flip o.toBasis
  have hGram : Aᵀ * A = Matrix.gram ℝ D := by
    ext i j
    change (Aᵀ * A) i j = inner ℝ (D i) (D j)
    rw [← o.repr.inner_map_map (D i) (D j),PiLp.inner_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    change ((o.repr (D i)).ofLp a) * ((o.repr (D j)).ofLp a) =
      inner ℝ ((o.repr (D i)).ofLp a) ((o.repr (D j)).ofLp a)
    simp [RCLike.inner_apply,mul_comm]
  have hInv : (Matrix.gram ℝ D)⁻¹ = B * Bᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [← hGram]
    calc
      (B * Bᵀ) * (Aᵀ * A) = B * (Bᵀ * Aᵀ) * A := by noncomm_ring
      _ = 1 := by rw [← Matrix.transpose_mul,hAB,Matrix.transpose_one,mul_one,hBA]
  let L (α i : Fin p → Ax) := ∏ a : Fin p, B (i a) (α a)
  have hB (a : Ax) : ∑ i : Ax, B i a • D i = o a :=
    D.sum_toMatrix_smul_self o.toBasis a
  have hExpand (G : ContinuousMultilinearMap ℝ (fun _ : Fin p => X) F)
      (α : Fin p → Ax) (c : Col) :
      (φ (G (fun a => o (α a)))).ofLp c =
        ∑ i : Fin p → Ax, L α i * (φ (G (fun a => D (i a)))).ofLp c := by
    have he : G (fun a => o (α a)) = ∑ i : Fin p → Ax, L α i • G (fun a => D (i a)) := by
      rw [show (fun a : Fin p => o (α a)) =
        (fun a => ∑ i : Ax, B i (α a) • D i) from funext fun a => (hB (α a)).symm]
      change G.toMultilinearMap (fun a => ∑ i : Ax, B i (α a) • D i) = _
      rw [G.toMultilinearMap.map_sum]
      exact Finset.sum_congr rfl fun i _ => G.toMultilinearMap.map_smul_univ _ _
    let C : F →L[ℝ] ℝ := (PiLp.proj 2 (fun _ : Col => ℝ) c).comp φ.toContinuousLinearMap
    change C (G (fun a => o (α a))) = ∑ i, L α i * C (G (fun a => D (i a)))
    simp only [he,map_sum,map_smul,smul_eq_mul]
  have hRaise (i j : Fin p → Ax) : (∑ α : Fin p → Ax, L α i * L α j) =
      ∏ a : Fin p, (Matrix.gram ℝ D)⁻¹ (i a) (j a) := by
    calc
      _ = ∑ α : Fin p → Ax, ∏ a : Fin p, B (i a) (α a) * B (j a) (α a) := by
        apply Finset.sum_congr rfl
        intro α _
        exact Finset.prod_mul_distrib.symm
      _ = ∏ a : Fin p, ∑ α : Ax, B (i a) α * B (j a) α :=
        (Fintype.prod_sum (fun a : Fin p => fun α : Ax => B (i a) α * B (j a) α)).symm
      _ = _ := by
        simp only [hInv,Matrix.mul_apply,Matrix.transpose_apply]
  calc
    _ = ∑ α : Fin p → Ax, ∑ c : Col,
        (φ (T (fun a => o (α a)))).ofLp c * (φ (R (fun a => o (α a)))).ofLp c := by
      apply Finset.sum_congr rfl
      intro α _
      rw [← φ.inner_map_map,PiLp.inner_apply]
      exact Finset.sum_congr rfl fun c _ => by simp [RCLike.inner_apply,mul_comm]
    _ = ∑ c : Col, ∑ α : Fin p → Ax,
        (φ (T (fun a => o (α a)))).ofLp c * (φ (R (fun a => o (α a)))).ofLp c :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      simp_rw [hExpand,finite_contraction,hRaise]

private theorem finite_rank_one_sum (F : (Fin 1 → Ax) → ℝ) :
    (∑ a, F a) = ∑ i : Ax, F ![i] := by
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) Ax)
  intro a
  congr 1
  funext j
  fin_cases j
  rfl

private theorem finite_rank_two_sum (F : (Fin 2 → Ax) → ℝ) :
    (∑ a, F a) = ∑ i : Ax, ∑ j : Ax, F ![i,j] := by
  calc
    _ = ∑ a : Ax × Ax, F ![a.1,a.2] := by
      apply Fintype.sum_equiv (piFinTwoEquiv fun _ : Fin 2 => Ax)
      intro a
      congr 1
      funext j
      fin_cases j <;> rfl
    _ = _ := Fintype.sum_prod_type _

/-- Coercivity on a compact patch follows by minimizing on its product with the unit sphere. -/
private theorem compact_operator_bounds {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [ProperSpace F]
    {K U : Set X} (hK : IsCompact K) (hKU : K ⊆ U)
    {A : X → F →L[ℝ] F} (hA : ContinuousOn A U)
    (hPos : ∀ x ∈ U, ∀ v : F, v ≠ 0 → 0 < inner ℝ (A x v) v) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
      ∀ x ∈ K, ∀ v : F, l * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v ∧ ‖A x‖ ≤ u := by
  let D := K ×ˢ Metric.sphere (0 : F) 1
  let q (a : X × F) := inner ℝ (A a.1 a.2) a.2
  have hc : IsCompact D := hK.prod (isCompact_sphere _ _)
  have hq : ContinuousOn q D :=
    ((hA.comp continuous_fst.continuousOn (fun _ ha => hKU ha.1)).clm_apply
      continuous_snd.continuousOn).inner continuous_snd.continuousOn
  have hp (a : X × F) (ha : a ∈ D) : 0 < q a :=
    hPos a.1 (hKU ha.1) a.2 (fun h => by
      have hn := mem_sphere_zero_iff_norm.mp ha.2
      rw [h,norm_zero] at hn
      norm_num at hn)
  have hLower : ∃ l > (0 : ℝ), ∀ a ∈ D, l ≤ q a := by
    by_cases hne : D.Nonempty
    · obtain ⟨a,ha,hm⟩ := hc.exists_isMinOn hne hq
      exact ⟨q a,hp a ha,hm⟩
    · exact ⟨1,zero_lt_one,fun a ha => False.elim (hne ⟨a,ha⟩)⟩
  obtain ⟨l,hl,hL⟩ := hLower
  obtain ⟨u,hu⟩ := hK.exists_bound_of_continuousOn (hA.mono hKU)
  refine ⟨l,max u 1,hl,zero_lt_one.trans_le (le_max_right _ _),fun x hx v => ⟨?_,(hu x hx).trans (le_max_left _ _)⟩⟩
  by_cases hv : v = 0
  · simp [hv]
  · let e : ℝ := ‖v‖⁻¹
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have he : (x,e • v) ∈ D := ⟨hx,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)⟩
    have h := hL (x,e • v) he
    calc
      _ ≤ q (x,e • v) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = _ := by
        change inner ℝ (A x (e • v)) (e • v) * ‖v‖ ^ 2 = _
        simp only [map_smul,real_inner_smul_left,real_inner_smul_right,e]
        field_simp

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
/-- Original primal and self-dual Hilbert pairings in the same affine body chart. -/
theorem the_same_actual_body_primal_and_selfdual_target_slots_have_their_physical_grams :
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
  let Dref := S.nativeAdjoint;
  let _μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let V := Model 4;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let C := EuclideanSpace ℝ (Fin 3 × Fin 4);
  let F0 := EuclideanSpace ℝ (Fin 3);
  let F6 := EuclideanSpace ℝ (Fin 3 × Fin 6);
  let Y := WithLp 2 (F0 × F6);
  let T0 := ASDAdjoint.CovariantTensor E 0;
  let Form := ASDClosedGraph.TwoForm E;
  let b := stdOrthonormalBasis ℝ ad;
  let G4 := Matrix (Fin 4) (Fin 4) ℝ;
  let low := fun i : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) i : Fin 6);
  let high := fun i : Fin 3 => (Fin.natAdd 3 i : Fin 6);
  let H := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient;
  ∃ (hcolor : Module.finrank ℝ ad = 3) (ε : ℝ), 0 < ε ∧
    (∀ Gm : G4, ‖Gm - (1 : G4)‖ < ε →
      Matrix.det (fun i j : Fin 3 => H Gm (low i) (high j)) ≠ 0) ∧
    ∀ (a₀ : P) (L : V ≃L[ℝ] V) (Uhat O : Set V),
      let c := extChartAt (𝓡 4) a₀;
      let coord := fun x : V => c a₀ + L x;
      let qMap := fun x : V => c.symm (coord x);
      let U := coord ⁻¹' (AdjointTensorChartReadout.chartDomain E J a₀);
      let fiber := fun x : V =>
        (trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ (qMap x);
      let dir := fun (x : V) (i : Fin 4) => mfderiv (𝓘(ℝ, V)) (𝓡 4) qMap x (d i);
      let gram : V → G4 := fun x => fun i j => g.tensor (qMap x) (dir x i) (dir x j);
      let frameMat : V → G4 := fun x => fun i j =>
        ((ASDGeometry.tangentCoordinates G (qMap x)) (dir x j)).ofLp i;
      IsOpen Uhat → Uhat ⊆ U → IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
      (∀ x ∈ Uhat, ASDGeometry.volumeCoefficient G g (qMap x) * Matrix.det (frameMat x) =
        Real.sqrt (Matrix.det (gram x))) →
      (∀ x ∈ Uhat, ‖gram x - (1 : G4)‖ < ε) →
      let color := fun (x : V) (u : ASDAdjoint.Fiber E (qMap x)) (i : Fin 3) =>
        b.repr (fiber x u) (Fin.cast hcolor.symm i);
      let coeff := fun (T : Form) (x : V) =>
        (WithLp.toLp 2 (fun ci : Fin 3 × Fin 6 =>
          color x (T (qMap x) ![dir x (ASDGeometry.pairFirst ci.2),
            dir x (ASDGeometry.pairSecond ci.2)]) ci.1) : F6);
      let phys := fun (u : T0) (T : Form) (x : V) =>
        (WithLp.toLp 2
          ((WithLp.toLp 2 (fun ci : Fin 3 => color x (u (qMap x) 0) ci) : F0), coeff T x) : Y);
      let SD := fun (x : V) (y : Y) =>
        ∀ i : Fin 3, ∀ l : Fin 6,
          (∑ j : Fin 6, H (gram x) l j * (WithLp.ofLp y).2.ofLp (i,j)) =
            (WithLp.ofLp y).2.ofLp (i,l);
      let T1 := ASDAdjoint.CovariantTensor E 1;
      let T2 := ASDAdjoint.CovariantTensor E 2;
      let Source := fun (T : T1) (x : V) =>
        (WithLp.toLp 2 (fun ci : Fin 3 × Fin 4 => color x (T (qMap x) ![dir x ci.2]) ci.1) : C);
      let Native0 := fun (T : T0) (q : P) =>
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
          ad g q ASDDomains.coefficientBasis (T q);
      let Native1 := fun (T : T1) (q : P) =>
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
          ad g q ASDDomains.coefficientBasis (T q);
      let Native2 := fun (T : T2) (q : P) =>
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2)
          ad g q ASDDomains.coefficientBasis (T q);
      let two := fun (T : Form) (q : P) => ((ASDClosedGraph.selfDualPart E g T) q).toContinuousMultilinearMap;
      let PairVal := fun (y : Y) (c : Fin 3) (i j : Fin 4) =>
        ∑ l : Fin 6, ((if ASDGeometry.pairFirst l = i ∧ ASDGeometry.pairSecond l = j then (1 : ℝ) else 0) -
          (if ASDGeometry.pairSecond l = i ∧ ASDGeometry.pairFirst l = j then (1 : ℝ) else 0)) *
          (WithLp.ofLp y).2.ofLp (c,l);
      ∃ (encode : Y →L[ℝ] C) (restore : V → C →L[ℝ] Y)
        (Gsrc Gtgt : V → C →L[ℝ] C),
        (∀ y i r, (encode y).ofLp (i,r) =
          Fin.cases ((WithLp.ofLp y).1.ofLp i)
            (fun j : Fin 3 => 2 * (WithLp.ofLp y).2.ofLp (i,low j)) r) ∧
        ContDiffOn ℝ ∞ restore Uhat ∧
        (∀ x ∈ Uhat, ∀ a : C, SD x (restore x a) ∧ encode (restore x a) = a) ∧
        (∀ x ∈ Uhat, ∀ y : Y, SD x y → restore x (encode y) = y) ∧
        ContDiffOn ℝ ∞ Gsrc Uhat ∧ ContDiffOn ℝ ∞ Gtgt Uhat ∧
        (∀ x ∈ Uhat, (Gsrc x).adjoint = Gsrc x ∧ (Gtgt x).adjoint = Gtgt x) ∧
        (∀ x ∈ Uhat, ∀ v : C, v ≠ 0 →
          0 < inner ℝ (Gsrc x v) v ∧ 0 < inner ℝ (Gtgt x v) v) ∧
        (∀ x ∈ Uhat, ∀ v w : C,
          inner ℝ (Gsrc x v) w =
            ∑ c : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4,
              ((gram x)⁻¹ i j) * (v.ofLp (c,i)) * (w.ofLp (c,j))) ∧
        (∀ x ∈ Uhat, ∀ v w : C,
          inner ℝ (Gtgt x v) w =
            inner ℝ (WithLp.ofLp (restore x v)).1 (WithLp.ofLp (restore x w)).1 +
            ∑ c : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
              ((gram x)⁻¹ i k) * ((gram x)⁻¹ j l) *
                PairVal (restore x v) c i j * PairVal (restore x w) c k l) ∧
        (∀ x ∈ Uhat, ∀ T R : T1,
          inner ℝ (Native1 T (qMap x)) (Native1 R (qMap x)) =
            inner ℝ (Gsrc x (Source T x)) (Source R x)) ∧
        (∀ x ∈ Uhat, ∀ (T R : T0) (A B : Form),
          inner ℝ (Native0 T (qMap x)) (Native0 R (qMap x)) +
            inner ℝ (Native2 (two A) (qMap x)) (Native2 (two B) (qMap x)) =
            inner ℝ (Gtgt x (encode (phys T (ASDClosedGraph.selfDualPart E g A) x)))
              (encode (phys R (ASDClosedGraph.selfDualPart E g B) x))) ∧
        ∃ (lower upper : ℝ), 0 < lower ∧ 0 < upper ∧
          ∀ x ∈ closure O, ∀ v : C,
            lower * ‖v‖^2 ≤ inner ℝ (Gsrc x v) v ∧
            lower * ‖v‖^2 ≤ inner ℝ (Gtgt x v) v ∧
            ‖Gsrc x‖ ≤ upper ∧ ‖Gtgt x‖ ≤ upper

:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g _Dref _μ ad hGeo V d C F0 F6 Y T0 Form b G4 low high H
  obtain ⟨hcolor,ε,hε,hBlock,hStage⟩ :=
    OriginalASDBodyHasItsExactTwelveSelfDualCoordinates.the_same_actual_body_selfdual_target_is_encoded_by_the_twelve_periodic_coordinates
      S hGeo
  refine ⟨hcolor,ε,hε,hBlock,?_⟩
  intro a₀ L Uhat O c coord qMap U fiber dir gram frameMat hUhat hSub hO hCompact hCU hOrient hNear
    color coeff phys SD T1 T2 Source Native0 Native1 Native2 two PairVal
  obtain ⟨hPosDef,hSD,encode,restore,hEncode,hRestoreSmooth,hEncodeRestore,hRestoreEncode,_,_⟩ :=
    hStage a₀ L Uhat O hUhat hSub hO hCompact hCU hOrient hNear

  have hGramSmooth : ContDiffOn ℝ ∞ gram Uhat := by
    intro x hx
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hUhat x hx
    let W := Metric.ball x (r/2)
    have hW : IsOpen W := Metric.isOpen_ball
    have hWclosed : closure W ⊆ Metric.closedBall x (r/2) :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    have hWcompact : IsCompact (closure W) :=
      (isCompact_closedBall x (r/2)).of_isClosed_subset isClosed_closure hWclosed
    have hWU : closure W ⊆ U := hWclosed.trans
      ((Metric.closedBall_subset_ball (half_lt_self hr)).trans (hball.trans hSub))
    obtain ⟨U',_gV,_B,_D,hU',hW',_,hs,_,_⟩ :=
      OriginalASDNormalizedOrdinaryChartHasItsActualMetricAndFirstConnectionCoefficients.the_same_original_ordinary_chart_has_the_literal_smooth_metric_and_reference_coefficients
        S hGeo a₀ L W hW hWcompact hWU
    have hx' := hW' (subset_closure (Metric.mem_ball_self (half_pos hr) : x ∈ W))
    exact ((hs x hx').contDiffAt (hU'.mem_nhds hx')).contDiffWithinAt
  have hInvSmooth (i j : Ax) : ContDiffOn ℝ ∞ (fun x => (gram x)⁻¹ i j) Uhat :=
    contDiff_inverse_entry (fun i j => contDiffOn_pi.1 (contDiffOn_pi.1 hGramSmooth i) j)
      (fun x hx => (hPosDef x hx).1.det_pos.ne') i j
  let Gsrc (x : V) : C →L[ℝ] C := matrixOperator (colorMatrix (gram x)⁻¹)
  let Gtgt (x : V) : C →L[ℝ] C := targetGram (gram x)⁻¹ (restore x)
  have hSrcSmooth : ContDiffOn ℝ ∞ Gsrc Uhat := colorOperator_smooth hInvSmooth
  have hTgtSmooth : ContDiffOn ℝ ∞ Gtgt Uhat := target_smooth hInvSmooth hRestoreSmooth
  have hSrcPosDef (x : V) (hx : x ∈ Uhat) : (colorMatrix (gram x)⁻¹).PosDef :=
    (Matrix.PosDef.one : (1 : Matrix Col Col ℝ).PosDef).kronecker (hPosDef x hx).1.inv.transpose
  have hAdjoint (x : V) (hx : x ∈ Uhat) :
      (Gsrc x).adjoint = Gsrc x ∧ (Gtgt x).adjoint = Gtgt x :=
    ⟨matrix_operator_adjoint _ (hSrcPosDef x hx).isHermitian, target_adjoint _ (hPosDef x hx).1.inv _⟩
  have hPos (x : V) (hx : x ∈ Uhat) (v : C) (hv : v ≠ 0) :
      0 < inner ℝ (Gsrc x v) v ∧ 0 < inner ℝ (Gtgt x v) v := by
    refine ⟨matrix_operator_pos (hSrcPosDef x hx) v hv, target_positive _ (hPosDef x hx).1.inv _ ?_ v hv⟩
    intro a a' h
    simpa only [(hEncodeRestore x hx a).2,(hEncodeRestore x hx a').2] using congrArg encode h
  have hSrcPair (x : V) (v w : C) :
      inner ℝ (Gsrc x v) w =
        ∑ c : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4,
          (gram x)⁻¹ i j * v.ofLp (c,i) * w.ofLp (c,j) :=
    color_pair _ v w
  have hSign (i j : Ax) (l : Fin 6) : pairSign i j l =
      ((if ASDGeometry.pairFirst l = i ∧ ASDGeometry.pairSecond l = j then (1 : ℝ) else 0) -
        (if ASDGeometry.pairSecond l = i ∧ ASDGeometry.pairFirst l = j then (1 : ℝ) else 0)) := by
    simp only [pairSign,eq_comm (a := i),eq_comm (a := j)]
  have hTgtPair (x : V) (v w : C) :
      inner ℝ (Gtgt x v) w =
        inner ℝ (WithLp.ofLp (restore x v)).1 (WithLp.ofLp (restore x w)).1 +
          ∑ c : Fin 3, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
            (gram x)⁻¹ i k * (gram x)⁻¹ j l *
              PairVal (restore x v) c i j * PairVal (restore x w) c k l := by
    simpa only [expandTwo_value,hSign,PairVal] using target_pair (gram x)⁻¹ (restore x) v w
  have hUniform : ∃ (lower upper : ℝ), 0 < lower ∧ 0 < upper ∧
      ∀ x ∈ closure O, ∀ v : C,
        lower * ‖v‖^2 ≤ inner ℝ (Gsrc x v) v ∧
        lower * ‖v‖^2 ≤ inner ℝ (Gtgt x v) v ∧
        ‖Gsrc x‖ ≤ upper ∧ ‖Gtgt x‖ ≤ upper := by
    obtain ⟨l₁,u₁,hl₁,hu₁,h₁⟩ := compact_operator_bounds hCompact hCU hSrcSmooth.continuousOn
      (fun x hx v hv => (hPos x hx v hv).1)
    obtain ⟨l₂,u₂,hl₂,hu₂,h₂⟩ := compact_operator_bounds hCompact hCU hTgtSmooth.continuousOn
      (fun x hx v hv => (hPos x hx v hv).2)
    refine ⟨min l₁ l₂,max u₁ u₂,lt_min hl₁ hl₂,hu₁.trans_le (le_max_left _ _),fun x hx v => ?_⟩
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (h₁ x hx v).1,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (h₂ x hx v).1,
      (h₁ x hx v).2.trans (le_max_left _ _),(h₂ x hx v).2.trans (le_max_right _ _)⟩

  obtain ⟨raw,hRaw,hRawData⟩ := ordinaryAffineLocalDiffeo G a₀ L
  let part := raw.toPartialEquiv.copy qMap hRaw raw.symm rfl raw.source rfl raw.target rfl
  let chart := raw.replacePartialEquiv part (PartialEquiv.copy_eq _ _ _ _ _ _ _ _ _).symm
  have hChartEq : chart = raw := raw.replacePartialEquiv_eq_self _ _
  have hEqv (x : V) (hx : x ∈ Uhat) :
      ∃ e : V ≃L[ℝ] TangentSpace (𝓡 4) (qMap x), ∀ i : Fin 4, e (axis i) = dir x i := by
    have hChart :
        x ∈ chart.source ∧ ContMDiffAt (𝓡 4) (𝓡 4) ∞ chart x ∧
          ContMDiffAt (𝓡 4) (𝓡 4) ∞ chart.symm (chart x) := by
      rw [hChartEq]
      exact hRawData x (hSub hx).1
    obtain ⟨e,he⟩ := original_smooth_local_coordinate_mfderiv_invertible chart x
      hChart.1 hChart.2.1 hChart.2.2
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.trans e,fun i => ?_⟩
    exact DFunLike.congr_fun he (d i)
  choose tangentIso hTangentIso using hEqv

  let hBase (x : V) (hx : x ∈ Uhat) :
      qMap x ∈ (trivializationAt ad (ASDAdjoint.Fiber E) a₀).baseSet := (hSub hx).2
  let reindex : EuclideanSpace ℝ (Fin (Module.finrank ℝ ad)) ≃ₗᵢ[ℝ] Scalar :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hcolor)
  let φ (x : V) (hx : x ∈ Uhat) : ASDAdjoint.Fiber E (qMap x) ≃ₗᵢ[ℝ] Scalar :=
    ((AdjointUnitaryFrame.frameIsometry E J a₀ (qMap x) (hBase x hx)).trans b.repr).trans reindex
  have hColor (x : V) (hx : x ∈ Uhat) (v : ASDAdjoint.Fiber E (qMap x)) (i : Col) :
      (φ x hx v).ofLp i = color x v i := by
    change b.repr (AdjointUnitaryFrame.frameIsometry E J a₀ (qMap x) (hBase x hx) v)
      (Fin.cast hcolor.symm i) = _
    let triv := trivializationAt ad (ASDAdjoint.Fiber E) a₀
    let e := triv.continuousLinearEquivAt ℝ (qMap x) (hBase x hx)
    have h₁ : AdjointUnitaryFrame.frameIsometry E J a₀ (qMap x) (hBase x hx) v = e v :=
      congrFun (AdjointUnitaryFrame.frameIsometry_full_value E J a₀ (qMap x) (hBase x hx)) v
    have h₂ : e v = fiber x v :=
      congrFun (triv.coe_continuousLinearEquivAt_eq (R := ℝ) (hBase x hx)) v
    exact congrArg (fun y : ad => (b.repr y).ofLp (Fin.cast hcolor.symm i)) (h₁.trans h₂)
  let PT (x : V) := PhysicalTangentMetric.PhysicalTangent g (qMap x)
  let tn (x : V) := PhysicalTangentMetric.PhysicalTangent.toNative g (qMap x)
  let D (x : V) (hx : x ∈ Uhat) : Module.Basis Ax ℝ (PT x) :=
    (EuclideanSpace.basisFun Ax ℝ).toBasis.map
      ((tangentIso x hx).toLinearEquiv.trans (tn x).symm)
  have hDirection (x : V) (hx : x ∈ Uhat) (i : Ax) : tn x (D x hx i) = dir x i := by
    change tn x ((tn x).symm (tangentIso x hx (EuclideanSpace.basisFun Ax ℝ i))) = _
    rw [(tn x).apply_symm_apply, EuclideanSpace.basisFun_apply]
    exact hTangentIso x hx i
  have hGramD (x : V) (hx : x ∈ Uhat) : Matrix.gram ℝ (D x hx) = gram x := by
    ext i j
    change inner ℝ (D x hx i) (D x hx j) = _
    rw [PhysicalTangentMetric.PhysicalTangent.inner_eq_g]
    change g.tensor (qMap x) (tn x (D x hx i)) (tn x (D x hx j)) = _
    rw [hDirection,hDirection]
  let ortho (x : V) := CFCMetricReadout.originalMetricONB g (qMap x)
  have hOrtho (x : V) (i : Ax) :
      tn x (ortho x i) = CovariantSobolev.metricFrame g (qMap x) i := by
    change tn x (CFCMetricReadout.originalMetricONB g (qMap x) i) = _
    rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g (qMap x)) i]
    exact (tn x).apply_symm_apply _
  let At (x : V) (p : ℕ) :=
    ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) (qMap x)) (ASDAdjoint.Fiber E (qMap x))
  let nativeRead (x : V) (p : ℕ) :=
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p)
      ad g (qMap x) ASDDomains.coefficientBasis
  let view (x : V) {p : ℕ} (T : At x p) := PhysicalTangentMetric.PhysicalTangent.physicalTensor g (qMap x) T

  -- The CFC read is the full ordered tensor inner product in its original metric ONB.
  have hNativeInner (x : V) (p : ℕ) (T R : At x p) :
      inner ℝ (nativeRead x p T) (nativeRead x p R) =
        ∑ a : Fin p → Ax, inner ℝ (view x T (fun j => ortho x (a j))) (view x R (fun j => ortho x (a j))) := by
    let ψ := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E)
      ad (qMap x) ASDDomains.coefficientBasis
    rw [PiLp.inner_apply,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    let z : Fin p → TangentSpace (𝓡 4) (qMap x) :=
      fun j => CovariantSobolev.metricFrame g (qMap x) (a j)
    have harg : (fun j : Fin p => tn x (ortho x (a j))) = z := funext fun j => hOrtho x (a j)
    change (∑ i : Fin ASDDomains.coefficientDimension, inner ℝ ((ψ (T z)).ofLp i) ((ψ (R z)).ofLp i)) =
      inner ℝ (T (fun j => tn x (ortho x (a j)))) (R (fun j => tn x (ortho x (a j))))
    rw [← PiLp.inner_apply,ψ.inner_map_map,harg]
  have hContract (x : V) (hx : x ∈ Uhat) (p : ℕ) (T R : At x p) :
      inner ℝ (nativeRead x p T) (nativeRead x p R) =
        ∑ c : Col, ∑ i : Fin p → Ax, ∑ j : Fin p → Ax,
          (∏ a : Fin p, (gram x)⁻¹ (i a) (j a)) *
            color x (T (fun a => dir x (i a))) c * color x (R (fun a => dir x (j a))) c := by
    rw [hNativeInner]
    have h := tensor_contraction (ortho x) (D x hx) (φ x hx).toLinearIsometry (view x T) (view x R)
    change (∑ α : Fin p → Ax, inner ℝ (view x T (fun a => ortho x (α a))) (view x R (fun a => ortho x (α a)))) =
      ∑ c : Col, ∑ i : Fin p → Ax, ∑ j : Fin p → Ax,
        (∏ a : Fin p, (Matrix.gram ℝ (D x hx))⁻¹ (i a) (j a)) *
          (φ x hx (T (fun a => tn x (D x hx (i a))))).ofLp c *
          (φ x hx (R (fun a => tn x (D x hx (j a))))).ofLp c at h
    simpa only [hGramD x hx,hDirection x hx,hColor x hx] using h

  have hZeroRead (x : V) (hx : x ∈ Uhat) (T R : T0) :
      inner ℝ (Native0 T (qMap x)) (Native0 R (qMap x)) =
        inner ℝ (φ x hx (T (qMap x) 0)) (φ x hx (R (qMap x) 0)) := by
    have h := hNativeInner x 0 (T (qMap x)) (R (qMap x))
    have hArg (a : Fin 0 → Ax) : (fun j : Fin 0 => tn x (ortho x (a j))) = 0 :=
      Subsingleton.elim _ _
    change inner ℝ (Native0 T (qMap x)) (Native0 R (qMap x)) =
      ∑ a : Fin 0 → Ax,
        inner ℝ (T (qMap x) (fun j => tn x (ortho x (a j)))) (R (qMap x) (fun j => tn x (ortho x (a j)))) at h
    simp only [hArg,Fintype.sum_unique] at h
    exact h.trans ((φ x hx).inner_map_map _ _).symm
  have hOneRead (x : V) (hx : x ∈ Uhat) (T R : T1) :
      inner ℝ (Native1 T (qMap x)) (Native1 R (qMap x)) =
        inner ℝ (Gsrc x (Source T x)) (Source R x) := by
    rw [hSrcPair]
    have h := hContract x hx 1 (T (qMap x)) (R (qMap x))
    have hArg (a : Ax) : (fun j : Fin 1 => dir x (![a] j)) = ![dir x a] := by
      funext j
      fin_cases j
      rfl
    simpa only [finite_rank_one_sum,Fin.prod_univ_one,Matrix.cons_val_zero,hArg] using h
  have hTwoRead (x : V) (hx : x ∈ Uhat) (T R : T2) :
      inner ℝ (Native2 T (qMap x)) (Native2 R (qMap x)) =
        ∑ c : Col, ∑ i : Ax, ∑ j : Ax, ∑ k : Ax, ∑ l : Ax,
          (gram x)⁻¹ i k * (gram x)⁻¹ j l *
            color x (T (qMap x) ![dir x i, dir x j]) c *
            color x (R (qMap x) ![dir x k, dir x l]) c := by
    have h := hContract x hx 2 (T (qMap x)) (R (qMap x))
    have hArg (a b : Ax) : (fun j : Fin 2 => dir x (![a,b] j)) = ![dir x a,dir x b] := by
      funext j
      fin_cases j <;> rfl
    simpa only [finite_rank_two_sum,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,hArg] using h

  have hScalarRead (x : V) (hx : x ∈ Uhat) (T : T0) (A : Form) :
      (phys T A x).ofLp.1 = φ x hx (T (qMap x) 0) := by
    apply PiLp.ext
    intro i
    exact (hColor x hx _ i).symm
  have hAlternatingRead (x : V) (hx : x ∈ Uhat) (T : T0) (A : Form)
      (c : Col) (i j : Ax) :
      PairVal (phys T A x) c i j = color x (A (qMap x) ![dir x i,dir x j]) c := by
    let C : ASDAdjoint.Fiber E (qMap x) →L[ℝ] ℝ :=
      (PiLp.proj 2 (fun _ : Col => ℝ) c).comp (φ x hx).toContinuousLinearMap
    have hC (z : ASDAdjoint.Fiber E (qMap x)) : C z = color x z c := hColor x hx z c
    have h := congrArg C (alternating_pair_expansion (A (qMap x)) (dir x) i j)
    simp only [map_sum,map_smul,smul_eq_mul] at h
    simp only [hC,hSign] at h
    exact h.symm

  refine ⟨encode,restore,Gsrc,Gtgt,hEncode,hRestoreSmooth,hEncodeRestore,hRestoreEncode,
    hSrcSmooth,hTgtSmooth,hAdjoint,hPos,fun x _ => hSrcPair x,fun x _ => hTgtPair x,hOneRead,?_,hUniform⟩
  intro x hx T R A B
  have hA := hRestoreEncode x hx _ (hSD x hx T A)
  have hB := hRestoreEncode x hx _ (hSD x hx R B)
  rw [hTgtPair,hA,hB,hScalarRead x hx T,hScalarRead x hx R,hZeroRead x hx T R,hTwoRead x hx]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply congrArg₂ (· * ·)
  · exact congrArg (((gram x)⁻¹ i k * (gram x)⁻¹ j l) * ·)
      (hAlternatingRead x hx T (ASDClosedGraph.selfDualPart E g A) c i j).symm
  · exact (hAlternatingRead x hx R (ASDClosedGraph.selfDualPart E g B) c k l).symm



end KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyHasItsPrimalDualMetricGrams
