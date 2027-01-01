import KnotHolonomy.ContractRevision20261024.NativeCPDualOutput

/-! The literal original matrix transport relation and reversed Weyl convention.
This does not construct actual geometric frames, paths, or transports. -/
noncomputable section
open Set Function
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261025.NativePaperMeridianODE
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

local instance : NormedAddCommGroup Matrix2 := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Matrix2 := Matrix.normedSpace

def leftLinear (A : Matrix2) : Matrix2 →ₗ[ℝ] Matrix2 where
  toFun B := A * B
  map_add' B C := Matrix.mul_add A B C
  map_smul' c B := Matrix.mul_smul A c B

def rightLinear (A : Matrix2) : Matrix2 →ₗ[ℝ] Matrix2 where
  toFun B := B * A
  map_add' B C := Matrix.add_mul B C A
  map_smul' c B := Matrix.smul_mul c B A

def leftContinuous (A : Matrix2) : Matrix2 →L[ℝ] Matrix2 :=
  LinearMap.toContinuousLinearMap (leftLinear A)

def rightContinuous (A : Matrix2) : Matrix2 →L[ℝ] Matrix2 :=
  LinearMap.toContinuousLinearMap (rightLinear A)

@[simp] theorem leftContinuous_apply (A B : Matrix2) : leftContinuous A B = A * B := rfl
@[simp] theorem rightContinuous_apply (A B : Matrix2) : rightContinuous A B = B * A := rfl

def multiplicationLinear : Matrix2 →ₗ[ℝ] (Matrix2 →L[ℝ] Matrix2) where
  toFun := leftContinuous
  map_add' A B := by ext C i j; exact congrFun (congrFun (Matrix.add_mul A B C) i) j
  map_smul' c A := by ext B i j; exact congrFun (congrFun (Matrix.smul_mul c A B) i) j

def multiplicationContinuous : Matrix2 →L[ℝ] (Matrix2 →L[ℝ] Matrix2) :=
  LinearMap.toContinuousLinearMap multiplicationLinear

@[simp] theorem multiplicationContinuous_apply (A B : Matrix2) :
    multiplicationContinuous A B = A * B := rfl

def paperContinuous : Matrix2 →L[ℝ] Matrix2 :=
  (rightContinuous weylInverse).comp (leftContinuous weylMatrix)

@[simp] theorem paperContinuous_apply (A : Matrix2) : paperContinuous A = paperMatrix A := rfl

theorem paper_one : paperMatrix 1 = 1 := by
  simp only [paperMatrix, mul_one, weyl_mul_inverse]

theorem paper_mul (A B : Matrix2) : paperMatrix (A * B) = paperMatrix A * paperMatrix B := by
  simp only [paperMatrix, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc weylInverse weylMatrix, weyl_inverse_mul, one_mul]

theorem paper_inv (A : Matrix2) : paperMatrix A⁻¹ = (paperMatrix A)⁻¹ := by
  have hW : weylMatrix⁻¹ = weylInverse := Matrix.inv_eq_left_inv weyl_inverse_mul
  have hWi : weylInverse⁻¹ = weylMatrix := Matrix.inv_eq_left_inv weyl_mul_inverse
  simp only [paperMatrix, Matrix.mul_inv_rev, hW, hWi, Matrix.mul_assoc]

theorem linear_ode_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ → E →L[ℝ] E} {T : ℝ} (hb : ContinuousOn b (Icc 0 T))
    {f g : ℝ → E} (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (b t (f t)) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivAt g (b t (g t)) t)
    (hzero : f 0 = g 0) : EqOn f g (Icc 0 T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  apply ODE_solution_unique_of_mem_Icc_right (v := fun t x => b t x) (s := fun _ => univ) (K := K)
  · intro t ht
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (b t).le_opNorm (x-y) |>.trans
      (mul_le_mul_of_nonneg_right ((hC t ⟨ht.1,ht.2.le⟩).trans (le_max_left _ _)) (norm_nonneg _))
  · intro t ht
    exact (hf t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hf t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt
  · intro t ht; exact mem_univ _
  · intro t ht
    exact (hg t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hg t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt
  · intro t ht; exact mem_univ _
  · exact hzero

theorem reverse_transport (a : ℝ → Matrix2) (H Hpaper : Matrix2)
    (ha : ContinuousOn a (Icc 0 (2 * Real.pi)))
    (hH : ParallelTransportRelation a H)
    (hP : ParallelTransportRelation (paperMeridianConnection a) Hpaper) :
    Hpaper = paperMatrix H⁻¹ := by
  rcases hH with ⟨U,hU0,hUT,hU⟩
  rcases hP with ⟨V,hV0,hVT,hV⟩
  let T := 2 * Real.pi
  change U T = H at hUT
  change V T = Hpaper at hVT
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hrev : MapsTo (fun t : ℝ => T-t) (Icc 0 T) (Icc 0 T) := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have hb : ContinuousOn
      (fun t => multiplicationContinuous (paperMatrix (a (T-t)))) (Icc 0 T) :=
    multiplicationContinuous.continuous.comp_continuousOn
      (paperContinuous.continuous.comp_continuousOn
        (ha.comp (continuous_const.sub continuous_id).continuousOn hrev))
  have hB : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => paperMatrix (U (T-t)))
      (multiplicationContinuous (paperMatrix (a (T-t))) (paperMatrix (U (T-t)))) t := by
    intro t ht
    have hu : HasDerivAt (fun t => U (T-t)) (a (T-t) * U (T-t)) t := by
      simpa only [Function.comp_def, neg_smul, one_smul, neg_neg] using
        (hU (T-t) (hrev ht)).scomp t ((hasDerivAt_id t).const_sub T)
    simpa only [Function.comp_def, paperContinuous_apply, multiplicationContinuous_apply,
      paper_mul] using paperContinuous.hasFDerivAt.comp_hasDerivAt t hu
  have hC : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => V t * paperMatrix H)
      (multiplicationContinuous (paperMatrix (a (T-t))) (V t * paperMatrix H)) t := by
    intro t ht
    have hv : HasDerivAt V (paperMatrix (a (T-t)) * V t) t := by
      simpa only [paperMeridianConnection, Matrix.neg_mul, neg_neg] using hV t ht
    simpa only [Function.comp_def, rightContinuous_apply, multiplicationContinuous_apply,
      Matrix.mul_assoc] using (rightContinuous (paperMatrix H)).hasFDerivAt.comp_hasDerivAt t hv
  have hzero : (fun t => paperMatrix (U (T-t))) 0 = (fun t => V t * paperMatrix H) 0 := by
    simp only [sub_zero, hUT, hV0, one_mul]
  have heq := linear_ode_unique (E := Matrix2) hb hB hC hzero (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩)
  have hinv : Hpaper * paperMatrix H = 1 := by
    simpa only [sub_self, hU0, hVT, paper_one] using heq.symm
  exact (Matrix.inv_eq_left_inv hinv).symm.trans (paper_inv H).symm

theorem diagonal_inverse_swap (t : ℝ) :
    paperMatrix (!![Complex.exp (t * Complex.I),0;0,Complex.exp (-t * Complex.I)])⁻¹ =
      !![Complex.exp (t * Complex.I),0;0,Complex.exp (-t * Complex.I)] := by
  have hexp : Complex.exp ((t:ℂ)*Complex.I) * Complex.exp (-((t:ℂ)*Complex.I)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hexp' : Complex.exp (-((t:ℂ)*Complex.I)) * Complex.exp ((t:ℂ)*Complex.I) = 1 := by
    rw [mul_comm]; exact hexp
  have hswap : (!![Complex.exp (-(t:ℂ)*Complex.I),0;0,Complex.exp ((t:ℂ)*Complex.I)] : Matrix2) *
      !![Complex.exp ((t:ℂ)*Complex.I),0;0,Complex.exp (-(t:ℂ)*Complex.I)] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hexp, hexp']
  rw [Matrix.inv_eq_left_inv hswap]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [paperMatrix, weylMatrix, weylInverse, Matrix.mul_apply, Fin.sum_univ_two]

theorem originalDictionaryOutput : PaperNativeMeridianDictionaryOutput :=
  ⟨reverse_transport, paperMatrix_diagonal, diagonal_inverse_swap⟩

end KnotHolonomy.ContractRevision20261025.NativePaperMeridianODE
