import P053E28ProductEllipticity
import P053SignedSelfDualAlgebra

/-! The actual signed self-dual adjoint principal symbol. The two possible
physical orientations are related by explicit involutive orthogonal block
flips, so the SAME metric covector square and rank-twelve inverse apply. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option maxRecDepth 4096
open Set Function
open scoped BigOperators Matrix
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open P038Geometry P046.SymbolMatrix P046.SymbolFourier I07FourierCore
namespace P053.SignedPrincipalSymbol

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def flipBlocks (ε : ℝ) (a : Fin 4 → V) : Fin 4 → V :=
  ![ε • a 0,a 1,a 2,a 3]

def flipBlocksCLM (ε : ℝ) : (Fin 4 → V) →L[ℝ] (Fin 4 → V) where
  toFun := flipBlocks ε
  map_add' := by intro a b; funext k; fin_cases k <;> simp [flipBlocks,smul_add]
  map_smul' := by
    intro r a
    funext k
    fin_cases k <;> first | rfl | exact smul_comm _ _ _
  cont := by
    apply continuous_pi
    intro k
    fin_cases k <;> first | exact (continuous_apply _).const_smul _ | exact continuous_apply _

theorem flipBlocks_involutive (ε : ℝ) (hε : ε^2 = 1) (a : Fin 4 → V) :
    flipBlocks ε (flipBlocks ε a) = a := by
  funext k
  fin_cases k <;> simp [flipBlocks,smul_smul,←sq,hε]

def twistCovector (ε : ℝ) (t : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![t 0,ε*t 1,ε*t 2,ε*t 3]

theorem twistCovector_involutive (ε : ℝ) (hε : ε^2 = 1) (t : Fin 4 → ℝ) :
    twistCovector ε (twistCovector ε t) = t := by
  funext k
  fin_cases k <;> simp [twistCovector,←mul_assoc,←sq,hε]

theorem covectorSquare_twist (ε : ℝ) (hε : ε^2 = 1) (t : Fin 4 → ℝ) :
    covectorSquare (twistCovector ε t) = covectorSquare t := by
  simp [covectorSquare,twistCovector,Fin.sum_univ_succ,mul_pow,hε]

theorem twistCovector_ne_zero (ε : ℝ) (hε : ε^2 = 1) (t : Fin 4 → ℝ) (ht : t ≠ 0) :
    twistCovector ε t ≠ 0 := by
  intro hz
  apply ht
  have hh := congrArg (twistCovector ε) hz
  rw [twistCovector_involutive ε hε] at hh
  exact hh.trans (by funext k; fin_cases k <;> simp [twistCovector])

def signedModule (ε : ℝ) (t : Fin 4 → ℝ) (a : Fin 4 → V) : Fin 4 → V :=
  flipBlocks ε (-asdTransposeModule (twistCovector ε t) (flipBlocks ε a))

theorem signedModule_map {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →ₗ[ℝ] W) (ε : ℝ) (t : Fin 4 → ℝ) (a : Fin 4 → V) :
    (fun j => L (signedModule ε t a j)) = signedModule ε t (fun j => L (a j)) := by
  funext j
  fin_cases j <;> simp [signedModule,flipBlocks,asdTransposeModule]

def flipEuclidean (ε : ℝ) : EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  (flattenEuclidean 4 3).toContinuousLinearMap.comp
    ((flipBlocksCLM ε).comp (flattenEuclidean 4 3).symm.toContinuousLinearMap)

theorem flipEuclidean_flatten (ε : ℝ) (a : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    flipEuclidean ε (flattenEuclidean 4 3 a) = flattenEuclidean 4 3 (flipBlocks ε a) := by
  change flattenEuclidean 4 3 (flipBlocks ε
    ((flattenEuclidean 4 3).symm (flattenEuclidean 4 3 a))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem flipEuclidean_involutive (ε : ℝ) (hε : ε^2 = 1) (w : EuclideanSpace ℝ (Fin 12)) :
    flipEuclidean ε (flipEuclidean ε w) = w := by
  obtain ⟨a,rfl⟩ := (flattenEuclidean 4 3).surjective w
  rw [flipEuclidean_flatten,flipEuclidean_flatten,flipBlocks_involutive ε hε]

theorem flipEuclidean_norm_sq (ε : ℝ) (hε : ε^2 = 1) (w : EuclideanSpace ℝ (Fin 12)) :
    ‖flipEuclidean ε w‖^2 = ‖w‖^2 := by
  obtain ⟨a,rfl⟩ := (flattenEuclidean 4 3).surjective w
  rw [flipEuclidean_flatten,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,
    flattenEuclidean_inner,flattenEuclidean_inner]
  rcases sq_eq_one_iff.mp hε with rfl | rfl <;>
    simp [flipBlocks,Fin.sum_univ_succ]

theorem flipEuclidean_norm (ε : ℝ) (hε : ε^2 = 1) (w : EuclideanSpace ℝ (Fin 12)) :
    ‖flipEuclidean ε w‖ = ‖w‖ := by
  have hh := flipEuclidean_norm_sq ε hε w
  nlinarith [norm_nonneg (flipEuclidean ε w),norm_nonneg w]

def signedAdjoint (ε : ℝ) (t : Fin 4 → ℝ) :
    EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  (flipEuclidean ε).comp ((-asdTransposeEuclidean (twistCovector ε t)).comp (flipEuclidean ε))

theorem signedAdjoint_apply (ε : ℝ) (t : Fin 4 → ℝ) (w : EuclideanSpace ℝ (Fin 12)) :
    signedAdjoint ε t w =
      flipEuclidean ε ((-asdTransposeEuclidean (twistCovector ε t)) (flipEuclidean ε w)) := rfl

theorem negative_transpose_flatten (t : Fin 4 → ℝ) (a : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    (-asdTransposeEuclidean t) (flattenEuclidean 4 3 a) =
      flattenEuclidean 4 3 (-asdTransposeModule t a) := by
  change -flattenEuclidean 4 3 (asdTransposeModule t
    ((flattenEuclidean 4 3).symm (flattenEuclidean 4 3 a))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,map_neg]

theorem signedAdjoint_flatten (ε : ℝ) (t : Fin 4 → ℝ)
    (a : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    signedAdjoint ε t (flattenEuclidean 4 3 a) = flattenEuclidean 4 3 (signedModule ε t a) := by
  rw [signedAdjoint_apply,flipEuclidean_flatten,negative_transpose_flatten,flipEuclidean_flatten]
  rfl

theorem negative_transpose_norm_sq (t : Fin 4 → ℝ) (w : EuclideanSpace ℝ (Fin 12)) :
    ‖(-asdTransposeEuclidean t) w‖^2 = covectorSquare t * ‖w‖^2 := by
  have hh := asdEuclidean_pairing t (asdTransposeEuclidean t w) w
  rw [asdEuclidean_cogram,real_inner_smul_left,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hh
  simpa only [ContinuousLinearMap.neg_apply,norm_neg] using hh.symm

theorem signedAdjoint_norm_sq (ε : ℝ) (hε : ε^2 = 1) (t : Fin 4 → ℝ)
    (w : EuclideanSpace ℝ (Fin 12)) :
    ‖signedAdjoint ε t w‖^2 = covectorSquare t * ‖w‖^2 := by
  rw [signedAdjoint_apply,flipEuclidean_norm_sq ε hε,negative_transpose_norm_sq,
    covectorSquare_twist ε hε,flipEuclidean_norm_sq ε hε]

def signedInverse (ε : ℝ) (t : Fin 4 → ℝ) :
    EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  (flipEuclidean ε).comp
    ((-(covectorSquare (twistCovector ε t))⁻¹ • asdEuclidean (twistCovector ε t)).comp (flipEuclidean ε))

theorem signed_right_inverse (ε : ℝ) (hε : ε^2 = 1) (t : Fin 4 → ℝ) (ht : t ≠ 0)
    (w : EuclideanSpace ℝ (Fin 12)) : signedAdjoint ε t (signedInverse ε t w) = w := by
  change flipEuclidean ε ((-asdTransposeEuclidean (twistCovector ε t))
    (flipEuclidean ε (flipEuclidean ε
      (-(covectorSquare (twistCovector ε t))⁻¹ • asdEuclidean (twistCovector ε t) (flipEuclidean ε w))))) = _
  rw [flipEuclidean_involutive ε hε,
    ProductSymbol.negative_transpose_right_inverse _ (twistCovector_ne_zero ε hε t ht),
    flipEuclidean_involutive ε hε]

theorem signed_left_inverse (ε : ℝ) (hε : ε^2 = 1) (t : Fin 4 → ℝ) (ht : t ≠ 0)
    (w : EuclideanSpace ℝ (Fin 12)) : signedInverse ε t (signedAdjoint ε t w) = w := by
  change flipEuclidean ε ((-(covectorSquare (twistCovector ε t))⁻¹ • asdEuclidean (twistCovector ε t))
    (flipEuclidean ε (flipEuclidean ε
      ((-asdTransposeEuclidean (twistCovector ε t)) (flipEuclidean ε w))))) = _
  rw [flipEuclidean_involutive ε hε,
    ProductSymbol.negative_transpose_left_inverse _ (twistCovector_ne_zero ε hε t ht),
    flipEuclidean_involutive ε hε]

theorem signed_fourier_isUnit (ε : ℝ) (hε : ε^2 = 1) (t : Fin 4 → ℝ) (ht : t ≠ 0) :
    IsUnit (fourierFactor • complexifyMatrix (clmMatrix (signedAdjoint ε t))) := by
  let L := signedAdjoint ε t
  let J := signedInverse ε t
  have hL : L.comp J = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 12)) := by
    ext w : 1
    exact signed_right_inverse ε hε t ht w
  have hJ : J.comp L = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 12)) := by
    ext w : 1
    exact signed_left_inverse ε hε t ht w
  have hr : (fourierFactor • complexifyMatrix (clmMatrix L)) *
      (fourierFactor⁻¹ • complexifyMatrix (clmMatrix J)) = 1 := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ fourierFactor_ne_zero,
      one_smul,←complexify_mul,←clmMatrix_comp,hL,clmMatrix_id,complexify_one]
  have hl : (fourierFactor⁻¹ • complexifyMatrix (clmMatrix J)) *
      (fourierFactor • complexifyMatrix (clmMatrix L)) = 1 := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ fourierFactor_ne_zero,
      one_smul,←complexify_mul,←clmMatrix_comp,hJ,clmMatrix_id,complexify_one]
  exact ⟨⟨_,fourierFactor⁻¹ • complexifyMatrix (clmMatrix J),hr,hl⟩,rfl⟩

section Slots
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem adjoint_rankOne_six_slots (ε : ℝ) (hε : ε^2 = 1) (e : Fin 4 → E) (ξ : E →L[ℝ] ℝ)
    (f : V) (T : E [⋀^Fin 2]→L[ℝ] V) (a : Fin 3 → V)
    (hT : actualTwoFormFrameCoefficient T e = SignedSelfDual.coefficients ε a) :
    (fun k : Fin 4 => ξ (e k) • f - Real.sqrt 2 •
      ∑ j : Fin 4, ξ (e j) • T ![e j,e k]) =
      signedModule ε (fun j => ξ (e j)) (normalizedTargetBlocks (f,a)) := by
  have h01 := congrFun hT 0
  have h02 := congrFun hT 1
  have h03 := congrFun hT 2
  have h23 := congrFun hT 3
  have h31 := congrFun hT 4
  have h12 := congrFun hT 5
  change T ![e 0,e 1] = a 0 at h01
  change T ![e 0,e 2] = a 1 at h02
  change T ![e 0,e 3] = a 2 at h03
  change T ![e 2,e 3] = ε • a 0 at h23
  change T ![e 3,e 1] = ε • a 1 at h31
  change T ![e 1,e 2] = ε • a 2 at h12
  have h10 := actualTwoForm_swap T (e 0) (e 1)
  have h20 := actualTwoForm_swap T (e 0) (e 2)
  have h30 := actualTwoForm_swap T (e 0) (e 3)
  have h32 := actualTwoForm_swap T (e 2) (e 3)
  have h13 := actualTwoForm_swap T (e 3) (e 1)
  have h21 := actualTwoForm_swap T (e 1) (e 2)
  have hb : normalizedTargetBlocks (f,a) =
      ![f,Real.sqrt 2 • a 0,Real.sqrt 2 • a 1,Real.sqrt 2 • a 2] := by
    funext j
    fin_cases j <;> rfl
  rw [hb]
  rcases sq_eq_one_iff.mp hε with rfl | rfl <;>
    funext k <;> fin_cases k <;>
    simp [signedModule,flipBlocks,twistCovector,asdTransposeModule,Fin.sum_univ_succ,
      actualTwoForm_same,h10,h20,h30,h32,h13,h21,h01,h02,h03,h23,h31,h12] <;> module

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem adjoint_rankOne_euclidean (ε : ℝ) (hε : ε^2 = 1) (e : Fin 4 → E) (ξ : E →L[ℝ] ℝ)
    (colour : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (f : W) (T : E [⋀^Fin 2]→L[ℝ] W) (a : Fin 3 → W)
    (hT : actualTwoFormFrameCoefficient T e = SignedSelfDual.coefficients ε a) :
    flattenEuclidean 4 3 (fun k : Fin 4 => colour
      (ξ (e k) • f - Real.sqrt 2 • ∑ j : Fin 4, ξ (e j) • T ![e j,e k])) =
      signedAdjoint ε (fun j => ξ (e j)) (normalizedTargetComponents colour (f,a)) := by
  have hs := congrArg (fun c : Fin 4 → W => flattenEuclidean 4 3 (fun j => colour (c j)))
    (adjoint_rankOne_six_slots ε hε e ξ f T a hT)
  change _ = signedAdjoint ε (fun j => ξ (e j))
    (flattenEuclidean 4 3 (fun j => colour (normalizedTargetBlocks (f,a) j)))
  rw [signedAdjoint_flatten]
  exact hs.trans (congrArg (flattenEuclidean 4 3)
    (signedModule_map colour.toLinearMap ε (fun j => ξ (e j)) (normalizedTargetBlocks (f,a))))

end Slots
#print axioms adjoint_rankOne_euclidean
#print axioms signedAdjoint_norm_sq
#print axioms signed_fourier_isUnit
end P053.SignedPrincipalSymbol
