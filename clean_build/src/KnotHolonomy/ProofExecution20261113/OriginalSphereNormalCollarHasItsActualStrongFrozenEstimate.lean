import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereNormalCollarHasActualMetricAndJacobian
import KnotHolonomy.ProofExecution20261113.OriginalNormalZeroHalfSpaceNeumannHasItsHessianLpEstimate

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSphereNormalCollarHasItsActualStrongFrozenEstimate

open scoped BigOperators InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1031:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B954_B956"

private abbrev X := S4StereographicMetric.E4
private abbrev Iso := X ≃ₗᵢ[ℝ] X
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev t (z : X) := inner ℝ z (b n)
private abbrev tang (z : X) := z - t z • b n
private abbrev U : Set X := {z | ‖tang z‖ < 1 ∧ t z < 1}
private abbrev V (O : Iso) : Set X := {x | 0 < inner ℝ x (O (b n))}
private abbrev B : Set X := Metric.ball (0 : X) 1
private abbrev θ (O : Iso) (z : X) :=
  O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n)
private abbrev F (O : Iso) (z : X) := (1 - t z) • θ O z
private abbrev J (O : Iso) (x : X) :=
  tang (O.symm (‖x‖⁻¹ • x)) + (1 - ‖x‖) • b n
private abbrev G (O : Iso) (z : X) : Mat :=
  fun i j => inner ℝ (fderiv ℝ (F O) z (b i)) (fderiv ℝ (F O) z (b j))
private abbrev alpha (O : Iso) (z : X) := @Inv.inv Mat Matrix.inv (G O z)
private abbrev d (v : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ v x (b i)
private abbrev dd (v : X → ℝ) (i j : Fin 4) := d (d v i) j
private def lap (v : X → ℝ) (x : X) : ℝ := ∑ i : Fin 4, dd v i i x
private abbrev beta (O : Iso) (i : Fin 4) (z : X) :=
  lap (fun x => inner ℝ (J O x) (b i)) (F O z)
private def LB (O : Iso) (v : X → ℝ) (z : X) : ℝ :=
  (∑ i : Fin 4, ∑ j : Fin 4, alpha O z i j * dd v i j z) +
    ∑ i : Fin 4, beta O i z * d v i z

private def coord (i : Fin 4) : X →L[ℝ] ℝ := innerSL ℝ (b i)
private abbrev key (g : X → X) (i : Fin 4) := fun x => inner ℝ (g x) (b i)
private theorem key_eq (g : X → X) (i : Fin 4) : key g i = coord i ∘ g := by
  funext x
  exact real_inner_comm _ _

private theorem basis_repr (z : X) : ∑ i : Fin 4, coord i z • b i = z := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  simpa only [coord, innerSL_apply_apply, e, EuclideanSpace.basisFun_apply, b,
    S4StereographicMetric.basis] using e.sum_repr' z

private theorem eval_repr (L : X →L[ℝ] ℝ) (z : X) :
    (∑ i : Fin 4, coord i z * L (b i)) = L z := by
  simpa only [map_sum, map_smul, smul_eq_mul] using
    congrArg (fun v : X => L v) (basis_repr z)

private theorem inner_repr (x y : X) :
    (∑ i : Fin 4, coord i x * coord i y) = inner ℝ x y := by
  change _ = (innerSL ℝ x) y
  rw [← eval_repr (innerSL ℝ x) y]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) x * inner ℝ (b i) y =
    inner ℝ (b i) y * inner ℝ x (b i)
  rw [real_inner_comm x (b i), mul_comm]

private def arr (L : X →L[ℝ] X) : Mat := fun i j => coord i (L (b j))

private theorem arr_id : arr (ContinuousLinearMap.id ℝ X) = (1 : Mat) := by
  ext i j
  change inner ℝ (b i) (b j) = _
  rw [Matrix.one_apply]
  simpa only [EuclideanSpace.basisFun_apply, b, S4StereographicMetric.basis] using
    (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal i j)

private theorem arr_comp (L M : X →L[ℝ] X) : arr (L.comp M) = arr L * arr M := by
  ext i j
  rw [Matrix.mul_apply]
  change (coord i).comp L (M (b j)) = ∑ k : Fin 4, coord i (L (b k)) * coord k (M (b j))
  rw [← eval_repr ((coord i).comp L) (M (b j))]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem arr_gram (L : X →L[ℝ] X) :
    (arr L)ᵀ * arr L = (fun i j => inner ℝ (L (b i)) (L (b j)) : Mat) := by
  ext i j
  rw [Matrix.mul_apply]
  exact inner_repr (L (b i)) (L (b j))

private theorem exact_inverse_gram (L M : X →L[ℝ] X)
    (hML : M.comp L = ContinuousLinearMap.id ℝ X)
    (hLM : L.comp M = ContinuousLinearMap.id ℝ X)
    (hdet : (Matrix.det (fun i j => inner ℝ (L (b i)) (L (b j)) : Mat)) ≠ 0) :
    arr M * (arr M)ᵀ =
      @Inv.inv Mat Matrix.inv (fun i j => inner ℝ (L (b i)) (L (b j))) := by
  let A := arr L
  let C := arr M
  have hAC : A * C = (1 : Mat) := by
    change arr L * arr M = _
    rw [← arr_comp, hLM, arr_id]
  have hCA : C * A = (1 : Mat) := by
    change arr M * arr L = _
    rw [← arr_comp, hML, arr_id]
  have hG : Aᵀ * A = (fun i j => inner ℝ (L (b i)) (L (b j)) : Mat) := arr_gram L
  have hOne : (Aᵀ * A) * (C * Cᵀ) = 1 := by
    calc
      (Aᵀ * A) * (C * Cᵀ) = Aᵀ * ((A * C) * Cᵀ) := by noncomm_ring
      _ = (C * A)ᵀ := by rw [hAC, one_mul, Matrix.transpose_mul]
      _ = 1 := by rw [hCA, Matrix.transpose_one]
  have hUnit : IsUnit (Matrix.det (Aᵀ * A)) := isUnit_iff_ne_zero.mpr (hG ▸ hdet)
  have hInv : (@Inv.inv Mat Matrix.inv (Aᵀ * A)) * (Aᵀ * A) = 1 :=
    Matrix.nonsing_inv_mul _ hUnit
  change C * Cᵀ = _
  rw [← hG]
  calc
    C * Cᵀ = ((@Inv.inv Mat Matrix.inv (Aᵀ * A)) * (Aᵀ * A)) * (C * Cᵀ) := by
      rw [hInv, one_mul]
    _ = (@Inv.inv Mat Matrix.inv (Aᵀ * A)) := by rw [mul_assoc, hOne, mul_one]

private theorem dkey {g : X → X} {x : X} (hg : DifferentiableAt ℝ g x) (i k : Fin 4) :
    d (key g i) k x = coord i (fderiv ℝ g x (b k)) := by
  rw [key_eq]
  exact congrArg (fun L : X →L[ℝ] ℝ => L (b k))
    (((coord i).hasFDerivAt.comp x hg.hasFDerivAt).fderiv)

private theorem d_comp {f : X → ℝ} {g : X → X} {x : X}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) (k : Fin 4) :
    d (f ∘ g) k x = ∑ i : Fin 4, d f i (g x) * d (key g i) k x := by
  change fderiv ℝ (f ∘ g) x (b k) = _
  rw [fderiv_comp x hf hg, ContinuousLinearMap.comp_apply,
    ← eval_repr (fderiv ℝ f (g x)) (fderiv ℝ g x (b k))]
  exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans
    (congrArg (d f i (g x) * ·) (dkey hg i k).symm)

private theorem d_sum {f : Fin 4 → X → ℝ} {x : X}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) (k : Fin 4) :
    d (fun y => ∑ i : Fin 4, f i y) k x = ∑ i : Fin 4, d (f i) k x := by
  change fderiv ℝ (fun y => ∑ i : Fin 4, f i y) x (b k) = _
  rw [fderiv_fun_sum (fun i _ => hf i), sum_apply]

private theorem d_mul {f g : X → ℝ} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin 4) :
    d (fun y => f y * g y) k x = d f k x * g x + f x * d g k x := by
  change fderiv ℝ (fun y => f y * g y) x (b k) = _
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, d]
  ring

private theorem chain_sum (h c a : Fin 4 → Fin 4 → ℝ) (q : Fin 4 → ℝ) :
    (∑ k : Fin 4, ∑ i : Fin 4,
      ((∑ j : Fin 4, h i j * c j k) * c i k + q i * a i k)) =
    (∑ i : Fin 4, ∑ j : Fin 4, (∑ k : Fin 4, c i k * c j k) * h i j) +
      ∑ i : Fin 4, (∑ k : Fin 4, a i k) * q i := by
  simp only [Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · calc
      (∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, h i j * c j k * c i k) =
          ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, h i j * c j k * c i k := Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, h i j * c j k * c i k :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, c i k * c j k * h i j := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k _
          ring
  · calc
      (∑ k : Fin 4, ∑ i : Fin 4, q i * a i k) =
          ∑ i : Fin 4, ∑ k : Fin 4, q i * a i k := Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ k : Fin 4, a i k * q i :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem lap_comp {f : X → ℝ} {g : X → X} {x : X}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) :
    lap (f ∘ g) x =
      (∑ i : Fin 4, ∑ j : Fin 4,
        (∑ k : Fin 4, d (key g i) k x * d (key g j) k x) * dd f i j (g x)) +
      ∑ i : Fin 4, lap (key g i) x * d f i (g x) := by
  have hgDiff := hg.differentiableAt (by norm_num)
  have hfd (i : Fin 4) : DifferentiableAt ℝ (d f i) (g x) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hkd (i k : Fin 4) : DifferentiableAt ℝ (d (key g i) k) x := by
    have hki : ContDiffAt ℝ 2 (key g i) x := by
      rw [key_eq]
      exact (coord i).contDiff.contDiffAt.comp x hg
    exact ((hki.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hNear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f (g y) :=
    hg.continuousAt.eventually (hf.eventually (by norm_num))
  have hdiag (k : Fin 4) :
      dd (f ∘ g) k k x = ∑ i : Fin 4,
        ((∑ j : Fin 4, dd f i j (g x) * d (key g j) k x) * d (key g i) k x +
          d f i (g x) * dd (key g i) k k x) := by
    have hGerm : d (f ∘ g) k =ᶠ[𝓝 x]
        (fun y => ∑ i : Fin 4, d f i (g y) * d (key g i) k y) := by
      filter_upwards [hNear, hg.eventually (by norm_num)] with y hyf hyg
      exact d_comp (hyf.differentiableAt (by norm_num)) (hyg.differentiableAt (by norm_num)) k
    change fderiv ℝ (d (f ∘ g) k) x (b k) = _
    rw [hGerm.fderiv_eq]
    change d (fun y => ∑ i : Fin 4, (d f i ∘ g) y * d (key g i) k y) k x = _
    let product (i : Fin 4) (y : X) := (d f i ∘ g) y * d (key g i) k y
    change d (fun y => ∑ i : Fin 4, product i y) k x = _
    rw [d_sum (f := product) (fun i => ((hfd i).comp x hgDiff).mul (hkd i k)) k]
    exact Finset.sum_congr rfl fun i _ => by
      have he := d_mul ((hfd i).comp x hgDiff) (hkd i k) k
      rw [d_comp (hfd i) hgDiff] at he
      exact he
  unfold lap
  simp_rw [hdiag]
  exact chain_sum (fun i j => dd f i j (g x)) (fun i k => d (key g i) k x)
    (fun i k => dd (key g i) k k x) (fun i => d f i (g x))

private theorem inverse_diff {f g : X → X} {z : X} {U₀ : Set X} (hU : IsOpen U₀)
    (hz : z ∈ U₀) (hgf : ∀ y ∈ U₀, g (f y) = y)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (f z)) :
    (fderiv ℝ g (f z)).comp (fderiv ℝ f z) = ContinuousLinearMap.id ℝ X := by
  have he : g ∘ f =ᶠ[𝓝 z] id := (show ∀ᶠ y in 𝓝 z, y ∈ U₀ from hU.mem_nhds hz).mono fun y hy => hgf y hy
  rw [← fderiv_comp z hg hf, he.fderiv_eq, fderiv_id]

private theorem lap_congr_open {f g : X → ℝ} {U₀ : Set X} (hU : IsOpen U₀)
    (hfg : EqOn f g U₀) : EqOn (lap f) (lap g) U₀ := by
  have h₁ (i : Fin 4) : EqOn (d f i) (d g i) U₀ := by
    intro x hx
    have he : f =ᶠ[𝓝 x] g := (show ∀ᶠ y in 𝓝 x, y ∈ U₀ from hU.mem_nhds hx).mono fun y hy => hfg hy
    exact congrArg (fun L : X →L[ℝ] ℝ => L (b i)) he.fderiv_eq
  intro x hx
  unfold lap
  exact Finset.sum_congr rfl fun i _ => by
    have he : d f i =ᶠ[𝓝 x] d g i := (show ∀ᶠ y in 𝓝 x, y ∈ U₀ from hU.mem_nhds hx).mono fun y hy => h₁ i hy
    exact congrArg (fun L : X →L[ℝ] ℝ => L (b i)) he.fderiv_eq

private theorem beta_smooth {O : Iso} (hV : IsOpen (V O))
    (hF : ContDiffOn ℝ ∞ (F O) U) (hJ : ContDiffOn ℝ ∞ (J O) (V O))
    (hFV : MapsTo (F O) U (V O)) (i : Fin 4) :
    ContDiffOn ℝ ∞ (beta O i) U := by
  have hKey : ContDiffOn ℝ ∞ (key (J O) i) (V O) := by
    rw [key_eq]
    exact (coord i).contDiff.comp_contDiffOn hJ
  have hDiff {v : X → ℝ} (hv : ContDiffOn ℝ ∞ v (V O)) (j : Fin 4) :
      ContDiffOn ℝ ∞ (d v j) (V O) :=
    (hv.fderiv_of_isOpen hV (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hL : ContDiffOn ℝ ∞ (lap (key (J O) i)) (V O) := by
    unfold lap
    exact ContDiffOn.sum fun j _ => hDiff (hDiff hKey j) j
  exact hL.comp hF hFV

private theorem physical_lap {O : Iso} (hU : IsOpen U) (hV : IsOpen (V O))
    (hF : ContDiffOn ℝ ∞ (F O) U) (hJ : ContDiffOn ℝ ∞ (J O) (V O))
    (hFV : MapsTo (F O) U (V O))
    (hJF : ∀ z ∈ U, J O (F O z) = z)
    (hFJ : ∀ x ∈ V O, F O (J O x) = x)
    {z : X} (hz : z ∈ U) (hzB : F O z ∈ B) (hDet : (G O z).det ≠ 0)
    {u : X → ℝ} (hu : ContDiffOn ℝ 2 u (Metric.closedBall (0 : X) 1)) :
    lap u (F O z) = LB O (u ∘ F O) z := by
  let x := F O z
  have hx : x ∈ V O := hFV hz
  have hFz : ContDiffAt ℝ ∞ (F O) z := hF.contDiffAt (hU.mem_nhds hz)
  have hJx : ContDiffAt ℝ ∞ (J O) x := hJ.contDiffAt (hV.mem_nhds hx)
  have hU2 : ContDiffAt ℝ 2 u x :=
    (hu.mono Metric.ball_subset_closedBall).contDiffAt (Metric.isOpen_ball.mem_nhds hzB)
  have hUComp : ContDiffAt ℝ 2 (u ∘ F O) (J O x) := by
    rw [hJF z hz]
    exact hU2.comp z (hFz.of_le (by simp))
  have ha := hFz.differentiableAt (by simp)
  have hc := hJx.differentiableAt (by simp)
  have hh₁ := inverse_diff hU hz hJF ha hc
  have hh₂ := inverse_diff hV hx hFJ hc (by rw [hJF z hz]; exact ha)
  rw [hJF z hz] at hh₂
  have hm := exact_inverse_gram (fderiv ℝ (F O) z) (fderiv ℝ (J O) x) hh₁ hh₂ hDet
  have hAlpha (i j : Fin 4) :
      (∑ k : Fin 4, d (key (J O) i) k x * d (key (J O) j) k x) = alpha O z i j := by
    have hi := congrArg (fun A : Mat => A i j) hm
    change (arr (fderiv ℝ (J O) x) * (arr (fderiv ℝ (J O) x))ᵀ) i j = _ at hi
    rw [Matrix.mul_apply] at hi
    simpa only [dkey hc, arr, Matrix.transpose_apply] using hi
  have hGerm : EqOn u ((u ∘ F O) ∘ J O) (V O) := fun y hy => (congrArg u (hFJ y hy)).symm
  rw [lap_congr_open hV hGerm hx]
  have hComp := lap_comp hUComp (hJx.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
  have hRead : J O x = z := hJF z hz
  rw [hRead] at hComp
  simp_rw [hAlpha] at hComp
  exact hComp

run_cmd recordBoundary "SAME_PHYSICAL_CHAIN_AND_INVERSE_GRAM"

private abbrev μ : Measure X := (volume : Measure X).restrict {z | 0 ≤ t z}
private abbrev ep (p : ℝ) := ENNReal.ofReal p
private abbrev normP (p : ℝ) (f : X → ℝ) := (eLpNorm f (ep p) μ).toReal

private theorem norm_add {p : ℝ} (hp : 1 ≤ ep p) {f g : X → ℝ}
    (hf : MemLp f (ep p) μ) (hg : MemLp g (ep p) μ) :
    normP p (f + g) ≤ normP p f + normP p g := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (μ := μ) (f := f) (g := g) hp)
  rwa [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] at h

private theorem norm_sum {p : ℝ} (hp : 1 ≤ ep p) {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) (ep p) μ) :
    normP p (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, normP p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hzero : eLpNorm (0 : X → ℝ) (ep p) μ = 0 := eLpNorm_zero
    change (eLpNorm (0 : X → ℝ) (ep p) μ).toReal ≤ 0
    rw [hzero, ENNReal.toReal_zero]
  | @insert i s hi ih =>
    have hmem : ∀ j ∈ s, MemLp (f j) (ep p) μ :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact (norm_add hp (hf i (Finset.mem_insert_self _ _)) (memLp_finsetSum _ hmem)).trans
      (add_le_add le_rfl (ih hmem))

private theorem lp_product {p : ℝ} {D : Set X} (hD : IsOpen D) {a f : X → ℝ}
    (ha : ContinuousOn a D) (hf : Continuous f) (hfK : HasCompactSupport f)
    (hs : tsupport f ⊆ D) :
    MemLp (fun x => a x * f x) (ep p) μ := by
  have hprod : tsupport (fun x => a x * f x) ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport f)
    intro x hx
    by_contra hn
    change a x * f x ≠ 0 at hx
    exact hx (by rw [image_eq_zero_of_notMem_tsupport hn, mul_zero])
  have hc : Continuous (fun x => a x * f x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ D
    · exact ((ha x hx).continuousAt (hD.mem_nhds hx)).mul hf.continuousAt
    · have hx' : x ∈ (tsupport f)ᶜ := fun h => hx (hs h)
      have hNear : ∀ᶠ y in 𝓝 x, y ∈ (tsupport f)ᶜ :=
        (isClosed_tsupport f).isOpen_compl.mem_nhds hx'
      have hz : ContinuousAt (fun _ : X => (0 : ℝ)) x := continuousAt_const
      exact hz.congr (hNear.mono fun y hy => by
        change (0 : ℝ) = a y * f y
        rw [image_eq_zero_of_notMem_tsupport hy, mul_zero])
  apply hc.memLp_of_hasCompactSupport
  exact (show IsCompact (tsupport f) from hfK).of_isClosed_subset (isClosed_tsupport (fun x => a x * f x)) hprod

private theorem norm_product {p : ℝ} {a f : X → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hBound : ∀ x ∈ tsupport f, ‖a x‖ ≤ K)
    (hf : MemLp f (ep p) μ) (haf : MemLp (fun x => a x * f x) (ep p) μ) :
    normP p (fun x => a x * f x) ≤ K * normP p f := by
  have hPoint (x : X) : ‖a x * f x‖ ≤ K * ‖f x‖ := by
    by_cases hx : x ∈ tsupport f
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hBound x hx) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul haf.aestronglyMeasurable
    (Eventually.of_forall hPoint) (ep p)
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] using ht

private def rawConstant (p : ℝ) : ℝ :=
  let C := ((36 / (2 * Real.pi ^ 2)) * (32 : ℝ)) * (2 * (volume : Measure X).real B)
  let q := p / (p - 1)
  let K := q * (2 * (689 + 4 * C) / (q - 1) + 4 / (2 - q))
  K ^ (p / q)

private theorem norm_root {p : ℝ} (hp : 0 < p) {f : X → ℝ}
    (hf : MemLp f (ep p) μ) :
    eLpNorm f (ep p) μ = (∫⁻ x : X, ENNReal.ofReal (|f x| ^ p) ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  congr 1
  apply lintegral_congr
  intro x
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

private theorem norm_from_powers {p : ℝ} (hp : 0 < p) {f g : X → ℝ}
    (hf : MemLp f (ep p) μ) (hg : MemLp g (ep p) μ) {A : ℝ≥0∞} (hA : A ≠ (∞ : ℝ≥0∞))
    (h : (∫⁻ x : X, ENNReal.ofReal (|f x| ^ p) ∂μ) ≤
      A * ∫⁻ x : X, ENNReal.ofReal (|g x| ^ p) ∂μ) :
    normP p f ≤ A.toReal ^ (1 / p) * normP p g := by
  have hx := ENNReal.rpow_le_rpow h (one_div_nonneg.mpr hp.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
    ← norm_root hp hf, ← norm_root hp hg] at hx
  have hTop := ENNReal.mul_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) hA).ne hg.eLpNorm_ne_top
  have he := ENNReal.toReal_mono hTop hx
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at he

private def kappa (p : ℝ) : ℝ := 1 + 16 * (ENNReal.ofReal (rawConstant p)).toReal ^ (1 / p)

private theorem kappa_pos (p : ℝ) : 0 < kappa p := by unfold kappa; positivity

private theorem flat_bound {p : ℝ} (hp : 2 < p) {v : X → ℝ} (hv : ContDiff ℝ 2 v)
    (hK : HasCompactSupport v) (hN : ∀ z, t z = 0 → d v n z = 0) :
    MemLp (lap v) (ep p) μ ∧ (∀ i j, MemLp (dd v i j) (ep p) μ) ∧
    (∑ i : Fin 4, ∑ j : Fin 4, normP p (dd v i j)) ≤ kappa p * normP p (lap v) := by
  have hB :=
    OriginalNormalZeroHalfSpaceNeumannHasItsHessianLpEstimate.the_actual_normal_zero_half_space_has_the_same_Hessian_lp_estimate
      v hv hK hN p hp
  have hΔ : MemLp (lap v) (ep p) μ := (hB 0 0).1
  have hdd (i j : Fin 4) : MemLp (dd v i j) (ep p) μ := (hB i j).2.1
  refine ⟨hΔ, hdd, ?_⟩
  let Cp := (ENNReal.ofReal (rawConstant p)).toReal ^ (1 / p) * normP p (lap v)
  have hb (i j : Fin 4) : normP p (dd v i j) ≤ Cp :=
    norm_from_powers (A := ENNReal.ofReal (rawConstant p)) (by linarith)
      (hdd i j) hΔ ENNReal.ofReal_ne_top (hB i j).2.2
  calc
    _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, Cp :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
    _ = 16 * Cp := by simp; ring
    _ ≤ kappa p * normP p (lap v) := by
      have hn : 0 ≤ normP p (lap v) := ENNReal.toReal_nonneg
      unfold kappa
      dsimp only [Cp]
      nlinarith only [hn]

private theorem choose_lower_bound {r : ℝ} {O : Iso} (hQ : Metric.closedBall (0 : X) r ⊆ U)
    (hBeta : ∀ i : Fin 4, ContDiffOn ℝ ∞ (beta O i) U) :
    ∃ L > (0 : ℝ), ∀ i (z : X), z ∈ Metric.closedBall (0 : X) r → ‖beta O i z‖ ≤ L := by
  have h (i : Fin 4) : ∃ c : ℝ, ∀ z ∈ Metric.closedBall (0 : X) r, ‖beta O i z‖ ≤ c :=
    (isCompact_closedBall (0 : X) r).exists_bound_of_continuousOn ((hBeta i).continuousOn.mono hQ)
  choose c hc using h
  let L : ℝ := 1 + ∑ i : Fin 4, |c i|
  refine ⟨L, by dsimp only [L]; positivity, ?_⟩
  intro i z hz
  have hi : |c i| ≤ ∑ j : Fin 4, |c j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i)
  have hn := (hc i z hz).trans (le_abs_self _)
  dsimp only [L]
  linarith

private theorem trace_identity (v : X → ℝ) (z : X) :
    (∑ i : Fin 4, ∑ j : Fin 4, (1 : Mat) i j * dd v i j z) = lap v z := by
  unfold lap
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.one_apply, ite_mul]

private theorem perturbed_bound {p r ε L : ℝ} {O : Iso}
    (hp : 2 < p) (hU : IsOpen U) (hrQ : Metric.closedBall (0 : X) r ⊆ U)
    (hε : 0 < ε) (hεK : kappa p * ε = 1 / 2)
    (hA : ContinuousOn (alpha O) U)
    (hABound : ∀ z ∈ Metric.closedBall (0 : X) r, ∀ i j : Fin 4,
      |alpha O z i j - (1 : Mat) i j| < ε)
    (hBeta : ∀ i : Fin 4, ContDiffOn ℝ ∞ (beta O i) U)
    (hL : 0 < L) (hLBound : ∀ i z, z ∈ Metric.closedBall (0 : X) r → ‖beta O i z‖ ≤ L) :
    ∀ v : X → ℝ, ContDiff ℝ 2 v → HasCompactSupport v → tsupport v ⊆ Metric.ball (0 : X) r →
      (∀ z : X, t z = 0 → d v n z = 0) →
      MemLp (LB O v) (ep p) μ ∧
      (∀ i j : Fin 4, MemLp (dd v i j) (ep p) μ) ∧
      (∑ i : Fin 4, ∑ j : Fin 4, normP p (dd v i j)) ≤
        (2 * kappa p * (1 + L)) * (normP p (LB O v) + ∑ i : Fin 4, normP p (d v i)) := by
  intro v hv hK hs hNormal
  obtain ⟨_, hDD, hFlat⟩ := flat_bound hp hv hK hNormal
  have hp1 : 1 ≤ ep p := by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p from by linarith))
  have hDs (i : Fin 4) : ContDiff ℝ 1 (d v i) :=
    (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hd (i : Fin 4) : Continuous (d v i) := (hDs i).continuous
  have hdd (i j : Fin 4) : Continuous (dd v i j) :=
    ((hDs i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hKd (i : Fin 4) : HasCompactSupport (d v i) := hK.fderiv_apply ℝ (b i)
  have hKdd (i j : Fin 4) : HasCompactSupport (dd v i j) := (hKd i).fderiv_apply ℝ (b j)
  have hs₀ : tsupport v ⊆ Metric.closedBall (0 : X) r := hs.trans Metric.ball_subset_closedBall
  have hsd (i : Fin 4) : tsupport (d v i) ⊆ Metric.closedBall (0 : X) r :=
    (tsupport_fderiv_apply_subset ℝ (b i)).trans hs₀
  have hsdd (i j : Fin 4) : tsupport (dd v i j) ⊆ Metric.closedBall (0 : X) r :=
    (tsupport_fderiv_apply_subset ℝ (b j)).trans (hsd i)
  have hD (i : Fin 4) : MemLp (d v i) (ep p) μ := (hd i).memLp_of_hasCompactSupport (hKd i)
  have hac (i j : Fin 4) : ContinuousOn (fun z => alpha O z i j) U := by
    have hEval : Continuous (fun A : Mat => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact hEval.comp_continuousOn hA
  have hLc (i : Fin 4) : ContinuousOn (beta O i) U := (hBeta i).continuousOn
  have hLPM : MemLp (LB O v) (ep p) μ := by
    unfold LB
    exact (memLp_finsetSum _ fun i _ =>
      memLp_finsetSum _ fun j _ => lp_product hU (hac i j) (hdd i j) (hKdd i j)
        ((hsdd i j).trans hrQ)).add
      (memLp_finsetSum _ fun i _ => lp_product hU (hLc i) (hd i) (hKd i) ((hsd i).trans hrQ))
  let a (i j : Fin 4) (z : X) := (1 : Mat) i j - alpha O z i j
  let c (i : Fin 4) (z : X) := -beta O i z
  let A₂ (i j : Fin 4) (z : X) := a i j z * dd v i j z
  let A₁ (i : Fin 4) (z : X) := c i z * d v i z
  let C₂ (i : Fin 4) (z : X) := ∑ j : Fin 4, A₂ i j z
  let R₂ (z : X) := ∑ i : Fin 4, C₂ i z
  let R₁ (z : X) := ∑ i : Fin 4, A₁ i z
  have hM₂ (i j : Fin 4) : MemLp (A₂ i j) (ep p) μ :=
    lp_product hU (continuousOn_const.sub (hac i j)) (hdd i j) (hKdd i j)
      ((hsdd i j).trans hrQ)
  have hM₁ (i : Fin 4) : MemLp (A₁ i) (ep p) μ :=
    lp_product hU ((hLc i).neg) (hd i) (hKd i) ((hsd i).trans hrQ)
  have hMC (i : Fin 4) : MemLp (C₂ i) (ep p) μ :=
    memLp_finsetSum _ fun j _ => hM₂ i j
  have hMR₂ : MemLp R₂ (ep p) μ := memLp_finsetSum _ fun i _ => hMC i
  have hMR₁ : MemLp R₁ (ep p) μ := memLp_finsetSum _ fun i _ => hM₁ i
  have h₂ (i j : Fin 4) : normP p (A₂ i j) ≤ ε * normP p (dd v i j) :=
    norm_product hε.le (fun z hz => by
      change ‖(1 : Mat) i j - alpha O z i j‖ ≤ ε
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (hABound z (hsdd i j hz) i j).le) (hDD i j) (hM₂ i j)
  have h₁ (i : Fin 4) : normP p (A₁ i) ≤ L * normP p (d v i) :=
    norm_product hL.le (fun z hz => by
      change ‖-beta O i z‖ ≤ L
      rw [norm_neg]
      exact hLBound i z (hsd i hz)) (hD i) (hM₁ i)
  let H₂ : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, normP p (dd v i j)
  let H₁ : ℝ := ∑ i : Fin 4, normP p (d v i)
  let Y : ℝ := normP p (LB O v)
  have hn₂ : normP p R₂ ≤ ε * H₂ := by
    calc
      _ ≤ ∑ i : Fin 4, normP p (C₂ i) := norm_sum hp1 _ fun i _ => hMC i
      _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, ε * normP p (dd v i j) :=
        Finset.sum_le_sum fun i _ => (norm_sum hp1 _ fun j _ => hM₂ i j).trans
          (Finset.sum_le_sum fun j _ => h₂ i j)
      _ = _ := by simp only [H₂, Finset.mul_sum]
  have hn₁ : normP p R₁ ≤ L * H₁ := by
    calc
      _ ≤ ∑ i : Fin 4, normP p (A₁ i) := norm_sum hp1 _ fun i _ => hM₁ i
      _ ≤ ∑ i : Fin 4, L * normP p (d v i) := Finset.sum_le_sum fun i _ => h₁ i
      _ = _ := by simp only [H₁, Finset.mul_sum]
  have hDelta : lap v = LB O v + R₂ + R₁ := by
    funext z
    change lap v z =
      ((∑ i : Fin 4, ∑ j : Fin 4, alpha O z i j * dd v i j z) +
        ∑ i : Fin 4, beta O i z * d v i z) +
      (∑ i : Fin 4, ∑ j : Fin 4, ((1 : Mat) i j - alpha O z i j) * dd v i j z) +
      ∑ i : Fin 4, -beta O i z * d v i z
    simp only [sub_mul, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib, trace_identity]
    ring
  have hnDelta : normP p (lap v) ≤ Y + ε * H₂ + L * H₁ := by
    rw [hDelta]
    exact (norm_add hp1 (hLPM.add hMR₂) hMR₁).trans
      (add_le_add ((norm_add hp1 hLPM hMR₂).trans (add_le_add le_rfl hn₂)) hn₁)
  have hk := (kappa_pos p).le
  have hAbs : H₂ ≤ 2 * kappa p * (Y + L * H₁) := by
    have htotal : H₂ ≤ kappa p * (Y + ε * H₂ + L * H₁) :=
      hFlat.trans (mul_le_mul_of_nonneg_left hnDelta hk)
    have he : kappa p * (Y + ε * H₂ + L * H₁) =
        kappa p * (Y + L * H₁) + (1 / 2) * H₂ := by
      calc
        _ = kappa p * (Y + L * H₁) + (kappa p * ε) * H₂ := by ring
        _ = _ := by rw [hεK]
    rw [he] at htotal
    linarith
  have hY : 0 ≤ Y := ENNReal.toReal_nonneg
  have hH : 0 ≤ H₁ := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hFact : Y + L * H₁ ≤ (1 + L) * (Y + H₁) := by
    nlinarith only [mul_nonneg hL.le hY, hH]
  refine ⟨hLPM, hDD, hAbs.trans ?_⟩
  change (2 * kappa p) * (Y + L * H₁) ≤ ((2 * kappa p) * (1 + L)) * (Y + H₁)
  rw [mul_assoc (2 * kappa p) (1 + L) (Y + H₁)]
  exact mul_le_mul_of_nonneg_left hFact (mul_nonneg (by norm_num) hk)

set_option linter.unusedVariables false in
theorem same_normal_collar_has_literal_strong_laplacian_and_its_small_patch_estimate :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun z : E4 => inner ℝ z (b n);
  let tang := fun z : E4 => z - t z • b n;
  let U : Set E4 := {z | ‖tang z‖ < 1 ∧ t z < 1};
  let B := Metric.ball (0 : E4) 1;
  let S := Metric.sphere (0 : E4) 1;
  let V := fun O : E4 ≃ₗᵢ[ℝ] E4 => {x : E4 | 0 < inner ℝ x (O (b n))};
  let θ := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) =>
    O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n);
  let F := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => (1 - t z) • θ O z;
  let J := fun (O : E4 ≃ₗᵢ[ℝ] E4) (x : E4) =>
    tang (O.symm (‖x‖⁻¹ • x)) + (1 - ‖x‖) • b n;
  let D := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => fderiv ℝ (F O) z;
  let G : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j => inner ℝ (D O z (b i)) (D O z (b j));
  let d := fun (v : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ v x (b i);
  let dd := fun (v : E4 → ℝ) (i j : Fin 4) => d (d v i) j;
  let lap := fun (v : E4 → ℝ) (x : E4) => ∑ i : Fin 4, dd v i i x;
  let alpha := fun O z => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G O z);
  let beta := fun O (i : Fin 4) z => lap (fun x => inner ℝ (J O x) (b i)) (F O z);
  let LB := fun O (v : E4 → ℝ) z =>
    (∑ i : Fin 4, ∑ j : Fin 4, alpha O z i j * dd v i j z) +
    ∑ i : Fin 4, beta O i z * d v i z;
  let mu := (volume : Measure E4).restrict {z : E4 | 0 ≤ t z};
  ∀ (p : ℝ), 2 < p →
    let ep := ENNReal.ofReal p;
    let LpN := fun f : E4 → ℝ => (eLpNorm f ep mu).toReal;
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : E4) r ⊆ U ∧
      let Q := Metric.ball (0 : E4) r;
      ∀ O : E4 ≃ₗᵢ[ℝ] E4,
        (∀ i : Fin 4, ContDiffOn ℝ ∞ (beta O i) U) ∧
        (∀ u : E4 → ℝ, ContDiffOn ℝ 2 u (Metric.closedBall (0 : E4) 1) →
          EqOn ((lap u) ∘ F O) (LB O (u ∘ F O)) (Q ∩ {z | 0 < t z})) ∧
        ∃ C > (0 : ℝ), ∀ v : E4 → ℝ,
          ContDiff ℝ 2 v → HasCompactSupport v → tsupport v ⊆ Q →
          (∀ z : E4, t z = 0 → d v n z = 0) →
          MemLp (LB O v) ep mu ∧
          (∀ i j : Fin 4, MemLp (dd v i j) ep mu) ∧
          (∑ i : Fin 4, ∑ j : Fin 4, LpN (dd v i j)) ≤
            C * (LpN (LB O v) + ∑ i : Fin 4, LpN (d v i)) := by
  dsimp only
  intro p hp
  have hGeom :=
    OriginalUnitSphereNormalCollarHasActualMetricAndJacobian.the_original_unit_sphere_normal_collars_have_the_same_actual_metric_and_volume
  dsimp only at hGeom
  obtain ⟨hU, _, hChart, hCloseness⟩ := hGeom
  let ε : ℝ := 1 / (2 * kappa p)
  have hκ : 0 < kappa p := kappa_pos p
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have heq : kappa p * ε = 1 / 2 := by
    dsimp only [ε]
    field_simp [hκ.ne']
  obtain ⟨r, hr, hrQ, hClose⟩ := hCloseness ε hε
  refine ⟨r, hr, hrQ, ?_⟩
  intro O
  obtain ⟨hV, hF, hJ, hFV, _, hJF, hFJ, hRead, _, _, hA, _, _⟩ := hChart O
  have hβ (i : Fin 4) : ContDiffOn ℝ ∞ (beta O i) U := beta_smooth hV hF hJ hFV i
  refine ⟨hβ, ?_, ?_⟩
  · intro u hu z hz
    have hzU : z ∈ U := hrQ (Metric.ball_subset_closedBall hz.1)
    obtain ⟨_, _, hBall, _, _, _, _, hDet, _⟩ := hRead z hzU
    exact physical_lap hU hV hF hJ hFV hJF hFJ hzU (hBall.mpr hz.2) hDet.ne' hu
  · obtain ⟨L, hL, hLBound⟩ := choose_lower_bound hrQ hβ
    have hAB (z : X) (hz : z ∈ Metric.closedBall (0 : X) r) (i j : Fin 4) :
        |alpha O z i j - (1 : Mat) i j| < ε := (hClose O z hz i j).2
    exact ⟨2 * kappa p * (1 + L), by positivity,
      perturbed_bound hp hU hrQ hε heq hA hAB hβ hL hLBound⟩

run_cmd recordBoundary "SAME_HALF_SPACE_NORM_AND_FROZEN_ABSORPTION"

end KnotHolonomy.ProofExecution20261113.OriginalSphereNormalCollarHasItsActualStrongFrozenEstimate
