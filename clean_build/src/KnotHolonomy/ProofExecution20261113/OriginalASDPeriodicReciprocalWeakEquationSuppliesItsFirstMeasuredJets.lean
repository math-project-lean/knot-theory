import KnotHolonomy.ProofExecution20261113.OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalTorusJetsAbsorbTheActualPositiveShift
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicReciprocalWeakEquationSuppliesItsFirstMeasuredJets

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1364:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_52d224042e66_B1364_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev Phys := EuclideanSpace ℝ (Fin 4)
private abbrev Mode := Fin 4 → ℤ
private abbrev Color (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev Torus := UnitAddTorus (Fin 4)
private abbrev haar := (volume : Measure Torus)
private abbrev HL (r : ℕ) := Lp (Color r) 2 haar
private abbrev Event (r : ℕ) := HL r →L[ℝ] HL r
private abbrev ScalarL := Lp ℂ 2 haar
private abbrev FB : HilbertBasis Mode ℂ ScalarL := UnitAddTorus.mFourierBasis
private abbrev coord {r : ℕ} (s : Fin r) : Color r →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) s)
private abbrev component {r : ℕ} (s : Fin r) : HL r →L[ℝ] ScalarL :=
  (coord s).compLpL 2 haar
private abbrev mode {r : ℕ} (f : HL r) (s : Fin r) (k : Mode) : ℂ :=
  FB.repr (component s f) k
private abbrev mass (k : Mode) : ℝ := 1 + ∑ i : Fin 4, (k i : ℝ)^2
private abbrev freq (i : Fin 4) (k : Mode) : ℂ := Complex.I * (k i : ℂ)
private abbrev dir (i : Fin 4) : Phys := EuclideanSpace.single i 1
private abbrev lattice (n : Mode) : Phys := WithLp.toLp 2 (fun i => (2 * Real.pi) * (n i : ℝ))
private abbrev physicalRead (z : Torus) : Phys :=
  WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)

open Lean Elab Term in
elab "pinned1364% " mod:ident nm:ident : term => do
  let moduleName := Name.str (Name.str (Name.str .anonymous "KnotHolonomy") "ProofExecution20261113")
    (mod.getId.toString)
  let name := mkPrivateNameCore moduleName (moduleName ++ nm.getId)
  let info ← getConstInfo name
  return mkConst name (info.levelParams.map fun _ => .zero)

private theorem inner_from_modal_products {r : ℕ} (f g f' g' : HL r)
    (h : ∀ (s : Fin r) (k : Mode),
      (starRingEnd ℂ) (mode f s k) * mode g s k =
        (starRingEnd ℂ) (mode f' s k) * mode g' s k) :
    inner ℝ f g = inner ℝ f' g' := by
  have hNorm (x : HL r) : ‖x‖ ^ 2 = ∑ s : Fin r, ‖component s x‖ ^ 2 :=
    (pinned1364% OriginalASDScalarBodyPeriodicInversePreservesActualRealCoefficientJets vector_norm_square) x
  have hInner (x y : HL r) :
      inner ℝ x y = ∑ s : Fin r, (inner ℂ (component s x) (component s y)).re := by
    have he := hNorm (x+y)
    rw [norm_add_sq_real] at he
    simp_rw [map_add,norm_add_sq (𝕜 := ℂ)] at he
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at he
    change ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 =
      (∑ s : Fin r, ‖component s x‖ ^ 2) +
        2 * (∑ s : Fin r, (inner ℂ (component s x) (component s y)).re) +
        (∑ s : Fin r, ‖component s y‖ ^ 2) at he
    linarith [hNorm x,hNorm y]
  rw [hInner,hInner]
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg Complex.re
  rw [← FB.repr.inner_map_map (component s f) (component s g),
    ← FB.repr.inner_map_map (component s f') (component s g'),lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  simpa only [RCLike.inner_apply'] using h s k

private theorem modal_jet_pairings {r : ℕ}
    (J : Event r) (D : Fin 4 → Event r) (T : Fin 4 → Fin 4 → Event r)
    (hJ : ∀ f s k, mode (J f) s k = ((mass k : ℂ)⁻¹) * mode f s k)
    (hD : ∀ f s i k, mode (D i f) s k = freq i k * mode (J f) s k)
    (hT : ∀ f s i j k, mode (T i j f) s k = freq i k * freq j k * mode (J f) s k) :
    Function.Injective J ∧ DenseRange J ∧
      (∀ f g i, inner ℝ (J f) (D i g) = - inner ℝ (D i f) (J g)) ∧
      (∀ f i, inner ℝ (J f) (T i i f) = - ‖D i f‖ ^ 2) := by
  have hMass (k : Mode) : (mass k : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < mass k by positivity).ne'
  have hInjective : Function.Injective J := by
    intro f g he
    apply (pinned1364% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph modal_ext)
    intro s k
    have h := congrArg (fun a : HL r => mode a s k) he
    rw [hJ,hJ] at h
    exact mul_left_cancel₀ (inv_ne_zero (hMass k)) h
  have hSym (f g : HL r) : inner ℝ (J f) g = inner ℝ f (J g) := by
    apply inner_from_modal_products
    intro s k
    rw [hJ,hJ,map_mul,map_inv₀,Complex.conj_ofReal]
    ring
  have hOrth : J.rangeᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro y hy
    have h := (Submodule.mem_orthogonal J.range y).1 hy (J (J y)) ⟨J y,rfl⟩
    change inner ℝ (J (J y)) y = 0 at h
    rw [hSym,inner_self_eq_zero] at h
    exact hInjective (h.trans J.map_zero.symm)
  have hDense : DenseRange J := by
    apply dense_iff_closure_eq.mpr
    change closure (J.range : Set (HL r)) = univ
    rw [← Submodule.topologicalClosure_coe,← Submodule.orthogonal_orthogonal_eq_closure,hOrth,
      Submodule.bot_orthogonal_eq_top]
    rfl
  have hNeg (f : HL r) (s : Fin r) (k : Mode) : mode (-f) s k = - mode f s k := by
    change FB.repr (component s (-f)) k = _
    simp only [map_neg,lp.coeFn_neg,Pi.neg_apply]
  have hFreq (i : Fin 4) (k : Mode) : (starRingEnd ℂ) (freq i k) = - freq i k := by
    simp only [freq,map_mul,Complex.conj_I,map_intCast,neg_mul]
  refine ⟨hInjective,hDense,?_,?_⟩
  · intro f g i
    rw [← inner_neg_left]
    apply inner_from_modal_products
    intro s k
    rw [hD,hNeg,hD,map_neg,map_mul,hFreq]
    ring
  · intro f i
    rw [← real_inner_self_eq_norm_sq,← inner_neg_left]
    apply inner_from_modal_products
    intro s k
    rw [hT,hNeg,hD,map_neg,map_mul,hFreq]
    ring

run_cmd recordBoundary "SAME_FOURIER_MATRIX_INJECTIVE_DENSE_AND_SKEW"

private abbrev partialJet {r : ℕ} (i : Fin 4) (f : Phys → Color r) (x : Phys) : Color r :=
  fderiv ℝ f x (dir i)

private theorem weighted_value {r : ℕ} (a : Torus → ℝ) (ha : Measurable a)
    (M : ℝ) (_hM : 0 ≤ M) (hb : ∀ z, |a z| ≤ M) (u : HL r) :
    ∃ w : HL r, ((fun z => w z) =ᵐ[haar] fun z => a z • u z) ∧ ‖w‖ ≤ M * ‖u‖ := by
  have hm : MemLp (fun z => a z • u z) 2 haar :=
    (Lp.memLp u).of_le_mul (ha.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
      (.of_forall fun z => by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))
  refine ⟨hm.toLp _,hm.coeFn_toLp,?_⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hm.coeFn_toLp] with z hz
  rw [hz,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)

private theorem principal_pair_bound {r : ℕ}
    (a : Phys → ℝ) (v : Phys → Color r) (i j : Fin 4)
    (ha : ContDiff ℝ ∞ a) (hap : ∀ k x, a (x+lattice k) = a x)
    (hv : ContDiff ℝ ∞ v) (hvp : ∀ k x, v (x+lattice k) = v x)
    (ε M : ℝ) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (haε : ∀ x, |a x| ≤ ε) (haD : ∀ x, |fderiv ℝ a x (dir i)| ≤ M)
    (u ui uj uij auij : HL r)
    (hu : (fun z => u z) =ᵐ[haar] fun z => v (physicalRead z))
    (hui : (fun z => ui z) =ᵐ[haar] fun z => partialJet i v (physicalRead z))
    (huj : (fun z => uj z) =ᵐ[haar] fun z => partialJet j v (physicalRead z))
    (huij : (fun z => uij z) =ᵐ[haar] fun z => partialJet i (partialJet j v) (physicalRead z))
    (hAu : (fun z => auij z) =ᵐ[haar] fun z => a (physicalRead z) • uij z) :
    |inner ℝ u auij| ≤ ε * ‖ui‖ * ‖uj‖ + M * ‖u‖ * ‖uj‖ := by
  have hRead : Measurable physicalRead :=
    pinned1364% OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart physicalRead_measurable
  have hDaSmooth : ContDiff ℝ ∞ (fun x => fderiv ℝ a x (dir i)) :=
    (pinned1364% OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart partialD_smooth) i ha
  obtain ⟨w,hw,hwn⟩ := weighted_value (fun z => a (physicalRead z)) (ha.continuous.measurable.comp hRead)
    ε hε (fun z => haε (physicalRead z)) ui
  obtain ⟨w',hw',hw'n⟩ := weighted_value (fun z => fderiv ℝ a (physicalRead z) (dir i))
    (hDaSmooth.continuous.measurable.comp hRead) M hM (fun z => haD (physicalRead z)) u
  let av : Phys → Color r := fun x => a x • v x
  have hav : ContDiff ℝ ∞ av ∧ ∀ k x, av (x+lattice k) = av x :=
    ⟨ha.smul hv,fun k x => by simp only [av,hap,hvp]⟩
  have hvj : ContDiff ℝ ∞ (partialJet j v) ∧ ∀ k x, partialJet j v (x+lattice k) = partialJet j v x :=
    ⟨(pinned1364% OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart partialD_smooth) j hv,
      (pinned1364% OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart partialD_periodic) v hv hvp j⟩
  have hIBP :
      (∫ z : Torus, inner ℝ (partialJet i av (physicalRead z)) (partialJet j v (physicalRead z)) ∂haar) =
      -(∫ z : Torus, inner ℝ (av (physicalRead z)) (partialJet i (partialJet j v) (physicalRead z)) ∂haar) :=
    (pinned1364% OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart first_ibp) hav hvj i
  have hDeriv (x : Phys) : partialJet i av x =
      a x • partialJet i v x + fderiv ℝ a x (dir i) • v x := by
    change fderiv ℝ (a • v) x (dir i) = _
    exact congrArg (fun L : Phys →L[ℝ] Color r => L (dir i))
      (fderiv_smul (ha.differentiable (by simp) x) (hv.differentiable (by simp) x))
  have hLeft : inner ℝ (w+w') uj =
      ∫ z : Torus, inner ℝ (partialJet i av (physicalRead z)) (partialJet j v (physicalRead z)) ∂haar := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add w w',hw,hw',hu,hui,huj] with z hAdd hW hW' hU hUi hUj
    change (w+w') z = w z + w' z at hAdd
    change inner ℝ ((w+w') z) (uj z) = _
    rw [hAdd,hW,hW',hU,hUi,hUj,hDeriv]
  have hRight : inner ℝ u auij =
      ∫ z : Torus, inner ℝ (av (physicalRead z)) (partialJet i (partialJet j v) (physicalRead z)) ∂haar := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu,huij,hAu] with z hU hUij hAU
    change inner ℝ (u z) (auij z) = _
    rw [hAU,hU,hUij]
    change inner ℝ (v _) (a _ • partialJet i (partialJet j v) _) =
      inner ℝ (a _ • v _) (partialJet i (partialJet j v) _)
    rw [real_inner_smul_left,real_inner_smul_right]
  rw [hRight,← neg_neg (∫ z : Torus,
    inner ℝ (av (physicalRead z)) (partialJet i (partialJet j v) (physicalRead z)) ∂haar),← hIBP,← hLeft,abs_neg]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans (by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hwn (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hw'n (norm_nonneg _))))

private theorem four_square_bound (d : Fin 4 → ℝ) :
    (∑ i, d i)^2 ≤ 4 * ∑ i, (d i)^2 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (d 0 + (d 1 + (d 2 + (d 3 + 0))))^2 ≤
    4 * (d 0^2 + (d 1^2 + (d 2^2 + (d 3^2 + 0))))
  nlinarith only [sq_nonneg (d 0-d 1),sq_nonneg (d 0-d 2),sq_nonneg (d 0-d 3),
    sq_nonneg (d 1-d 2),sq_nonneg (d 1-d 3),sq_nonneg (d 2-d 3)]

private theorem energy_lower
    (u ε M B Lam : ℝ) (d e : Fin 4 → ℝ) (a : Fin 4 → Fin 4 → ℝ) (c : ℝ)
    (hε : 0 ≤ ε) (hSmall : 16*ε < 1) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hu : 0 ≤ u) (hd : ∀ i, 0 ≤ d i)
    (hLam : B + 2 * (4*M+B)^2 + 1 ≤ Lam)
    (ha : ∀ i j, |a i j| ≤ ε*d i*d j+M*u*d j)
    (he : ∀ i, |e i| ≤ B*u*d i)
    (hc : |c| ≤ B*u^2) :
    (1/4 : ℝ) * (u^2 + ∑ i, (d i)^2) ≤
      (∑ i, (d i)^2) + (∑ i, ∑ j, a i j) + (∑ i, e i) + c + Lam*u^2 := by
  let S : ℝ := ∑ i, d i
  let Q : ℝ := ∑ i, (d i)^2
  let W := Real.sqrt Q
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hd i
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hWSq : W^2 = Q := Real.sq_sqrt hQ
  have hSQ : S^2 ≤ 4*Q := four_square_bound d
  have hSW : S ≤ 2*W := by
    apply (sq_le_sq₀ hS (by positivity)).mp
    nlinarith only [hSQ,hWSq]
  have hAlo (i j : Fin 4) : -(ε*d i*d j+M*u*d j) ≤ a i j :=
    (neg_le_neg (ha i j)).trans (neg_abs_le _)
  have hAsum : -(ε*S^2+4*M*u*S) ≤ ∑ i, ∑ j, a i j := by
    have hFirst : (∑ i, ε*d i*S) = ε*S^2 := by
      calc
        _ = ∑ i, (ε*S)*d i := Finset.sum_congr rfl fun _ _ => by ring
        _ = (ε*S)*S := by rw [← Finset.mul_sum]
        _ = _ := by ring
    have hEach (i : Fin 4) : (∑ j : Fin 4, -(ε*d i*d j+M*u*d j)) = -(ε*d i*S+M*u*S) := by
      simp only [Finset.sum_neg_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
      rfl
    calc
      -(ε*S^2+4*M*u*S) = ∑ i : Fin 4, ∑ j : Fin 4, -(ε*d i*d j+M*u*d j) := by
        simp only [hEach,Finset.sum_neg_distrib,Finset.sum_add_distrib,hFirst,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hAlo i j
  have hEsum : -(B*u*S) ≤ ∑ i,e i := by
    dsimp [S]
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => (neg_le_neg (he i)).trans (neg_abs_le _)
  have hClo := (neg_le_neg hc).trans (neg_abs_le c)
  have hCross : (4*M+B)*u*S ≤ (1/2 : ℝ)*Q + 2*(4*M+B)^2*u^2 := by
    have h := mul_le_mul_of_nonneg_left hSW (mul_nonneg (by positivity : 0 ≤ 4*M+B) hu)
    nlinarith only [h,hWSq,sq_nonneg (W-2*(4*M+B)*u)]
  have hPrincipal := mul_le_mul_of_nonneg_left hSQ hε
  have hLow := mul_le_mul_of_nonneg_right hLam (sq_nonneg u)
  have hQSmall : 4*ε*Q ≤ (1/4 : ℝ)*Q := by
    have hs : 4*ε ≤ (1/4 : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right hs hQ
  change (1/4 : ℝ) * (u^2+Q) ≤ Q + (∑ i, ∑ j, a i j) + (∑ i,e i) + c + Lam*u^2
  nlinarith only [hAsum,hEsum,hClo,hCross,hPrincipal,hLow,hQSmall,sq_nonneg u]

run_cmd recordBoundary "ACTUAL_PERIODIC_ONCE_IBP_AND_FOUR_DIRECTION_ENERGY"

private theorem expanded_real_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x c : H) (t b : Fin 4 → H) (a : Fin 4 → Fin 4 → H) (d : Fin 4 → ℝ) (lambda : ℝ)
    (hLap : ∀ i, inner ℝ x (t i) = -d i^2) :
    inner ℝ x (-(∑ i, t i) + (∑ i, ∑ j, a i j) + (∑ i, b i) + c + lambda • x) =
      (∑ i, d i^2) + (∑ i, ∑ j, inner ℝ x (a i j)) +
        (∑ i, inner ℝ x (b i)) + inner ℝ x c + lambda * ‖x‖^2 := by
  simp only [inner_add_right, inner_neg_right, inner_sum, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hLap, Finset.sum_neg_distrib, neg_neg]

private theorem riesz_read_on_dense_range {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H →L[ℝ] H) (hInjective : Function.Injective J) (hDense : DenseRange J)
    (g : H →L[ℝ] ℝ) (B : ℝ) (hB : 0 ≤ B) (hBound : ∀ f, ‖g f‖ ≤ B * ‖J f‖) :
    ∃ u : H, (∀ f, inner ℝ u (J f) = g f) ∧ ‖u‖ ≤ B := by
  let e : H ≃ₗ[ℝ] J.range := LinearEquiv.ofInjective J.toLinearMap hInjective
  let l := g.toLinearMap.comp e.symm.toLinearMap
  have hL (x : J.range) : ‖l x‖ ≤ B * ‖x‖ := by
    have hx : J (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
    change ‖g (e.symm x)‖ ≤ B * ‖x.val‖
    rw [← hx]
    exact hBound (e.symm x)
  let lC : J.range →L[ℝ] ℝ := l.mkContinuous B hL
  let incl : J.range →L[ℝ] H := J.range.subtypeL
  have hIncl : IsUniformInducing incl := isometry_subtype_coe.isUniformInducing
  have hDenseIncl : DenseRange incl := by
    intro x
    apply closure_mono _ (hDense x)
    rintro _ ⟨y,rfl⟩
    exact ⟨e y,rfl⟩
  let lExt := lC.extend incl
  have hExt (x : J.range) : lExt x.val = lC x := lC.extend_eq hDenseIncl hIncl x
  have hExtBound (x : H) : ‖lExt x‖ ≤ B * ‖x‖ := by
    refine hDenseIncl.induction_on (p := fun y => ‖lExt y‖ ≤ B * ‖y‖) x
      (isClosed_le lExt.continuous.norm (continuous_const.mul continuous_norm))
      (fun y => ?_)
    change ‖lExt y.val‖ ≤ B * ‖y‖
    rw [hExt y]
    exact hL y
  let u := (InnerProductSpace.toDual ℝ H).symm lExt
  refine ⟨u,?_,?_⟩
  · intro f
    have hi : J f = (e f).val := rfl
    rw [InnerProductSpace.toDual_symm_apply,hi,hExt]
    change g (e.symm (e f)) = g f
    rw [e.symm_apply_apply]
  · rw [(InnerProductSpace.toDual ℝ H).symm.norm_map]
    exact lExt.opNorm_le_bound hB hExtBound

private theorem dual_source_first_jet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (J P Rp : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (lambda κ : ℝ) (hκ : 0 < κ)
    (hInjective : Function.Injective J) (hDense : DenseRange J)
    (hSkew : ∀ f g i, inner ℝ (J f) (D i g) = -inner ℝ (D i f) (J g))
    (hRight : (P+lambda • J).comp Rp = ContinuousLinearMap.id ℝ H)
    (hEnergy : ∀ f, κ * (‖J f‖^2 + ∑ j : Fin 4, ‖D j f‖^2) ≤ inner ℝ (J f) ((P+lambda • J) f))
    (u s0 : H) (s1 : Fin 4 → H)
    (hWeak : ∀ f : H, inner ℝ u (P f) = inner ℝ s0 (J f) + ∑ j : Fin 4, inner ℝ (s1 j) (D j f)) :
    ∃ du : Fin 4 → H,
      (∀ (i : Fin 4) (f : H), inner ℝ (du i) (J f) = -inner ℝ u (D i f)) ∧
      (∀ i, ‖du i‖ ≤ κ⁻¹ * (‖s0 + lambda • u‖ + ∑ j : Fin 4, ‖s1 j‖)) ∧
      ∀ du' : Fin 4 → H,
        (∀ (i : Fin 4) (f : H), inner ℝ (du' i) (J f) = -inner ℝ u (D i f)) →
        du' = du := by
  let s := s0 + lambda • u
  let B := ‖s‖ + ∑ j : Fin 4, ‖s1 j‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBound (i : Fin 4) (h : H) : |inner ℝ u (D i h)| ≤ (κ⁻¹*B) * ‖J h‖ := by
    let f := Rp (D i h)
    have hP : (P+lambda • J) f = D i h :=
      DFunLike.congr_fun hRight (D i h)
    let E := ‖J f‖^2 + ∑ j : Fin 4, ‖D j f‖^2
    let n := Real.sqrt E
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hn : 0 ≤ n := Real.sqrt_nonneg _
    have hnSq : n^2 = E := Real.sq_sqrt hE
    have hJ (j : Fin 4) : ‖D j f‖ ≤ n := by
      apply (sq_le_sq₀ (norm_nonneg _) hn).mp
      rw [hnSq]
      exact (Finset.single_le_sum (f := fun k : Fin 4 => ‖D k f‖^2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans (le_add_of_nonneg_left (sq_nonneg _))
    have h0 : ‖J f‖ ≤ n := by
      apply (sq_le_sq₀ (norm_nonneg _) hn).mp
      rw [hnSq]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hEN := hEnergy f
    rw [hP,hSkew] at hEN
    have hUpper : κ * E ≤ n * ‖J h‖ :=
      hEN.trans ((neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hJ i) (norm_nonneg _))))
    have hNBound : n ≤ κ⁻¹ * ‖J h‖ := by
      by_cases he : n = 0
      · rw [he]
        positivity
      have hnPos : 0 < n := lt_of_le_of_ne hn (Ne.symm he)
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ hκ).mpr
      apply le_of_mul_le_mul_right _ hnPos
      calc
        n * κ * n = κ * E := by rw [← hnSq]; ring
        _ ≤ n * ‖J h‖ := hUpper
        _ = ‖J h‖ * n := mul_comm _ _
    have hRhs : inner ℝ u (D i h) = inner ℝ s (J f) + ∑ j : Fin 4, inner ℝ (s1 j) (D j f) := by
      rw [← hP]
      change inner ℝ u (P f + lambda • J f) =
        inner ℝ (s0+lambda • u) (J f) + ∑ j : Fin 4, inner ℝ (s1 j) (D j f)
      rw [inner_add_right,inner_add_left,real_inner_smul_right,real_inner_smul_left,hWeak]
      ring
    rw [hRhs]
    calc
      |inner ℝ s (J f) + ∑ j : Fin 4, inner ℝ (s1 j) (D j f)| ≤
        |inner ℝ s (J f)| + ∑ j : Fin 4, |inner ℝ (s1 j) (D j f)| :=
        (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
      _ ≤ ‖s‖ * n + ∑ j : Fin 4, ‖s1 j‖ * n := by
        apply add_le_add
        · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h0 (norm_nonneg _))
        · exact Finset.sum_le_sum fun j _ => (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hJ j) (norm_nonneg _))
      _ = B * n := by rw [← Finset.sum_mul]; dsimp [B]; ring
      _ ≤ B * (κ⁻¹*‖J h‖) := mul_le_mul_of_nonneg_left hNBound hB
      _ = _ := by ring
  have hRep (i : Fin 4) : ∃ v : H,
      (∀ f, inner ℝ v (J f) = -inner ℝ u (D i f)) ∧ ‖v‖ ≤ κ⁻¹*B := by
    let g := -((innerSL ℝ u).comp (D i))
    apply riesz_read_on_dense_range J hInjective hDense g (κ⁻¹*B)
      (mul_nonneg (inv_nonneg.mpr hκ.le) hB)
    intro f
    change ‖-inner ℝ u (D i f)‖ ≤ _
    rw [norm_neg,Real.norm_eq_abs]
    exact hBound i f
  choose du hRead hNorm using hRep
  refine ⟨du,hRead,hNorm,?_⟩
  intro du' hdu'
  funext i
  apply (InnerProductSpace.toDual ℝ H).injective
  apply ContinuousLinearMap.ext
  apply congrFun (hDense.equalizer ((innerSL ℝ (du' i)).continuous)
    ((innerSL ℝ (du i)).continuous) ?_)
  funext f
  exact (hdu' i f).trans (hRead i f).symm

run_cmd recordBoundary "EXACT_DUAL_SOURCE_BOUND_AND_DENSE_RIESZ"

set_option linter.style.haveILetI false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_shifted_periodic_graph_gives_ordinary_first_jets_from_the_dual_source :
∀ r : ℕ,
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let E := EuclideanSpace ℝ (Fin 4);
  let C := EuclideanSpace ℝ (Fin r);
  let A := UnitAddTorus (Fin 4);
  let μ := (volume : Measure A);
  let H := Lp C 2 μ;
  let LC := Lp ℂ 2 μ;
  let F : HilbertBasis (Fin 4 → ℤ) ℂ LC := UnitAddTorus.mFourierBasis;
  let coeff := fun s : Fin r =>
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) s)).compLpL 2 μ;
  let q := fun k : Fin 4 → ℤ => 1 + ∑ i : Fin 4, (k i : ℝ)^2;
  let period := 2 * Real.pi;
  let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun i => period * (n i : ℝ)) : E);
  let physRead := fun z : A => (WithLp.toLp 2
    (period • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : E);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let EndC := C →L[ℝ] C;
  let IC := ContinuousLinearMap.id ℝ C;
  let IH := ContinuousLinearMap.id ℝ H;
  ∀ (J : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
    (∀ (f : H) s k, F.repr (coeff s (J f)) k = ((q k : ℂ)⁻¹) * F.repr (coeff s f) k) →
    (∀ (f : H) s i k,
      F.repr (coeff s (D i f)) k = (Complex.I * (k i : ℂ)) * F.repr (coeff s (J f)) k) →
    (∀ (f : H) s i j k, F.repr (coeff s (T i j f)) k =
      (Complex.I * (k i : ℂ)) * (Complex.I * (k j : ℂ)) * F.repr (coeff s (J f)) k) →
    J - (∑ i : Fin 4, T i i) = IH →
    ∀ (a : Fin 4 → Fin 4 → E → ℝ) (b : Fin 4 → E → EndC) (c : E → EndC) (ε : ℝ),
      0 ≤ ε → 16 * ε < 1 → (∀ i j x, |a i j x| ≤ ε) →
      (∀ i j, ContDiff ℝ ∞ (a i j)) → (∀ i, ContDiff ℝ ∞ (b i)) → ContDiff ℝ ∞ c →
      (∀ (n : Fin 4 → ℤ) x, (∀ i j, a i j (x+lattice n) = a i j x) ∧
        (∀ i, b i (x+lattice n) = b i x) ∧ c (x+lattice n) = c x) →
      ∀ (Au : Fin 4 → Fin 4 → H →L[ℝ] H) (Bu : Fin 4 → H →L[ℝ] H) (Cu : H →L[ℝ] H),
        (∀ (f : H) i j, (fun z : A => Au i j f z) =ᵐ[μ] fun z => a i j (physRead z) • f z) →
        (∀ (f : H) i, (fun z : A => Bu i f z) =ᵐ[μ] fun z => b i (physRead z) (f z)) →
        (∀ f : H, (fun z : A => Cu f z) =ᵐ[μ] fun z => c (physRead z) (f z)) →
        let P := -(∑ i : Fin 4, T i i) + (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
          (∑ i : Fin 4, (Bu i).comp (D i)) + Cu.comp J;
        Function.Injective J ∧ DenseRange J ∧
        (∀ (f g : H) (i : Fin 4), inner ℝ (J f) (D i g) = -inner ℝ (D i f) (J g)) ∧
        ∃ (lambda κ : ℝ) (Rp : H →L[ℝ] H),
          1 ≤ lambda ∧ 0 < κ ∧
          let Pshift := P + lambda • J;
          Rp.comp Pshift = IH ∧ Pshift.comp Rp = IH ∧
          (∀ f : H, κ * (‖J f‖^2 + ∑ j : Fin 4, ‖D j f‖^2) ≤ inner ℝ (J f) (Pshift f)) ∧
          ∀ (u s0 : H) (s1 : Fin 4 → H),
            (∀ f : H, inner ℝ u (P f) = inner ℝ s0 (J f) + ∑ j : Fin 4, inner ℝ (s1 j) (D j f)) →
            ∃ du : Fin 4 → H,
              (∀ (i : Fin 4) (f : H), inner ℝ (du i) (J f) = -inner ℝ u (D i f)) ∧
              (∀ i, ‖du i‖ ≤ κ⁻¹ * (‖s0 + lambda • u‖ + ∑ j : Fin 4, ‖s1 j‖)) ∧
              ∀ du' : Fin 4 → H,
                (∀ (i : Fin 4) (f : H), inner ℝ (du' i) (J f) = -inner ℝ u (D i f)) →
                du' = du


:= by
  classical
  intro r
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  intro E C A μ H LC F coeff q period lattice dirRead dirPC EndC IC IH
  intro J D T hJ hD hT hFlat a b c ε hε hSmall haε ha hb hc hper
  intro Au Bu Cu hAu hBu hCu P
  obtain ⟨hInjective,hDense,hSkew,hLap⟩ :=
    modal_jet_pairings J D T hJ hD hT
  refine ⟨hInjective,hDense,hSkew,?_⟩
  have hAperiod (i j : Fin 4) : ∀ k x, a i j (x + lattice k) = a i j x :=
    fun k x => (hper k x).1 i j
  have hPartBound (i j : Fin 4) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |fderiv ℝ (a i j) x (dir i)| ≤ M := by
    let aD : Phys → ℝ := fun x => fderiv ℝ (a i j) x (dir i)
    have hs : ContDiff ℝ ∞ aD :=
      (pinned1364% OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart partialD_smooth) i (ha i j)
    have hp : ∀ n x, aD (x+lattice n)=aD x :=
      (pinned1364% OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart partialD_periodic)
        (a i j) (ha i j) (hAperiod i j) i
    obtain ⟨M,hM,hb⟩ :=
      (pinned1364% OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart bounded_periodic)
        aD hs.continuous hp
    exact ⟨M,hM,fun x => by simpa only [Real.norm_eq_abs] using hb x⟩
  choose G hGpos hG using hPartBound
  let M := ∑ i : Fin 4, ∑ j : Fin 4, G i j
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hGpos i j
  have hDer (i j : Fin 4) (x : E) : |fderiv ℝ (a i j) x (dir i)| ≤ M :=
    (hG i j x).trans ((Finset.single_le_sum (fun k _ => hGpos i k)
      (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hGpos k l)
          (Finset.mem_univ i)))
  let B := ‖Cu‖ + ∑ i : Fin 4, ‖Bu i‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hCuNorm : ‖Cu‖ ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hBuNorm (i : Fin 4) : ‖Bu i‖ ≤ B :=
    (Finset.single_le_sum (fun k _ => norm_nonneg (Bu k)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (norm_nonneg Cu))
  let γ := 1-16*ε
  have hγ : 0 < γ := sub_pos.mpr hSmall
  obtain ⟨lambda₀,hLam₀,hSmall₀⟩ :=
    (pinned1364% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph choose_common_shift)
      B γ hB hγ
  let lambda := max lambda₀ (B + 2*(4*M+B)^2 + 1)
  have hLam : 1 ≤ lambda := hLam₀.trans (le_max_left _ _)
  have hLampos : 0 < lambda₀ := zero_lt_one.trans_le hLam₀
  have hLamEnergy : B + 2*(4*M+B)^2 + 1 ≤ lambda := le_max_right _ _
  have hLamSmall : 4*B*(Real.sqrt lambda)⁻¹ + B*lambda⁻¹ ≤ γ/2 := by
    have hle : lambda₀ ≤ lambda := le_max_left _ _
    exact (add_le_add
      (mul_le_mul_of_nonneg_left
        (inv_anti₀ (Real.sqrt_pos.2 hLampos) (Real.sqrt_le_sqrt hle)) (by positivity))
      (mul_le_mul_of_nonneg_left (inv_anti₀ hLampos hle) hB)).trans hSmall₀
  obtain ⟨U,hU,_,hJn,hDn,hTn,_,_,_,hFlatShift,_⟩ :=
    OriginalASDSamePhysicalTorusJetsAbsorbTheActualPositiveShift.the_same_real_scalar_H2_graph_has_the_exact_shift_and_uniform_lower_estimates
      r J D T hJ hD hT lambda hLam
  let Pshift := P + lambda • J
  let Pert : Event r :=
    (∑ i : Fin 4, ∑ j : Fin 4, Au i j * (T i j * U)) +
      (∑ i : Fin 4, Bu i * (D i * U)) + Cu * (J * U)
  have hAuNorm (i j : Fin 4) : ‖Au i j‖ ≤ ε :=
    (pinned1364% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph scalar_multiplier_norm)
      (Au i j) (a i j) ε hε (haε i j) (fun f => hAu f i j)
  have hPert : ‖Pert‖ ≤ 1-γ/2 := by
    have he :=
      (pinned1364% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph perturbation_bound)
        Au (fun i j => T i j * U) Bu (fun i => D i * U) Cu (J*U) B ε lambda
        hAuNorm hTn hBuNorm hDn hCuNorm hJn
    exact he.trans (by dsimp only [γ] at hLamSmall ⊢; linarith)
  have hFlatAt (f : H) : J f - ∑ i : Fin 4, T i i f = f := by
    have he := congrArg (fun m : Event r => m f) hFlat
    change (J - ∑ i : Fin 4, T i i) f = f at he
    simpa only [sub_apply, sum_apply] using he
  have hShiftAt (f : H) : lambda • J (U f) - ∑ i : Fin 4, T i i (U f) = f := by
    have he := congrArg (fun m : Event r => m f) hFlatShift
    change (lambda • (J.comp U) - ∑ i : Fin 4, (T i i).comp U) f = f at he
    simpa only [sub_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply] using he
  have hMulApp (A B : Event r) (f : H) : (A * B) f = A (B f) := rfl
  have hShiftOp : Pshift * U = 1 + Pert := by
    apply ContinuousLinearMap.ext
    intro f
    change P (U f) + lambda • J (U f) = f + Pert f
    calc
      _ = (lambda • J (U f) - ∑ i : Fin 4, T i i (U f)) + Pert f := by
        simp only [P,Pert,add_apply,sum_apply,neg_apply,hMulApp,ContinuousLinearMap.comp_apply]
        abel
      _ = _ := by rw [hShiftAt]
  let L : Event r := 1 + (lambda-1) • J
  have hLU : L * U = 1 := by
    apply ContinuousLinearMap.ext
    intro f
    change U f + (lambda-1) • J (U f) = f
    calc
      _ = (J (U f) - ∑ i : Fin 4, T i i (U f)) + (lambda-1) • J (U f) :=
        congrArg (fun w : H => w + (lambda-1) • J (U f)) (hFlatAt (U f)).symm
      _ = lambda • J (U f) - ∑ i : Fin 4, T i i (U f) := by
        rw [sub_smul,one_smul]
        abel
      _ = f := hShiftAt f
  have hUJ : U * J = J * U := by
    apply ContinuousLinearMap.ext
    intro f
    apply (pinned1364% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph modal_ext)
    intro s k
    change mode (U (J f)) s k = mode (J (U f)) s k
    have hJMode (g : H) : mode (J g) s k = (mass k : ℂ)⁻¹ * mode g s k := hJ g s k
    have hUMode (g : H) : mode (U g) s k =
        ((mass k : ℂ) / ((lambda + ∑ i : Fin 4, (k i : ℝ)^2 : ℝ) : ℂ)) * mode g s k := hU g s k
    simp only [hJMode,hUMode]
    ring
  have hUL : U * L = 1 := by
    calc
      U * L = L * U := by
        apply ContinuousLinearMap.ext
        intro f
        change U (f + (lambda-1) • J f) = U f + (lambda-1) • J (U f)
        have he := DFunLike.congr_fun hUJ f
        change U (J f) = J (U f) at he
        rw [map_add,map_smul,he]
      _ = 1 := hLU
  obtain ⟨Vp,hVpL,hVpR,_⟩ :=
    (pinned1364% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph inverse_near_one)
      Pert γ hγ hPert
  let Rp : Event r := U*Vp
  obtain ⟨hInvL,hInvR⟩ :=
    (pinned1364% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph inverse_on_same_input)
      Pshift U L Vp hUL (by rw [hShiftOp]; exact hVpL) (by rw [hShiftOp]; exact hVpR)
  refine ⟨lambda,1/4,Rp,hLam,by norm_num,?_⟩
  intro Pshift'
  run_tac liftM (recordBoundary "SAME_POSITIVE_SHIFT_AND_BOTH_ACTUAL_INVERSES")
  have hPrincipal (f : H) (i j : Fin 4) :
      |inner ℝ (J f) (Au i j (T i j f))| ≤
        ε * ‖D i f‖ * ‖D j f‖ + M * ‖J f‖ * ‖D j f‖ := by
    obtain ⟨v,U₀,U₁,U₂,hv,hU₀,hU₁,hU₂,_,hTU₀,hTU₁,hTU₂⟩ :=
      OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores.the_same_real_periodic_H2_resolvent_has_an_actual_smooth_physical_core
        r J D T hJ hD hT f
    have hLeft : Tendsto (fun n => |inner ℝ (U₀ n) (Au i j (U₂ i j n))|) atTop
        (𝓝 |inner ℝ (J f) (Au i j (T i j f))|) :=
      (hTU₀.inner ((Au i j).continuous.continuousAt.tendsto.comp (hTU₂ i j))).abs
    have hRight : Tendsto (fun n =>
      ε * ‖U₁ i n‖ * ‖U₁ j n‖ + M * ‖U₀ n‖ * ‖U₁ j n‖) atTop
        (𝓝 (ε * ‖D i f‖ * ‖D j f‖ + M * ‖J f‖ * ‖D j f‖)) :=
      ((tendsto_const_nhds.mul (hTU₁ i).norm).mul (hTU₁ j).norm).add
        ((tendsto_const_nhds.mul hTU₀.norm).mul (hTU₁ j).norm)
    refine le_of_tendsto_of_tendsto hLeft hRight (Filter.Eventually.of_forall fun n => ?_)
    exact principal_pair_bound (a i j) (v n) i j (ha i j) (hAperiod i j) (hv n).1 (hv n).2
      ε M hε hM (haε i j) (hDer i j) (U₀ n) (U₁ i n) (U₁ j n) (U₂ i j n)
      (Au i j (U₂ i j n)) (hU₀ n) (hU₁ i n) (hU₁ j n) (hU₂ i j n) (hAu (U₂ i j n) i j)
  have hEnergy (f : H) :
      (1/4 : ℝ) * (‖J f‖^2 + ∑ j : Fin 4, ‖D j f‖^2) ≤ inner ℝ (J f) (Pshift f) := by
    have hBterm (i : Fin 4) : |inner ℝ (J f) (Bu i (D i f))| ≤ B * ‖J f‖ * ‖D i f‖ := by
      calc
        _ ≤ ‖J f‖ * ‖Bu i (D i f)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖J f‖ * (‖Bu i‖ * ‖D i f‖) :=
          mul_le_mul_of_nonneg_left ((Bu i).le_opNorm _) (norm_nonneg _)
        _ ≤ ‖J f‖ * (B * ‖D i f‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hBuNorm i) (norm_nonneg _))
            (norm_nonneg _)
        _ = _ := by ring
    have hCterm : |inner ℝ (J f) (Cu (J f))| ≤ B * ‖J f‖^2 := by
      calc
        _ ≤ ‖J f‖ * ‖Cu (J f)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖J f‖ * (‖Cu‖ * ‖J f‖) :=
          mul_le_mul_of_nonneg_left (Cu.le_opNorm _) (norm_nonneg _)
        _ ≤ ‖J f‖ * (B * ‖J f‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCuNorm (norm_nonneg _))
            (norm_nonneg _)
        _ = _ := by ring
    have hBound := energy_lower ‖J f‖ ε M B lambda (fun i => ‖D i f‖)
      (fun i => inner ℝ (J f) (Bu i (D i f))) (fun i j => inner ℝ (J f) (Au i j (T i j f)))
      (inner ℝ (J f) (Cu (J f))) hε hSmall hM hB (norm_nonneg _) (fun _ => norm_nonneg _)
      hLamEnergy (hPrincipal f) hBterm hCterm
    have hPair : inner ℝ (J f) (Pshift f) =
        (∑ i : Fin 4, ‖D i f‖^2) + (∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (J f) (Au i j (T i j f))) +
          (∑ i : Fin 4, inner ℝ (J f) (Bu i (D i f))) + inner ℝ (J f) (Cu (J f)) + lambda * ‖J f‖^2 := by
      simp only [Pshift,P,add_apply,neg_apply,sum_apply,ContinuousLinearMap.comp_apply,smul_apply]
      exact expanded_real_energy (J f : HL r) (Cu (J f)) (fun i => T i i f) (fun i => Bu i (D i f))
        (fun i j => Au i j (T i j f)) (fun i => ‖D i f‖) lambda (hLap f)
    rw [hPair]
    exact hBound
  refine ⟨hInvL,hInvR,hEnergy,?_⟩
  exact dual_source_first_jet J P Rp D lambda (1/4) (by norm_num) hInjective hDense hSkew hInvR hEnergy

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicReciprocalWeakEquationSuppliesItsFirstMeasuredJets
