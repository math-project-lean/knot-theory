import KnotHolonomy.Dots.Development.SphereIntegration.ConeGaugeGreenIntegral
import KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.OriginalLeviCivitaFormulaUsesItsActualOverlappingChart
import KnotHolonomy.FullContracts20261013.BoundaryConeMetric
import KnotHolonomy.ProofExecution20261113.LeviCivitaKoszul
import KnotHolonomy.ProofExecution20261113.SmoothFirstCovariantTensor

noncomputable section

open Set Filter Function Topology Manifold Matrix Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators Matrix InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ChernSimonsFunctional
open KnotHolonomy.FullContracts20261013
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndScalarTraceHasItsActualCompactGreenTest

def ExpectedWholeB2359 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    ∀ a : (q : P) → TangentSpace (𝓡 3) q →L[ℝ] ℝ,
      let T := fun q : P => ContinuousMultilinearMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
      CovariantSobolev.SmoothTensor ℝ T →
      let ρ := nativeConeCoordinateDensity K (n : ℝ) 1
      let m := fun (i : Fin 3) (q : P) =>
        ρ q * a q (nativeConeRaisedCoordinate K (n : ℝ) 1 q i)
      let δ := fun q : P => -(∑ i : Fin 3, CovariantSobolev.jetAt ℝ g D T 1 q ![e q i,e q i])
      let readForm := fun q : P => (WithLp.toLp 2 (fun i => a q (e q i)) : E)
      let grad := fun (f : P → ℝ) (q : P) =>
        (WithLp.toLp 2 (fun i : Fin 3 => mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f q (e q i)) : E)
      (∀ i : Fin 3, ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (m i)) ∧
      (∀ q, δ q = -( (ρ q)⁻¹ * ∑ i : Fin 3,
        complementDirectionalDerivative (1 : Circle) (m i) (Pi.single i 1) q)) ∧
      ∀ f : P → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
        Integrable (fun q => ⟪readForm q, grad f q⟫_ℝ) μ ∧
        Integrable (fun q => f q * δ q) μ ∧
        (∫ q, ⟪readForm q, grad f q⟫_ℝ ∂μ) = (∫ q, f q * δ q ∂μ)

open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev Gram := Matrix (Fin 3) (Fin 3) ℝ
private abbrev ConeField (K : Representative) := (q : Complement K) → TangentSpace (𝓡 3) q

private abbrev SmoothField {K : Representative} (X : ConeField K) :=
  ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) (Complement K)))

private abbrev OneForm (K : Representative) :=
  (q : Complement K) → TangentSpace (𝓡 3) q →L[ℝ] ℝ

private def oneTensor {K : Representative} (a : OneForm K) :
    Tensor (n := 3) (V := Bundle.Trivial (Complement K) ℝ) 1 :=
  fun q => ContinuousMultilinearMap.ofSubsingleton ℝ
    (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)

private abbrev coordinateAxis (K : Representative) (i : Fin 3) : ConeField K :=
  fun q => complementCoordinateFrame K (1 : Circle) q (Pi.single i 1)

private abbrev coordinateRead (K : Representative) (i : Fin 3) (q : Complement K) :=
  nativeCoordinateCovector K (1 : Circle) q i

private abbrev directional {K : Representative} (f : Complement K → ℝ)
    (i : Fin 3) (q : Complement K) :=
  complementDirectionalDerivative (1 : Circle) f (Pi.single i 1) q

private abbrev physicalAxis (K : Representative) (nu : ℝ) (i : Fin 3) : ConeField K :=
  fun q => patchedConeFrame K nu (1 : Circle) q i

private theorem coordinateAxis_smooth (K : Representative) (i : Fin 3) :
    SmoothField (coordinateAxis K i) :=
  complementCoordinateFrame_contMDiff K (1 : Circle) (Pi.single i 1)

private theorem coordinateRead_axis (K : Representative) (i j : Fin 3) (q : Complement K) :
    coordinateRead K i q (coordinateAxis K j q) = if i = j then 1 else 0 := by
  change (mvfderiv (𝓡 3) (complementCoordinates K (1 : Circle)) q
    (complementCoordinateFrame K (1 : Circle) q (Pi.single j 1))) i = _
  rw [complementCoordinateFrame_velocity]
  simp [Pi.single_apply]

private theorem directional_mul {K : Representative} (f g : Complement K → ℝ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (i : Fin 3) (q : Complement K) :
    directional (fun x => f x * g x) i q =
      f q * directional g i q + g q * directional f i q := by
  change (mvfderiv (𝓡 3) (fun x => f x * g x) q) (coordinateAxis K i q) =
    f q * (mvfderiv (𝓡 3) g q) (coordinateAxis K i q) +
      g q * (mvfderiv (𝓡 3) f q) (coordinateAxis K i q)
  rw [mvfderiv_fun_mul (hf.mdifferentiable (by simp) q) (hg.mdifferentiable (by simp) q)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]

private theorem scalarEvaluation_smooth {K : Representative} (a : OneForm K)
    (ha : SmoothTensor ℝ (oneTensor a)) (Y : ConeField K) (hY : SmoothField Y) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun q => a q (Y q)) := by
  have h := SmoothFirstCovariantTensor.tensorEvaluation_contMDiffOn
    ℝ (oneTensor a) ha Set.univ isOpen_univ (fun _ : Fin 1 => Y)
    (fun _ => hY.contMDiffOn)
  apply (contMDiff_trivial_section_iff (𝓡 3) ℝ _).mp
  simpa [oneTensor] using contMDiffOn_univ.mp h

private theorem oneJet_eval {K : Representative} (g : SmoothMetric (n := 3) (Complement K))
    (a : OneForm K) (ha : SmoothTensor ℝ (oneTensor a)) (q : Complement K)
    (X Y : ConeField K) (hX : SmoothField X) (hY : SmoothField Y) :
    jetAt ℝ g (trivialNativeCovariantDerivative (M := Complement K) (𝓡 3) ℝ)
      (oneTensor a) 1 q ![X q, Y q] =
      mvfderiv (𝓡 3) (fun p => a p (Y p)) q (X q) -
        a q (leviCivitaFormula g Y X q) := by
  let D := trivialNativeCovariantDerivative (M := Complement K) (𝓡 3) ℝ
  let U : Fin 2 → ConeField K := ![X, Y]
  have hU (i : Fin 2) : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, U i x⟩ : TangentBundle (𝓡 3) (Complement K))) q := by
    fin_cases i
    · exact hX.contMDiffAt
    · exact hY.contMDiffAt
  have he := covariantStep_eq_firstTensor ℝ g D (oneTensor a) ha q U hU
  have hv : (fun i => U i q) = ![X q, Y q] := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at he
  have hj := congrFun (firstTensor_full_value ℝ g D (oneTensor a) ha q) ![X q, Y q]
  rw [← hj, ← he]
  simp [covariantStep, U, D, oneTensor]

private theorem det_by_rows (A : Gram) :
    A.det = ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin 3, A i (σ i) := by
  rw [← Matrix.det_transpose A, Matrix.det_apply']
  rfl

private theorem determinant_replace_row (A B : Gram) (hA : IsUnit A.det) (i : Fin 3) :
    (A.updateRow i (B i)).det = A.det * (B * A⁻¹) i i := by
  classical
  have hRow : (∑ j : Fin 3, (B * A⁻¹) i j • A j) = B i := by
    ext k
    have hCancel : (B * A⁻¹) * A = B := by
      rw [mul_assoc, Matrix.nonsing_inv_mul A hA, mul_one]
    have h := congrArg (fun M : Gram => M i k) hCancel
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply] using h
  nth_rw 1 [← hRow]
  rw [Matrix.det_updateRow_sum, smul_eq_mul, mul_comm]

private theorem determinant_directional {K : Representative} (A : Complement K → Gram)
    (ha : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun q => A q i j))
    (q : Complement K) (k : Fin 3) :
    directional (fun p => (A p).det) k q =
      ∑ i : Fin 3, ((A q).updateRow i (fun j => directional (fun p => A p i j) k q)).det := by
  classical
  let L (i j : Fin 3) : TangentSpace (𝓡 3) q →L[ℝ] ℝ :=
    mvfderiv (𝓡 3) (fun p => A p i j) q
  have hD (i j : Fin 3) : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ)
      (fun p => A p i j) q (L i j) := ((ha i j).mdifferentiable (by simp) q).hasMFDerivAt
  let productRow (σ : Equiv.Perm (Fin 3)) : Complement K → ℝ :=
    ∏ i : Fin 3, fun p => A p i (σ i)
  let sign (σ : Equiv.Perm (Fin 3)) : ℝ := (Equiv.Perm.sign σ : ℤ)
  let determinantSum : Complement K → ℝ := ∑ σ, sign σ • productRow σ
  let derivativeRow (σ : Equiv.Perm (Fin 3)) : TangentSpace (𝓡 3) q →L[ℝ] ℝ :=
    ∑ i : Fin 3, (∏ j ∈ Finset.univ.erase i, A q j (σ j)) • L i (σ i)
  let derivativeSum : TangentSpace (𝓡 3) q →L[ℝ] ℝ := ∑ σ, sign σ • derivativeRow σ
  have hP (σ : Equiv.Perm (Fin 3)) :
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (productRow σ) q (derivativeRow σ) :=
    HasMFDerivAt.prod (t := Finset.univ) (fun i _ => hD i (σ i))
  have hS : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) determinantSum q derivativeSum :=
    HasMFDerivAt.sum (t := Finset.univ) (fun σ _ => (hP σ).const_smul (sign σ))
  have hd : (fun p => (A p).det) = determinantSum := by
    funext p
    simpa only [determinantSum, productRow, sign, Finset.sum_apply, Pi.smul_apply,
      Finset.prod_apply, smul_eq_mul] using det_by_rows (A p)
  have hactual : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun p => (A p).det) q derivativeSum := by
    rw [hd]
    exact hS
  have hm := congrArg (fun D : TangentSpace (𝓡 3) q →L[ℝ] ℝ =>
    D (coordinateAxis K k q)) hactual.mfderiv
  change (mvfderiv (𝓡 3) (fun p => (A p).det) q) (coordinateAxis K k q) =
    ∑ i : Fin 3, ((A q).updateRow i (fun j => L i j (coordinateAxis K k q))).det
  have he : (mvfderiv (𝓡 3) (fun p => (A p).det) q) (coordinateAxis K k q) =
      ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i : Fin 3, (∏ j ∈ Finset.univ.erase i, A q j (σ j)) *
          L i (σ i) (coordinateAxis K k q) := by
    calc
      _ = derivativeSum (coordinateAxis K k q) := hm
      _ = _ := by
        unfold derivativeSum
        rw [_root_.sum_apply]
        apply Finset.sum_congr rfl
        intro σ _
        rw [_root_.smul_apply, smul_eq_mul]
        change sign σ * derivativeRow σ (coordinateAxis K k q) = sign σ * _
        congr 1
  rw [he]
  simp_rw [Finset.mul_sum]
  simp_rw [det_by_rows]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  rw [← Finset.prod_erase_mul Finset.univ
    (fun j => ((A q).updateRow i (fun l => L i l (coordinateAxis K k q))) j (σ j))
    (Finset.mem_univ i), Matrix.updateRow_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hj)]

private theorem trace_compatible_rows (A B C : Gram) (hA : IsUnit A.det)
    (hB : B = Cᵀ * A + A * C) :
    Matrix.trace (B * A⁻¹) = 2 * Matrix.trace C := by
  rw [hB, add_mul, Matrix.trace_add, mul_assoc Cᵀ A A⁻¹, Matrix.mul_nonsing_inv A hA,
    mul_one, Matrix.trace_transpose, Matrix.trace_mul_comm (A * C) A⁻¹,
    ← mul_assoc, Matrix.nonsing_inv_mul A hA, one_mul, two_mul]

run_cmd Lean.logInfo "B2359:SCALAR_JET_AND_MATRIX_DERIVATIVE"


private theorem gram_smooth (K : Representative) (nu : ℝ) (i j : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p => patchedConeCoordinateGram K nu 1 p i j) := by
  let X := coordinateAxis K i
  let Y := coordinateAxis K j
  have hx : SmoothField X := coordinateAxis_smooth K i
  have hy : SmoothField Y := coordinateAxis_smooth K j
  have hxy : SmoothField (X + Y) := hx.add_section hy
  let Q := patchedConeInner_quadratic_contMDiff K nu
  have h := (((Q.comp hxy).sub (Q.comp hx)).sub (Q.comp hy)).div_const 2
  apply h.congr
  intro p
  exact patchedConeInner_polarization K nu p (X p) (Y p)

private def connectionRows (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (q : Complement K) (i : Fin 3) : Gram :=
  fun l j => coordinateRead K l q
    (leviCivitaFormula (BoundaryConeMetric.metric K nu hnu)
      (coordinateAxis K j) (coordinateAxis K i) q)

private theorem connectionRows_symm (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (q : Complement K) (l i j : Fin 3) :
    connectionRows K nu hnu q i l j = connectionRows K nu hnu q j l i := by
  let X := coordinateAxis K i
  let Y := coordinateAxis K j
  have h := LeviCivitaKoszul.torsion_free (BoundaryConeMetric.metric K nu hnu) q X Y
    ((coordinateAxis_smooth K i).mdifferentiable (by simp) q)
    ((coordinateAxis_smooth K j).mdifferentiable (by simp) q)
  rw [show _root_.VectorField.mlieBracket (𝓡 3) X Y q = 0 from
    complementCoordinateFrame_mlieBracket K (1 : Circle) (Pi.single i 1) (Pi.single j 1) q] at h
  exact congrArg (coordinateRead K l q) (sub_eq_zero.mp h)

private theorem gram_derivative_compatible (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (q : Complement K) (k : Fin 3) :
    (Matrix.of fun i j => directional (fun p => patchedConeCoordinateGram K nu 1 p i j) k q) =
      (connectionRows K nu hnu q k)ᵀ * patchedConeCoordinateGram K nu 1 q +
        patchedConeCoordinateGram K nu 1 q * connectionRows K nu hnu q k := by
  let g := BoundaryConeMetric.metric K nu hnu
  let X := coordinateAxis K k
  let A := patchedConeCoordinateGram K nu 1 q
  let C := connectionRows K nu hnu q k
  ext i j
  let Y := coordinateAxis K i
  let Z := coordinateAxis K j
  let U := leviCivitaFormula g Y X q
  let V := leviCivitaFormula g Z X q
  have hd (a : Fin 3) := (coordinateAxis_smooth K a).mdifferentiable (by simp) q
  have h := LeviCivitaKoszul.metric_compatible g q X Y Z (hd k) (hd i) (hd j)
  have hfirst : g.tensor q U (Z q) = ∑ l : Fin 3, C l i * A l j := by
    conv_lhs => rw [← nativeCoordinateFrame_expansion K 1 q U]
    simp only [map_sum, _root_.sum_apply, map_smul,
      _root_.smul_apply, smul_eq_mul]
    rfl
  have hsecond : g.tensor q (Y q) V = ∑ l : Fin 3, A i l * C l j := by
    conv_lhs => rw [← nativeCoordinateFrame_expansion K 1 q V]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro l _
    exact mul_comm _ _
  change directional (fun p => patchedConeCoordinateGram K nu 1 p i j) k q =
    (∑ l : Fin 3, C l i * A l j) + (∑ l : Fin 3, A i l * C l j)
  exact h.trans (congrArg₂ (· + ·) hfirst hsecond)

private theorem density_directional (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (q : Complement K) (k : Fin 3) :
    directional (nativeConeCoordinateDensity K nu 1) k q =
      nativeConeCoordinateDensity K nu 1 q *
        ∑ j : Fin 3, connectionRows K nu hnu q j j k := by
  let A := patchedConeCoordinateGram K nu 1
  let C := connectionRows K nu hnu q k
  let rho := nativeConeCoordinateDensity K nu 1
  have hpos (p : Complement K) : 0 < rho p := nativeConeCoordinateDensity_pos K hnu 1 p
  have hdet (p : Complement K) : 0 < (A p).det := by
    rw [show (A p).det = _ from patchedConeCoordinateGram_det K nu 1 p]
    exact mul_pos (pow_pos (complementFrameScale_pos K 1 p) _) (patchedConeGram_det_pos K hnu 1 p)
  have hs : (fun p => (A p).det) = fun p => rho p * rho p := by
    funext p
    rw [show rho p = _ from nativeConeCoordinateDensity_eq_sqrt_det K nu 1 p]
    exact (Real.mul_self_sqrt (hdet p).le).symm
  have hu : IsUnit (A q).det := isUnit_iff_ne_zero.mpr (hdet q).ne'
  let B : Gram := Matrix.of fun i j => directional (fun p => A p i j) k q
  have hJ : directional (fun p => (A p).det) k q =
      (A q).det * Matrix.trace (B * (A q)⁻¹) := by
    rw [determinant_directional A (gram_smooth K nu) q k, Matrix.trace, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact determinant_replace_row (A q) B hu i
  rw [trace_compatible_rows (A q) B C hu (gram_derivative_compatible K nu hnu q k)] at hJ
  have hρ := nativeConeCoordinateDensity_contMDiff K hnu (1 : Circle)
  rw [hs, directional_mul rho rho hρ hρ, congrFun hs q] at hJ
  have htrace : Matrix.trace C = ∑ j : Fin 3, connectionRows K nu hnu q j j k := by
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro j _
    exact connectionRows_symm K nu hnu q j k j
  rw [htrace] at hJ
  have hr : rho q ≠ 0 := (hpos q).ne'
  apply (mul_left_cancel₀ hr)
  nlinarith only [hJ]

run_cmd Lean.logInfo "B2359:ACTUAL_CONE_DENSITY"


private abbrev raisedAxis (K : Representative) (nu : ℝ) (i : Fin 3) : ConeField K :=
  fun q => nativeConeRaisedCoordinate K nu (1 : Circle) q i

private theorem raisedAxis_smooth (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (i : Fin 3) : SmoothField (raisedAxis K nu i) :=
  nativeConeRaisedCoordinate_contMDiff K hnu 1 i

private abbrev dualComponents {K : Representative} (nu : ℝ) (a : OneForm K)
    (i : Fin 3) (q : Complement K) := a q (raisedAxis K nu i q)

private def metricDual {K : Representative} (nu : ℝ) (a : OneForm K) : ConeField K :=
  fun q => ∑ i : Fin 3, dualComponents nu a i q • coordinateAxis K i q

private theorem metricDual_smooth {K : Representative} (nu : ℝ) (hnu : nu ≠ 0)
    (a : OneForm K) (ha : SmoothTensor ℝ (oneTensor a)) : SmoothField (metricDual nu a) := by
  exact ContMDiff.sum_section (fun i _ =>
    (scalarEvaluation_smooth a ha _ (raisedAxis_smooth K nu hnu i)).smul_section
      (coordinateAxis_smooth K i))

private theorem metricDual_expand {K : Representative} (nu : ℝ) (hnu : nu ≠ 0)
    (a : OneForm K) (q : Complement K) :
    metricDual nu a q = ∑ j : Fin 3, a q (physicalAxis K nu j q) • physicalAxis K nu j q := by
  unfold metricDual
  simp only [dualComponents, raisedAxis, nativeConeRaisedCoordinate_eq_frameSum K hnu, map_sum,
    map_smul, smul_eq_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hexpand := congrArg (fun v : TangentSpace (𝓡 3) q => a q (physicalAxis K nu j q) • v)
    (nativeCoordinateFrame_expansion K 1 q (physicalAxis K nu j q))
  rw [← hexpand, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul, mul_comm]

private theorem metricDual_pair {K : Representative} (nu : ℝ) (hnu : nu ≠ 0)
    (a : OneForm K) (q : Complement K) (v : TangentSpace (𝓡 3) q) :
    (BoundaryConeMetric.metric K nu hnu).tensor q (metricDual nu a q) v = a q v := by
  rw [metricDual_expand nu hnu a q]
  simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply,
    smul_eq_mul, BoundaryConeMetric.metric_tensor_apply]
  conv_rhs =>
    rw [← patchedConeFrame_expansion K hnu 1 q v, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, patchedConeCoframe, patchedConeFlat_apply, mul_comm]

private theorem trace_in_coordinates {K : Representative} (nu : ℝ) (hnu : nu ≠ 0)
    (q : Complement K)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 3) q) ℝ) :
    (∑ j : Fin 3, B ![physicalAxis K nu j q, physicalAxis K nu j q]) =
      ∑ i : Fin 3, B ![coordinateAxis K i q, raisedAxis K nu i q] := by
  classical
  have left (v : TangentSpace (𝓡 3) q) (w : Fin 3 → TangentSpace (𝓡 3) q)
      (c : Fin 3 → ℝ) :
      B ![∑ i : Fin 3, c i • w i, v] = ∑ i : Fin 3, c i * B ![w i, v] := by
    have h (x : TangentSpace (𝓡 3) q) :
        ![x, v] = Function.update (![0, v] : Fin 2 → TangentSpace (𝓡 3) q) 0 x := by
      funext i
      fin_cases i <;> simp
    rw [h (∑ i : Fin 3, c i • w i)]
    change B.toMultilinearMap (Function.update _ _ _) = _
    rw [MultilinearMap.map_update_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [MultilinearMap.map_update_smul, ← h]
    rfl
  have right (v : TangentSpace (𝓡 3) q) (w : Fin 3 → TangentSpace (𝓡 3) q)
      (c : Fin 3 → ℝ) :
      B ![v, ∑ i : Fin 3, c i • w i] = ∑ i : Fin 3, c i * B ![v, w i] := by
    have h (x : TangentSpace (𝓡 3) q) :
        ![v, x] = Function.update (![v, 0] : Fin 2 → TangentSpace (𝓡 3) q) 1 x := by
      funext i
      fin_cases i <;> simp
    rw [h (∑ i : Fin 3, c i • w i)]
    change B.toMultilinearMap (Function.update _ _ _) = _
    rw [MultilinearMap.map_update_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [MultilinearMap.map_update_smul, ← h]
    rfl
  calc
    _ = ∑ j : Fin 3, ∑ i : Fin 3,
        coordinateRead K i q (physicalAxis K nu j q) *
          B ![coordinateAxis K i q, physicalAxis K nu j q] := by
      apply Finset.sum_congr rfl
      intro j _
      nth_rw 1 [← nativeCoordinateFrame_expansion K 1 q (physicalAxis K nu j q)]
      exact left _ _ _
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
        coordinateRead K i q (physicalAxis K nu j q) *
          B ![coordinateAxis K i q, physicalAxis K nu j q] := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show raisedAxis K nu i q = _ from nativeConeRaisedCoordinate_eq_frameSum K hnu 1 q i]
      exact (right _ _ _).symm

private theorem covariantField_sum {K : Representative} (g : SmoothMetric (n := 3) (Complement K))
    (q : Complement K) (X : ConeField K) (Y : Fin 3 → ConeField K)
    (hY : ∀ j, SmoothField (Y j)) :
    leviCivitaFormula g (∑ j : Fin 3, Y j) X q =
      ∑ j : Fin 3, leviCivitaFormula g (Y j) X q := by
  classical
  have hz : leviCivitaFormula g (0 : ConeField K) X q = 0 := by
    have hd : chartVector q (0 : ConeField K) = 0 := by
      funext z
      simp only [chartVector, Pi.zero_apply, map_zero]
    simp [leviCivitaFormula, hd]
  change leviCivitaFormula g (∑ j ∈ (Finset.univ : Finset (Fin 3)), Y j) X q = _
  have H (S : Finset (Fin 3)) :
      leviCivitaFormula g (∑ j ∈ S, Y j) X q =
        ∑ j ∈ S, leviCivitaFormula g (Y j) X q := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hz
    | insert j S hj hS =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, ← hS]
      apply leviCivitaFormula_add
      · exact (hY j).mdifferentiable (by simp) q
      · simpa only [Finset.sum_apply] using
          (ContMDiff.sum_section (s := S) (fun l _ => hY l)).mdifferentiable (by simp) q
  exact H Finset.univ

private theorem dual_derivative_read {K : Representative} (nu : ℝ) (hnu : nu ≠ 0)
    (a : OneForm K) (ha : SmoothTensor ℝ (oneTensor a)) (q : Complement K) (i : Fin 3) :
    coordinateRead K i q (leviCivitaFormula (BoundaryConeMetric.metric K nu hnu)
        (metricDual nu a) (coordinateAxis K i) q) =
      directional (dualComponents nu a i) i q +
        ∑ j : Fin 3, (dualComponents nu a j q) * connectionRows K nu hnu q i i j := by
  let g := BoundaryConeMetric.metric K nu hnu
  let U := dualComponents nu a
  let X := coordinateAxis K
  have hu (j : Fin 3) := scalarEvaluation_smooth a ha _ (raisedAxis_smooth K nu hnu j)
  have hv : metricDual nu a = ∑ j : Fin 3, U j • X j := by
    funext q
    simp only [metricDual, U, X, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  have hLeibniz (j : Fin 3) :
      leviCivitaFormula g (U j • X j) (X i) q =
        U j q • leviCivitaFormula g (X j) (X i) q +
          directional (U j) i q • X j q := by
    exact leviCivitaFormula_smul g q (U j) ((hu j).mdifferentiable (by simp) q)
      (X j) (X i) ((coordinateAxis_smooth K j).mdifferentiable (by simp) q)
  have hs (j : Fin 3) : SmoothField (U j • X j) :=
    (hu j).smul_section (coordinateAxis_smooth K j)
  calc
    _ = ∑ j : Fin 3, (U j q * connectionRows K nu hnu q i i j +
          directional (U j) i q * coordinateRead K i q (X j q)) := by
      change coordinateRead K i q (leviCivitaFormula g (metricDual nu a) (X i) q) = _
      rw [hv, covariantField_sum g q (X i) _ hs, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hLeibniz, map_add, map_smul, map_smul]
      rfl
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [X, coordinateRead_axis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_univ i)]
      rw [add_comm]
private theorem scalar_trace_flux (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (a : OneForm K) (ha : SmoothTensor ℝ (oneTensor a)) (q : Complement K) :
    (∑ i : Fin 3, jetAt ℝ (BoundaryConeMetric.metric K nu hnu)
      (trivialNativeCovariantDerivative (M := Complement K) (𝓡 3) ℝ) (oneTensor a) 1 q
      ![physicalAxis K nu i q, physicalAxis K nu i q]) =
      (nativeConeCoordinateDensity K nu 1 q)⁻¹ *
        ∑ i : Fin 3, directional (fun p => nativeConeCoordinateDensity K nu 1 p *
            dualComponents nu a i p) i q := by
  let g := BoundaryConeMetric.metric K nu hnu
  let D := trivialNativeCovariantDerivative (M := Complement K) (𝓡 3) ℝ
  let X := coordinateAxis K
  let Y := raisedAxis K nu
  let V := metricDual nu a
  let U := dualComponents nu a
  let C : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i l j => connectionRows K nu hnu q i l j
  let rho := nativeConeCoordinateDensity K nu 1
  have hρ := nativeConeCoordinateDensity_contMDiff K hnu (1 : Circle)
  have hpos : rho q ≠ 0 := (nativeConeCoordinateDensity_pos K hnu 1 q).ne'
  have hU (i : Fin 3) := scalarEvaluation_smooth a ha (Y i) (raisedAxis_smooth K nu hnu i)
  have hV := metricDual_smooth nu hnu a ha
  have hconv (i : Fin 3) :
      jetAt ℝ g D (oneTensor a) 1 q ![X i q, Y i q] =
        coordinateRead K i q (leviCivitaFormula g V (X i) q) := by
    rw [oneJet_eval g a ha q (X i) (Y i) (coordinateAxis_smooth K i)
      (raisedAxis_smooth K nu hnu i)]
    have hpair : (fun p => a p (Y i p)) = fun p => g.tensor p (V p) (Y i p) :=
      funext fun p => (metricDual_pair nu hnu a p (Y i p)).symm
    rw [hpair, LeviCivitaKoszul.metric_compatible g q (X i) V (Y i)
      ((coordinateAxis_smooth K i).mdifferentiable (by simp) q)
      (hV.mdifferentiable (by simp) q)
      ((raisedAxis_smooth K nu hnu i).mdifferentiable (by simp) q),
      metricDual_pair nu hnu a q, add_sub_cancel_right]
    change patchedConeInner K nu q _ _ = _
    rw [patchedConeInner_symmetric K nu q]
    exact patchedConeInner_sharp K hnu 1 q _ _
  have htrace := trace_in_coordinates nu hnu q (firstTensor ℝ g D (oneTensor a) ha q)
  simp only [firstTensor_full_value] at htrace
  change (∑ i : Fin 3, jetAt ℝ g D (oneTensor a) 1 q _) = (rho q)⁻¹ * _
  rw [htrace]
  have hread : (∑ i : Fin 3, jetAt ℝ g D (oneTensor a) 1 q ![X i q, Y i q]) =
      ∑ i : Fin 3, (directional (U i) i q + ∑ j : Fin 3, U j q * C i i j) :=
    Finset.sum_congr rfl fun i _ => (hconv i).trans (dual_derivative_read nu hnu a ha q i)
  rw [hread]
  have hprod (i : Fin 3) :
      (rho q)⁻¹ * directional (fun p => rho p * U i p) i q =
        directional (U i) i q + U i q * ∑ j : Fin 3, C j j i := by
    rw [directional_mul rho (U i) hρ (hU i), density_directional K nu hnu q i]
    field_simp [hpos]
    ring
  rw [Finset.mul_sum]
  have hsum : (∑ i : Fin 3, (rho q)⁻¹ * directional (fun p => rho p * U i p) i q) =
      ∑ i : Fin 3, (directional (U i) i q + U i q * ∑ j : Fin 3, C j j i) :=
    Finset.sum_congr rfl fun i _ => hprod i
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

run_cmd Lean.logInfo "B2359:ACTUAL_STOKES_FLUX_READOUT"


private theorem compactGreen_integral (K : Representative) (nu : ℝ) (hnu : 0 < nu)
    (a : OneForm K) (ha : SmoothTensor ℝ (oneTensor a))
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hs : HasCompactSupport f) :
    let ρ := nativeConeCoordinateDensity K nu 1
    let m := fun (i : Fin 3) p => ρ p * dualComponents nu a i p
    let δ := fun p => -(ρ p)⁻¹ * ∑ i : Fin 3, directional (m i) i p
    let b := fun p => ⟪(WithLp.toLp 2 (fun j : Fin 3 => a p (physicalAxis K nu j p)) :
      EuclideanSpace ℝ (Fin 3)),
      (WithLp.toLp 2 (fun j : Fin 3 => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f p
        (physicalAxis K nu j p)) : EuclideanSpace ℝ (Fin 3))⟫_ℝ
    Integrable b (patchedConeMeasure K nu) ∧ Integrable (fun p => f p * δ p) (patchedConeMeasure K nu) ∧
      (∫ p, b p ∂patchedConeMeasure K nu) = ∫ p, f p * δ p ∂patchedConeMeasure K nu := by
  dsimp only
  let ρ := nativeConeCoordinateDensity K nu 1
  let U := dualComponents nu a
  let m (i : Fin 3) (p : Complement K) := ρ p * U i p
  let δ (p : Complement K) := -(ρ p)⁻¹ * ∑ i : Fin 3, directional (m i) i p
  let b (p : Complement K) := ⟪(WithLp.toLp 2 (fun j : Fin 3 => a p (physicalAxis K nu j p)) :
    EuclideanSpace ℝ (Fin 3)),
    (WithLp.toLp 2 (fun j : Fin 3 => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f p
      (physicalAxis K nu j p)) : EuclideanSpace ℝ (Fin 3))⟫_ℝ
  let G (p : Complement K) := f p * δ p
  let μ := patchedConeMeasure K nu
  let : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hnu
  have hρ := nativeConeCoordinateDensity_contMDiff K hnu.ne' (1 : Circle)
  have hρinv := nativeConeCoordinateDensity_inv_contMDiff K hnu.ne' (1 : Circle)
  have hm (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (m i) :=
    hρ.mul (scalarEvaluation_smooth a ha _ (raisedAxis_smooth K nu hnu.ne' i))
  have hG : Continuous G := (hf.mul (hρinv.neg.mul
    (contMDiff_finsetSum (fun i _ => complementDirectionalDerivative_smooth (1 : Circle)
      (hm i) (Pi.single i 1))))).continuous
  have hGc : HasCompactSupport G := by
    apply hs.mono
    intro p hp
    contrapose! hp
    simp only [mem_support, not_not] at hp ⊢
    simp [G, hp]
  have hGi : Integrable G μ := hG.integrable_of_hasCompactSupport hGc
  let F (i : Fin 3) := patchedConeOrientedCoefficient K nu 1
    (complementDirectionalDerivative (1 : Circle) (fun p => f p * m i p) (Pi.single i 1))
  have hFc (i : Fin 3) : HasCompactSupport (fun p => f p * m i p) := by
    apply hs.mono
    intro p hp
    contrapose! hp
    simp only [mem_support, not_not] at hp ⊢
    simp [hp]
  have hF (i : Fin 3) : Integrable (F i) μ ∧ (∫ p, F i p ∂μ) = 0 :=
    patchedCone_integral_coordinateDerivative_eq_zero K hnu.ne' 1
      (hf.mul (hm i)) (hFc i) (Pi.single i 1)
  have hpair (p : Complement K) : b p = ∑ i : Fin 3, U i p * directional f i p := by
    have h := nativeConeOneFormInner_coordinate K hnu.ne' 1 p (mvfderiv (𝓡 3) f p) (a p)
    simp only [nativeConeOneFormInner, Real.inner_apply] at h
    have hb : b p = ∑ j : Fin 3, (mvfderiv (𝓡 3) f p) (physicalAxis K nu j p) *
        a p (physicalAxis K nu j p) := by
      simp only [b, EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial]
      rfl
    rw [hb]
    simpa only [U, dualComponents, raisedAxis, directional, complementDirectionalDerivative,
      mul_comm] using h
  have hid : (fun p => b p - G p) = fun p => ∑ i : Fin 3, F i p := by
    funext p
    rw [hpair]
    have hr : ρ p ≠ 0 := (nativeConeCoordinateDensity_pos K hnu.ne' 1 p).ne'
    have hFi (i : Fin 3) : F i p = (ρ p)⁻¹ * (f p * directional (m i) i p) +
        U i p * directional f i p := by
      change (ρ p)⁻¹ * directional (fun q => f q * m i q) i p = _
      rw [directional_mul f (m i) hf (hm i)]
      change (ρ p)⁻¹ * (f p * directional (m i) i p +
        (ρ p * U i p) * directional f i p) = _
      field_simp [hr]
    simp_rw [hFi]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, G, δ]
    ring
  have hsum : Integrable (fun p => ∑ i : Fin 3, F i p) μ :=
    integrable_finsetSum _ (fun i _ => (hF i).1)
  have hsub : Integrable (fun p => b p - G p) μ := hid ▸ hsum
  have hbi : Integrable b μ := by
    exact (hsub.add hGi).congr (Filter.Eventually.of_forall (fun p => by simp))
  have hz : (∫ p, b p - G p ∂μ) = 0 := by
    rw [hid, integral_finsetSum _ (fun i _ => (hF i).1)]
    simp only [(hF _).2, Finset.sum_const_zero]
  rw [integral_sub hbi hGi] at hz
  exact ⟨hbi, hGi, sub_eq_zero.mp hz⟩

/-- The literal native scalar first-jet trace is the actual patched cone divergence.
The same coordinate flux yields the compact Green identity by patched cone Stokes. -/
theorem the_original_end_scalar_trace_has_its_actual_compact_green_test :
    ExpectedWholeB2359 := by
  intro K n hn hnu P E μ g e D a T ha ρ m δ readForm grad
  have hnuPos : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha' : SmoothTensor ℝ (oneTensor a) := ha
  have hs (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (m i) :=
    (nativeConeCoordinateDensity_contMDiff K hnu 1).mul
      (scalarEvaluation_smooth a ha' _ (raisedAxis_smooth K (n : ℝ) hnu i))
  have hδ (q : P) : δ q = -((ρ q)⁻¹ * ∑ i : Fin 3, directional (m i) i q) :=
    congrArg Neg.neg (scalar_trace_flux K (n : ℝ) hnu a ha' q)
  refine ⟨hs, hδ, ?_⟩
  intro f hf hfc
  have h := compactGreen_integral K (n : ℝ) hnuPos a ha' f hf hfc
  have hδfun : δ = fun q => -(ρ q)⁻¹ * ∑ i : Fin 3, directional (m i) i q := by
    funext q
    rw [hδ, neg_mul]
  dsimp only at h
  rw [hδfun]
  exact h

run_cmd Lean.logInfo "B2359:KERNEL_EOF"


end KnotHolonomy.ProofExecution20261113.OriginalEndScalarTraceHasItsActualCompactGreenTest
